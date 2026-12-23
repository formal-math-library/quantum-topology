import Canon.Topology.Knot.KhovanovRozansky.VertexDuplex
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The MOY graph of one loop

The MOY graph for `sl_n` with no vertices and no edges and with one loop labelled `i`, and lemmas
on polynomials that the tests of the homology of MOY graphs use: the complete homogeneous
symmetric polynomials in one variable, polynomials in the variables of one block among the
polynomials symmetric in each block, constant coefficients, the maps out of a quotient of a ring
of polynomials that an evaluation induces, and the grading in which every variable has degree
`2`.
-/

namespace MOYGraph

/-- The MOY graph for `sl_n` with no vertices and no edges and with one loop labelled `i`. -/
abbrev unknot (n i : ℕ) (h : 0 < i ∧ i < n) : MOYGraph n where
  V := Empty
  E := Empty
  O := Unit
  src := Empty.elim
  tgt := Empty.elim
  label := Empty.elim
  loopLabel _ := i
  rot := Equiv.refl _
  label_mem e := e.elim
  loopLabel_mem _ := h
  trivalent v := v.elim
  flow v := v.elim
  rot_end d := d.1.elim
  rot_cycle d := d.1.elim
  planar := by simp

end MOYGraph

namespace MvPolynomial

variable (k : Type*) [CommRing k]

/-- In one variable `x` the complete homogeneous symmetric polynomial of degree `m` is `x^m`. -/
theorem hsymm_fin_one (m : ℕ) : hsymm (Fin 1) k m = X 0 ^ m := by
  rw [hsymm, Fintype.sum_unique]
  have h : (default : Sym (Fin 1) m) = Sym.replicate m 0 := Subsingleton.elim _ _
  rw [h]
  simp [Sym.replicate]

/-- A complete homogeneous symmetric polynomial in the variables of a block that has one variable
`x` only is a power of `x`. -/
theorem rename_sigmaMk_hsymm {ι : Type} (m : ι → ℕ) (c : ι) (hc : m c = 1) (j : Fin (m c))
    (d : ℕ) :
    rename (Sigma.mk c) (hsymm (Fin (m c)) k d) = X (⟨c, j⟩ : Σ i, Fin (m i)) ^ d := by
  rw [← rename_hsymm (Fin 1) k d (finCongr hc.symm), hsymm_fin_one, map_pow, rename_X, map_pow,
    rename_X]
  exact congrArg (fun i : Fin (m c) => (X (⟨c, i⟩ : Σ i, Fin (m i)) : MvPolynomial _ k) ^ d)
    (Fin.ext (by have := j.2; simp only [finCongr_apply, Fin.val_cast, Fin.val_zero]; omega))

/-- A symmetric polynomial in the variables of one block is symmetric in the variables of each
block. -/
theorem rename_sigmaMk_mem_blockSymmetric {ι : Type} (m : ι → ℕ) (c : ι)
    {p : MvPolynomial (Fin (m c)) k} (hp : p.IsSymmetric) :
    rename (Sigma.mk c) p ∈ blockSymmetric k m :=
  mem_blockSymmetric_of_rename_eq fun φ => by
    have h : (Equiv.sigmaCongrRight φ : _ → _) ∘ Sigma.mk c = Sigma.mk c ∘ φ c := rfl
    rw [rename_rename, h, ← rename_rename, hp]

/-- The variable of a block that has one variable only is symmetric in the variables of each
block. -/
theorem X_mem_blockSymmetric {ι : Type} (m : ι → ℕ) (c : ι) (hc : m c = 1) (j : Fin (m c)) :
    (X ⟨c, j⟩ : MvPolynomial (Σ i, Fin (m i)) k) ∈ blockSymmetric k m := by
  have h := rename_sigmaMk_mem_blockSymmetric k m c (hsymm_isSymmetric (Fin (m c)) k 1)
  rwa [rename_sigmaMk_hsymm k m c hc j, pow_one] at h

/-- The constant coefficient of a complete homogeneous symmetric polynomial of positive degree
is zero. -/
theorem constantCoeff_hsymm (σ : Type*) [Fintype σ] [DecidableEq σ] {m : ℕ} (hm : m ≠ 0) :
    constantCoeff (hsymm σ k m) = 0 := by
  rw [hsymm, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_multiset_prod, Multiset.map_map]
  have h : (s.1.map (constantCoeff ∘ (X : σ → MvPolynomial σ k))) = Multiset.replicate m 0 := by
    rw [Multiset.eq_replicate]
    exact ⟨by rw [Multiset.card_map]; exact s.2, fun b hb => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hb
      exact constantCoeff_X k a⟩
  rw [h, Multiset.prod_replicate, zero_pow hm]

variable {k}

/-- A homomorphism from a ring of polynomials that kills a family of elements of a subalgebra
induces a homomorphism from the quotient of the subalgebra by the ideal that the family
generates. -/
theorem exists_algHom_quotient_span_range {σ A ι' : Type*} [CommRing A] [Algebra k A]
    (S : Subalgebra k (MvPolynomial σ k)) (f : ι' → S) (φ : MvPolynomial σ k →ₐ[k] A)
    (h : ∀ i, φ (f i).1 = 0) :
    ∃ ψ : (S ⧸ Ideal.span (Set.range f)) →ₐ[k] A,
      ∀ x : S, ψ (Ideal.Quotient.mk _ x) = φ x.1 :=
  ⟨Ideal.Quotient.liftₐ _ (φ.comp S.val) fun x hx =>
    (Ideal.span_le (I := RingHom.ker (φ.comp S.val).toRingHom)).2
      (by rintro _ ⟨i, rfl⟩; exact h i) hx, fun _ => rfl⟩

/-- The unit of a subalgebra of a ring of polynomials is homogeneous of degree zero for the
grading in which every variable has degree `2`. -/
theorem one_mem_evenGrading_zero {σ : Type*} (S : Subalgebra k (MvPolynomial σ k)) :
    (1 : S) ∈ evenGrading S 0 :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_one k _)

/-- A polynomial that is homogeneous of a nonzero degree, every variable having degree `2`, has
constant coefficient zero. -/
theorem constantCoeff_eq_zero_of_mem_evenGrading {σ : Type*} (S : Subalgebra k (MvPolynomial σ k))
    {j : ℤ} (hj : j ≠ 0) {x : S} (hx : x ∈ evenGrading S j) : constantCoeff x.1 = 0 :=
  ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hx).coeff_eq_zero 0 (by
    rw [map_zero]
    exact hj.symm)

end MvPolynomial

namespace MOYGraph

open MvPolynomial

/-- The difference `σ_i(out) - σ_i(in)` of elementary symmetric polynomials is homogeneous of
degree `2i` for the grading in which every variable has degree `2`. -/
theorem vertexDuplex.isWeightedHomogeneous_sigmaOf (k : Type*) [CommRing k] {ι : Type}
    [Fintype ι] (out : ι → Bool) (i : ℕ) :
    IsWeightedHomogeneous (fun _ : ι => (2 : ℤ)) (vertexDuplex.sigmaOf k out i) (2 * i) := by
  have key : ∀ b, IsWeightedHomogeneous (fun _ : ι => (2 : ℤ)) (vertexDuplex.esymmOf k out b i)
      (2 * i) := fun b =>
    IsWeightedHomogeneous.sum _ _ _ fun t ht => by
      have := IsWeightedHomogeneous.prod t (fun x => (X x : MvPolynomial ι k))
        (fun _ => (2 : ℤ)) fun x _ => isWeightedHomogeneous_X k _ x
      rwa [Finset.sum_const, (Finset.mem_powersetCard.1 ht).2, nsmul_eq_mul, mul_comm] at this
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (sub_mem
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (key true))
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (key false)))

end MOYGraph
