/-
Dual vectors, polynomial in the point, for equivariant families of linear forms along a translate of
a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Points
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Frame

/-!
# Dual vectors along a translate of a torus

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus `T`, and `ψ` a linear
form of weight for `h` on a representation `M`.  Multilinear equivariant families `A j` of maps from
`V` to `M` give linear forms `ψ ∘ A j (e + x)` on `V`, for `x` in `Lie T`.  If these are linearly
independent at `x = 0` they are so for all `x`, with dual vectors that are polynomial in `x`: the
weights of `h` show that a minor which does not vanish at `0` is constant.

## Main results

* `FurtherTheory.KostantSection.exists_dual_polynomialMap`: the dual vectors.
-/

noncomputable section

open FDComod HopfAlgebra Module

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section LinearAlgebra

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Linearly independent forms have a minor that is not zero at vectors of any spanning set. -/
theorem exists_det_ne_zero {r : ℕ} {a : Fin r → Dual k V} (ha : LinearIndependent k a) {s : Set V}
    (hs : Submodule.span k s = ⊤) :
    ∃ v : Fin r → V, (∀ i, v i ∈ s) ∧ (Matrix.of fun j i ↦ a j (v i)).det ≠ 0 := by
  let ev : V →ₗ[k] Fin r → k := LinearMap.pi a
  have hev : LinearMap.range ev = ⊤ := by
    by_contra h
    obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hl (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_)
    have h0 := Fintype.linearIndependent_iff.1 ha (fun j ↦ l (Pi.single j 1))
      (LinearMap.ext fun v ↦ ?_) j
    · exact h0
    · have h1 : l (ev v) = 0 := hle ⟨v, rfl⟩
      rw [← (Pi.basisFun k (Fin r)).sum_repr (ev v), map_sum] at h1
      rw [LinearMap.zero_apply, ← h1, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ev, mul_comm]
  have hsp : ⊤ ≤ Submodule.span k (ev '' s) := by
    rw [Submodule.span_image, hs, Submodule.map_top, hev]
  let b := (Basis.ofSpan hsp).reindex ((Basis.ofSpan hsp).indexEquiv (Pi.basisFun k (Fin r)))
  have hb (i) : b i ∈ ev '' s := Basis.ofSpan_subset hsp (by
    rw [Basis.reindex_apply]
    exact ⟨_, rfl⟩)
  choose v hv hvb using hb
  refine ⟨v, hv, ?_⟩
  have h := ((Pi.basisFun k (Fin r)).isUnit_det b).ne_zero
  rw [Basis.det_apply] at h
  convert h using 2
  ext j i
  rw [Basis.toMatrix_apply, ← hvb]
  simp [ev]

/-- A minor that is not zero is constant, if every entry has a weight, the sum of a weight of its
row and one of its column, that is a natural number unless the entry is zero, and if the entries of
weight zero are constant. -/
theorem det_eq_of_weights [CharZero k] {r : ℕ} {f g : Fin r → Fin r → k} {a c : Fin r → k}
    (h₁ : ∀ j i, f j i ≠ 0 → ∃ d : ℕ, a j + c i = d) (h₂ : ∀ j i, a j + c i = 0 → f j i = g j i)
    (h₃ : ∀ j i, g j i ≠ 0 → a j + c i = 0) (hg : (Matrix.of g).det ≠ 0) :
    (Matrix.of f).det = (Matrix.of g).det := by
  simp only [Matrix.det_apply, Matrix.of_apply] at hg ⊢
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  have hsum (τ : Equiv.Perm (Fin r)) : ∑ i, (a (τ i) + c i) = ∑ i, a i + ∑ i, c i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp τ a]
  have h0 : ∑ i, a i + ∑ i, c i = 0 := by
    rw [← hsum σ]
    refine Finset.sum_eq_zero fun i _ ↦ h₃ _ _ fun h ↦ hσ ?_
    rw [Finset.prod_eq_zero (f := fun i ↦ g (σ i) i) (Finset.mem_univ i) h, smul_zero]
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg _ ?_
  by_cases hτ : ∀ i, a (τ i) + c i = 0
  · exact Finset.prod_congr rfl fun i _ ↦ h₂ _ _ (hτ i)
  · push Not at hτ
    obtain ⟨i, hi⟩ := hτ
    rw [Finset.prod_eq_zero (f := fun i ↦ g (τ i) i) (Finset.mem_univ i)
      (by_contra fun h ↦ hi (h₃ _ _ h))]
    by_contra h
    rw [Finset.prod_eq_zero_iff] at h
    push Not at h
    choose d hd using fun i ↦ h₁ _ _ (h i (Finset.mem_univ i))
    have hd0 := (hsum τ).trans h0
    simp only [hd, ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at hd0
    exact hi ((hd i).trans (by rw [hd0 i (Finset.mem_univ i), Nat.cast_zero]))

/-- A multilinear map along the diagonal is polynomial. -/
theorem IsPolynomialMap.multilinear [FiniteDimensional k V] {U : Type*} [AddCommGroup U]
    [Module k U] {τ : U → V} (hτ : IsPolynomialMap k τ) {n : ℕ}
    (A : MultilinearMap k (fun _ : Fin n ↦ V) W) : IsPolynomialMap k fun x ↦ A fun _ ↦ τ x :=
  fun l ↦ by
    let b := finBasis k V
    have h := sum_mem (S := polynomialFunctions k U) (t := Finset.univ)
      fun p : Fin n → Fin (finrank k V) ↦ fun _ ↦ (polynomialFunctions k U).smul_mem
        (prod_mem (S := polynomialFunctions k U) (t := Finset.univ)
          fun i _ ↦ hτ (b.coord (p i))) (l (A fun i ↦ b (p i)))
    convert h using 1
    ext x
    beta_reduce
    have hx : (fun _ : Fin n ↦ τ x) = fun _ ↦ ∑ j, b.coord j (τ x) • b j :=
      funext fun _ ↦ (b.sum_repr (τ x)).symm
    rw [hx, A.map_sum]
    simp only [A.map_smul_univ, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      Finset.prod_apply, smul_eq_mul, mul_comm]

end LinearAlgebra

section Weights

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {V M : FDComod k H}

/-- The values of an equivariant family at two eigenvectors `e` and `x` of the bracket with `d`, of
eigenvalues `2` and `0`: the number of the arguments `x` is determined by the weights. -/
theorem IsEquivariantFamily.two_mul_card_eq {n : ℕ}
    {A : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (V →ₗ[k] M)}
    (hA : IsEquivariantFamily A) {d e x : PointDerivation k H} (he : ⁅d, e⁆ = (2 : k) • e)
    (hx : ⁅d, x⁆ = 0) {ψ : Dual k M} {μ : k} (hμ : ∀ w, ψ (M.lieAction d w) = μ * ψ w) {v : V}
    {c : k} (hv : V.lieAction d v = c • v) {s : Finset (Fin n)}
    (hs : ψ (A (s.piecewise (fun _ ↦ x) fun _ ↦ e) v) ≠ 0) : 2 * n - μ + c = (2 * s.card : ℕ) := by
  classical
  set z := s.piecewise (fun _ : Fin n ↦ x) fun _ ↦ e with hz
  have h (i) : A (Function.update z i ⁅d, z i⁆) v = (if i ∈ s then (0 : k) else 2) • A z v := by
    by_cases hi : i ∈ s
    · have : z i = x := Finset.piecewise_eq_of_mem _ _ _ hi
      rw [this, hx, A.map_update_zero, LinearMap.zero_apply, if_pos hi, zero_smul]
    · have : z i = e := Finset.piecewise_eq_of_notMem _ _ _ hi
      rw [this, he, A.map_update_smul, ← this, Function.update_eq_self, LinearMap.smul_apply,
        if_neg hi]
  have h1 := hμ (A z v)
  rw [hA, Finset.sum_congr rfl fun i _ ↦ h i, ← Finset.sum_smul, hv, map_smul, map_add, map_smul,
    map_smul, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul, ← add_mul] at h1
  have h2 := mul_right_cancel₀ hs h1
  have h3 : ((Finset.univ.filter (· ∉ s)).card : k) + s.card = n := by
    rw [Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff, ← Nat.cast_add,
      Finset.card_compl_add_card, Fintype.card_fin]
  push_cast
  linear_combination h2 - 2 * h3

/-- **Dual vectors.**  Linear forms from equivariant families, independent at `e`, have dual vectors
along `e + τ x`, for `τ x` in the centraliser of `d`, that are polynomial in `x`. -/
theorem exists_dual_polynomialMap [CharZero k] {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k (PointDerivation k H)] {d e : PointDerivation k H}
    (he : ⁅d, e⁆ = (2 : k) • e) (τ : E →ₗ[k] PointDerivation k H) (hτ : ∀ x, ⁅d, τ x⁆ = 0)
    (hV : ⨆ c, (V.lieAction d).eigenspace c = ⊤) {ψ : Dual k M} {μ : k}
    (hμ : ∀ w, ψ (M.lieAction d w) = μ * ψ w) {r : ℕ} {n : Fin r → ℕ}
    {A : ∀ j, MultilinearMap k (fun _ : Fin (n j) ↦ PointDerivation k H) (V →ₗ[k] M)}
    (hA : ∀ j, IsEquivariantFamily (A j))
    (hlin : LinearIndependent k fun j ↦ ψ ∘ₗ A j fun _ ↦ e) :
    ∃ u : Fin r → E → V, (∀ l, IsPolynomialMap k (u l)) ∧
      ∀ x j l, ψ (A j (fun _ ↦ e + τ x) (u l x)) = if j = l then 1 else 0 := by
  classical
  have hsp : Submodule.span k {v : V | ∃ c : k, V.lieAction d v = c • v} = ⊤ :=
    top_unique (hV.ge.trans (iSup_le fun c v hv ↦
      Submodule.subset_span ⟨c, Module.End.mem_eigenspace_iff.1 hv⟩))
  obtain ⟨v, hv, hdet⟩ := exists_det_ne_zero hlin hsp
  choose c hv using hv
  let f (x : E) (j i : Fin r) : k := ψ (A j (fun _ ↦ e + τ x) (v i))
  have hf (x j i) : f x j i = ∑ s : Finset (Fin (n j)),
      ψ (A j (s.piecewise (fun _ ↦ τ x) fun _ ↦ e) (v i)) := by
    have h : (fun _ : Fin (n j) ↦ e + τ x) = (fun _ ↦ τ x) + fun _ ↦ e :=
      funext fun _ ↦ add_comm _ _
    simp only [f, h, MultilinearMap.map_add_univ, LinearMap.sum_apply, map_sum]
  have hw {x j i} {s : Finset (Fin (n j))}
      (hs : ψ (A j (s.piecewise (fun _ ↦ τ x) fun _ ↦ e) (v i)) ≠ 0) :
      2 * n j - μ + c i = (2 * s.card : ℕ) :=
    (hA j).two_mul_card_eq he (hτ x) hμ (hv i) hs
  have hD (x) : (Matrix.of (f x)).det = (Matrix.of fun j i ↦ (ψ ∘ₗ A j fun _ ↦ e) (v i)).det := by
    refine det_eq_of_weights (a := fun j ↦ 2 * n j - μ) (c := c) (fun j i h ↦ ?_) (fun j i h ↦ ?_)
      (fun j i h ↦ ?_) hdet
    · rw [hf] at h
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact ⟨_, hw hs⟩
    · rw [hf, Finset.sum_eq_single ∅ (fun s _ hs ↦ by_contra fun h0 ↦ hs ?_)
        fun h ↦ absurd (Finset.mem_univ _) h, Finset.piecewise_empty]
      · rfl
      · have h1 := (hw h0).symm.trans h
        rwa [Nat.cast_eq_zero, mul_eq_zero, or_iff_right two_ne_zero, Finset.card_eq_zero] at h1
    · have h1 := hw (x := 0) (s := ∅) (j := j) (i := i) (by rwa [Finset.piecewise_empty])
      rwa [Finset.card_empty, mul_zero, Nat.cast_zero] at h1
  set D := (Matrix.of fun j i ↦ (ψ ∘ₗ A j fun _ ↦ e) (v i)).det
  have hτ' : IsPolynomialMap k fun x ↦ e + τ x :=
    (isPolynomialMap_const e).add (isPolynomialMap_linear τ)
  let P : Matrix (Fin r) (Fin r) (polynomialFunctions k E) := Matrix.of fun j i ↦
    ⟨fun x ↦ f x j i, hτ'.multilinear (A j) (ψ ∘ₗ LinearMap.applyₗ (v i))⟩
  let ev (x : E) : polynomialFunctions k E →+* k :=
    (Pi.evalRingHom (fun _ ↦ k) x).comp (polynomialFunctions k E).val.toRingHom
  have hP (x i l) : (P.adjugate i l).1 x = (Matrix.of (f x)).adjugate i l :=
    congrFun (congrFun ((ev x).map_adjugate P) i) l
  refine ⟨fun l x ↦ ∑ i, (D⁻¹ * (P.adjugate i l).1 x) • v i, fun l ↦ .sum _ fun i _ ξ ↦ ?_,
    fun x j l ↦ ?_⟩
  · convert (polynomialFunctions k E).smul_mem (P.adjugate i l).2 (D⁻¹ * ξ (v i)) using 1
    ext x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_right_comm]
  · have h := congrFun (congrFun (Matrix.of (f x)).mul_adjugate j) l
    rw [Matrix.mul_apply, hD, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simp only [map_sum, map_smul, hP, smul_eq_mul]
    rw [← inv_mul_cancel_left₀ hdet (if j = l then 1 else 0), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.of_apply]; ring

end Weights

end FurtherTheory.KostantSection
