/-
Two properties of the quantum trace on stated skein algebras: it keeps the grading modulo two,
and for a triangle it is onto.
-/
import Canon.QuantumTrace.ReducedTrace
import Canon.Lemmas.QuantumTrace.FaceTraceLeading
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.QuantumTrace.TriangleTraceKernel
import Canon.Lemmas.QuantumTrace.TriangleArc

/-!
# Parity of exponents and surjectivity for the quantum trace

* `FurtherTheory.stateSum_modEq_of_fst_eq`: two choices of states on one tangle have state sums
  congruent modulo two on every set of end points.
* `FurtherTheory.exists_forall_coeff_ne_zero_modEq`: all exponents occurring in the quantum trace
  of one stated tangle are congruent modulo two, so the quantum trace respects the grading of the
  balanced Chekhov–Fock algebra by classes modulo two.
* `FurtherTheory.surjective_of_triangleValues`: the quantum trace of the ideal triangle is onto
  the balanced Chekhov–Fock algebra.
-/

namespace FurtherTheory

open scoped Manifold ContDiff TensorProduct
open MulOpposite Skein Skein.IsQuantumTrace Surface Surface.IdealTriangulation

universe u v t

section Parity

/-- **Changing states changes a state sum by an even number.**  Two stated tangles on the same
tangle have congruent state sums modulo two on every set of end points. -/
theorem stateSum_modEq_of_fst_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] {X : Set S}
    {T T' : StatedTangle (𝓡∂ 2) X ℤˣ} (h : T.1.1 = T'.1.1) (C : Set S) :
    T.stateSum C ≡ T'.stateSum C [ZMOD 2] := by
  classical
  obtain ⟨n, m, c, a, σ', hp, hB, he⟩ := T'.2
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bandSystemSet_eq hp (h.trans hB)
  rw [T.stateSum_eq hp hσ, T'.stateSum_eq hp he]
  unfold paramStateSum
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e _ => ?_
  split_ifs
  · rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ' e.1 e.2) with h2 | h2 <;> simp [h1, h2]
  · simp

end Parity

section Grading

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v}
  {E : Type t} [Fintype F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}
  {TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)}

/-- **The exponents of the value of one tangle agree modulo two.** -/
theorem exists_forall_coeff_ne_zero_modEq (hTrS : IsStatedQuantumTrace w o' lam τ TrS)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ p : E → ℤ, ∀ k : E → ℤ,
      QuantumTorus.coeff w (Surface.edgeForm lam.side)
          (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) k ≠ 0 →
        ∀ e, k e ≡ p e [ZMOD 2] := by
  classical
  obtain ⟨ρ, trT, ⟨h, hτ, χ, hχ, -, hsum⟩, hval, hsq⟩ := hTrS
  have := lam.t2Space
  have := τ.t2Space
  have hs : Function.Injective (τ.side ()) := side_unit_injective τ
  have hbij : Function.Bijective (τ.side ()) := ⟨hs, Finite.injective_iff_surjective.1 hs⟩
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
  have hK'' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK'
  have hfin : (IsTriangularDecomposition.lifts χ K').Finite :=
    (Set.Finite.pi' fun f =>
      StatedTangle.finite_setOf_fst_eq (Prod.map (χ f) id ⁻¹' K'.1.1)).subset fun Q hQ f => hQ.1 f
  choose c hc using fun T₀ : StatedSurfaceTangle (𝓡∂ 2) D => hval.exists_smul_monomial hτ T₀
  have hwt : ∀ L ∈ IsTriangularDecomposition.lifts χ K', ∃ kL : E → ℤ,
      ∀ f, facePullback lam.side τ.side f kL = fun e => (L f).stateSum (τ.edgeSet e) :=
    fun L hL => exists_facePullback_eq lam.side hbij
      (fun f e => (L f).stateSum (τ.edgeSet e))
      (fun f g i j hij => StatedTangle.IsFaceLift.stateSum_eq hχ hL hij)
  choose! kL hkL using hwt
  have hTr : (TrS (op (StatedSkein.mk o R w⁻¹ K)) : ChekhovFock R w lam.side) =
      ∑ L ∈ hfin.toFinset, (∏ f, c (L f)) • ChekhovFock.monomial w lam.side (kL L) := by
    apply ChekhovFock.faceSplit_injective w lam.side hs lam.side_surjective
    rw [← IsStatedQuantumTrace.map_val_faceHom, hsq, StatedSkein.mk_eq_of_isotopic hKK',
      hsum K' hK'', finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hL' := hfin.mem_toFinset.1 hL
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, map_smul,
      ChekhovFock.faceSplit_monomial, ← MultilinearMap.map_smul_univ]
    refine congrArg _ (funext fun f => ?_)
    rw [hkL L hL' f]
    exact hc (L f)
  rcases hfin.toFinset.eq_empty_or_nonempty with he | ⟨L₀, hL₀⟩
  · refine ⟨0, fun k hk => ?_⟩
    rw [hTr, he, Finset.sum_empty, map_zero] at hk
    exact absurd rfl hk
  refine ⟨kL L₀, fun k hk e => ?_⟩
  rw [hTr, map_sum, Finsupp.finsetSum_apply] at hk
  obtain ⟨L, hL, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hkL' : kL L = k := by
    by_contra hc'
    apply hne
    rw [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, QuantumTorus.coeff_e,
      Finsupp.single_eq_of_ne (Ne.symm hc'), smul_zero]
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  have hLf := hfin.mem_toFinset.1 hL
  have hL₀f := hfin.mem_toFinset.1 hL₀
  rw [← hkL', ← facePullback_side lam.side hs f (kL L) i, hkL L hLf f,
    ← facePullback_side lam.side hs f (kL L₀) i, hkL L₀ hL₀f f]
  exact stateSum_modEq_of_fst_eq ((hLf.1 f).trans (hL₀f.1 f).symm) _

end Grading

section Triangle

/-- With equal states `ε` the value on the corner opposite to the side `i` is the monomial with
exponent `0` at the edge of that side and `ε` at the two others. -/
theorem cornerValue_self_eq {R : Type*} [CommRing R] (w : Rˣ) {D : Type u} [TopologicalSpace D]
    (τ : IdealTriangulation D Unit (Fin 3)) (i : Fin 3)
    (ε : ℤˣ) : cornerValue w τ.side () (i + 1) ε ε =
      ChekhovFock.monomial w τ.side fun e => if e = τ.side () i then 0 else (ε : ℤ) := by
  classical
  have hs := side_unit_injective τ
  rw [cornerValue, if_neg (fun h => by simpa using h.1.symm.trans h.2)]
  refine congrArg _ (funext fun e => ?_)
  obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hs e
  fin_cases i <;> fin_cases j <;> simp [hs.eq_iff]

variable {R : Type*} [CommRing R] {w : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {T : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}

/-- **The quantum trace of the triangle is onto.**  A homomorphism with the values of the quantum
trace on the corner arcs takes every value in the balanced Chekhov–Fock algebra. -/
theorem surjective_of_triangleValues (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hv : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (T (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side)) :
    Function.Surjective T := by
  classical
  let f : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side :=
    (ChekhovFock.balanced (R := R) w τ.side).val.comp T
  let M : AddSubmonoid (Fin 3 → ℤ) :=
    { carrier := {a | ChekhovFock.monomial w τ.side a ∈ f.range}
      zero_mem' := by
        change _ ∈ f.range
        rw [ChekhovFock.monomial_zero]
        exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change _ ∈ f.range
        have e : ChekhovFock.monomial (R := R) w τ.side (a + b) =
            (((w ^ Surface.edgeForm τ.side a b)⁻¹ : Rˣ) : R) •
              (ChekhovFock.monomial w τ.side a * ChekhovFock.monomial w τ.side b) := by
          rw [ChekhovFock.monomial_mul_monomial, smul_smul, Units.inv_mul, one_smul]
        rw [e]
        exact Subalgebra.smul_mem _ (mul_mem ha hb) _ }
  have hgen : ∀ (i : Fin 3) (n : ℤ), ChekhovFock.cornerLattice τ.side ()
      (Pi.single i n) ∈ M := by
    intro i n
    have hp : ChekhovFock.cornerLattice τ.side () (Pi.single i 1) ∈ M := by
      obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (i + 1) 1 1
      refine ⟨op (StatedSkein.mk o' R w⁻¹ K), ?_⟩
      rw [ChekhovFock.cornerLattice_single]
      exact (hv K p₁ p₂ 1 1 (i + 1) hK h₁ h₂).trans (cornerValue_self_eq w τ i 1)
    have hm : ChekhovFock.cornerLattice τ.side () (Pi.single i (-1)) ∈ M := by
      obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (i + 1) (-1) (-1)
      refine ⟨op (StatedSkein.mk o' R w⁻¹ K), ?_⟩
      rw [ChekhovFock.cornerLattice_single]
      exact (hv K p₁ p₂ (-1) (-1) (i + 1) hK h₁ h₂).trans (cornerValue_self_eq w τ i (-1))
    induction n using Int.induction_on with
    | zero => rw [Pi.single_zero, map_zero]; exact M.zero_mem
    | succ m ih => rw [Pi.single_add, map_add]; exact M.add_mem ih hp
    | pred m ih => rw [sub_eq_add_neg, Pi.single_add, map_add]; exact M.add_mem ih hm
  have hbal : ∀ a ∈ balancedExponents τ.side, a ∈ M := by
    intro a ha
    have h : a ∈ AddMonoidHom.mrange (ChekhovFock.cornerLattice τ.side ()) := by
      rw [ChekhovFock.mrange_cornerLattice τ.side () (side_unit_injective τ)]
      exact ha
    obtain ⟨n, rfl⟩ := h
    rw [← Finset.univ_sum_single n, map_sum]
    exact M.sum_mem fun i _ => hgen i (n i)
  rintro ⟨y, hy⟩
  have hle : Submodule.span R (ChekhovFock.monomial (R := R) w τ.side ''
      (Surface.balancedExponents τ.side : Set (Fin 3 → ℤ))) ≤ f.range.toSubmodule :=
    Submodule.span_le.2 fun z hz => by
      obtain ⟨a, ha, rfl⟩ := hz
      exact hbal a ha
  obtain ⟨x, hx⟩ := hle ((ChekhovFock.mem_balanced_iff w τ.side).1 hy)
  exact ⟨x, Subtype.ext hx⟩

end Triangle

end FurtherTheory
