/-
Consequences of Chevalley generators over a commutative `ℚ`-algebra: the Killing form is
nondegenerate and the span of the `h i` is a Cartan subalgebra.
-/
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.Lie.RationalForm.Coweight
import Canon.Lemmas.Lie.RationalForm.GradeZero
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Canon.Lemmas.Lie.RationalForm.Span
import Canon.Lemmas.Lie.RationalForm.Triangular
import Mathlib.Algebra.Lie.TraceForm

/-!
# Chevalley generators over a `ℚ`-algebra

## Main results

* `LieAlgebra.Basis.A_eq_of_lie_h_e`: over a commutative `ℚ`-algebra the Cartan numbers
  of the generators are determined by the brackets `⁅h i, e j⁆`.
* `LieAlgebra.Basis.isCartanSubalgebra_of_rat`: over a commutative `ℚ`-algebra the span of the
  `h i` is a Cartan subalgebra.
* `LieAlgebra.Basis.isKilling_of_finite_free`: over a commutative `ℚ`-algebra, a finite free Lie
  algebra with Chevalley generators of the type of a Cartan datum has a nondegenerate Killing
  form.
-/

namespace LieAlgebra.Basis

open scoped TensorProduct

variable {k : Type*} [CommRing k] [Algebra ℚ k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {H : LieSubalgebra k g}

section Numbers

variable {I : Type*} [Finite I] (b : Basis I H)

/-- Over a commutative `ℚ`-algebra the Cartan numbers of Chevalley generators are
determined by the brackets `⁅h i, e j⁆ = a i j • e j`. -/
theorem A_eq_of_lie_h_e {a : I → I → ℤ} (hb : ∀ i j, ⁅b.h i, b.e j⁆ = a i j • b.e j) (i j : I) :
    b.A i j = a j i := by
  by_contra hne
  have h : ((b.A i j - a j i : ℤ) : k) • b.e i = 0 := by
    rw [Int.cast_smul_eq_zsmul, sub_smul, ← b.lie_h_e i j, hb, sub_self]
  have hu : IsUnit ((b.A i j - a j i : ℤ) : k) := by
    rw [← map_intCast (algebraMap ℚ k)]
    exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 (sub_ne_zero.2 hne))).map _
  exact (b.sl2 i).e_ne_zero (hu.smul_eq_zero.1 h)

end Numbers

section Cartan

variable {I : Type*} [Finite I] (b : Basis I H) [LieAlgebra ℚ g] [IsScalarTower ℚ k g]

omit [Algebra ℚ k] [IsScalarTower ℚ k g] in
/-- A multiple by a scalar of `k` of a vector of degree `d` has degree `d`. -/
theorem smul_mem_principalGrade [SMulCommClass ℚ k g] {ρ x : g} {d : ℤ} (c : k)
    (hx : x ∈ principalGrade ρ d) : c • x ∈ principalGrade ρ d := by
  rw [mem_principalGrade_iff] at hx ⊢
  rw [lie_smul, hx, smul_comm]

include b in
/-- Over a commutative `ℚ`-algebra the span of the `h i` is its own normalizer, and so is a Cartan
subalgebra. -/
theorem isCartanSubalgebra_of_rat : H.IsCartanSubalgebra := by
  have := b.isLieAbelian_cartan
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) H.le_normalizer⟩
  obtain ⟨ρ, hρh, hρe, hρf⟩ := b.exists_principal_coweight
  have hhH : ∀ v ∈ Submodule.span ℚ (Set.range b.h), v ∈ H := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact (b.h' i).2
    | zero => exact zero_mem H
    | add u w _ _ hu hw => exact add_mem hu hw
    | smul q w _ hw =>
      rw [← algebraMap_smul k q w]
      exact H.smul_mem _ hw
  let W : Submodule ℚ g := ⨆ d : {d : ℤ // d ≠ 0}, principalGrade ρ d
  have hWsmul : ∀ (c : k), ∀ w ∈ W, c • w ∈ W := fun c w hw => by
    induction hw using Submodule.iSup_induction' with
    | mem d v hv => exact Submodule.mem_iSup_of_mem d (smul_mem_principalGrade c hv)
    | zero => rw [smul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
  have hWρ : ∀ w ∈ W, ⁅ρ, w⁆ ∈ W := fun w hw => by
    induction hw using Submodule.iSup_induction' with
    | mem d v hv =>
      rw [mem_principalGrade_iff.1 hv]
      exact Submodule.mem_iSup_of_mem d ((principalGrade ρ d).smul_mem _ hv)
    | zero => rw [lie_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  have hgen : ∀ (y : I → g) (ε : ℤ), ε ≠ 0 → (∀ i, ⁅ρ, y i⁆ = (ε : ℚ) • y i) →
      (LieSubalgebra.lieSpan ℚ g (Set.range y)).toSubmodule ≤ W := fun y ε hε hy => by
    refine (lieSpan_le_iSup_principalGrade (ρ := ρ) (p := fun d => 0 < ε * d)
      (fun a c ha hc => by rw [mul_add]; exact add_pos ha hc) ?_).trans ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨ε, mul_self_pos.2 hε, mem_principalGrade_iff.2 (hy i)⟩
    · exact iSup_le fun d => le_iSup_of_le
        (⟨d.1, fun h => by simpa [h] using d.2⟩ : {d : ℤ // d ≠ 0}) le_rfl
  have hdec : ∀ v : g, ∃ a ∈ H, v - a ∈ W := fun v => by
    have hv : v ∈ Submodule.span k (b.ratForm : Set g) := by rw [b.span_ratForm]; trivial
    induction hv using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨s, hs, e, he, rfl⟩ := Submodule.mem_sup.1 (b.ratForm_le_triangular hu)
      obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.1 hs
      refine ⟨a, hhH a ha, ?_⟩
      rw [add_assoc, add_sub_cancel_left]
      exact add_mem (hgen b.f (-1) (by decide) (fun i => by simp [hρf i]) hf)
        (hgen b.e 1 (by decide) (fun i => by simp [hρe i]) he)
    | zero => exact ⟨0, zero_mem H, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨a, ha, hu⟩ := hu
      obtain ⟨c, hc, hw⟩ := hw
      refine ⟨a + c, add_mem ha hc, ?_⟩
      rw [add_sub_add_comm]
      exact add_mem hu hw
    | smul c w _ hw =>
      obtain ⟨a, ha, hw⟩ := hw
      refine ⟨c • a, H.smul_mem c ha, ?_⟩
      rw [← smul_sub]
      exact hWsmul c _ hw
  have hρH : ρ ∈ H := hhH ρ hρh
  have habel : ∀ a ∈ H, ⁅ρ, a⁆ = 0 := fun a ha =>
    congrArg Subtype.val (trivial_lie_zero H H ⟨ρ, hρH⟩ ⟨a, ha⟩)
  have hdisj := Submodule.disjoint_def.1 (disjoint_principalGrade_zero_iSup ρ)
  obtain ⟨a, ha, hy⟩ := hdec x
  have h1 : ⁅ρ, x⁆ ∈ H := (LieSubalgebra.mem_normalizer_iff' H x).1 hx ρ hρH
  have h2 : ⁅ρ, ⁅ρ, x - a⁆⁆ = 0 := by rw [lie_sub, habel a ha, sub_zero, habel _ h1]
  have h3 : ⁅ρ, x - a⁆ = 0 :=
    hdisj _ (mem_principalGrade_iff.2 (by rw [h2, Int.cast_zero, zero_smul])) (hWρ _ hy)
  have h4 : x - a = 0 := hdisj _ (mem_principalGrade_iff.2 (by rw [h3, Int.cast_zero, zero_smul])) hy
  rwa [sub_eq_zero.1 h4]

end Cartan

section Killing

variable {I : Type*} [Fintype I] (b : Basis I H) [Module.Finite k g] [Module.Free k g]

/-- Over a commutative `ℚ`-algebra, a finite free Lie algebra with Chevalley generators of the
type of a Cartan datum has a nondegenerate Killing form: it is nondegenerate modulo every maximal
ideal. -/
theorem isKilling_of_finite_free (C : QuantumGroup.CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) : LieAlgebra.IsKilling k g := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k g
    exact ⟨Subsingleton.elim _ _⟩
  let c := Module.Free.chooseBasis k g
  let M := LinearMap.BilinForm.toMatrix c (killingForm k g)
  have hu : IsUnit M.det := by
    by_contra hu
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
    let _ := Ideal.Quotient.field m
    have : CharZero (k ⧸ m) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (k ⧸ m)).injective
    let b' := b.baseChangeField (k ⧸ m)
    have : LieAlgebra.IsKilling (k ⧸ m) ((k ⧸ m) ⊗[k] g) :=
      b'.isKilling C hb (b'.isFiniteType_of_field C hb)
    have hne := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c.baseChange (k ⧸ m))).1
      (LieAlgebra.IsKilling.killingForm_nondegenerate (k ⧸ m) ((k ⧸ m) ⊗[k] g))
    refine hne ?_
    have e : LinearMap.BilinForm.toMatrix (c.baseChange (k ⧸ m))
        (killingForm (k ⧸ m) ((k ⧸ m) ⊗[k] g)) = (algebraMap k (k ⧸ m)).mapMatrix M := by
      ext i j
      simp [M, killingForm, Algebra.smul_def]
    rw [e, ← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  replace hx : killingForm k g x = 0 := LinearMap.ext fun y => by
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl k g ⊤).1 hx y trivial
  have hrep : M.mulVec (c.repr x) = 0 := funext fun i => by
    have h : killingForm k g (c i) (∑ j, c.repr x j • c j) = 0 := by
      rw [c.sum_repr x, LieModule.traceForm_comm]
      exact LinearMap.congr_fun hx (c i)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa [M, Matrix.mulVec, dotProduct, killingForm, mul_comm] using h
  have h0 := congrArg (M⁻¹).mulVec hrep
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
  exact c.repr.map_eq_zero_iff.1 (Finsupp.ext (congrFun h0))

end Killing

end LieAlgebra.Basis
