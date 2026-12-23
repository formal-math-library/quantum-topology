/-
The root space decomposition of a reductive Lie algebra.
-/
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# The root space decomposition of a reductive Lie algebra

Let `L` be a finite dimensional Lie algebra over a field of characteristic zero whose radical is
its centre, and `H` a splitting Cartan subalgebra.  The derived algebra has a nondegenerate Killing
form, and `H` is the sum of the centre and of a Cartan subalgebra of the derived algebra.  So `H` is
abelian, `L` is spanned by `H` and the root vectors, and two root vectors of one root are
proportional.

## Main results

* `FurtherTheory.Reductive.lie_eq_zero`: `H` is abelian.
* `FurtherTheory.Reductive.mem_sup_span`: `L` is spanned by `H` and the root vectors.
* `FurtherTheory.Reductive.exists_eq_smul`: root spaces have dimension at most one.
-/

open LieAlgebra LieModule

noncomputable section

namespace FurtherTheory.Reductive

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The centre lies in every Cartan subalgebra. -/
theorem center_le (H : LieSubalgebra K L) [H.IsCartanSubalgebra] {x : L}
    (hx : x ∈ center K L) : x ∈ H := by
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
  intro y _
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L x).1 hx y, neg_zero]
  exact H.zero_mem

variable [CharZero K] [FiniteDimensional K L] (hL : radical K L = center K L)
  (H : LieSubalgebra K L)

/-- The part of a subalgebra in the derived algebra. -/
abbrev derivedPart : LieSubalgebra K (derivedSeries K L 1) :=
  H.comap (derivedSeries K L 1).incl

include hL in
/-- Every element is the sum of a central one and of one of the derived algebra. -/
theorem exists_center_add (x : L) :
    ∃ z ∈ center K L, ∃ d ∈ derivedSeries K L 1, z + d = x := by
  obtain ⟨z, hz, d, hd, h⟩ := (LieSubmodule.mem_sup _ _ x).1
    ((isCompl_center_derivedSeries_of_radical_eq_center hL).sup_eq_top ▸ LieSubmodule.mem_top x)
  exact ⟨z, hz, d, hd, h⟩

include hL in
/-- A Cartan subalgebra meets the derived algebra in a Cartan subalgebra. -/
theorem isCartanSubalgebra_derivedPart [H.IsCartanSubalgebra] :
    (derivedPart H).IsCartanSubalgebra where
  nilpotent := by
    let f : derivedPart H →ₗ⁅K⁆ H :=
      { toFun := fun x => ⟨(x : derivedSeries K L 1), x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := rfl }
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : H => (t : L)) h))
    exact hf.lieAlgebra_isNilpotent
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    change (x : L) ∈ H
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    intro h hh
    obtain ⟨z, hz, d, hd, rfl⟩ := exists_center_add hL h
    have hdH : d ∈ H := by
      simpa using H.sub_mem hh (center_le H hz)
    rw [lie_add, (LieModule.mem_maxTrivSubmodule K L L z).1 hz, zero_add]
    exact hx ⟨d, hd⟩ hdH

omit [CharZero K] in
/-- A splitting Cartan subalgebra meets the derived algebra in a splitting subalgebra. -/
theorem isTriangularizable_derivedPart [H.IsCartanSubalgebra] [(derivedPart H).IsCartanSubalgebra]
    [IsTriangularizable K H L] :
    IsTriangularizable K (derivedPart H) (derivedSeries K L 1) where
  maxGenEigenspace_eq_top x := by
    have h : ∀ y ∈ (derivedSeries K L 1).toSubmodule,
        toEnd K H L ⟨(x : derivedSeries K L 1), x.2⟩ y ∈ (derivedSeries K L 1).toSubmodule :=
      fun y hy => (derivedSeries K L 1).lie_mem hy
    exact Module.End.genEigenspace_restrict_eq_top h
      (IsTriangularizable.maxGenEigenspace_eq_top (⟨(x : derivedSeries K L 1), x.2⟩ : H))

include hL in
/-- A splitting Cartan subalgebra of a reductive Lie algebra is abelian. -/
theorem lie_eq_zero [H.IsCartanSubalgebra] [IsTriangularizable K H L] (h h' : H) :
    ⁅(h : L), (h' : L)⁆ = 0 := by
  have := isCartanSubalgebra_derivedPart hL H
  have := isTriangularizable_derivedPart H
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL
  obtain ⟨z, hz, d, hd, e⟩ := exists_center_add hL (h : L)
  obtain ⟨z', hz', d', hd', e'⟩ := exists_center_add hL (h' : L)
  have hdH : d ∈ H := by
    rw [← add_sub_cancel_left z d, e]
    exact H.sub_mem h.2 (center_le H hz)
  have hdH' : d' ∈ H := by
    rw [← add_sub_cancel_left z' d', e']
    exact H.sub_mem h'.2 (center_le H hz')
  have key := trivial_lie_zero (derivedPart H) (derivedPart H) ⟨⟨d, hd⟩, hdH⟩ ⟨⟨d', hd'⟩, hdH'⟩
  have key' : ⁅d, d'⁆ = 0 := congrArg (fun t : derivedPart H => ((t : derivedSeries K L 1) : L)) key
  rw [← e, ← e', lie_add, (LieModule.mem_maxTrivSubmodule K L L z').1 hz', zero_add, add_lie, key',
    add_zero, ← lie_skew, (LieModule.mem_maxTrivSubmodule K L L z).1 hz, neg_zero]

include hL in
/-- A linear form on the part of `H` in the derived algebra extends to `H` by zero on the centre. -/
theorem exists_extension [H.IsCartanSubalgebra] (φ : Module.Dual K (derivedPart H)) :
    ∃ β : Module.Dual K H, (∀ h : derivedPart H, β ⟨(h : derivedSeries K L 1), h.2⟩ = φ h) ∧
      ∀ z : H, (z : L) ∈ center K L → β z = 0 := by
  have hc : IsCompl (derivedSeries K L 1).toSubmodule (center K L).toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.2
      (isCompl_center_derivedSeries_of_radical_eq_center hL).symm
  let π : L →ₗ[K] derivedSeries K L 1 := Submodule.projectionOnto _ _ hc
  have hleft : ∀ d (hd : d ∈ derivedSeries K L 1), π d = ⟨d, hd⟩ := fun d hd =>
    Submodule.projectionOnto_apply_of_mem_left hc hd
  have hright : ∀ z ∈ center K L, π z = 0 := fun z hz =>
    (Submodule.projectionOnto_apply_eq_zero_iff hc).2 hz
  have hπ : ∀ h : H, π h ∈ derivedPart H := fun h => by
    obtain ⟨z, hz, d, hd, e⟩ := exists_center_add hL (h : L)
    have hdH : d ∈ H := by
      rw [← add_sub_cancel_left z d, e]
      exact H.sub_mem h.2 (center_le H hz)
    have : π h = ⟨d, hd⟩ := by rw [← e, map_add, hright z hz, zero_add, hleft d hd]
    rw [this]
    exact hdH
  refine ⟨φ ∘ₗ LinearMap.codRestrict (derivedPart H).toSubmodule
    (π ∘ₗ H.toSubmodule.subtype) hπ, fun h => ?_, fun z hz => ?_⟩
  · exact congrArg φ (Subtype.ext (hleft _ (h : derivedSeries K L 1).2))
  · exact (congrArg φ (Subtype.ext (hright _ hz))).trans (map_zero φ)

include hL in
/-- A reductive Lie algebra is spanned by a splitting Cartan subalgebra and the root vectors. -/
theorem mem_sup_span [H.IsCartanSubalgebra] [IsTriangularizable K H L] (x : L) :
    x ∈ H.toSubmodule ⊔ Submodule.span K
      {y | ∃ β : Module.Dual K H, β ≠ 0 ∧ ∀ h : H, ⁅(h : L), y⁆ = β h • y} := by
  have := isCartanSubalgebra_derivedPart hL H
  have := isTriangularizable_derivedPart H
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL
  obtain ⟨z, hz, d, hd, rfl⟩ := exists_center_add hL x
  refine add_mem (Submodule.mem_sup_left (center_le H hz)) ?_
  suffices h : ∀ w : derivedSeries K L 1, (w : L) ∈ H.toSubmodule ⊔ Submodule.span K
      {y | ∃ β : Module.Dual K H, β ≠ 0 ∧ ∀ h : H, ⁅(h : L), y⁆ = β h • y} from h ⟨d, hd⟩
  intro w
  have hw : w ∈ ⨆ χ : Weight K (derivedPart H) (derivedSeries K L 1),
      rootSpace (derivedPart H) χ := by
    rw [iSup_genWeightSpace_eq_top' K (derivedPart H) (derivedSeries K L 1)]
    exact LieSubmodule.mem_top w
  induction hw using LieSubmodule.iSup_induction' with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mem χ y hy =>
    by_cases h0 : χ.IsZero
    · refine Submodule.mem_sup_left ?_
      rw [h0, rootSpace_zero_eq] at hy
      exact hy
    · obtain ⟨β, hβ, hβz⟩ := exists_extension hL H (Weight.toLinear K _ _ χ)
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨β, fun e => h0 ?_, fun h => ?_⟩)
      · funext t
        have := hβ t
        rw [e] at this
        exact this.symm
      · obtain ⟨z', hz', d', hd', e⟩ := exists_center_add hL (h : L)
        have hdH : d' ∈ H := by
          rw [← add_sub_cancel_left z' d', e]
          exact H.sub_mem h.2 (center_le H hz')
        have h1 : h = ⟨z', center_le H hz'⟩ + ⟨d', hdH⟩ := Subtype.ext e.symm
        have h2 : ⁅d', (y : L)⁆ = χ ⟨⟨d', hd'⟩, hdH⟩ • (y : L) := congrArg Subtype.val
          (IsKilling.lie_eq_smul_of_mem_rootSpace hy (⟨⟨d', hd'⟩, hdH⟩ : derivedPart H))
        have h3 : β ⟨d', hdH⟩ = χ ⟨⟨d', hd'⟩, hdH⟩ := hβ ⟨⟨d', hd'⟩, hdH⟩
        rw [← e, add_lie, ← lie_skew, (LieModule.mem_maxTrivSubmodule K L L z').1 hz', neg_zero,
          zero_add, h1, map_add, hβz _ hz', zero_add, h3, h2]

include hL in
/-- In a reductive Lie algebra two root vectors of one root are proportional. -/
theorem exists_eq_smul [H.IsCartanSubalgebra] [IsTriangularizable K H L] {β : Module.Dual K H}
    (hβ : β ≠ 0) {x y : L} (hx : ∀ h : H, ⁅(h : L), x⁆ = β h • x)
    (hy : ∀ h : H, ⁅(h : L), y⁆ = β h • y) (h0 : x ≠ 0) : ∃ c : K, y = c • x := by
  have := isCartanSubalgebra_derivedPart hL H
  have := isTriangularizable_derivedPart H
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL
  obtain ⟨h₀, hh₀⟩ : ∃ h, β h ≠ 0 := by
    by_contra! h
    exact hβ (LinearMap.ext h)
  have hmem : ∀ v : L, (∀ h : H, ⁅(h : L), v⁆ = β h • v) → v ∈ derivedSeries K L 1 := fun v hv => by
    have h1 : ⁅(h₀ : L), v⁆ ∈ derivedSeries K L 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rw [hv h₀] at h1
    simpa [smul_smul, inv_mul_cancel₀ hh₀] using (derivedSeries K L 1).smul_mem (β h₀)⁻¹ h1
  let χ : derivedPart H → K := fun t => β ⟨(t : derivedSeries K L 1), t.2⟩
  have hroot : ∀ (v : L) (hv : ∀ h : H, ⁅(h : L), v⁆ = β h • v),
      (⟨v, hmem v hv⟩ : derivedSeries K L 1) ∈ rootSpace (derivedPart H) χ := fun v hv =>
    weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).2 fun t =>
      Subtype.ext (hv ⟨(t : derivedSeries K L 1), t.2⟩))
  have hx0 : (⟨x, hmem x hx⟩ : derivedSeries K L 1) ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  let α : Weight K (derivedPart H) (derivedSeries K L 1) := ⟨χ, fun e => hx0 (by
    have := hroot x hx
    rwa [rootSpace, e, LieSubmodule.mem_bot] at this)⟩
  have hα : α.IsNonZero := fun e => hh₀ (by
    obtain ⟨z, hz, d, hd, e'⟩ := exists_center_add hL (h₀ : L)
    have hdH : d ∈ H := by
      rw [← add_sub_cancel_left z d, e']
      exact H.sub_mem h₀.2 (center_le H hz)
    have h1 : h₀ = ⟨z, center_le H hz⟩ + ⟨d, hdH⟩ := Subtype.ext e'.symm
    have h2 : β ⟨z, center_le H hz⟩ • x = 0 := by
      rw [← hx, ← lie_skew, (LieModule.mem_maxTrivSubmodule K L L z).1 hz, neg_zero]
    have h3 : β ⟨d, hdH⟩ = 0 := congrFun e (⟨⟨d, hd⟩, hdH⟩ : derivedPart H)
    rw [h1, map_add, h3, (smul_eq_zero.1 h2).resolve_right h0, add_zero])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hroot x hx⟩ : rootSpace (derivedPart H) α)
    fun e => hx0 (congrArg Subtype.val e)).1 (IsKilling.finrank_rootSpace_eq_one α hα)
    ⟨_, hroot y hy⟩
  exact ⟨c, (congrArg (fun t : rootSpace (derivedPart H) α => ((t : derivedSeries K L 1) : L))
    hc).symm⟩

end FurtherTheory.Reductive
