import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TStructures

/-!
# The degrees of a t-structure

The objects of degree at least `n` and those of degree at most `n` for a t-structure on a stable
infinity-category form a t-structure.  The latter are reflective and the former coreflective in the
homotopy category, and the former are closed under colimits.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `FurtherTheory.isTStructure_degree`: the t-structure of degree `n`.
* `FurtherTheory.exists_reflection`, `FurtherTheory.exists_coreflection`: truncations.
* `FurtherTheory.coconeApex_mem_connectiveFrom`: closure under colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityFoundations
  Pretriangulated Triangulated

noncomputable section

namespace FurtherTheory

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- The degrees of a t-structure are those of a t-structure on the triangulated homotopy category,
whose shifts are t-structures and whose truncations are adjoint to the inclusions. -/
private theorem degrees (h : IsTStructure C P Q) (n : ℤ) :
    IsTStructure C (connectiveFrom C P n) (coconnectiveUpTo C Q n) ∧
      (∀ x, x ∈ connectiveFrom C P (n + 1) ↔
        ∀ y ∈ coconnectiveUpTo C Q n, Subsingleton (hoObj x ⟶ hoObj y)) ∧
      (∀ x : C _⦋0⦌, ∃ y ∈ coconnectiveUpTo C Q n, ∃ f : hoObj x ⟶ hoObj y,
        ∀ z ∈ coconnectiveUpTo C Q n, Function.Bijective fun g : hoObj y ⟶ hoObj z => f ≫ g) ∧
      ∀ x : C _⦋0⦌, ∃ y ∈ connectiveFrom C P n, ∃ f : hoObj y ⟶ hoObj x,
        ∀ z ∈ connectiveFrom C P n, Function.Bijective fun g : hoObj z ⟶ hoObj y => g ≫ f := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨t, hP, hQ⟩ := h.exists_homotopy_tStructure (φ := suspensionShiftIso hC) fun T => Iff.rfl
  obtain rfl : {x | t.le 0 (hoObj x)} = P := Set.ext hP
  obtain rfl : {x | t.ge 0 (hoObj x)} = Q := Set.ext hQ
  have hle : ∀ n, connectiveFrom C {x | t.le 0 (hoObj x)} n = {x | t.le (-n) (hoObj x)} :=
    fun n => by simpa using connectiveFrom_neg_le_eq (suspensionShiftIso hC) hC t (-n)
  have hge : ∀ n, coconnectiveUpTo C {x | t.ge 0 (hoObj x)} n = {x | t.ge (-n) (hoObj x)} :=
    fun n => by simpa using coconnectiveUpTo_neg_ge_eq (suspensionShiftIso hC) hC t (-n)
  let s : TStructure (hoFunctor.obj C) :=
    { le := fun k => t.le (k - n)
      ge := fun k => t.ge (k - n)
      le_shift := fun k a k' hk X hX => t.le_shift _ a _ (by omega) X hX
      ge_shift := fun k a k' hk X hX => t.ge_shift _ a _ (by omega) X hX
      zero' := fun X Y f hX hY => t.zero_of_isLE_of_isGE f (0 - n) (1 - n) (by omega) ⟨hX⟩ ⟨hY⟩
      le_zero_le := t.le_monotone (by omega)
      ge_one_le := t.ge_antitone (by omega)
      exists_triangle_zero_one := fun X => t.exists_triangle X (0 - n) (1 - n) (by omega) }
  rw [hle, hge, hle]
  refine ⟨?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hs : IsTStructure C {x | t.le (0 - n) (hoObj x)} {x | t.ge (0 - n) (hoObj x)} :=
      isTStructure_of_homotopy (suspensionShiftIso hC) hC s fun T => Iff.rfl
    rwa [zero_sub] at hs
  · refine (t.le_iff_isLE _ _).trans
      ((t.isLE_iff_orthogonal (-(n + 1)) (-n) (by omega) (hoObj x)).trans ⟨fun H y hy => ?_, ?_⟩)
    · exact ⟨fun f g => (H _ f ⟨hy⟩).trans (H _ g ⟨hy⟩).symm⟩
    · exact fun H W f hW => @Subsingleton.elim _ (H W.as.as hW.ge) f 0
  · refine ⟨((t.truncGE (-n)).obj (hoObj x)).as.as, t.ge_of_isGE ((t.truncGE (-n)).obj _) (-n),
      (t.truncGEπ (-n)).app (hoObj x), fun z hz => ?_⟩
    have : t.IsGE (hoObj z) (-n) := ⟨hz⟩
    exact ⟨fun _ _ e => t.from_truncGE_obj_ext e,
      fun g => ⟨t.descTruncGE g (-n), t.π_descTruncGE g (-n)⟩⟩
  · have hy : t.IsLE ((t.truncLT (-n + 1)).obj (hoObj x)) (-n) := inferInstance
    refine ⟨((t.truncLT (-n + 1)).obj (hoObj x)).as.as, hy.le,
      (t.truncLTι (-n + 1)).app (hoObj x), fun z hz => ?_⟩
    have : t.IsLE (hoObj z) (-n) := ⟨hz⟩
    have : t.IsLE (hoObj z) (-n + 1 - 1) := by rwa [add_sub_cancel_right]
    exact ⟨fun _ _ e => t.to_truncLT_obj_ext e,
      fun g => ⟨t.liftTruncLT g (-n) (-n + 1) rfl, t.liftTruncLT_ι g (-n) (-n + 1) rfl⟩⟩

/-- **The objects of degree at least `n` and those of degree at most `n` form a t-structure.** -/
theorem isTStructure_degree (h : IsTStructure C P Q) (n : ℤ) :
    IsTStructure C (connectiveFrom C P n) (coconnectiveUpTo C Q n) :=
  (degrees h n).1

/-- The objects of degree at least `n + 1` are those with only zero maps to degrees at most
`n`. -/
theorem mem_connectiveFrom_iff (h : IsTStructure C P Q) (n : ℤ) (x : C _⦋0⦌) :
    x ∈ connectiveFrom C P (n + 1) ↔
      ∀ y ∈ coconnectiveUpTo C Q n, Subsingleton (hoObj x ⟶ hoObj y) :=
  (degrees h n).2.1 x

/-- Every object has a universal map to an object of degree at most `n`. -/
theorem exists_reflection (h : IsTStructure C P Q) (n : ℤ) (x : C _⦋0⦌) :
    ∃ y ∈ coconnectiveUpTo C Q n, ∃ f : hoObj x ⟶ hoObj y,
      ∀ z ∈ coconnectiveUpTo C Q n, Function.Bijective fun g : hoObj y ⟶ hoObj z => f ≫ g :=
  (degrees h n).2.2.1 x

/-- Every object has a universal map from an object of degree at least `n`. -/
theorem exists_coreflection (h : IsTStructure C P Q) (n : ℤ) (x : C _⦋0⦌) :
    ∃ y ∈ connectiveFrom C P n, ∃ f : hoObj y ⟶ hoObj x,
      ∀ z ∈ connectiveFrom C P n, Function.Bijective fun g : hoObj z ⟶ hoObj y => g ≫ f :=
  (degrees h n).2.2.2 x

/-- A colimit of objects of degree at least `n` has degree at least `n`. -/
theorem coconeApex_mem_connectiveFrom (h : IsTStructure C P Q) (n : ℤ) {K : SSet.{u}} {p : K ⟶ C}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ connectiveFrom C P n) :
    coconeApex c ∈ connectiveFrom C P n := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  obtain ⟨n, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mem_connectiveFrom_iff h]
  intro y hy
  refine subsingleton_hom_of_isColimitCocone hC
    (fun y hy w hw => (isTStructure_degree h n).coconnective_loop hw hy)
    (exists_isSuspension_to hC) (isColimitCocone_of_sset hc) (fun v => ?_) hy
  rw [ι₀_coconeCylinder]
  exact (mem_connectiveFrom_iff h n _).1 (hp v)

end FurtherTheory
