import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEnds
import Canon.Lemmas.InfinityCat.PushToEnd
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# The map between the ends as a retraction

Let `P : E ⟶ K × Δ¹` be a coCartesian fibration.  The map between its ends extends to a map from
`E` to the target that keeps coCartesian edges: transport to the last end.

## Main results

* `FurtherTheory.IsMapOfEnds.exists_retraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat InfinityCat.transportArrows InfinityCat.Straightening

namespace FurtherTheory

variable {K E F Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {a : F ⟶ E} {p : F ⟶ K} {q : Y ⟶ K}

/-- **The map between the ends is a retraction to the last end**: it extends to a map over `K` from
the whole fibration that keeps coCartesian edges and is an equivalence on the last end. -/
theorem IsMapOfEnds.exists_retraction [Quasicategory K] (hP : IsCoCartesianFibration P)
    (sq : IsPullback a p P ι₀) {f : F ⟶ Y} (h : IsMapOfEnds P a q f) :
    ∃ g : E ⟶ Y, g ≫ q = P ≫ fst _ _ ∧
      (∀ e, IsCoCartesianEdge P e → IsCoCartesianEdge q (g.app _ e)) ∧
      IsEquivalenceOver (lastPart.proj P) q ((lastPart P).ι ≫ g) ∧ a ≫ g = f := by
  have hq := (h.isAssociatedMap hP sq).2.isCoCartesianFibration hP
  obtain ⟨s, t, hs, ht, hst⟩ := h
  have hP' := hP.1
  have hq' := hq.1
  have := quasicategory_cylinder K
  have hl := isCoCartesianFibration_lastPart hP
  have sql := FurtherNotions.AssociatedMap.isPullback_lastPart P
  -- transport to the last end
  obtain ⟨m, m₀, m₁, m₀', m₁'⟩ := exists_pushToEnd K
  obtain ⟨G, hG, hGl, hG₀, hGc⟩ := hP.exists_coCartesian_homotopy_of_mono (lastPart P).ι (𝟙 E)
    (P ▷ Δ[1] ≫ m) (fst _ _ ≫ (lastPart P).ι)
    (by rw [ι₀_comp_assoc, m₀, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, sql.w, ← comp_whiskerRight_assoc, sql.w, comp_whiskerRight_assoc, m₁',
      whiskerRight_fst_assoc])
    (by rw [ι₀_fst_assoc, Category.comp_id]) fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hP' _
  let π : E ⟶ (lastPart P : SSet.{u}) := sql.lift (ι₁ ≫ G) (P ≫ fst _ _) (by
    rw [Category.assoc, hG, ι₁_comp_assoc, m₁, Category.assoc])
  have hπ : π ≫ (lastPart P).ι = ι₁ ≫ G := sql.lift_fst _ _ _
  have hπ' : π ≫ lastPart.proj P = P ≫ fst _ _ := sql.lift_snd _ _ _
  have hlπ : (lastPart P).ι ≫ π = 𝟙 _ := by
    refine sql.hom_ext ?_ ?_
    · rw [Category.assoc, hπ, ← ι₁_comp_assoc, hGl, ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, hπ', ← Category.assoc, sql.w, Category.assoc, ι₁_fst, Category.comp_id,
        Category.id_comp]
  -- on the first end it gives the targets
  obtain ⟨v, hv, hv₀, hv₁⟩ := transportArrows.exists_lift (P := P) (τ := p) (κ := a ▷ Δ[1] ≫ G)
    (by rw [Category.assoc, hG, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, m₀',
      Category.comp_id]) fun x => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hGc _
  have hvs : v ≫ s = 𝟙 F := by
    obtain rfl := eq_lift_of_start sq hs
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hs, hv₀, ι₀_comp_assoc, hG₀, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, sq.lift_snd, hv, Category.id_comp]
  have hvt : v ≫ target P = a ≫ π := by
    refine sql.hom_ext ?_ ?_
    · rw [Category.assoc, target_ι, hv₁, Category.assoc, hπ, ι₁_comp_assoc]
    · rw [Category.assoc, target_proj, hv, Category.assoc, hπ', ← Category.assoc, sq.w,
        Category.assoc, ι₀_fst, Category.comp_id]
  have key : AreNaturallyEquivalentOver q f (a ≫ π ≫ t) := by
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left v hst
    rwa [← Category.assoc, hvs, Category.id_comp, ← Category.assoc, hvt, Category.assoc] at h
  -- so it can be replaced by an extension of the given map
  have hπq : (π ≫ t) ≫ q = P ≫ fst _ _ := by rw [Category.assoc, ht.1, hπ']
  have : Mono (ι₀ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst K)
  have : Mono a := ⟨fun x y h => sq.hom_ext h ((cancel_mono (ι₀ : K ⟶ K ⊗ Δ[1])).1 (by
    rw [Category.assoc, Category.assoc, ← sq.w, reassoc_of% h]))⟩
  obtain ⟨c, hc, hc₀, hc₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 key
  obtain ⟨D, hD, hDa, hD₁⟩ := IsVerticalHomotopy.extend_one hq a (π ≫ t) c
    (by rw [← hc.ι₁_comp, hc₁, Category.assoc] at hc; exact hc) hc₁
  refine ⟨ι₀ ≫ D, hD.ι₀_comp.trans hπq, fun e he => ?_, ?_, ?_⟩
  · refine (isCoCartesianEdge_iff_of_verticalHomotopy hq D _ hD.comp_eq hD.component e).2 ?_
    rw [hD₁]
    refine (CatTransfer.exists_inverse_preserving hl hq ht).2.1 _
      (IsCoCartesianEdge.of_isPullback sql ?_)
    change IsCoCartesianEdge P ((π ≫ (lastPart P).ι).app _ e)
    rw [hπ]
    exact isCoCartesianEdge_app_end hP' G e (by rwa [hG₀]) hGc
  · have := quasicategory_of_innerFibration q
    have := hl.1
    have := quasicategory_of_innerFibration (lastPart.proj P)
    have hD' : AreNaturallyEquivalentOver q ((lastPart P).ι ≫ ι₀ ≫ D) t := by
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left (lastPart P).ι
        ((CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
          ⟨D, by rwa [hD.ι₀_comp], rfl, hD₁⟩)
      rwa [reassoc_of% hlπ] at h
    have h := ht.isEquivalence.of_areNaturallyEquivalent hD'.areNaturallyEquivalent.symm
    exact h.isEquivalenceOver hl hq (by
      rw [Category.assoc, hD.ι₀_comp, hπq, ← Category.assoc, sql.w, Category.assoc, ι₁_fst,
        Category.comp_id])
  · rw [← ι₀_comp_assoc, hDa, hc₀]

end FurtherTheory
