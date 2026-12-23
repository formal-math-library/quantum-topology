import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique
import Canon.Lemmas.InfinityCat.Monadicity.EquivalenceCriterion
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# Restriction of left Kan extensions

If maps over a base on the nerve of a category `Q` are left Kan extensions from a full subcategory
`Y`, then restriction to `Y` is an equivalence from the infinity-category of these maps to that of
the maps that are equivalent to their restrictions (Lurie, *Higher topos theory*, 4.3.2.15).

## Main results

* `InfinityCat.isInitialOver_sectionsPrecomposition`: a left Kan extension is initial over
  restriction.
* `InfinityCat.isEquivalence_sectionsPrecomposition_of_isColimitOver`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (uncurry)

namespace InfinityCat

/-- A map of quasicategories with every vertex of the source initial over it and every vertex of
the target equivalent to one in its image is an equivalence. -/
theorem isEquivalence_of_forall_isInitialOver {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : D ⟶ C} (hF : ∀ d, IsInitialOver F d)
    (hC : ∀ c, ∃ (d : D _⦋0⦌) (e : Edge (F.app _ d) c), IsInvertibleEdge e) : IsEquivalence F := by
  let r : D ⟶ (fullSubcomplex C (Set.range (F.app (op ⦋0⦌))) : SSet.{u}) :=
    Subcomplex.lift F (range_le_fullSubcomplex _ fun d => ⟨d, rfl⟩)
  have hr : r ≫ (fullSubcomplex C _).ι = F := Subcomplex.lift_ι _ _
  rw [← hr]
  refine (isEquivalence_of_isInitialOver r (fun d n σ τ hστ hσ => ?_) fun c => ?_).comp
    (isEquivalence_fullSubcomplex_ι fun c => ?_)
  · obtain ⟨l, hl, hlF⟩ := hF d n σ (τ ≫ (fullSubcomplex C _).ι)
      ((congrArg (σ ≫ ·) hr.symm).trans (by rw [reassoc_of% hστ])) hσ
    exact ⟨l, hl, (cancel_mono (fullSubcomplex C _).ι).1 (by rw [Category.assoc, hr, hlF])⟩
  · obtain ⟨d, hd⟩ := (vertex_mem_fullSubcomplex_iff _).1 c.2
    exact ⟨d, Subtype.ext hd⟩
  · obtain ⟨d, e, he⟩ := hC c
    exact ⟨_, ⟨d, rfl⟩, e, he⟩

variable {Q D : Type u} [Category.{0} Q] [Category.{0} D] {Y : ObjectProperty Q} {X : SSet.{u}}
  {π : X ⟶ nerve D} [InnerFibration π] {v : nerve Q ⟶ nerve D} {R : (nerve Q ⟶ X) → Prop}
  {R' : (nerve Y.FullSubcategory ⟶ X) → Prop}
  (hR : ∀ a : nerve Q ⟶ X, a ≫ π = v → R a → R' (nerveMap Y.ι ≫ a))

/-- A left Kan extension from a full subcategory is initial over restriction to it. -/
theorem isInitialOver_sectionsPrecomposition (m : (sectionsWith π v R : SSet.{u}) _⦋0⦌)
    (hm : ∀ b, ¬ Y b → NerveCone.IsColimitOver π (nerveMap (KanExtension.cone Y
      (ComposableArrows.mk₀ b)) ≫ (homVertexEquiv _ X).symm m.1)) :
    IsInitialOver (sectionsPrecomposition (m := nerveMap Y.ι ≫ v) rfl hR) m := by
  intro n σ τ hστ hσ
  let M := sectionsWith π v R
  let M' := sectionsWith π (nerveMap Y.ι ≫ v) R'
  have hsq : nerveMap Y.ι ▷ _ ≫ uncurry (σ ≫ M.ι) = _ ◁ ∂Δ[n + 1].ι ≫ uncurry (τ ≫ M'.ι) := by
    rw [← MonoidalClosed.uncurry_pre_app, ← MonoidalClosed.uncurry_natural_left, ← reassoc_of% hστ,
      sectionsPrecomposition_ι, Category.assoc]
  obtain ⟨G, hGP, hGT, hGq⟩ := KanExtension.exists_extension_of_isColimitOver (q := π) Y v
    (uncurry (σ ≫ M.ι)) ((KanExtension.chainsInIso Y).hom ▷ _ ≫ uncurry (τ ≫ M'.ι))
    (uncurry_sections_comp (σ ≫ Subcomplex.homOfLE (inf_le_left : M ≤ sections π v))) (by
      rw [Category.assoc]
      exact (congrArg _ (uncurry_sections_comp
        (τ ≫ Subcomplex.homOfLE (inf_le_left : M' ≤ sections π _)))).trans rfl)
    (by
      ext d ⟨y, s⟩
      exact congrArg (fun φ => φ.app d ((KanExtension.chainsInIso Y).hom.app d y, s)) hsq)
    fun b hb => by
      convert hm b hb using 2
      rw [show m.1 = (σ ≫ M.ι).app _ (boundaryVertex n 0) from (congrArg Subtype.val hσ).symm,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  obtain ⟨l, hl⟩ := exists_hom_sectionsWith (P := R) G hGq fun k => by
    have hk : k ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      exact Set.mem_univ _
    have h := (lift_const_uncurry_ι σ ⟨k, hk⟩).symm ▸ (sectionsWith_vertex (σ.app _ ⟨k, hk⟩)).2
    rw [← hGP] at h
    exact h
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono M.ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hl, hGP]
  · rw [← cancel_mono M'.ι, Category.assoc, sectionsPrecomposition_ι]
    apply MonoidalClosed.uncurry_injective
    rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, hl]
    ext d ⟨x, s⟩
    exact congrArg (fun φ => φ.app d ((⟨(nerveMap Y.ι).app d x, fun i =>
      ((x : ComposableArrows Y.FullSubcategory _).obj i).property⟩ :
        (KanExtension.chainsIn (fun b : Qᵒᵖ => Y b.unop) : SSet.{u}).obj d), s)) hGT

/-- **Restriction of left Kan extensions is an equivalence** to the infinity-category of the maps
that are equivalent to a restriction. -/
theorem isEquivalence_sectionsPrecomposition_of_isColimitOver
    (hcolim : ∀ a : nerve Q ⟶ X, a ≫ π = v → R a → ∀ b, ¬ Y b → NerveCone.IsColimitOver π
      (nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b)) ≫ a))
    (hsurj : ∀ a' : nerve Y.FullSubcategory ⟶ X, a' ≫ π = nerveMap Y.ι ≫ v → R' a' →
      ∃ a, a ≫ π = v ∧ R a ∧ AreNaturallyEquivalentOver π (nerveMap Y.ι ≫ a) a') :
    IsEquivalence (sectionsPrecomposition (P := R') (m := nerveMap Y.ι ≫ v) rfl hR) := by
  refine isEquivalence_of_forall_isInitialOver
    (fun m => isInitialOver_sectionsPrecomposition hR m fun b hb =>
      hcolim _ (sectionsWith_vertex m).1 (sectionsWith_vertex m).2 b hb) fun m' => ?_
  obtain ⟨a, ha, haR, h⟩ := hsurj _ (sectionsWith_vertex m').1 (sectionsWith_vertex m').2
  obtain ⟨H, h₀, h₁, hπ, hH⟩ := h.exists_invertibleTransformation
  obtain ⟨e, he⟩ := exists_sectionEdge (P := R') (π := π)
    (x := (sectionsPrecomposition rfl hR).app _ (sectionVertex a ha haR)) (y := m') H
    (by rw [hπ, Category.assoc, ha]) h₀ h₁
  exact ⟨sectionVertex a ha haR, e, isInvertibleEdge_of_edgeFamily e (he.symm ▸ hH)⟩

end InfinityCat
