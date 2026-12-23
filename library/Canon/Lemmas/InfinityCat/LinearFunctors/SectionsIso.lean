import Canon.Lemmas.InfinityCat.LinearFunctors.ExtendingSections

/-!
# Sections along isomorphisms

The infinity-category of the maps over a base with a given property does not change if source,
target and base are replaced by isomorphic ones, or the base by one that contains it.

## Main results

* `InfinityCat.LinearFunctors.exists_sectionsWith_iso`
* `InfinityCat.LinearFunctors.sectionsWith_comp_of_mono`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.LinearFunctors

variable {M M' E E' S S' : SSet.{u}} {π : E ⟶ S} {π' : E' ⟶ S'} {m : M ⟶ S} {m' : M' ⟶ S'}
  {Q : (M ⟶ E) → Prop} {Q' : (M' ⟶ E') → Prop}

/-- Sections are carried along maps of their source and target. -/
theorem exists_hom_sectionsWith_of_hom (θ : M' ⟶ M) (κ : E ⟶ E') (f : S ⟶ S')
    (hm : θ ≫ m ≫ f = m') (hπ : κ ≫ π' = π ≫ f) (hQ : ∀ F, Q F → Q' (θ ≫ F ≫ κ)) :
    ∃ e : (sectionsWith π m Q : SSet.{u}) ⟶ sectionsWith π' m' Q',
      MonoidalClosed.uncurry (e ≫ (sectionsWith π' m' Q').ι) =
        θ ▷ _ ≫ MonoidalClosed.uncurry (sectionsWith π m Q).ι ≫ κ := by
  refine exists_hom_sectionsWith _ ?_ fun v => ?_
  · have h : MonoidalClosed.uncurry (sectionsWith π m Q).ι ≫ π = fst _ _ ≫ m :=
      uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left : sectionsWith π m Q ≤ sections π m))
    simp only [Category.assoc, hπ]
    rw [reassoc_of% h, whiskerRight_fst_assoc, hm]
  · have h := hQ _ (sectionsWith_vertex v).2
    have h' := homVertexEquiv_symm_app_eq_lift_comp_uncurry (sectionsWith π m Q).ι v
    rw [show v.1 = (sectionsWith π m Q).ι.app _ v from rfl, h'] at h
    convert h using 1
    simp only [← Category.assoc]
    congr 2

/-- **Sections transport along isomorphisms** of their source, their target and the base. -/
theorem exists_sectionsWith_iso (θ : M ≅ M') (κ : E ≅ E') (f : S ≅ S')
    (hm : θ.hom ≫ m' = m ≫ f.hom) (hπ : κ.hom ≫ π' = π ≫ f.hom)
    (hQ : ∀ F, Q F ↔ Q' (θ.inv ≫ F ≫ κ.hom)) :
    ∃ e : (sectionsWith π m Q : SSet.{u}) ≅ sectionsWith π' m' Q',
      MonoidalClosed.uncurry (e.hom ≫ (sectionsWith π' m' Q').ι) =
        θ.inv ▷ _ ≫ MonoidalClosed.uncurry (sectionsWith π m Q).ι ≫ κ.hom := by
  obtain ⟨a, ha⟩ := exists_hom_sectionsWith_of_hom (π := π) (m := m) (Q := Q) θ.inv κ.hom f.hom
    (by rw [← hm, Iso.inv_hom_id_assoc]) hπ fun F => (hQ F).1
  obtain ⟨b, hb⟩ := exists_hom_sectionsWith_of_hom (π := π') (m := m') (Q := Q') (π' := π)
    (m' := m) (Q' := Q) θ.hom κ.inv f.inv
    (by rw [reassoc_of% hm, Iso.hom_inv_id, Category.comp_id])
    (by rw [Iso.inv_comp_eq, reassoc_of% hπ, Iso.hom_inv_id, Category.comp_id]) fun F h =>
      (hQ _).2 (by simpa using h)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono (sectionsWith π m Q).ι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hb, whisker_exchange_assoc,
      ← Category.assoc (M' ◁ a), ← MonoidalClosed.uncurry_natural_left, ha]
    simp [← comp_whiskerRight_assoc]
  · rw [← cancel_mono (sectionsWith π' m' Q').ι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ha, whisker_exchange_assoc,
      ← Category.assoc (M ◁ b), ← MonoidalClosed.uncurry_natural_left, hb]
    simp [← comp_whiskerRight_assoc]

/-- The fibres of a map do not change along a monomorphism of its target. -/
theorem fibre_comp_of_mono {X S T : SSet.{u}} (p : X ⟶ S) (f : S ⟶ T) [Mono f] (s : S _⦋0⦌) :
    fibre (p ≫ f) (f.app _ s) = fibre p s := by
  ext Δ x
  change (p ≫ f).app _ x ∈ (Subcomplex.ofSimplex _).obj _ ↔
    p.app _ x ∈ (Subcomplex.ofSimplex _).obj _
  rw [Subcomplex.mem_ofSimplex_obj_iff, Subcomplex.mem_ofSimplex_obj_iff]
  refine exists_congr fun g => ?_
  rw [← NatTrans.naturality_apply, NatTrans.comp_app_apply]
  exact ((mono_iff_injective _).1 (inferInstance : Mono (f.app Δ))).eq_iff

/-- Sections over a base are sections over anything that contains it. -/
theorem sectionsWith_comp_of_mono {M E S T : SSet.{u}} (π : E ⟶ S) (m : M ⟶ S) (f : S ⟶ T) [Mono f]
    (Q : (M ⟶ E) → Prop) : sectionsWith (π ≫ f) (m ≫ f) Q = sectionsWith π m Q := by
  have h : fibre ((ihom M).map (π ≫ f)) (homVertexEquiv M T (m ≫ f)) =
      fibre ((ihom M).map π) (homVertexEquiv M S m) := by
    rw [Functor.map_comp, ← fibre_comp_of_mono ((ihom M).map π) ((ihom M).map f)]
    congr 1
  exact congrArg (· ⊓ _) h

end InfinityCat.LinearFunctors
