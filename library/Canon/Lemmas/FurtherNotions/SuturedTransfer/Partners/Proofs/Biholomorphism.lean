/-
Systems of orientations carried between biholomorphic based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Transport.Diagram
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Carried

/-!
# Systems carried along a biholomorphism

A biholomorphism of the surfaces that carries circles and basepoints to those of a second based
diagram carries all data, classes and discs, so it carries the systems of orientations with their
ratios and their groups.

## Main results

* `FurtherNotions.SuturedTransfer.carriesSystems_of_biholomorph`: to the first diagram.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Transport FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {E D : BasedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}

/-- **Systems are carried to a biholomorphic diagram.** -/
theorem carriesSystems_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hE : E.IsAdmissible) {S : Set E.Generator}
    {U : Set D.Generator} (hS : IsClassClosed S)
    (hSU : ∀ (x : E.Generator) (y : D.Generator),
      SymmetricProductSpace.points y.1 = (SymmetricProductSpace.points x.1).map σ →
        (x ∈ S ↔ y ∈ U)) :
    CarriesSystems σ.symm U S := by
  obtain ⟨g', k', d', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D
  have hdd : d' = E.d := by
    have hi : Injective fun i => range (σ ∘ E.lower i) := fun i i' hii' =>
      injective_range_of_disjoint E.lower_disjoint ((show Injective (⇑σ) from
        σ.injective).image_injective (by simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Injective (⇑σ) from σ.injective)
    E.upper_disjoint hud' hu
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (f := σ ∘ E.w) (f' := w')
    (σ.injective.comp E.w_injective) hwi' (by rw [range_comp]; exact hw)
  obtain ⟨A⟩ := nonempty_analyticData E
  obtain ⟨T, hm, hV, hg⟩ := _root_.Sutured.SurfaceFloerData.exists_map ha hb
    ({ A.toNearlySymmetricData with
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      exists_compact := ⟨univ, isCompact_univ, fun p ⟨_, h⟩ => absurd trivial h⟩
      disjoint_closure := A.disjoint_closure } :
      _root_.Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
  let D' : BasedDiagram := ⟨g', k', E.d, hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr',
    hwi', hwn', hlc', huc'⟩
  let A₁ : FarFloer.Based.AnalyticData D' :=
    { marked := T.marked
      nearDiagonal := T.nearDiagonal
      metric := T.metric
      isData := T.exists_isNearlySymmetric.choose_spec.1
      meetsEveryRegion := T.meetsEveryRegion
      disjoint_closure := T.disjoint_closure
      w_mem := fun m => hm.ge ⟨E.w (τ m), A.w_mem _, (hτ m).symm⟩ }
  set Φ := realDiffeomorph (symMap (d := E.d) σ) with hΦ
  have hP : ∀ J, A.IsPath J → A₁.IsPath (pullbackPath Φ.symm J) := fun J hJ => by
    show IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric _
    rw [hV]
    exact isNearlySymmetricPathFor_symMap hg (intertwines_pullbackPath Φ.symm J).symm hJ
  have hα := image_torus_symMap (σ := σ) ha
  have hβ := image_torus_symMap (σ := σ) hb
  obtain ⟨μ, hμ, hμg⟩ := exists_pulledSystems (D := E) (Ψ := Φ)
    (𝒥 := {J | FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ lo')) (torus (range ∘ up')) J})
    hα hβ A (fun K hK => paths_subset_tamed A₁ (hP K hK)) (C := IsHatClass D') fun x y φ => by
      refine and_congr (forall_congr' fun μ => iff_congr
        (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ⟨fun h i n => ?_, fun h i n => ?_⟩
      · have hi : w' (τ.symm i) = σ (E.w i) := by rw [hτ, τ.apply_symm_apply]; rfl
        exact (isClassMultiplicity_classMap_iff ha hb (E.w i) φ n).symm.trans (hi ▸ h (τ.symm i) n)
      · have hi : w' i = σ (E.w (τ i)) := hτ i
        show IsClassMultiplicity (range ∘ lo') (range ∘ up') (w' i) _ n ↔ n = 0
        rw [hi]
        exact (isClassMultiplicity_classMap_iff ha hb (E.w (τ i)) φ n).trans (h (τ i) n)
  have hSimg : intersectionImage hα hβ '' S = U := by
    ext y
    obtain ⟨x, rfl⟩ := (intersectionImage hα hβ).surjective y
    rw [(Equiv.injective _).mem_set_image]
    exact hSU x _ rfl
  refine ⟨μ, fun x hx φ F hF => ⟨intersectionImage hα hβ x, (hSU x _ rfl).1 hx,
    classImage hα hβ rfl rfl φ, fun q hq n => ?_, fun p p₁ ε h => hμ p p₁ x x φ ε h⟩,
    fun p G _ hG => ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, σ s = q := σ.surjective q
    rw [comp_apply, σ.symm_apply_apply]
    refine (isClassMultiplicity_classMap_iff ha hb s φ n).trans (hF s (fun hs => hq ?_) n)
    rcases hs with hs | hs <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    · exact Or.inl (mem_iUnion.2 ⟨π.symm i, (ha (π.symm i)).ge ⟨s, by simpa using hi, rfl⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨ρ.symm i, (hb (ρ.symm i)).ge ⟨s, by simpa using hi, rfl⟩⟩)
  · have hp := Orientation.two_lt_four
    have hp' := Orientation.four_ne_top
    have hmb : A.marked = σ.symm '' T.marked := by rw [hm]; simp [image_image]
    have hVb : A.nearDiagonal = symMap σ.symm '' T.nearDiagonal := by
      rw [hV, image_image]
      exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
        (image_id' A.nearDiagonal)).symm
    have hgen : A.HoldsForGenericPath fun J => D'.IsHatRegular 4 (pullbackPath Φ.symm J) :=
      holdsForGenericPath_symMap (σ := σ.symm) (eq_symm_image ha) (eq_symm_image hb) hmb hVb
        hg.symm A₁.exists_isNearlySymmetric A.exists_isNearlySymmetric
        (fun _ J hint hJ₁ => eq_pullbackPath hint ▸ hJ₁)
        (A₁.holdsForGenericPath_isHatRegular hp hp')
    obtain ⟨J, -, hJ, hr, hr'⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
      (NearlySymmetricData.HoldsForGenericPath.and (A.holdsForGenericPath_isHatRegular hp hp') hgen)
      Filter.univ_mem
    have key := hμg p J hJ S
    rw [hSimg] at key
    exact hasGroup_of_regular hE hS A hJ hr ⟨key.some.trans (hG A₁ _ (hP J hJ) hr').some⟩

end FurtherNotions.SuturedTransfer

end
