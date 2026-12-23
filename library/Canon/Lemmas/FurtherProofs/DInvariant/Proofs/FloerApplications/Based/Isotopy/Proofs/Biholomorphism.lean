import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Sutured.Diffeomorphism.Biholomorphism

/-!
# Biholomorphisms and hat groups

A biholomorphism of the surfaces that carries circles and basepoints to those of a second based
diagram carries all data of the first to data of the second, and pulls systems back with the same
groups.  So the first diagram has the same hat groups as the second as soon as each of them has
those of itself for any two data.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hasHatPartners_of_biholomorph`: partners on the first
  diagram.
* `FurtherProofs.DInvariant.FarFloer.Based.hasSameHatGroups_of_biholomorph`: both directions.
-/

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Transport

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

variable {E D : BasedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}

/-- **Partners on a biholomorphic diagram.** -/
theorem hasHatPartners_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hsame : HasHatPartners D D) : HasHatPartners E D := by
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
  intro A A' o'
  obtain ⟨T, hm, hV, hg⟩ := Sutured.SurfaceFloerData.exists_map ha hb
    ({ A.toNearlySymmetricData with
      exists_isNearlySymmetric := A.exists_isNearlySymmetric
      exists_compact := ⟨univ, isCompact_univ, fun p ⟨_, h⟩ => absurd trivial h⟩
      disjoint_closure := A.disjoint_closure } :
      _root_.Sutured.SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper))
  let A₁ : FarFloer.Based.AnalyticData _ :=
    { marked := T.marked
      nearDiagonal := T.nearDiagonal
      metric := T.metric
      isData := T.exists_isNearlySymmetric.choose_spec.1
      meetsEveryRegion := T.meetsEveryRegion
      disjoint_closure := T.disjoint_closure
      w_mem := fun m => hm.ge ⟨E.w (τ m), A.w_mem _, (hτ m).symm⟩ }
  obtain ⟨o₁, ho₁⟩ := hsame A₁ A' o'
  set Φ := realDiffeomorph (symMap (d := E.d) σ) with hΦ
  have hPi : ∀ J ∈ {J | A.IsPath J}, Intertwines Φ J (pullbackPath Φ.symm J) :=
    fun J _ => (intertwines_pullbackPath Φ.symm J).symm
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J} {J | A₁.IsPath J} := fun J hJ => by
    show IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric _
    rw [hV]
    exact isNearlySymmetricPathFor_symMap hg (hPi J hJ) hJ
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun J hJ =>
    (tendsto_pullbackPath Φ.symm hJ.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hα := Sutured.image_torus_symMap (σ := σ) ha
  have hβ := Sutured.image_torus_symMap (σ := σ) hb
  refine ⟨Sutured.pullbackOrientation hα hβ hP hPc hPi o₁,
    NearlySymmetricData.HoldsForGenericPath.mono ho₁ fun J' hJ' => ?_⟩
  have hmb : A.marked = σ.symm '' T.marked := by rw [hm]; simp [image_image]
  have hVb : A.nearDiagonal = symMap σ.symm '' T.nearDiagonal := by
    rw [hV, image_image]
    exact ((image_congr fun x _ => (symMap σ).symm_apply_apply x).trans
      (image_id' A.nearDiagonal)).symm
  have hG : A.HoldsForGenericPath fun J =>
      Nonempty (hatGroup o' J' ≃+ hatGroup o₁ (pullbackPath Φ.symm J)) :=
    holdsForGenericPath_symMap (σ := σ.symm) (eq_symm_image ha) (eq_symm_image hb) hmb hVb
      hg.symm A₁.exists_isNearlySymmetric A.exists_isNearlySymmetric
      (fun _ J hint hJ₁ => eq_pullbackPath hint ▸ hJ₁) hJ'
  refine NearlySymmetricData.HoldsForGenericPath.mono hG.and_isPath fun J ⟨⟨e⟩, hJ⟩ => ?_
  have key := Sutured.nonempty_signedHomology_pullback hα hβ hP hPc hPi o₁ hJ
    (C := IsHatClass E) (C' := IsHatClass _) (fun x y φ => ?_) univ
  · rw [image_univ, (Sutured.intersectionImage hα hβ).range_eq_univ] at key
    exact ⟨e.trans key.some.symm⟩
  refine and_congr (forall_congr' fun μ => iff_congr
    (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ⟨fun h i n => ?_, fun h i n => ?_⟩
  · have hi : w' (τ.symm i) = σ (E.w i) := by rw [hτ, τ.apply_symm_apply]; rfl
    exact (isClassMultiplicity_classMap_iff ha hb (E.w i) φ n).symm.trans (hi ▸ h (τ.symm i) n)
  · have hi : w' i = σ (E.w (τ i)) := hτ i
    show IsClassMultiplicity (range ∘ lo') (range ∘ up') (w' i) _ n ↔ n = 0
    rw [hi]
    exact (isClassMultiplicity_classMap_iff ha hb (E.w (τ i)) φ n).trans (h (τ i) n)

/-- **A biholomorphic diagram has the same hat groups.** -/
theorem hasSameHatGroups_of_biholomorph
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) (hE : HasSameHatGroups E E) (hD : HasSameHatGroups D D) :
    HasSameHatGroups E D := by
  have hback : ∀ {n n' : ℕ} {γ : Fin n → Circle → E.Surface} {γ' : Fin n' → Circle → D.Surface},
      range (fun i => range (σ ∘ γ i)) = range (range ∘ γ') →
      range (fun i => range (σ.symm ∘ γ' i)) = range (range ∘ γ) := fun {n n' γ γ'} h => by
    rw [show (fun i => range (σ.symm ∘ γ' i)) = (σ.symm '' ·) ∘ (range ∘ γ') from
      funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [← range_comp]
    exact congrArg range (funext fun u => σ.symm_apply_apply (γ i u))
  refine ⟨hasHatPartners_of_biholomorph hl hu hw hD.1,
    hasHatPartners_of_biholomorph (σ := σ.symm) (hback hl) (hback hu) ?_ hE.1⟩
  rw [← hw, image_image]
  simp

end FurtherProofs.DInvariant.FarFloer.Based

end
