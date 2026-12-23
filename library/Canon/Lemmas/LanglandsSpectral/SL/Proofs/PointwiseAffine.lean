import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance

/-!
# Affineness at a point

Whether the base change of a map to the objects under a point has a strongly initial vertex passes
along equivalences, between the diagonal of a left fibration and its paths over pairs of ends, and
along homotopies of sections.  So a map may be shown affine at one point at a time.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `LanglandsSpectral.exists_isStronglyInitial_underObjects_comp_iff`: equivalences.
* `LanglandsSpectral.exists_isStronglyInitial_underObjects_ends_iff`: paths and the diagonal.
* `LanglandsSpectral.exists_isStronglyInitial_underObjects_of_section`: values of sections.
* `LanglandsSpectral.exists_isStronglyInitial_pullback_of_homotopy`: homotopic maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat DerivedGeometry SSet
open SSet (leftFibrations leftHornInclusions Quasicategory)

noncomputable section

namespace LanglandsSpectral

variable {A X Y Z B : SSet.{u}}

/-- An equivalence in front does not change initial vertices of objects under a point. -/
theorem exists_isStronglyInitial_underObjects_comp_iff [Quasicategory Y] {e : X ⟶ Z}
    (he : InfinityCat.IsEquivalence e) (f : Z ⟶ Y) (y : Y _⦋0⦌) :
    (∃ c : (underObjects (e ≫ f) y) _⦋0⦌, IsStronglyInitial c) ↔
      ∃ c : (underObjects f y) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs,
    ← exists_isStronglyInitial_pullback_iff hτ hs]
  obtain ⟨-, _, G, -, hG⟩ := id he
  have hfst := ((leftFibrations.isCoCartesianFibration
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) τ f hτ)
      ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback (pullback.snd τ f) e) he hG.symm).1
  exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso τ f e)).symm.trans
    (exists_isStronglyInitial_iff_of_isEquivalence hfst)

/-- An equivalence out of the target may be cancelled at a point. -/
theorem exists_isStronglyInitial_underObjects_of_comp_isEquivalence [Quasicategory Y]
    {f : X ⟶ Z} {e : Z ⟶ Y} (he : InfinityCat.IsEquivalence e) {z : Z _⦋0⦌}
    (h : ∃ c : (underObjects (f ≫ e) (e.app _ z)) _⦋0⦌, IsStronglyInitial c) :
    ∃ c : (underObjects f z) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨-, _, -⟩ := id he
  obtain ⟨s, hs, hse⟩ := exists_slice_vertex (e.app _ z)
  obtain ⟨l, hl, hlz⟩ := exists_isStronglyInitial_slice_baseChange he z
  let τ := altSlice.forget (SSet.const (e.app _ z) : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  rw [← hse, ← exists_isStronglyInitial_pullback_iff hτ hs] at h
  rw [← hlz, ← exists_isStronglyInitial_pullback_iff
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ e hτ) hl]
  exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso τ e f)).2 h

/-- The paths of a left fibration are affine at a pair of ends exactly when its diagonal is. -/
theorem exists_isStronglyInitial_underObjects_ends_iff [Quasicategory B] {q : Y ⟶ B}
    (hq : leftFibrations q) (w : (pullback q q : SSet.{u}) _⦋0⦌) :
    (∃ c : (underObjects (VerticalPath.ends q) w) _⦋0⦌, IsStronglyInitial c) ↔
      ∃ c : (underObjects (pullback.diagonal q) w) _⦋0⦌, IsStronglyInitial c := by
  have := quasicategory_of_leftFibrations hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  have : Quasicategory (VerticalPath q) :=
    quasicategory_of_leftFibrations hq.leftFibrations_ends
  obtain ⟨s, hs, hsw⟩ := exists_slice_vertex w
  let τ := altSlice.forget (SSet.const w : Δ[0] ⟶ pullback q q)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hΔ : VerticalPath.refl q ≫ VerticalPath.ends q = pullback.diagonal q :=
    pullback.hom_ext (by simp) (by simp)
  rw [← hsw, ← exists_isStronglyInitial_pullback_iff hτ hs,
    ← exists_isStronglyInitial_pullback_iff hτ hs]
  exact (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_pullback_fst_of_section
    hq.rlp_monomorphisms_source (VerticalPath.refl_source q)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) τ (VerticalPath.ends q) hτ))
      ).symm.trans (exists_isStronglyInitial_iff_of_iso
        (pullbackLeftPullbackSndIso τ (VerticalPath.ends q) (VerticalPath.refl q) ≪≫
          pullback.congrHom rfl hΔ))

/-- Homotopic maps over the base have base changes of a left fibration with initial vertices at
the same time. -/
theorem exists_isStronglyInitial_pullback_of_homotopy [Quasicategory B] {L M : SSet.{u}}
    {π : X ⟶ M} (hπ : leftFibrations π) {p : M ⟶ B} (hp : leftFibrations p) {q : L ⟶ B}
    (hq : leftFibrations q) (H : L ⊗ Δ[1] ⟶ M) (hH : H ≫ p = fst _ _ ≫ q) {a b : L ⟶ M}
    (ha : ι₀ ≫ H = a) (hb : ι₁ ≫ H = b)
    (h : ∃ v : (pullback π b : SSet.{u}) _⦋0⦌, IsStronglyInitial v) :
    ∃ v : (pullback π a : SSet.{u}) _⦋0⦌, IsStronglyInitial v := by
  have haq : a ≫ p = q := by rw [← ha, Category.assoc, hH, ι₀_fst_assoc]
  let h₀ := VerticalPath.curry p H hH
  have hs₀ : h₀ ≫ VerticalPath.source p = a := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, ha]
  have ht₀ : h₀ ≫ VerticalPath.target p = b := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, hb]
  -- both are sections of the paths out of the values of the first map
  let E := pullback (VerticalPath.source p) a
  let t : E ⟶ L := pullback.snd _ _
  have ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hp.rlp_monomorphisms_source
  let σ₀ : L ⟶ E := pullback.lift (a ≫ VerticalPath.refl p) (𝟙 _) (by simp)
  let σ₁ : L ⟶ E := pullback.lift h₀ (𝟙 _) (by rw [hs₀, Category.id_comp])
  let g : E ⟶ M := pullback.fst _ _ ≫ VerticalPath.target p
  have := quasicategory_of_leftFibrations hp
  have := quasicategory_of_leftFibrations hq
  have : Quasicategory E :=
    quasicategory_of_leftFibrations (leftFibrations_of_trivialFibrations ht)
  have key : ∀ σ : L ⟶ E, σ ≫ t = 𝟙 L → ((∃ v : (pullback π (σ ≫ g) : SSet.{u}) _⦋0⦌,
      IsStronglyInitial v) ↔ ∃ v : (pullback π g : SSet.{u}) _⦋0⦌, IsStronglyInitial v) :=
    fun σ hσ => (exists_isStronglyInitial_iff_of_iso
      (pullbackLeftPullbackSndIso π g σ)).symm.trans
        (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_pullback_fst_of_section ht hσ
          (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hπ)))
  have e₀ : σ₀ ≫ g = a := by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    rw [Category.assoc, VerticalPath.refl_target, Category.comp_id]
  have e₁ : σ₁ ≫ g = b := (pullback.lift_fst_assoc _ _ _ _).trans ht₀
  exact (exists_isStronglyInitial_iff_of_iso (pullback.congrHom rfl e₀)).1
    ((key σ₀ (pullback.lift_snd _ _ _)).2 ((key σ₁ (pullback.lift_snd _ _ _)).1
      ((exists_isStronglyInitial_iff_of_iso (pullback.congrHom rfl e₁)).2 h)))

/-- **Values of sections.**  If the base change of a map of left fibrations along a section has a
strongly initial vertex, the map is affine at the value of the section at a strongly initial
vertex. -/
theorem exists_isStronglyInitial_underObjects_of_section [Quasicategory A] {x : A _⦋0⦌}
    (hx : IsStronglyInitial x) {p : Y ⟶ A} (hp : leftFibrations p) {π : X ⟶ Y}
    (hπ : leftFibrations π) (c : A ⟶ Y) (hc : c ≫ p = 𝟙 A)
    (h : ∃ v : (pullback π c : SSet.{u}) _⦋0⦌, IsStronglyInitial v) :
    ∃ v : (underObjects π (c.app _ x)) _⦋0⦌, IsStronglyInitial v := by
  have := quasicategory_of_leftFibrations hp
  obtain ⟨s, hs, hsw⟩ := exists_slice_vertex (c.app _ x)
  let τ := altSlice.forget (SSet.const (c.app _ x) : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hr : leftFibrations (τ ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hτ hp
  have hrs : (τ ≫ p).app _ s = x := by
    rw [NatTrans.comp_app_apply, hsw, ← NatTrans.comp_app_apply, hc]
    rfl
  have hrc : ((τ ≫ p) ≫ c).app _ s = τ.app _ s := by
    rw [NatTrans.comp_app_apply, hrs, hsw]
  obtain ⟨H, h₀, h₁, hH⟩ := hp.exists_homotopy_of_isStronglyInitial hs τ ((τ ≫ p) ≫ c)
    (by rw [Category.assoc, hc, Category.comp_id]) hrc.symm
  rw [← hsw, ← exists_isStronglyInitial_pullback_iff hτ hs]
  refine (exists_isStronglyInitial_iff_of_iso (pullbackSymmetry π τ)).1
    (exists_isStronglyInitial_pullback_of_homotopy hπ hp hr H hH h₀ h₁ ?_)
  refine (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso π c (τ ≫ p))).1 ?_
  refine (exists_isStronglyInitial_iff_of_iso (pullbackSymmetry (τ ≫ p) _)).1
    ((exists_isStronglyInitial_pullback_iff hr hs _).2 ?_)
  rw [hrs, ← show (𝟙 A : A ⟶ A).app (op ⦋0⦌) x = x from rfl,
    ← exists_isStronglyInitial_pullback_iff
      (MorphismProperty.id_mem leftHornInclusions.rlp A) hx]
  exact (exists_isStronglyInitial_iff_of_iso (asIso (pullback.snd (𝟙 A) (pullback.snd π c)))).2 h

end LanglandsSpectral

end
