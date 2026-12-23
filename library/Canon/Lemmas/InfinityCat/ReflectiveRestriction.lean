import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.InfinityCat.DeformationRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Restriction of left fibrations to a reflective part of the base

Let `A` be a simplicial subset of `S` with a deformation `H` of `S` into `A`, stationary on `A`,
whose end `r : S ⟶ A` inverts every track.  Then, for a left fibration `W` over `S` and a left
fibration `G` over `A`, maps over `S` from `W` to the base change of `G` along `r` are maps over
`A` from the part of `W` over `A` to `G`: restriction to `A` is left adjoint to base change along
`r`.  In particular restriction carries universal maps to universal maps.

## Main results

* `InfinityCat.mapOverIsoOfIsPullback`: maps into a base change.
* `InfinityCat.LeftLocalization.restricts_preimage`: the adjunction.
* `InfinityCat.LeftLocalization.isEquivalence_precomp_preimage`: universal maps restrict.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

open SSet

section pullback

variable {S T W E E' : SSet.{u}} {t : E' ⟶ E} {g' : E' ⟶ S} {g : E ⟶ T} {r : S ⟶ T}

/-- Maps into a base change are maps into the original over the original base. -/
def mapOverIsoOfIsPullback (sq : IsPullback t g' g r) (q : W ⟶ S) :
    mapOver q g' ≅ mapOver (q ≫ r) g where
  hom := mapOver.curry (q ≫ r) g (mapOver.ev q g' ≫ t) (by
    rw [Category.assoc, sq.w, ← Category.assoc, mapOver.ev_comp, Category.assoc])
  inv := mapOver.curry q g'
    (sq.lift (mapOver.ev (q ≫ r) g) (fst _ _ ≫ q) (by rw [mapOver.ev_comp, Category.assoc]))
    (sq.lift_snd _ _ _)
  hom_inv_id := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, mapOver.whiskerLeft_curry_ev]
    · rw [Category.assoc, sq.lift_snd, whiskerLeft_fst_assoc, mapOver.ev_comp]
  inv_hom_id := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      reassoc_of% (mapOver.whiskerLeft_curry_ev (p := q) (q := g') _ (sq.lift_snd _ _ _)),
      sq.lift_fst, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Maps into a base change, naturally in the source. -/
theorem mapOverIsoOfIsPullback_precomp (sq : IsPullback t g' g r) {V : SSet.{u}} (j : V ⟶ W)
    {p : V ⟶ S} {q : W ⟶ S} (hj : j ≫ q = p) :
    mapOver.precomp j hj g' ≫ (mapOverIsoOfIsPullback sq p).hom =
      (mapOverIsoOfIsPullback sq q).hom ≫
        mapOver.precomp j (by rw [← Category.assoc, hj]) g := by
  apply mapOver.hom_ext
  rw [mapOverIsoOfIsPullback, mapOverIsoOfIsPullback]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_precomp_ev]
  rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
    reassoc_of% (mapOver.whiskerLeft_precomp_ev j hj g')]

end pullback

namespace LeftLocalization

variable {S : SSet.{u}} (A : S.Subcomplex) [Quasicategory (A : SSet.{u})]
  (r : S ⟶ (A : SSet.{u})) (H : Δ[1] ⊗ S ⟶ S)
  (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _)
  (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = r ≫ A.ι)
  (hA : Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι)
  (hinv : ∀ s : S _⦋0⦌, (A : SSet.{u}).IsInvertibleEdge
    (yonedaEquiv (lift (𝟙 Δ[1]) (const s) ≫ H ≫ r)))

omit [Quasicategory (A : SSet.{u})] in
include h₁ hA in
/-- The end of a deformation stationary on `A` retracts onto `A`. -/
theorem ι_comp_retraction : A.ι ≫ r = 𝟙 _ := by
  rw [← cancel_mono A.ι, Category.assoc, ← h₁, Category.id_comp]
  have e : A.ι ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ Δ[1] ◁ A.ι := by
    rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
  rw [reassoc_of% e, hA, lift_snd_assoc, Category.id_comp]

include h₀ h₁ hA hinv in
/-- Maps from a left fibration over `S`, seen over `A` along `r`, into a left fibration over `A`
are maps from its part over `A`. -/
theorem restricts_preimage {W : SSet.{u}} (q : W ⟶ S) (hq : leftFibrations q)
    {G : Over (A : SSet.{u})} (hG : leftFibrations G.hom) :
    Restricts (Over.homMk (A.preimage q).ι rfl :
      Over.mk ((A.preimage q).ι ≫ q ≫ r) ⟶ Over.mk (q ≫ r)) G := by
  let W₀ := A.preimage q
  obtain ⟨L, hLq, hLu, hL₀⟩ := hq.exists_homotopy_lift W₀.ι
    ((β_ W Δ[1]).hom ≫ Δ[1] ◁ q ≫ H) (fst _ _ ≫ W₀.ι) (𝟙 W)
    (by
      rw [Category.assoc, ← Subcomplex.fromPreimage_ι A q,
        BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Subcomplex.fromPreimage_ι A q, MonoidalCategory.whiskerLeft_comp_assoc, hA,
        whiskerLeft_snd_assoc, braiding_hom_snd_assoc])
    (by
      have e : (ι₀ : W ⟶ W ⊗ Δ[1]) ≫ (β_ W Δ[1]).hom ≫ Δ[1] ◁ q =
          q ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [Category.id_comp, reassoc_of% e, h₀, Category.comp_id])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  let K : Δ[1] ⊗ W ⟶ W := (β_ Δ[1] W).hom ≫ L
  have hK : K ≫ q = Δ[1] ◁ q ≫ H := by
    rw [Category.assoc, hLq, SymmetricCategory.symmetry_assoc]
  let k₁ := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ K
  have hk₁ : Subcomplex.range k₁ ≤ W₀ := by
    have e : k₁ ≫ q = q ≫ r ≫ A.ι := by
      rw [Category.assoc, hK, lift_whiskerLeft_assoc, Category.id_comp, ← h₁, ← Category.assoc q,
        comp_lift, comp_const, Category.comp_id]
    rintro m _ ⟨w, rfl⟩
    change q.app m (k₁.app m w) ∈ A.obj m
    rw [← NatTrans.comp_app_apply, e]
    exact (r.app m (q.app m w)).2
  refine restricts_of_deformation (Y := Over.mk (q ≫ r)) W₀ (Subcomplex.lift k₁ hk₁) K ?_
    (Subcomplex.lift_ι k₁ hk₁).symm ?_ (fun w => ?_) hG
  · change lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ (β_ Δ[1] W).hom ≫ L = 𝟙 W
    refine Eq.trans ?_ hL₀
    rw [← Category.assoc]
    congr 1
  · change Δ[1] ◁ W₀.ι ≫ (β_ Δ[1] W).hom ≫ L = _
    rw [BraidedCategory.braiding_naturality_right_assoc, hLu, braiding_hom_fst_assoc]
  · change (A : SSet.{u}).IsInvertibleEdge (yonedaEquiv (lift (𝟙 Δ[1]) (const w) ≫ K ≫ q ≫ r))
    rw [reassoc_of% hK, lift_whiskerLeft_assoc, const_comp]
    exact hinv _

omit [Quasicategory (A : SSet.{u})] in
include h₁ hA in
/-- Over `A`, the part of a map to `S` over `A` sits in it along the retraction. -/
theorem preimage_ι_comp_retraction {W : SSet.{u}} (q : W ⟶ S) :
    (A.preimage q).ι ≫ q ≫ r = A.fromPreimage q := by
  rw [← Category.assoc, ← Subcomplex.fromPreimage_ι A q, Category.assoc,
    ι_comp_retraction A r H h₁ hA, Category.comp_id]

include h₀ h₁ hA hinv in
/-- A map from a simplicial set over `A` to a left fibration over `S` through which maps into the
base change of `G` factor uniquely up to homotopy restricts to a map over `A` through which maps
into `G` factor uniquely up to homotopy. -/
theorem isEquivalence_precomp_preimage {W P E' : SSet.{u}} {q : W ⟶ S} (hq : leftFibrations q)
    {G : Over (A : SSet.{u})} (hG : leftFibrations G.hom) {t : E' ⟶ G.left} {g' : E' ⟶ S}
    (sq : IsPullback t g' G.hom r) {p : P ⟶ (A : SSet.{u})} {η : P ⟶ W}
    (η₀ : P ⟶ (A.preimage q : SSet.{u})) (hη₀ : η₀ ≫ (A.preimage q).ι = η)
    (hp : η₀ ≫ A.fromPreimage q = p) (hη : η ≫ q = p ≫ A.ι)
    (hW : IsEquivalence (mapOver.precomp η hη g')) :
    IsEquivalence (mapOver.precomp η₀ hp G.hom) := by
  have e₁ := (preimage_ι_comp_retraction A r H h₁ hA q)
  have := leftFibrations.kanComplex_mapOver hG (q ≫ r)
  have := leftFibrations.kanComplex_mapOver hG (A.fromPreimage q)
  have h₂ : IsEquivalence (mapOver.precomp (A.preimage q).ι e₁ G.hom) := by
    apply isEquivalence_of_trivialFibration
    intro n
    suffices h : ∀ {π : (A.preimage q : SSet.{u}) ⟶ (A : SSet.{u})}
        (e : (A.preimage q).ι ≫ q ≫ r = π),
        HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
          (mapOver.precomp (A.preimage q).ι e G.hom) from h e₁
    rintro _ rfl
    exact restricts_preimage A r H h₀ h₁ hA hinv q hq hG _
      (MorphismProperty.monomorphisms.infer_property _)
  refine h₂.of_comp_left ?_
  have hp' : η ≫ q ≫ r = p := by rw [← hη₀, Category.assoc, e₁, hp]
  have h₃ : mapOver.precomp (A.preimage q).ι e₁ G.hom ≫ mapOver.precomp η₀ hp G.hom =
      mapOver.precomp η hp' G.hom := by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, mapOver.whiskerLeft_precomp_ev,
      ← comp_whiskerRight_assoc, hη₀]
  rw [h₃]
  suffices h : ∀ {p' : P ⟶ (A : SSet.{u})} (e : η ≫ q ≫ r = p'),
      IsEquivalence (mapOver.precomp η e G.hom) from h hp'
  rintro p' rfl
  have hp'' : (p ≫ A.ι) ≫ r = η ≫ q ≫ r := by rw [← hη, Category.assoc]
  suffices h : ∀ {p' : P ⟶ (A : SSet.{u})} (e : (p ≫ A.ι) ≫ r = p') (e' : η ≫ q ≫ r = p'),
      IsEquivalence (mapOver.precomp η e' G.hom) from h hp'' rfl
  rintro _ rfl e'
  have h₄ := mapOverIsoOfIsPullback_precomp sq η hη
  rw [← Iso.inv_comp_eq] at h₄
  rw [← h₄]
  exact hW.iso_comp_iso (mapOverIsoOfIsPullback sq q).symm (mapOverIsoOfIsPullback sq _)

end LeftLocalization

end InfinityCat
