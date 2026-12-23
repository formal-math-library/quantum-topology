import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionAdjoint
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Change of base of the local commas along a left fibration

Let `g : K' ⟶ K` be a left fibration and `z' : Z' ⟶ K'` the base change of `z : Z ⟶ K` along it.
Over `σ : L ⟶ K'` the arrows out of `L` in `K'` lie over those in `K` by a trivial fibration, and
so do the triples.  So the comma of `σ ≫ g` maps to that of `σ`, this map has a retraction which
is a trivial fibration, and final and pointwise final objects correspond: a pointwise right Kan
extension restricts along `g` to a pointwise right Kan extension (Lurie, *Higher topos theory*,
Lemma 4.3.2.13 and Proposition 4.1.2.15).  For sheaves this is base change of pushforward along a
left fibration of prestacks of points.

## Main definitions and results

* `InfinityCat.LocalComma.pushTriples`, a trivial fibration for a left fibration `g`.
* `InfinityCat.LocalComma.baseMap`: the map of commas.
* `InfinityCat.LocalComma.isPointwiseFinal_baseMap_iff`: it reflects and preserves finality.
* `InfinityCat.LocalComma.exists_isPointwiseFinal_comp_iff`: existence of pointwise final objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S B K : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} [Quasicategory S]

/-- Sections descend along a trivial fibration. -/
theorem descends_of_trivialFibration (hq : InnerFibration q) {r : B ⟶ K}
    (hr : trivialFibrations r) : Descends q v r := by
  obtain ⟨s, H, hsr, h₀, h₁, hH⟩ := exists_section_homotopy_over r fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)
  refine descends_of_section hq r s hsr (r ≫ s) H (fst B (Δ[1] : SSet.{u}) ≫ r ≫ s)
    (by rw [reassoc_of% hH]) ?_ h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  simp only [Category.assoc, reassoc_of% hsr]

/-- Restriction along a section of a trivial fibration is a trivial fibration. -/
theorem trivialFibrations_restriction_section (hq : IsCoCartesianFibration q) {r : B ⟶ K}
    (hr : trivialFibrations r) {s : K ⟶ B} (hsr : s ≫ r = 𝟙 K) {w : B ⟶ S} (hw : r ≫ v = w)
    (hs : s ≫ w = v) : trivialFibrations (restriction q s hs) := by
  subst hw
  have : Mono s := mono_of_mono_fac hsr
  refine trivialFibrations_restriction s hs ((descends_iff_extends hq).1 ?_)
  exact Descends.of_comp_left (descends_of_trivialFibration hq.1 hr)
    (hsr.symm ▸ descends_id hq.1 v)

end MarkedPair

open MarkedPair

namespace overObjects

variable {C C₁ C₂ C' D D₁ D₂ D' : SSet.{u}} {F : C ⟶ D} {F₁ : C₁ ⟶ D₁} {F₂ : C₂ ⟶ D₂}
  {F' : C' ⟶ D'} {d : D _⦋0⦌} {d₁ : D₁ _⦋0⦌} {d₂ : D₂ _⦋0⦌} {d' : D' _⦋0⦌}
  {a : C ⟶ C₁} {b : D ⟶ D₁} {h : F ≫ b = a ≫ F₁} {hd : b.app _ d = d₁}
  {a' : C₁ ⟶ C'} {b' : D₁ ⟶ D'} {h' : F₁ ≫ b' = a' ≫ F'} {hd' : b'.app _ d₁ = d'}

/-- Two composites of squares with equal sides are equal. -/
theorem mapSquare_comp_eq {c : C ⟶ C₂} {e : D ⟶ D₂} {k : F ≫ e = c ≫ F₂} {kd : e.app _ d = d₂}
    {c' : C₂ ⟶ C'} {e' : D₂ ⟶ D'} {k' : F₂ ≫ e' = c' ≫ F'} {kd' : e'.app _ d₂ = d'}
    (ha : a ≫ a' = c ≫ c') (hb : b ≫ b' = e ≫ e') :
    mapSquare a b h hd ≫ mapSquare a' b' h' hd' =
      mapSquare c e k kd ≫ mapSquare c' e' k' kd' := by
  have hh : F ≫ b ≫ b' = (a ≫ a') ≫ F' := by rw [reassoc_of% h, h', Category.assoc]
  have hdd : (b ≫ b').app _ d = d' := by rw [NatTrans.comp_app_apply, hd, hd']
  exact (mapSquare_comp h' hd' hh hdd rfl rfl).trans
    (mapSquare_comp k' kd' hh hdd ha.symm hb.symm).symm

/-- A composite of squares with identity sides is the identity. -/
theorem mapSquare_comp_eq_id {a' : C₁ ⟶ C} {b' : D₁ ⟶ D} {h' : F₁ ≫ b' = a' ≫ F}
    {hd' : b'.app _ d₁ = d} (ha : a ≫ a' = 𝟙 C) (hb : b ≫ b' = 𝟙 D) :
    mapSquare a b h hd ≫ mapSquare a' b' h' hd' = 𝟙 _ := by
  have hh : F ≫ 𝟙 D = 𝟙 C ≫ F := by rw [Category.comp_id, Category.id_comp]
  exact (mapSquare_comp h' hd' hh rfl ha hb).trans (mapSquare_eq_id hh rfl rfl rfl)

end overObjects

namespace LocalComma

variable {X S K K' Z Z' L L' : SSet.{u}} {g : K' ⟶ K} {z : Z ⟶ K} {z' : Z' ⟶ K'} {gZ : Z' ⟶ Z}

/-- The image of a family of arrows. -/
theorem comp_toArrows (k : L' ⟶ L) (G : L ⊗ Δ[1] ⟶ K) :
    k ≫ toArrows G = toArrows (k ▷ Δ[1] ≫ G) := by
  apply toHomotopy_injective
  rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows]

/-- Taking the image of arrows is natural. -/
theorem comp_toArrows_image (k : L' ⟶ L) (A : L ⟶ (ihom Δ[1]).obj K') :
    k ≫ toArrows (toHomotopy A ≫ g) = toArrows (toHomotopy (k ≫ A) ≫ g) := by
  rw [comp_toArrows, toHomotopy_comp, Category.assoc]

/-- A triple over `σ` as a triple over `σ ≫ g`. -/
def pushTriples (w : gZ ≫ z = z' ≫ g) (σ : L ⟶ K') :
    arrowTriples σ z' ⟶ arrowTriples (σ ≫ g) z :=
  triplesLift (σ ≫ g) z (triplePoint σ z') (toArrows (toHomotopy (tripleArrow σ z') ≫ g))
    (tripleEnd σ z' ≫ gZ)
    (by rw [comp_source, toHomotopy_toArrows, ← Category.assoc, triplePoint_comp,
      comp_source, Category.assoc])
    (by rw [comp_target, toHomotopy_toArrows, Category.assoc, w, ← Category.assoc,
      ← comp_target, tripleArrow_comp, Category.assoc])

section

variable (w : gZ ≫ z = z' ≫ g)

/-- The point of an image triple. -/
theorem pushTriples_point (σ : L ⟶ K') :
    pushTriples w σ ≫ triplePoint (σ ≫ g) z = triplePoint σ z' :=
  triplesLift_point _ _ _ _ _ _ _

/-- The arrow of an image triple. -/
theorem pushTriples_arrow (σ : L ⟶ K') :
    pushTriples w σ ≫ tripleArrow (σ ≫ g) z =
      toArrows (toHomotopy (tripleArrow σ z') ≫ g) :=
  triplesLift_arrow _ _ _ _ _ _ _

/-- The end of an image triple. -/
theorem pushTriples_end (σ : L ⟶ K') :
    pushTriples w σ ≫ tripleEnd (σ ≫ g) z = tripleEnd σ z' ≫ gZ :=
  triplesLift_end _ _ _ _ _ _ _

/-- Image triples are natural in the simplicial set over the base. -/
theorem pushTriples_naturality (k : L' ⟶ L) {σ : L ⟶ K'} {σ' : L' ⟶ K'} (hk : k ≫ σ = σ') :
    arrowTriplesMap k hk z' ≫ pushTriples w σ =
      pushTriples w σ' ≫ arrowTriplesMap k (by rw [← Category.assoc, hk]) z := by
  apply triples_ext
  · rw [Category.assoc, pushTriples_point, Category.assoc, arrowTriplesMap_point,
      arrowTriplesMap_point, ← Category.assoc, pushTriples_point]
  · rw [Category.assoc, pushTriples_arrow, Category.assoc, arrowTriplesMap_arrow,
      pushTriples_arrow, comp_toArrows, ← Category.assoc, ← toHomotopy_comp, arrowTriplesMap_arrow]
  · rw [Category.assoc, pushTriples_end, Category.assoc, arrowTriplesMap_end, pushTriples_end,
      ← Category.assoc, arrowTriplesMap_end]

/-- The arrows of image triples are the images of the arrows. -/
theorem pushTriples_toSlice (σ : L ⟶ K') :
    pushTriples w σ ≫ toSlice (σ ≫ g) z =
      toSlice σ z' ≫ pushTriples (z := 𝟙 K) (z' := 𝟙 K') (gZ := g)
        ((Category.comp_id g).trans (Category.id_comp g).symm) σ := by
  apply triples_ext
  · simp only [Category.assoc, toSlice, triplesLift_point, pushTriples_point]
  · rw [Category.assoc, toSlice, triplesLift_arrow, pushTriples_arrow, Category.assoc,
      pushTriples_arrow, comp_toArrows, ← Category.assoc, ← toHomotopy_comp, toSlice,
      triplesLift_arrow]
  · rw [Category.assoc, toSlice_end, ← Category.assoc, pushTriples_end, Category.assoc,
      Category.assoc, pushTriples_end, ← Category.assoc (toSlice σ z'), toSlice_end, w,
      Category.assoc]

/-- **Triples lift uniquely up to homotopy along a left fibration.** -/
theorem trivialFibrations_pushTriples (hg : leftFibrations g) (hz : IsPullback gZ z' z g)
    (σ : L ⟶ K') : trivialFibrations (pushTriples hz.w σ) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let H := toHomotopy (b ≫ tripleArrow (σ ≫ g) z)
  let u := toHomotopy (a ≫ tripleArrow σ z')
  have hu : u ≫ g = i ▷ Δ[1] ≫ H := by
    have h := congrArg toHomotopy (sq.w =≫ tripleArrow (σ ≫ g) z)
    rw [Category.assoc, pushTriples_arrow, Category.assoc, comp_toArrows, toHomotopy_toArrows,
      toHomotopy_comp i] at h
    rw [← h]
    simp only [u, toHomotopy_comp, Category.assoc]
  have hv : (b ≫ triplePoint (σ ≫ g) z ≫ σ) ≫ g = ι₀ ≫ H := by
    rw [← comp_source]
    exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ((Category.assoc _ _ _).trans
      (triplePoint_comp (σ ≫ g) z))).trans (Category.assoc _ _ _).symm)
  have huv : i ≫ b ≫ triplePoint (σ ≫ g) z ≫ σ = ι₀ ≫ u := by
    rw [← comp_source]
    refine (Category.assoc i b _).symm.trans ((congrArg (· ≫ _) sq.w.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (pushTriples_point hz.w σ))).trans
      (triplePoint_comp σ z')
  obtain ⟨G, hG, hGi, hG₀⟩ := hg.exists_homotopy_lift i H u _ hu hv huv
  have hend : (b ≫ tripleEnd (σ ≫ g) z) ≫ z = (ι₁ ≫ G) ≫ g := by
    rw [Category.assoc, Category.assoc, hG, ← tripleArrow_comp, ← Category.assoc, comp_target]
  let l : B ⟶ arrowTriples σ z' := triplesLift σ z' (b ≫ triplePoint (σ ≫ g) z) (toArrows G)
    (hz.lift (b ≫ tripleEnd (σ ≫ g) z) (ι₁ ≫ G) hend)
    (by rw [comp_source, toHomotopy_toArrows, hG₀, Category.assoc])
    (by rw [comp_target, toHomotopy_toArrows, hz.lift_snd])
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply triples_ext
    · rw [Category.assoc, triplesLift_point, ← Category.assoc, ← sq.w, Category.assoc,
        pushTriples_point]
    · rw [Category.assoc, triplesLift_arrow, comp_toArrows, hGi]
      exact toHomotopy_injective (toHomotopy_toArrows _)
    · rw [Category.assoc, triplesLift_end]
      refine hz.hom_ext ?_ ?_
      · rw [Category.assoc, hz.lift_fst, ← Category.assoc, ← sq.w, Category.assoc,
          pushTriples_end, Category.assoc]
      · rw [Category.assoc, hz.lift_snd, ← Category.assoc, ← ι₁_comp, Category.assoc, hGi,
          ← comp_target, Category.assoc, tripleArrow_comp, Category.assoc]
  · apply triples_ext
    · rw [Category.assoc, pushTriples_point, triplesLift_point]
    · rw [Category.assoc, pushTriples_arrow, comp_toArrows, ← Category.assoc, ← toHomotopy_comp,
        triplesLift_arrow, toHomotopy_toArrows, hG]
      exact toHomotopy_injective (toHomotopy_toArrows _)
    · rw [Category.assoc, pushTriples_end, ← Category.assoc, triplesLift_end, hz.lift_fst]

variable (q : X ⟶ S) (v : K ⟶ S) {d : (sectionsOver q (z ≫ v)) _⦋0⦌}
  {d' : (sectionsOver q (z' ≫ g ≫ v)) _⦋0⦌}
  (hd : (restriction q gZ (by rw [← Category.assoc, w, Category.assoc] :
    gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d = d')

include hd in
/-- The pullback of `d` to the triples over `σ ≫ g` restricts to that of `d'`. -/
theorem restriction_pushTriples_localValue (σ : L ⟶ K') {h} :
    (restriction q (pushTriples w σ) h).app _ (localValue q v z d (σ ≫ g)) =
      localValue q (g ≫ v) z' d' σ := by
  subst hd
  exact (restriction_app_app _ _ (r'' := tripleEnd σ z' ≫ gZ)
    (by rw [Category.assoc, ← Category.assoc gZ, w, Category.assoc]) (pushTriples_end w σ) d).trans
    (restriction_app_app _ _ (r'' := tripleEnd σ z' ≫ gZ)
    (by rw [Category.assoc, ← Category.assoc gZ, w, Category.assoc]) rfl d).symm

/-- **The change of base of the commas.** -/
def baseMap (σ : L ⟶ K') : comma q v z d (σ ≫ g) ⟶ comma q (g ≫ v) z' d' σ :=
  overObjects.mapSquare
    (restriction q (pushTriples (z := 𝟙 K) (z' := 𝟙 K') (gZ := g)
        ((Category.comp_id g).trans (Category.id_comp g).symm) σ)
      (by rw [← Category.assoc, pushTriples_end, Category.assoc]))
    (restriction q (pushTriples w σ)
      (by rw [← Category.assoc, pushTriples_end, Category.assoc, ← Category.assoc gZ, w,
        Category.assoc]))
    ((restriction_comp _ _).trans ((restriction_congr _ _ (pushTriples_toSlice w σ)).trans
      (restriction_comp _ _).symm))
    (restriction_pushTriples_localValue w q v hd σ)

variable {q v}

/-- The change of base is natural in the simplicial set over the base. -/
theorem map_baseMap (k : L' ⟶ L) {σ : L ⟶ K'} {σ' : L' ⟶ K'} (hk : k ≫ σ = σ') :
    map q v z d k (σ := σ ≫ g) (σ' := σ' ≫ g) (by rw [← Category.assoc, hk]) ≫
        baseMap w q v hd σ' =
      baseMap w q v hd σ ≫ map q (g ≫ v) z' d' k hk := by
  exact overObjects.mapSquare_comp_eq
    ((restriction_comp _ _).trans ((restriction_congr _ _
      (pushTriples_naturality _ k hk).symm).trans (restriction_comp _ _).symm))
    ((restriction_comp _ _).trans ((restriction_congr _ _
      (pushTriples_naturality _ k hk).symm).trans (restriction_comp _ _).symm))

end

variable {q : X ⟶ S} {v : K ⟶ S} {d : (sectionsOver q (z ≫ v)) _⦋0⦌}
  {d' : (sectionsOver q (z' ≫ g ≫ v)) _⦋0⦌} [Quasicategory S]

/-- **The change of base is a section of a trivial fibration.** -/
theorem exists_retraction_baseMap (hq : IsCoCartesianFibration q) (hg : leftFibrations g)
    (hz : IsPullback gZ z' z g) (hd : (restriction q gZ
      (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d = d')
    (σ : L ⟶ K') :
    ∃ φ : comma q (g ≫ v) z' d' σ ⟶ comma q v z d (σ ≫ g),
      trivialFibrations φ ∧ baseMap hz.w q v hd σ ≫ φ = 𝟙 _ := by
  let r := pushTriples (z := 𝟙 K) (z' := 𝟙 K') (gZ := g)
    ((Category.comp_id g).trans (Category.id_comp g).symm) σ
  have hr : trivialFibrations r :=
    trivialFibrations_pushTriples hg (IsPullback.of_vert_isIso ⟨by simp⟩) σ
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over r fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)
  let r' := pushTriples hz.w σ
  have hrt : r ≫ tripleEnd (σ ≫ g) (𝟙 K) = tripleEnd σ (𝟙 K') ≫ g := pushTriples_end _ _
  have hcond : tripleEnd (σ ≫ g) z ≫ z =
      (toSlice (σ ≫ g) z ≫ s ≫ tripleEnd σ (𝟙 K')) ≫ g := by
    simp only [Category.assoc, ← hrt, reassoc_of% hs, toSlice_end]
  let s' : arrowTriples (σ ≫ g) z ⟶ arrowTriples σ z' :=
    triplesLift σ z' (toSlice (σ ≫ g) z ≫ s ≫ triplePoint σ (𝟙 K'))
      (toSlice (σ ≫ g) z ≫ s ≫ tripleArrow σ (𝟙 K'))
      (hz.lift (tripleEnd (σ ≫ g) z) (toSlice (σ ≫ g) z ≫ s ≫ tripleEnd σ (𝟙 K')) hcond)
      ((Category.assoc _ _ _).trans ((congrArg (toSlice (σ ≫ g) z ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (s ≫ ·) (triplePoint_comp σ (𝟙 K'))).trans (Category.assoc _ _ _).symm))).trans
          (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (toSlice (σ ≫ g) z ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) ((tripleArrow_comp σ (𝟙 K')).trans (Category.comp_id _))))).trans
          (hz.lift_snd _ _ _).symm))
  have hs't : s' ≫ toSlice σ z' = toSlice (σ ≫ g) z ≫ s := by
    apply triples_ext
    · simp only [Category.assoc, toSlice, triplesLift_point, s']
    · simp only [Category.assoc, toSlice, triplesLift_arrow, s']
    · rw [Category.assoc, toSlice_end, ← Category.assoc s', triplesLift_end, hz.lift_snd,
        Category.assoc]
  have hs'r : s' ≫ r' = 𝟙 _ := by
    apply triples_ext
    · rw [Category.assoc, pushTriples_point, triplesLift_point, Category.id_comp,
        ← pushTriples_point (z := 𝟙 K) (z' := 𝟙 K') (gZ := g)
          ((Category.comp_id g).trans (Category.id_comp g).symm) σ, reassoc_of% hs, toSlice,
        triplesLift_point]
    · refine (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·) (pushTriples_arrow _ σ)).trans ?_)
      refine (comp_toArrows_image s' _).trans ((congrArg (fun A => toArrows (toHomotopy A ≫ g))
        ((triplesLift_arrow _ _ _ _ _ _ _).trans (Category.assoc _ _ _).symm)).trans ?_)
      refine (comp_toArrows_image _ _).symm.trans ((congrArg (_ ≫ ·)
        (pushTriples_arrow (z := 𝟙 K) (z' := 𝟙 K') (gZ := g)
          ((Category.comp_id g).trans (Category.id_comp g).symm) σ).symm).trans ?_)
      refine ((Category.assoc _ _ _).trans (congrArg (toSlice (σ ≫ g) z ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp
          _))))).trans ?_
      exact (triplesLift_arrow _ _ _ _ _ _ _).trans (Category.id_comp _).symm
    · rw [Category.assoc, pushTriples_end, ← Category.assoc, triplesLift_end, hz.lift_fst,
        Category.id_comp]
  have hsv : s ≫ tripleEnd σ (𝟙 K') ≫ g ≫ v = tripleEnd (σ ≫ g) (𝟙 K) ≫ v := by
    rw [← Category.assoc (tripleEnd σ (𝟙 K')), ← hrt, Category.assoc, reassoc_of% hs]
  have hs'v : s' ≫ tripleEnd σ z' ≫ z' ≫ g ≫ v = tripleEnd (σ ≫ g) z ≫ z ≫ v := by
    rw [← Category.assoc s', triplesLift_end, ← Category.assoc, hz.lift_snd,
      ← Category.assoc _ g v, ← hcond, Category.assoc]
  let a := restriction q s hsv
  let b := restriction q s' hs'v
  have ha : trivialFibrations a := trivialFibrations_restriction_section hq hr hs
    (by rw [← Category.assoc, hrt, Category.assoc]) hsv
  have hb : trivialFibrations b := trivialFibrations_restriction_section hq
    (trivialFibrations_pushTriples hg hz σ) hs'r
    (by rw [← Category.assoc, pushTriples_end, Category.assoc, ← Category.assoc gZ, hz.w,
      Category.assoc]) hs'v
  refine ⟨overObjects.mapSquare a b ?_ ?_, overObjects.trivialFibrations_mapSquare ha hb, ?_⟩
  · exact (restriction_comp _ _).trans
      ((restriction_congr _ _ hs't).trans (restriction_comp _ _).symm)
  · rw [← restriction_pushTriples_localValue hz.w q v hd σ
        (h := by rw [← Category.assoc, pushTriples_end, Category.assoc, ← Category.assoc gZ,
          hz.w, Category.assoc]),
      restriction_app_app _ _ (r'' := 𝟙 _) (Category.id_comp _) hs'r, restriction_id]
    rfl
  · exact overObjects.mapSquare_comp_eq_id
      (restriction_comp_eq _ _ (Category.id_comp _) hs |>.trans (restriction_id _ _))
      (restriction_comp_eq _ _ (Category.id_comp _) hs'r |>.trans (restriction_id _ _))

variable (hq : IsCoCartesianFibration q) (hg : leftFibrations g) (hz : IsPullback gZ z' z g)
  (hd : (restriction q gZ
    (by rw [← Category.assoc, hz.w, Category.assoc] : gZ ≫ z ≫ v = z' ≫ g ≫ v)).app _ d = d')

include hq hg in
/-- **Strongly final objects correspond.** -/
theorem isStronglyFinal_baseMap_iff {σ : L ⟶ K'} (x : (comma q v z d (σ ≫ g)) _⦋0⦌) :
    IsStronglyFinal ((baseMap hz.w q v hd σ).app _ x) ↔ IsStronglyFinal x := by
  obtain ⟨φ, hφ, hφb⟩ := exists_retraction_baseMap hq hg hz hd σ
  have hx : φ.app _ ((baseMap hz.w q v hd σ).app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφb _) x
  exact ⟨fun h => hx ▸ h.app_of_trivialFibration hφ,
    fun h => IsStronglyFinal.of_trivialFibration hφ (hx.symm ▸ h)⟩

include hq hg in
/-- **Pointwise final objects correspond.** -/
theorem isPointwiseFinal_baseMap_iff {σ : L ⟶ K'} (x : (comma q v z d (σ ≫ g)) _⦋0⦌) :
    IsPointwiseFinal ((baseMap hz.w q v hd σ).app _ x) ↔ IsPointwiseFinal x := by
  have key : ∀ (p : L _⦋0⦌) (σp : Δ[0] ⟶ K') (h : (SSet.yonedaEquiv.symm p) ≫ σ = σp),
      IsStronglyFinal ((map q (g ≫ v) z' d' (SSet.yonedaEquiv.symm p) h).app _ ((baseMap hz.w q v hd
        σ).app _ x)) ↔
        IsStronglyFinal ((map q v z d (SSet.yonedaEquiv.symm p) (σ' := σp ≫ g)
          (by rw [← Category.assoc, h])).app _ x) := fun p σp h => by
    rw [← isStronglyFinal_baseMap_iff hq hg hz hd, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, map_baseMap hz.w hd _ h]
  refine ⟨fun hx p σp h => ?_, fun hx p σp h => (key p σp h).2 (hx p _ _)⟩
  obtain rfl : (SSet.yonedaEquiv.symm p) ≫ σ ≫ g = σp := h
  exact (key p ((SSet.yonedaEquiv.symm p) ≫ σ) rfl).1 (hx p _ rfl)

include hq hg hz hd in
/-- **Pointwise final objects exist on one side when they exist on the other.** -/
theorem exists_isPointwiseFinal_comp_iff {σ : L ⟶ K'} :
    (∃ x : (comma q v z d (σ ≫ g)) _⦋0⦌, IsPointwiseFinal x) ↔
      ∃ y : (comma q (g ≫ v) z' d' σ) _⦋0⦌, IsPointwiseFinal y := by
  refine ⟨fun ⟨x, hx⟩ => ⟨_, (isPointwiseFinal_baseMap_iff hq hg hz hd x).2 hx⟩, fun ⟨y, hy⟩ => ?_⟩
  obtain ⟨φ, hφ, hφb⟩ := exists_retraction_baseMap hq hg hz hd σ
  have := quasicategory_comma (v := v) (z := z) (d := d) hq.1 (σ ≫ g)
  refine ⟨φ.app _ y, (isPointwiseFinal_baseMap_iff hq hg hz hd _).1 ?_⟩
  obtain ⟨t, H, -, h₀, h₁, hH⟩ := exists_section_homotopy_over φ fun n =>
    hφ _ (MorphismProperty.monomorphisms.infer_property _)
  have hleft : leftFibrations φ := fun _ _ i hi =>
    hφ i (by obtain ⟨⟩ := hi; exact MorphismProperty.monomorphisms.infer_property _)
  have := quasicategory_comma (v := g ≫ v) (z := z') (d := d') hq.1 σ
  let e : ∀ x, Edge x (t.app _ (φ.app _ x)) := fun x =>
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
      ((δ_one_component _ _).trans (by rw [h₀]; rfl))
      ((δ_zero_component _ _).trans (by rw [h₁]; rfl))
  have he : ∀ x, IsInvertibleEdge (e x) := fun x => (isInvertibleEdge_iff_edge _).2 <| by
    refine hleft.isInvertibleEdge_of_map ?_
    change (comma q v z d (σ ≫ g)).IsInvertibleEdge (φ.app _ (SSet.yonedaEquiv (lift (SSet.const x)
      (𝟙 Δ[1]) ≫ H)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, component_fst_comp]
    exact (isInvertibleEdge_iff_edge (Edge.id (φ.app _ x))).1 (isInvertibleEdge_id _)
  have hy' := hy.of_invertible hq.1 (he y)
  have hx : φ.app _ ((baseMap hz.w q v hd σ).app _ (φ.app _ y)) = φ.app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hφb _) _
  intro p σp h
  have := quasicategory_comma (v := g ≫ v) (z := z') (d := d') hq.1 σp
  have h' := hy' p σp h
  rw [← hx] at h'
  exact h'.of_edge_to (IsInvertibleEdge.map (he ((baseMap hz.w q v hd σ).app _ (φ.app _ y))) _)

end LocalComma

end InfinityCat
