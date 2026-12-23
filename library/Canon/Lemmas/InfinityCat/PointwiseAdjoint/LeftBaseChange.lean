import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftFamily
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Base change of pushforwards of arrows along left fibrations

Let `F` be a coCartesian section of `p : N ⟶ B` over `h : A ⟶ B` and `b : B' ⟶ B` a left
fibration. The triples of the pushforward of the arrows out of the pulled back section over a
point of the pullback of `N` map to those over its image by a trivial fibration, as arrows out of
a point of `B'` are the arrows out of its image. So a fibrewise initial family over a point of
`B'` gives one over its image.

## Main results

* `InfinityCat.arrowsPushforward.exists_lift_triples`: the triples lift.
* `InfinityCat.arrowsPushforward.exists_isFibrewiseInitialOver_of_leftFibration`: descent.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory MonoidalClosed Opposite Limits

noncomputable section

namespace InfinityCat

/-- The source of the image of an arrow is the image of its source. -/
theorem ihom_map_source {M N : SSet.{u}} (f : M ⟶ N) :
    (ihom Δ[1]).map f ≫ source N = source M ≫ f := by
  change _ ≫ SSet.evalAt N _ = SSet.evalAt M _ ≫ f
  rw [← endIncl_uncurry, ← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f),
    uncurry_natural_right, ← Category.assoc, endIncl_uncurry, Category.id_comp]

/-- The target of the image of an arrow is the image of its target. -/
theorem ihom_map_target {M N : SSet.{u}} (f : M ⟶ N) :
    (ihom Δ[1]).map f ≫ target N = target M ≫ f := by
  change _ ≫ SSet.evalAt N _ = SSet.evalAt M _ ≫ f
  rw [← endIncl_uncurry, ← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map f),
    uncurry_natural_right, ← Category.assoc, endIncl_uncurry, Category.id_comp]

namespace arrowsPushforward

variable {A B B' N T : SSet.{u}} (p : N ⟶ B) (h : A ⟶ B) (b : B' ⟶ B)

/-- The pairs over the pulled back family, as pairs over the family. -/
abbrev pairsMap : pullback (pullback.snd p b) (pullback.snd h b) ⟶ pullback p h :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p b) (pullback.snd _ _ ≫ pullback.fst h b) (by
    rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition, ← Category.assoc,
      pullback.condition, Category.assoc])

/-- The triples over the pulled back family, as triples over the family. -/
abbrev triplesBaseMap (φ : T ⟶ pullback p b) :
    arrowTriples φ (pullback.fst (pullback.snd p b) (pullback.snd h b)) ⟶
      arrowTriples (φ ≫ pullback.fst p b) (pullback.fst p h) :=
  triplesLift _ _ (triplePoint φ _) (tripleArrow φ _ ≫ (ihom Δ[1]).map (pullback.fst p b))
    (tripleEnd φ _ ≫ pairsMap p h b)
    ((congrArg (· ≫ _) (triplePoint_comp φ _)).trans (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (ihom_map_source _).symm)).trans (Category.assoc _ _ _).symm) |>
      (Category.assoc _ _ _).symm.trans)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ihom_map_target _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tripleArrow_comp φ _)).trans (by
        rw [Category.assoc, Category.assoc, pullback.lift_fst])))))

/-- The base map keeps the ends. -/
theorem triplesBaseMap_end (φ : T ⟶ pullback p b) :
    triplesBaseMap p h b φ ≫ tripleEnd _ _ = tripleEnd φ _ ≫ pairsMap p h b :=
  triplesLift_end _ _ _ _ _ _ _

/-- The base map is natural. -/
theorem arrowTriplesMap_triplesBaseMap {T' : SSet.{u}} (k : T' ⟶ T) (φ : T ⟶ pullback p b)
    {φ' : T' ⟶ pullback p b} (hk : k ≫ φ = φ') :
    arrowTriplesMap k hk _ ≫ triplesBaseMap p h b φ = triplesBaseMap p h b φ' ≫
      arrowTriplesMap k (hk ▸ (Category.assoc _ _ _).symm) _ := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, triplesLift_point, arrowTriplesMap_point,
      arrowTriplesMap_point, ← Category.assoc, triplesLift_point]
  · rw [Category.assoc, Category.assoc, triplesLift_arrow, ← Category.assoc, arrowTriplesMap_arrow,
      arrowTriplesMap_arrow, triplesLift_arrow]
  · rw [Category.assoc, Category.assoc, triplesLift_end, ← Category.assoc, arrowTriplesMap_end,
      arrowTriplesMap_end, triplesLift_end]

variable {p h b}

/-- **Triples lift along a left fibration, relative to any monomorphism.** -/
theorem exists_lift_triples (hb : SSet.leftFibrations b) (φ : T ⟶ pullback p b) {K₀ K : SSet.{u}}
    (i : K₀ ⟶ K) [Mono i] (x : K ⟶ arrowTriples (φ ≫ pullback.fst p b) (pullback.fst p h))
    (x₀ : K₀ ⟶ arrowTriples φ (pullback.fst (pullback.snd p b) (pullback.snd h b)))
    (hx : x₀ ≫ triplesBaseMap p h b φ = i ≫ x) :
    ∃ x' : K ⟶ arrowTriples φ (pullback.fst (pullback.snd p b) (pullback.snd h b)),
      i ≫ x' = x₀ ∧ x' ≫ triplesBaseMap p h b φ = x := by
  let pt : K ⟶ T := x ≫ triplePoint _ _
  let g : K ⟶ (ihom Δ[1]).obj N := x ≫ tripleArrow _ _
  let w : K ⟶ pullback p h := x ≫ tripleEnd _ _
  let g₀ : K₀ ⟶ (ihom Δ[1]).obj (pullback p b) := x₀ ≫ tripleArrow _ _
  have hg : endIncl 0 K ≫ uncurry g = pt ≫ φ ≫ pullback.fst p b := by
    rw [endIncl_uncurry_zero, Category.assoc, ← triplePoint_comp]
    simp only [pt, Category.assoc]
  have hg₀ : endIncl 0 K₀ ≫ uncurry g₀ = i ≫ pt ≫ φ := by
    rw [endIncl_uncurry_zero, Category.assoc, ← triplePoint_comp, ← Category.assoc, ← Category.assoc i pt]
    refine congrArg (· ≫ φ) ?_
    simp only [pt]
    rw [← Category.assoc i, ← hx, Category.assoc, triplesLift_point]
  have hg₀N : uncurry g₀ ≫ pullback.fst p b = (Δ[1] : SSet.{u}) ◁ i ≫ uncurry g := by
    rw [← uncurry_natural_left, ← uncurry_natural_right, Category.assoc, ← reassoc_of% hx,
      triplesLift_arrow]
  have hι (S : SSet.{u}) : ι₀ ≫ (β_ S Δ[1]).hom = endIncl 0 S := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, braiding_hom_fst, ι₀_snd, lift_fst]
    · simp only [Category.assoc, braiding_hom_snd, ι₀_fst, lift_snd]
  obtain ⟨L, hLb, hLi, hL₀⟩ := hb.exists_homotopy_lift i ((β_ K Δ[1]).hom ≫ uncurry g ≫ p)
    ((β_ K₀ Δ[1]).hom ≫ uncurry g₀ ≫ pullback.snd p b) (pt ≫ φ ≫ pullback.snd p b)
    (by
      rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hg₀N,
        BraidedCategory.braiding_naturality_left_assoc])
    (by
      simp only [Category.assoc]
      rw [← pullback.condition, ← Category.assoc ι₀, hι, reassoc_of% hg])
    (by rw [← Category.assoc ι₀, hι, reassoc_of% hg₀])
  let H : Δ[1] ⊗ K ⟶ pullback p b := pullback.lift (uncurry g) ((β_ Δ[1] K).hom ≫ L)
    (by rw [Category.assoc, hLb, SymmetricCategory.symmetry_assoc])
  have hH₀ : endIncl 0 K ≫ H = pt ≫ φ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [H, Category.assoc, pullback.lift_fst, hg]
    · simp only [H, Category.assoc, pullback.lift_snd]
      rw [← hι, Category.assoc, SymmetricCategory.symmetry_assoc, hL₀]
  have hHi : (Δ[1] : SSet.{u}) ◁ i ≫ H = uncurry g₀ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [H, Category.assoc, pullback.lift_fst, hg₀N]
    · simp only [H, Category.assoc, pullback.lift_snd]
      rw [BraidedCategory.braiding_naturality_right_assoc, hLi, SymmetricCategory.symmetry_assoc]
  let e : K ⟶ pullback (pullback.snd p b) (pullback.snd h b) :=
    pullback.lift (endIncl 1 K ≫ H)
      (pullback.lift (w ≫ pullback.snd p h) (endIncl 1 K ≫ H ≫ pullback.snd p b) (by
        simp only [Category.assoc]
        rw [← pullback.condition, ← pullback.condition, pullback.lift_fst_assoc,
          ← Category.assoc (endIncl 1 K), endIncl_uncurry_one, ← Category.assoc w]
        refine congrArg (· ≫ p) ?_
        simp only [g, w, Category.assoc]
        exact (congrArg (x ≫ ·) (tripleArrow_comp _ _)).symm))
      (by rw [pullback.lift_snd, Category.assoc])
  refine ⟨triplesLift _ _ pt (curry H) e (by rw [← endIncl_uncurry_zero, uncurry_curry, hH₀])
    (by rw [← endIncl_uncurry_one, uncurry_curry, pullback.lift_fst]), ?_, ?_⟩
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, ← reassoc_of% hx, triplesLift_point]
    · rw [Category.assoc, triplesLift_arrow, ← curry_natural_left, hHi, curry_uncurry]
    · rw [Category.assoc, triplesLift_end]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, endIncl_naturality_assoc, hHi, endIncl_uncurry]
        simp only [g₀, Category.assoc]
        exact congrArg (x₀ ≫ ·) (tripleArrow_comp _ _)
      · rw [Category.assoc, pullback.lift_snd]
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst]
          simp only [w, Category.assoc]
          rw [← reassoc_of% hx, triplesLift_end_assoc]
          simp only [Category.assoc, pullback.lift_snd]
        · rw [Category.assoc, pullback.lift_snd, endIncl_naturality_assoc, reassoc_of% hHi,
            ← Category.assoc, endIncl_uncurry]
          simp only [g₀, Category.assoc]
          rw [← pullback.condition]
          exact congrArg (x₀ ≫ ·) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ pullback.snd p b) ((Category.assoc _ _ _).trans
              (tripleArrow_comp φ _))).trans (Category.assoc _ _ _)))
  · refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, triplesLift_point]
    · rw [Category.assoc, triplesLift_arrow, ← Category.assoc, triplesLift_arrow,
        ← curry_natural_right,
        pullback.lift_fst, curry_uncurry]
    · rw [Category.assoc, triplesLift_end, ← Category.assoc, triplesLift_end]
      refine pullback.hom_ext ?_ ?_
      · simp only [e, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, H,
          endIncl_uncurry]
        simp only [g, Category.assoc]
        exact congrArg (x ≫ ·) (tripleArrow_comp _ _)
      · simp only [e, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
          pullback.lift_fst]
        rfl

variable (p h b) in
/-- The pulled back section. -/
abbrev pulledSection (F : A ⟶ N) (hF : F ≫ p = h) : pullback h b ⟶ pullback p b :=
  pullback.lift (pullback.fst h b ≫ F) (pullback.snd h b) (by
    rw [Category.assoc, hF, pullback.condition])

section

variable {F : A ⟶ N} (hF : F ≫ p = h)

/-- The value of a pair in `N` is the image of its value. -/
@[reassoc]
theorem pairsMap_fst :
    pairsMap p h b ≫ pullback.fst p h = pullback.fst _ _ ≫ pullback.fst p b :=
  pullback.lift_fst _ _ _

/-- The point of a pair in `A` is the image of its point. -/
@[reassoc]
theorem pairsMap_snd :
    pairsMap p h b ≫ pullback.snd p h = pullback.snd _ _ ≫ pullback.fst h b :=
  pullback.lift_snd _ _ _

/-- The values of the pulled back section are those of the section. -/
@[reassoc]
theorem pulledSection_fst :
    pulledSection p h b F hF ≫ pullback.fst p b = pullback.fst h b ≫ F :=
  pullback.lift_fst _ _ _

/-- The pulled back section is a section. -/
@[reassoc]
theorem pulledSection_snd : pulledSection p h b F hF ≫ pullback.snd p b = pullback.snd h b :=
  pullback.lift_snd _ _ _

/-- The arrows out of the pulled back section, as arrows out of the section. -/
theorem exists_arrowsBaseMap :
    ∃ ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
        arrowsFromSection p h F,
      ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
          sectionArrows.proj _ _ _ ≫ pairsMap p h b ∧
        sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b := by
  refine sectionArrows.exists_lift _ _ ?_ ?_ ?_
  · rw [← Category.assoc, sectionArrows.endIncl_zero_arrow]
    simp only [Category.assoc, Category.id_comp]
    rw [pulledSection_fst, pairsMap_snd_assoc]
  · rw [← Category.assoc, sectionArrows.endIncl_one_arrow]
    simp only [Category.assoc, Category.id_comp]
    rw [pairsMap_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, sectionArrows.arrow_comp_proj]
    simp only [Category.assoc, Category.id_comp]
    rw [pulledSection_snd_assoc, pairsMap_snd_assoc, hF, pullback.condition]

variable {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
  arrowsFromSection p h F} (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F)
    (pullback.fst p h) = sectionArrows.proj _ _ _ ≫ pairsMap p h b)
  (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
include hω hωa

omit hω in
/-- The cylinder of an image. -/
theorem arrow_comp_arrowsBaseMap {K : SSet.{u}}
    (m : K ⟶ arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)) :
    sectionArrows.arrow (m ≫ ω) = sectionArrows.arrow m ≫ pullback.fst p b := by
  conv_rhs => rw [← Category.comp_id m]
  rw [sectionArrows.arrow_comp, sectionArrows.arrow_comp, hωa, Category.assoc]

omit hω in
/-- An arrow out of the pulled back section is given by its image and its point. -/
theorem arrowsBaseMap_hom_ext {K : SSet.{u}}
    {m m' : K ⟶ arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)}
    (e : m ≫ ω = m' ≫ ω)
    (e' : m ≫ sectionArrows.proj _ _ _ = m' ≫ sectionArrows.proj _ _ _) : m = m' := by
  refine sectionArrows.hom_ext e' (pullback.hom_ext ?_ ?_)
  · rw [← arrow_comp_arrowsBaseMap hF hωa, ← arrow_comp_arrowsBaseMap hF hωa, e]
  · rw [sectionArrows.arrow_comp_proj, sectionArrows.arrow_comp_proj, reassoc_of% e']

/-- An arrow out of the section with a lift of its point lifts. -/
theorem exists_lift_arrowsBaseMap {K : SSet.{u}} (m : K ⟶ arrowsFromSection p h F)
    (x' : K ⟶ pullback (pullback.snd p b) (pullback.snd h b))
    (hm : m ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      x' ≫ pairsMap p h b) :
    ∃ m' : K ⟶ arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF),
      m' ≫ sectionArrows.proj _ _ _ = x' ∧ m' ≫ ω = m := by
  obtain ⟨m', h₁, h₂⟩ := sectionArrows.exists_lift (q := pullback.snd p b)
    (a := pullback.snd (pullback.snd p b) (pullback.snd h b) ≫ pulledSection p h b F hF)
    (b := pullback.fst (pullback.snd p b) (pullback.snd h b)) x'
    (pullback.lift (sectionArrows.arrow m) (snd _ _ ≫ x' ≫ pullback.snd _ _ ≫ pullback.snd h b) (by
      rw [sectionArrows.arrow_comp_proj, reassoc_of% hm]
      simp only [Category.assoc]
      rw [pairsMap_snd_assoc, hF, pullback.condition]))
    (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, sectionArrows.endIncl_zero_arrow, reassoc_of% hm]
        simp only [Category.assoc]
        rw [pulledSection_fst, pairsMap_snd_assoc]
      · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.id_comp]
        simp only [Category.assoc]
        rw [pulledSection_snd])
    (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, sectionArrows.endIncl_one_arrow, reassoc_of% hm]
        simp only [Category.assoc]
        rw [pairsMap_fst]
      · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.id_comp]
        simp only [Category.assoc]
        rw [pullback.condition])
    (by
      simp only [Category.assoc]
      rw [pulledSection_snd, pullback.lift_snd])
  refine ⟨m', h₁, sectionArrows.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hω, reassoc_of% h₁, hm]
  · rw [arrow_comp_arrowsBaseMap hF hωa, h₂, pullback.lift_fst]

end

/-- The triples over the pulled back family have a section over those over the family. -/
theorem exists_section_triples (hb : SSet.leftFibrations b) (φ : T ⟶ pullback p b) :
    ∃ s, s ≫ triplesBaseMap p h b φ = 𝟙 _ := by
  obtain ⟨s, -, hs⟩ := exists_lift_triples hb φ
    (⊥ : (arrowTriples (φ ≫ pullback.fst p b) (pullback.fst p h)).Subcomplex).ι (𝟙 _)
    (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨s, hs⟩

section

variable {F : A ⟶ N} {hF : F ≫ p = h}
  {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
    arrowsFromSection p h F} (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F)
      (pullback.fst p h) = sectionArrows.proj _ _ _ ≫ pairsMap p h b)
  (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
include hω

/-- Families over the pulled back family push along sections of the triples. -/
theorem pushed_proj {φ : Over (pullback p b)}
    (f : φ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF))
    {s : arrowTriples (φ.hom ≫ pullback.fst p b) (pullback.fst p h) ⟶
      arrowTriples φ.hom (pullback.fst (pullback.snd p b) (pullback.snd h b))}
    (hs : s ≫ triplesBaseMap p h b φ.hom = 𝟙 _) :
    (s ≫ endsPushforward.adjunctMap f ≫ ω) ≫
      sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) = tripleEnd _ _ := by
  rw [Category.assoc, Category.assoc, hω, reassoc_of% (endsPushforward.adjunctMap_comp f),
    ← triplesBaseMap_end, reassoc_of% hs]

include hωa

/-- A family differs from the pullback of its pushforward by a homotopy over the points. -/
theorem exists_homotopy_pushed (hb : SSet.leftFibrations b) {φ : Over (pullback p b)}
    (f f' : φ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF))
    (s : arrowTriples (φ.hom ≫ pullback.fst p b) (pullback.fst p h) ⟶
      arrowTriples φ.hom (pullback.fst (pullback.snd p b) (pullback.snd h b)))
    (hs : s ≫ triplesBaseMap p h b φ.hom = 𝟙 _)
    (hf' : endsPushforward.adjunctMap f' ≫ ω =
      triplesBaseMap p h b φ.hom ≫ s ≫ endsPushforward.adjunctMap f ≫ ω) :
    ∃ L : Over.mk (fst φ.left Δ[1] ≫ φ.hom) ⟶ arrowsPushforward (pullback.snd p b)
        (pullback.snd h b) (pulledSection p h b F hF),
      ι₀ ≫ L.left = f.left ∧ ι₁ ≫ L.left = f'.left := by
  let X := arrowTriples φ.hom (pullback.fst (pullback.snd p b) (pullback.snd h b))
  let i := (⊥ : X.Subcomplex).ι
  obtain ⟨gu, hgu, hgc⟩ := endsUnion.exists_desc i ![𝟙 X, triplesBaseMap p h b φ.hom ≫ s]
    (snd _ _ ≫ i) (fun ε => SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨D, hD, hDt⟩ := exists_lift_triples hb φ.hom (endsUnion i).ι
    (snd _ _ ≫ triplesBaseMap p h b φ.hom) gu (endsUnion.hom_ext _ (fun ε => by
      rw [reassoc_of% hgu, ← Category.assoc _ (endsUnion _).ι, endsUnion.ofEnd_ι,
        lift_snd_assoc, Category.id_comp]
      fin_cases ε
      · exact Category.id_comp _
      · exact (Category.assoc _ _ _).trans (by rw [hs, Category.comp_id]))
      (by
        rw [reassoc_of% hgc, ← Category.assoc _ (endsUnion _).ι, endsUnion.ofCylinder_ι,
          whiskerLeft_snd_assoc]))
  have hDe : ∀ ε, endIncl ε X ≫ D = ![𝟙 X, triplesBaseMap p h b φ.hom ≫ s] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, Category.assoc, hD, hgu]
  let φ₁ : Over (pullback p b) := Over.mk (fst φ.left Δ[1] ≫ φ.hom)
  let m : arrowTriples φ₁.hom (pullback.fst (pullback.snd p b) (pullback.snd h b)) ⟶ Δ[1] ⊗ X :=
    CartesianMonoidalCategory.lift (triplePoint φ₁.hom _ ≫ snd _ _)
      (arrowTriplesMap (fst _ _) rfl _)
  obtain ⟨g, hg, hgω⟩ := exists_lift_arrowsBaseMap hF hω hωa
    (m ≫ D ≫ endsPushforward.adjunctMap f ≫ ω) (tripleEnd φ₁.hom _) (by
      simp only [Category.assoc]
      rw [hω, reassoc_of% (endsPushforward.adjunctMap_comp f), ← triplesBaseMap_end,
        reassoc_of% hDt, triplesBaseMap_end]
      simp only [m, lift_snd_assoc]
      rw [← Category.assoc, arrowTriplesMap_end]
      rfl)
  refine ⟨endsPushforward.lift φ₁ g hg, ?_⟩
  suffices h : ∀ (ε : Fin 2) (ι : φ.left ⟶ φ.left ⊗ Δ[1]), ι ≫ fst _ _ = 𝟙 _ →
      ι ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm ε) →
      ∀ f₂ : φ ⟶ arrowsPushforward _ _ _, endsPushforward.adjunctMap f₂ ≫ ω =
        ![𝟙 X, triplesBaseMap p h b φ.hom ≫ s] ε ≫ endsPushforward.adjunctMap f ≫ ω →
      ι ≫ (endsPushforward.lift φ₁ g hg).left = f₂.left by
    exact ⟨h 0 ι₀ (ι₀_fst _) (ι₀_snd _) f (Category.id_comp _).symm,
      h 1 ι₁ (ι₁_fst _) (ι₁_snd _) f' (hf'.trans (Category.assoc _ _ _).symm)⟩
  intro ε ι hι₁ hι₂ f₂ hf₂
  let k : φ ⟶ φ₁ := Over.homMk ι ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ.hom) hι₁).trans (Category.id_comp _)))
  refine congrArg CommaMorphism.left (endsPushforward.hom_ext ?_ : k ≫ _ = f₂)
  rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift]
  refine arrowsBaseMap_hom_ext hF hωa ?_ ?_
  · rw [Category.assoc, hgω, hf₂, ← hDe ε]
    simp only [← Category.assoc]
    refine congrArg (fun u => ((u ≫ D) ≫ endsPushforward.adjunctMap f) ≫ ω) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, arrowTriplesMap_point,
        Category.assoc]
      exact (congrArg (_ ≫ ·) hι₂).trans (comp_const _ _)
    · rw [Category.assoc, lift_snd, lift_snd]
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, Category.id_comp]
        exact ((congrArg (· ≫ fst _ _) (arrowTriplesMap_point _ _ _)).trans
          (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) hι₁).trans (Category.comp_id _))
      · rw [Category.assoc, arrowTriplesMap_arrow, Category.id_comp]
        exact arrowTriplesMap_arrow _ _ _
      · rw [Category.assoc, arrowTriplesMap_end, Category.id_comp]
        exact arrowTriplesMap_end _ _ _
  · rw [Category.assoc, hg, arrowTriplesMap_end, endsPushforward.adjunctMap_comp]

end

/-- Fibrewise initiality over a composite with a left fibration passes along a path over a
constant one. -/
theorem isFibrewiseInitialOver_of_path {X N B : SSet.{u}} {r : X ⟶ N} {p : N ⟶ B}
    (hr : SSet.leftFibrations r) [InnerFibration p] [Quasicategory N] (n : N _⦋0⦌)
    (L : Δ[1] ⟶ X) (hL : L ≫ r = SSet.const n)
    (hz : IsFibrewiseInitialOver (r ≫ p) (𝟙 B) (L.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsFibrewiseInitialOver (r ≫ p) (𝟙 B) (L.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  let y := p.app _ n
  let c : (Δ[0] : SSet.{u}) ⟶ B := SSet.const y
  let P := pullback (r ≫ p) c
  let Q := pullback p c
  let r₀ : P ⟶ Q := pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition])
  have hr₀ : SSet.leftFibrations r₀ := by
    refine MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (g' := r₀) (f' := pullback.fst (r ≫ p) c) (f := pullback.fst p c) ?_ hr
    exact IsPullback.of_bot (v₂₁ := pullback.snd p c)
      (by simpa only [r₀, pullback.lift_snd] using IsPullback.of_hasPullback (r ≫ p) c)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback p c)
  have := hr₀.innerFibration
  have : InnerFibration (pullback.snd p c) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (IsPullback.of_hasPullback p c)
      (mem_innerFibrations _)⟩
  have hπ : InnerFibration (r₀ ≫ pullback.snd p c) :=
    ⟨innerFibrations.comp_mem _ _ hr₀.innerFibration.mem (mem_innerFibrations _)⟩
  rw [pullback.lift_snd] at hπ
  have : Quasicategory Q :=
    (quasicategory_iff_of_isTerminal (pullback.snd p c) stdSimplex.isTerminalObj₀).2 inferInstance
  have : Quasicategory P :=
    (quasicategory_iff_of_isTerminal (pullback.snd (r ≫ p) c) stdSimplex.isTerminalObj₀).2 hπ
  let e : (Δ[1] : SSet.{u}) ⟶ P := pullback.lift L (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [reassoc_of% hL, const_comp, const_comp]
    exact congrArg SSet.const (const_app_zero y _).symm)
  let e₀ := e.app _ (stdSimplex.obj₀Equiv.symm 0)
  let e₁ := e.app _ (stdSimplex.obj₀Equiv.symm 1)
  have he : ∀ i : (Δ[1] : SSet.{u}) _⦋0⦌,
      (pullback.fst (r ≫ p) c).app _ (e.app _ i) = L.app _ i := fun i => by
    rw [← NatTrans.comp_app_apply, pullback.lift_fst]
  let E : Edge e₀ e₁ := Edge.mk (SSet.yonedaEquiv e) (δ_yonedaEquiv_eq_app e 1)
    (δ_yonedaEquiv_eq_app e 0)
  have hE : r₀.app _ E.edge = Q.σ 0 (r₀.app _ e₀) := by
    let q : Q _⦋0⦌ := r₀.app _ e₀
    have h : e ≫ r₀ = SSet.const q := by
      refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hL, const_comp]
      refine congrArg SSet.const ?_
      change n = (r₀ ≫ pullback.fst p c).app _ e₀
      rw [pullback.lift_fst]
      exact (congrArg (r.app _) (he _)).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hL _) _).trans (const_app_zero _ _)) |>.symm
    change r₀.app _ (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, h]
    exact const_app_edge q (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hEi : IsInvertibleEdge E := (isInvertibleEdge_iff_edge E).2 (hr₀.isInvertibleEdge_of_map (by
    rw [hE]
    exact (isInvertibleEdge_iff_edge (Edge.id (r₀.app _ e₀))).1 (isInvertibleEdge_id _)))
  have hyn : ∀ i, (r ≫ p).app _ (L.app _ i) = y := fun i => by
    change p.app _ ((L ≫ r).app _ i) = y
    rw [hL, const_app_zero]
  have hinit : IsInitialOver (pullback.snd (r ≫ p) c) e₀ := fun m σ τ hσ hσ₀ => by
    obtain ⟨l, hl, hlπ⟩ := hz m (σ ≫ pullback.fst _ _) (τ ≫ c)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hσ])
      (by rw [NatTrans.comp_app_apply, hσ₀, he])
      (by rw [Category.comp_id, comp_const]; exact congrArg SSet.const (hyn _).symm)
    refine ⟨pullback.lift l τ hlπ, pullback.hom_ext ?_ ?_, pullback.lift_snd _ _ _⟩
    · rw [Category.assoc, pullback.lift_fst, hl]
    · rw [Category.assoc, pullback.lift_snd, hσ]
  have : Quasicategory (Δ[0] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 0
  have hinit₁ := IsInitialOver.of_invertible_edge E hEi hinit
  have : Mono c := stdSimplex.isTerminalObj₀.mono_from c
  intro m σ τ hσ hσ₁ hτ
  have hτ' : τ = SSet.const y := by
    rw [Category.comp_id] at hτ
    exact hτ.trans (congrArg SSet.const (hyn _))
  obtain ⟨l, hl, -⟩ := hinit₁ m (pullback.lift σ (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
      rw [hσ, hτ', const_comp, comp_const]
      exact congrArg SSet.const (const_app_zero y _).symm))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
      refine (mono_iff_injective ((pullback.fst (r ≫ p) c).app _)).1 inferInstance ?_
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, hσ₁, he])
  refine ⟨l ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [reassoc_of% hl, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, hτ', ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (l ≫ pullback.snd (r ≫ p) c)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)), const_comp]
    exact congrArg SSet.const (const_app_zero y _)


/-- A family whose pullback is fibrewise initial is fibrewise initial. -/
theorem isFibrewiseInitialOver_of_pulled (hb : SSet.leftFibrations b) {F : A ⟶ N} (hF : F ≫ p = h)
    {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
      arrowsFromSection p h F} (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F)
        (pullback.fst p h) = sectionArrows.proj _ _ _ ≫ pairsMap p h b)
    (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
    (n' : (pullback p b) _⦋0⦌)
    (fz : Over.mk (SSet.yonedaEquiv.symm n' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F)
    (f₁ : Over.mk (SSet.yonedaEquiv.symm n') ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF))
    (hf₁ : endsPushforward.adjunctMap f₁ ≫ ω =
      triplesBaseMap p h b (SSet.yonedaEquiv.symm n') ≫ endsPushforward.adjunctMap (T := Over.mk _) fz)
    (hinit : IsFibrewiseInitialOver ((arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).hom ≫ pullback.snd p b) (𝟙 B')
        (f₁.left.app _ (stdSimplex.obj₀Equiv.symm 0))) :
    (arrowsPushforwardProj p h F).app _ (fz.left.app _ (stdSimplex.obj₀Equiv.symm 0)) =
        b.app _ ((pullback.snd p b).app _ n') ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B)
        (fz.left.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  set r' := (arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)).hom
  let φ₀ : Over (pullback p b) := Over.mk (SSet.yonedaEquiv.symm n')
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let y' := (pullback.snd p b).app _ n'
  let z := fz.left.app _ pt
  have hz : (arrowsPushforwardProj p h F).app _ z = b.app _ y' := by
    change p.app _ ((fz.left ≫ (arrowsPushforward p h F).hom).app _ pt) = _
    rw [Over.w fz]
    change (SSet.yonedaEquiv.symm n' ≫ pullback.fst p b ≫ p).app _ pt = _
    rw [pullback.condition]
    change b.app _ ((pullback.snd p b).app _ ((SSet.yonedaEquiv.symm n').app _ pt)) = _
    rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
  have hz'' : IsFibrewiseInitialOver (r' ≫ pullback.snd p b) (𝟙 B') (f₁.left.app _ pt) := hinit
  refine ⟨hz, fun m σ τ hσ hσ₀ hτ => ?_⟩
  have hτ' : τ = SSet.const (b.app _ y') := by
    rw [Category.comp_id] at hτ
    exact hτ.trans (congrArg SSet.const hz)
  -- the boundary pulls back
  let φ : Over (pullback p b) := Over.mk (pullback.lift (σ ≫ (arrowsPushforward p h F).hom)
    (SSet.const y' : (∂Δ[m + 1] : SSet.{u}) ⟶ B') (by
      rw [Category.assoc]
      exact hσ.trans (by rw [hτ', comp_const, const_comp])))
  let fσ : Over.mk (φ.hom ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    Over.homMk σ (pullback.lift_fst _ _ _).symm
  obtain ⟨gσ, hgσ, hgσω⟩ := exists_lift_arrowsBaseMap hF hω hωa
    (triplesBaseMap p h b φ.hom ≫ endsPushforward.adjunctMap (T := Over.mk _) fσ) (tripleEnd φ.hom _)
    (by rw [Category.assoc, endsPushforward.adjunctMap_comp]; exact triplesBaseMap_end _ _ _ _)
  let fσ' : φ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) :=
    endsPushforward.lift φ gσ hgσ
  let j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) := SSet.const (boundaryVertex m 0)
  have hj : j ≫ φ.hom = φ₀.hom := by
    change j ≫ pullback.lift _ _ _ = SSet.yonedaEquiv.symm n'
    rw [SSet.yonedaEquiv_symm_zero]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% const_comp, const_comp, const_comp]
      refine congrArg SSet.const ?_
      rw [hσ₀]
      change (fz.left ≫ (arrowsPushforward p h F).hom).app _ pt = _
      rw [Over.w fz]
      change (pullback.fst p b).app _ ((SSet.yonedaEquiv.symm n').app _ pt) = _
      rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
    · rw [Category.assoc, pullback.lift_snd, comp_const, const_comp]
  have hσ'₀ : fσ'.left.app _ (boundaryVertex m 0) = f₁.left.app _ pt := by
    let k : φ₀ ⟶ φ := Over.homMk j hj
    have : k ≫ fσ' = f₁ := by
      refine endsPushforward.hom_ext (arrowsBaseMap_hom_ext hF hωa ?_ ?_)
      · rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift,
          Category.assoc, hgσω, hf₁]
        let k₂ : Over.mk (φ₀.hom ≫ pullback.fst p b) ⟶ Over.mk (φ.hom ≫ pullback.fst p b) :=
          Over.homMk j ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst p b) hj))
        have hk₂ : k₂ ≫ fσ = fz := by
          refine Over.OverMorphism.ext ?_
          change j ≫ σ = fz.left
          rw [const_comp, hσ₀, ← SSet.yonedaEquiv_symm_zero]
          refine SSet.yonedaEquiv.injective ?_
          rw [Equiv.apply_symm_apply]
          exact congrArg (fz.left.app _) (SSet.stdSimplex.ext _ _ fun _ =>
            Subsingleton.elim (α := Fin 1) _ _)
        rw [← hk₂, endsPushforward.adjunctMap_naturality, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ endsPushforward.adjunctMap (T := Over.mk _) fσ)
          (arrowTriplesMap_triplesBaseMap p h b j φ.hom hj)
      · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]
    rw [← this, Over.comp_left, NatTrans.comp_app_apply]
    exact congrArg (fσ'.left.app _) (const_app_zero _ pt).symm
  -- the pulled back boundary fills
  obtain ⟨l', hl', hl'π⟩ := hz'' m fσ'.left (SSet.const y') (by
      rw [← Category.assoc, Over.w fσ']
      exact (pullback.lift_snd _ _ _).trans (comp_const _ _).symm) hσ'₀ (by
      rw [Category.comp_id]
      refine congrArg SSet.const ?_
      change _ = (pullback.snd p b).app _ ((f₁.left ≫ r').app _ pt)
      rw [Over.w f₁]
      change _ = (pullback.snd p b).app _ ((SSet.yonedaEquiv.symm n').app _ pt)
      rw [SSet.yonedaEquiv_symm_zero, const_app_zero])
  -- and descends
  let ψ : Over (pullback p b) := Over.mk (l' ≫ r')
  let fl : ψ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) :=
    Over.homMk l' rfl
  let c : φ ⟶ ψ := Over.homMk ∂Δ[m + 1].ι (by
    change ∂Δ[m + 1].ι ≫ l' ≫ r' = φ.hom
    rw [← Category.assoc, hl']
    exact Over.w fσ')
  have hc : c ≫ fl = fσ' := Over.OverMorphism.ext hl'
  let c₂ : Over.mk (φ.hom ≫ pullback.fst p b) ⟶ Over.mk (ψ.hom ≫ pullback.fst p b) :=
    Over.homMk ∂Δ[m + 1].ι ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst p b) (Over.w c)))
  obtain ⟨s, hs⟩ := exists_section_triples (h := h) hb φ.hom
  have : Mono (arrowTriplesMap ∂Δ[m + 1].ι (Over.w c₂) (pullback.fst p h)) := ⟨fun u v e => by
    refine triples_ext ?_ ?_ ?_
    · have e₁ := congrArg (· ≫ triplePoint _ _) e
      simp only [Category.assoc] at e₁
      refine (cancel_mono ∂Δ[m + 1].ι).1 ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (u ≫ ·) (arrowTriplesMap_point ∂Δ[m + 1].ι (Over.w c₂) _).symm)).trans
        (e₁.trans ((congrArg (v ≫ ·) (arrowTriplesMap_point _ _ _)).trans
          (Category.assoc _ _ _).symm))
    · rw [← arrowTriplesMap_arrow ∂Δ[m + 1].ι (Over.w c₂) (pullback.fst p h), reassoc_of% e]
    · rw [← arrowTriplesMap_end ∂Δ[m + 1].ι (Over.w c₂) (pullback.fst p h), reassoc_of% e]⟩
  have hnat : arrowTriplesMap ∂Δ[m + 1].ι (Over.w c) _ ≫ triplesBaseMap p h b ψ.hom =
      triplesBaseMap p h b φ.hom ≫ arrowTriplesMap ∂Δ[m + 1].ι (Over.w c₂) _ :=
    arrowTriplesMap_triplesBaseMap p h b ∂Δ[m + 1].ι ψ.hom (Over.w c)
  obtain ⟨s', hs'i, hs't⟩ := exists_lift_triples hb ψ.hom
    (arrowTriplesMap ∂Δ[m + 1].ι (Over.w c₂) (pullback.fst p h)) (𝟙 _)
    (s ≫ arrowTriplesMap ∂Δ[m + 1].ι (Over.w c) _)
    (by rw [Category.assoc, hnat, reassoc_of% hs, Category.comp_id])
  let gl : Over.mk (ψ.hom ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    endsPushforward.lift (Over.mk (ψ.hom ≫ pullback.fst p b))
      (s' ≫ endsPushforward.adjunctMap fl ≫ ω) (pushed_proj hω fl hs't)
  refine ⟨gl.left, ?_, ?_⟩
  · refine congrArg CommaMorphism.left (endsPushforward.hom_ext ?_ : c₂ ≫ gl = fσ)
    rw [endsPushforward.adjunctMap_naturality, endsPushforward.adjunctMap_lift]
    have h₁ : endsPushforward.adjunctMap fσ' =
        arrowTriplesMap ∂Δ[m + 1].ι (Over.w c) _ ≫ endsPushforward.adjunctMap fl := by
      rw [← hc]
      exact endsPushforward.adjunctMap_naturality c fl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs'i).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ω) h₁.symm)))).trans ?_
    rw [endsPushforward.adjunctMap_lift, hgσω, reassoc_of% hs]
  · change gl.left ≫ (arrowsPushforward p h F).hom ≫ p = τ
    rw [← Category.assoc, Over.w gl]
    change ((l' ≫ r') ≫ pullback.fst p b) ≫ p = τ
    rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc l', hl'π, hτ',
      const_comp]

/-- A fibrewise initial family upstairs is, up to a path, the pullback of a family. -/
theorem exists_pulled_isFibrewiseInitialOver [Quasicategory B]
    (hb : SSet.leftFibrations b) (hp : IsCoCartesianFibration p) {F : A ⟶ N} (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
      arrowsFromSection p h F} (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F)
        (pullback.fst p h) = sectionArrows.proj _ _ _ ≫ pairsMap p h b)
    (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
    (z' : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌)
    (hz' : IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) (𝟙 B') z') :
    ∃ (n' : (pullback p b) _⦋0⦌)
      (fz : Over.mk (SSet.yonedaEquiv.symm n' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F)
      (f₁ : Over.mk (SSet.yonedaEquiv.symm n') ⟶
        arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)),
      endsPushforward.adjunctMap f₁ ≫ ω = triplesBaseMap p h b (SSet.yonedaEquiv.symm n') ≫
        endsPushforward.adjunctMap (T := Over.mk _) fz ∧
      (pullback.snd p b).app _ n' = (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ z' ∧
      IsFibrewiseInitialOver ((arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).hom ≫ pullback.snd p b) (𝟙 B')
          (f₁.left.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := hp.1
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  set r' := (arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)).hom
  have hp' : IsCoCartesianFibration (pullback.snd p b) :=
    hp.of_isPullback (IsPullback.of_hasPullback p b)
  have := hp'.1
  have : Quasicategory (pullback p b) := quasicategory_of_innerFibration (pullback.snd p b)
  have hr' : SSet.leftFibrations r' := leftFibrations_arrowsPushforward (pulledSection_snd hF)
    fun e => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p b) _).1 (by
        rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
        exact hFe _)
  -- the vertex
  let n' := r'.app _ z'
  let φ₀ : Over (pullback p b) := Over.mk (SSet.yonedaEquiv.symm n')
  let f₀ : φ₀ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) :=
    Over.homMk (SSet.yonedaEquiv.symm z') (SSet.yonedaEquiv_symm_comp _ _)
  obtain ⟨s₀, hs₀⟩ := exists_section_triples (h := h) hb φ₀.hom
  let fz : Over.mk (φ₀.hom ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    endsPushforward.lift (Over.mk (φ₀.hom ≫ pullback.fst p b))
      (s₀ ≫ endsPushforward.adjunctMap f₀ ≫ ω) (pushed_proj hω f₀ hs₀)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  -- its pullback is fibrewise initial
  obtain ⟨g₁, hg₁, hg₁ω⟩ := exists_lift_arrowsBaseMap hF hω hωa
    (triplesBaseMap p h b φ₀.hom ≫ endsPushforward.adjunctMap (T := Over.mk _) fz) (tripleEnd φ₀.hom _)
    (by rw [Category.assoc, endsPushforward.adjunctMap_comp]; exact triplesBaseMap_end _ _ _ _)
  let f₁ : φ₀ ⟶ arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) :=
    endsPushforward.lift φ₀ g₁ hg₁
  obtain ⟨L, hL₀, hL₁⟩ := exists_homotopy_pushed hω hωa hb f₀ f₁ s₀ hs₀ (by
    rw [endsPushforward.adjunctMap_lift, hg₁ω, endsPushforward.adjunctMap_lift])
  let path : (Δ[1] : SSet.{u}) ⟶ (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left :=
    CartesianMonoidalCategory.lift (SSet.const pt) (𝟙 Δ[1]) ≫ L.left
  have hz'' : IsFibrewiseInitialOver (r' ≫ pullback.snd p b) (𝟙 B')
      (f₁.left.app _ pt) := by
    have hend : ∀ (ε : Fin 2) (ι : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1]),
        ι.app _ pt = (pt, stdSimplex.obj₀Equiv.symm ε) →
        path.app _ (stdSimplex.obj₀Equiv.symm ε) = (ι ≫ L.left).app _ pt := fun ε ι hι => by
      change L.left.app _ _ = L.left.app _ (ι.app _ pt)
      refine congrArg (L.left.app _) (Eq.trans ?_ hι.symm)
      exact Prod.ext (const_app_zero pt (stdSimplex.obj₀Equiv.symm ε)) rfl
    have hz₀ : path.app _ (stdSimplex.obj₀Equiv.symm 0) = z' := by
      rw [hend 0 ι₀ (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)), hL₀]
      change (SSet.yonedaEquiv.symm z').app _ pt = z'
      rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
    have h₁ := isFibrewiseInitialOver_of_path hr' (p := pullback.snd p b) n' path (by
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (Over.w L)).trans ?_
      change _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm n' = _
      rw [lift_fst_assoc, SSet.yonedaEquiv_symm_zero, comp_const]) (by rw [hz₀]; exact hz')
    rw [hend 1 ι₁ (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)), hL₁] at h₁
    exact h₁
  exact ⟨n', fz, f₁, by rw [endsPushforward.adjunctMap_lift, hg₁ω]; rfl, rfl, hz''⟩

/-- **A fibrewise initial family descends along a left fibration of the base.** -/
theorem exists_isFibrewiseInitialOver_of_leftFibration [Quasicategory B]
    (hb : SSet.leftFibrations b) (hp : IsCoCartesianFibration p) {F : A ⟶ N} (hF : F ≫ p = h)
    (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (z' : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌)
    (hz' : IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) (𝟙 B') z') :
    ∃ z, (arrowsPushforwardProj p h F).app _ z = b.app _ ((arrowsPushforwardProj
        (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)).app _ z') ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z := by
  obtain ⟨ω, hω, hωa⟩ := exists_arrowsBaseMap (b := b) hF
  obtain ⟨n', fz, f₁, hf₁, hn', hz''⟩ := exists_pulled_isFibrewiseInitialOver hb hp hF hFe hω hωa
    z' hz'
  obtain ⟨hz, hzi⟩ := isFibrewiseInitialOver_of_pulled hb hF hω hωa n' fz f₁ hf₁ hz''
  exact ⟨_, hz.trans (congrArg (b.app _) hn'), hzi⟩

end arrowsPushforward

end InfinityCat
