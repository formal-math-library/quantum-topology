import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Locality in a slice

For left fibrations `V ⟶ W ⟶ C` the space of maps over `W` from `b : T ⟶ W` to `V` is the fibre
over `b` of the Kan fibration `Map_C(T, V) ⟶ Map_C(T, W)`.  So when `V` and `W` are local along a
map over `C`, the left fibration `V ⟶ W` is local along each of its lifts to `W`.

## Main results

* `InfinityCat.mapOver.fibration_postcomp`: composition with a left fibration is a Kan fibration.
* `InfinityCat.mapOver.isPullback_postcomp_fibre`: its fibres.
* `SSet.IsLocalAlong.isWeakEquivalence_precomp_lift`: locality along the lifts.
* `InfinityCat.LeftLocalization.rlp_pullback_lift_of_lifts`: the relative statement.
* `InfinityCat.LeftLocalization.Restricts.of_lifts`: the converse, along monomorphisms.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

variable {C W V T T' : SSet.{u}} {p : W ⟶ C} {q : V ⟶ C} {f : V ⟶ W}

/-- Composition with a left fibration is a left fibration on spaces of maps over the base. -/
theorem leftFibrations_postcomp (hf : leftFibrations f) (hfq : f ≫ p = q) (t : T ⟶ C) :
    leftFibrations (postcomp t f hfq) := by
  intro A B j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let i := (⊥ : T.Subcomplex).ι
  let e : ∀ Z X : SSet.{u}, (((⊥ : T.Subcomplex) : SSet.{u}) ⊗ Z ⟶ X) := fun Z X ↦
    { app := fun n ↦ ↾fun z ↦ z.1.2.elim
      naturality := fun n m g ↦ by ext z; exact z.1.2.elim }
  have he : ∀ {Z X : SSet.{u}} (a b : ((⊥ : T.Subcomplex) : SSet.{u}) ⊗ Z ⟶ X), a = b :=
    fun a b ↦ by
      ext n z
      exact z.1.2.elim
  obtain ⟨L, hL, -, hLv⟩ := hf.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    ((T ◁ bot) ≫ ev t p) (e B V) ((T ◁ top) ≫ ev t q) (he _ _) (by
      rw [Category.assoc, ← whiskerLeft_postcomp_ev t f hfq,
        ← MonoidalCategory.whiskerLeft_comp_assoc, sq.w, MonoidalCategory.whiskerLeft_comp_assoc])
    (he _ _)
  have hLq : L ≫ q = fst T B ≫ t := by
    rw [← hfq, reassoc_of% hL, ev_comp, whiskerLeft_fst_assoc]
  refine ⟨⟨⟨curry t q L hLq, hom_ext _ _ ?_, hom_ext _ _ ?_⟩⟩⟩
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_curry_ev, hLv]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_postcomp_ev,
      ← Category.assoc, whiskerLeft_curry_ev, hL]

/-- Composition with a left fibration is a Kan fibration on spaces of maps over the base. -/
theorem fibration_postcomp (hp : leftFibrations p) (hf : leftFibrations f) (hfq : f ≫ p = q)
    (t : T ⟶ C) : Fibration (postcomp t f hfq) :=
  have := hp.kanComplex_mapOver t
  (leftFibrations_postcomp hf hfq t).fibration_of_kanComplex

variable (f) in
/-- A map over `W` is a map over the base of `W`. -/
def forgetLift (hfq : f ≫ p = q) (b : T ⟶ W) {t : T ⟶ C} (hb : b ≫ p = t) :
    mapOver b f ⟶ mapOver t q :=
  curry t q (ev b f) (by rw [← hfq, ← Category.assoc, ev_comp, Category.assoc, hb])

/-- The maps over `W` from `b` are the fibre over `b` of composition with `f`. -/
theorem isPullback_postcomp_fibre (hfq : f ≫ p = q) (b : T ⟶ W) {t : T ⟶ C} (hb : b ≫ p = t) :
    IsPullback (forgetLift f hfq b hb) (SSet.stdSimplex.isTerminalObj₀.from _)
      (postcomp t f hfq)
      (curry t p (fst T Δ[0] ≫ b) (by rw [Category.assoc, hb])) := by
  have w : forgetLift f hfq b hb ≫ postcomp t f hfq =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        curry t p (fst T Δ[0] ≫ b) (by rw [Category.assoc, hb]) := by
    refine hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_postcomp_ev,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_curry_ev, forgetLift,
      ← Category.assoc, whiskerLeft_curry_ev, whiskerLeft_fst_assoc, ev_comp]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s ↦ curry b f ((T ◁ s.fst) ≫ ev t q) ?_)
    (fun s ↦ hom_ext _ _ ?_) (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun s m h₁ h₂ ↦ hom_ext _ _ ?_⟩⟩
  · refine (Category.assoc _ _ _).trans ?_
    rw [← whiskerLeft_postcomp_ev t f hfq,
      ← MonoidalCategory.whiskerLeft_comp_assoc, s.condition,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_curry_ev, whiskerLeft_fst_assoc]
  · simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, forgetLift,
      whiskerLeft_curry_ev]
  · rw [whiskerLeft_curry_ev, ← h₁]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, forgetLift,
      whiskerLeft_curry_ev]

end InfinityCat.mapOver

namespace SSet

open InfinityCat

variable {C : SSet.{u}} {T T' W V : Over C}

/-- When the target and the source of a map of left fibrations which is a left fibration are
local along `g`, it is local along every lift of `g`. -/
theorem IsLocalAlong.isWeakEquivalence_precomp_lift {g : T ⟶ T'} (hW : leftFibrations W.hom)
    (hV : leftFibrations V.hom) (f : V ⟶ W) (hf : leftFibrations f.left)
    (hgW : IsLocalAlong g W) (hgV : IsLocalAlong g V) (b : T' ⟶ W) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp g.left (rfl : g.left ≫ b.left = _) f.left) := by
  have := hW.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver T'.hom
  have := hV.kanComplex_mapOver T.hom
  have := hV.kanComplex_mapOver T'.hom
  have : KanComplex (Δ[0] : SSet.{u}) := HigherCat.kanComplex_stdSimplex_zero
  have := mapOver.fibration_postcomp hW hf (Over.w f) T.hom
  have := mapOver.fibration_postcomp hW hf (Over.w f) T'.hom
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hgW hgV
  refine Export.isWeakEquivalence_of_isPullback_cospan hgV
    (HigherCat.isWeakEquivalence_id Δ[0]) hgW
    (mapOver.postcomp_precomp g.left (Over.w g) f.left (Over.w f)) ?_
    (mapOver.isPullback_postcomp_fibre (Over.w f) b.left (Over.w b))
    (mapOver.isPullback_postcomp_fibre (Over.w f) (g.left ≫ b.left) (t := T.hom)
      (by rw [Category.assoc, Over.w b, Over.w g]))
    (mapOver.hom_ext _ _ ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · refine mapOver.hom_ext _ _ ?_
    rw [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.forgetLift,
      mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_precomp_ev,
      MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.forgetLift, mapOver.whiskerLeft_curry_ev]

end SSet

namespace InfinityCat.LeftLocalization

variable {C : SSet.{u}} {K K' W V : Over C} {g : K ⟶ K'} [Mono g.left]

/-- A map of left fibrations over the base which is a trivial fibration along every lift of a
monomorphism `g` gives maps into it as those into its target with their restrictions along `g`. -/
theorem rlp_pullback_lift_of_lifts (f : V ⟶ W) (hf : SSet.leftFibrations f.left)
    (h : ∀ b : K' ⟶ W, Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left) (Over.mk f.left)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.lift (mapOver.postcomp K'.hom f.left (Over.w f)) (restr g V)
        (mapOver.postcomp_precomp g.left (Over.w g) f.left (Over.w f)) :
        mapOver K'.hom V.hom ⟶
          pullback (restr g W) (mapOver.postcomp K.hom f.left (Over.w f))) := by
  let r := restr g W
  let pK := mapOver.postcomp K.hom f.left (Over.w f)
  let P' := mapOver.postcomp K'.hom f.left (Over.w f)
  let G : mapOver K'.hom V.hom ⟶ pullback r pK :=
    pullback.lift P' (restr g V) (mapOver.postcomp_precomp g.left (Over.w g) f.left (Over.w f))
  have hG₁ : G ≫ pullback.fst r pK = mapOver.postcomp K'.hom f.left (Over.w f) :=
    pullback.lift_fst _ _ _
  have hG₂ : G ≫ pullback.snd r pK = mapOver.precomp g.left (Over.w g) V.hom :=
    pullback.lift_snd _ _ _
  have hcomm : ∀ {Z : SSet.{u}} (c : Z ⟶ pullback r pK),
      ((g.left ▷ Z) ≫ (K'.left ◁ (c ≫ pullback.fst r pK)) ≫ mapOver.ev K'.hom W.hom) =
        ((K.left ◁ (c ≫ pullback.snd r pK)) ≫ mapOver.ev K.hom V.hom) ≫ f.left := fun {Z} c ↦ by
    rw [Category.assoc, ← mapOver.whiskerLeft_postcomp_ev K.hom f.left (Over.w f),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc c (pullback.snd r pK),
      ← pullback.condition, ← Category.assoc c,
      MonoidalCategory.whiskerLeft_comp_assoc _ (c ≫ pullback.fst r pK) r,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc]
  have hG : SSet.leftFibrations G := by
    intro A B j hj
    refine ⟨fun {top bot} sq ↦ ?_⟩
    obtain ⟨L, hL, hLv, hLu⟩ := hf.exists_lift_pushoutProduct g.left j
      (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
      ((K'.left ◁ (bot ≫ pullback.fst r pK)) ≫ mapOver.ev K'.hom W.hom)
      ((K.left ◁ (bot ≫ pullback.snd r pK)) ≫ mapOver.ev K.hom V.hom)
      ((K'.left ◁ top) ≫ mapOver.ev K'.hom V.hom)
      (hcomm bot).symm
      (by
        rw [Category.assoc, ← mapOver.whiskerLeft_postcomp_ev K'.hom f.left (Over.w f),
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← reassoc_of% sq.w, hG₁])
      (by
        rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev g.left (Over.w g) V.hom,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← reassoc_of% sq.w, hG₂])
    have hLq : L ≫ V.hom = fst K'.left B ≫ K'.hom := by
      rw [← Over.w f, reassoc_of% hL, mapOver.ev_comp, whiskerLeft_fst_assoc]
    refine ⟨⟨⟨mapOver.curry _ _ L hLq, mapOver.hom_ext _ _ ?_,
      pullback.hom_ext (mapOver.hom_ext _ _ ?_) (mapOver.hom_ext _ _ ?_)⟩⟩⟩
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hLu]
    · rw [Category.assoc, hG₁, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_postcomp_ev, ← Category.assoc, mapOver.whiskerLeft_curry_ev, hL]
    · rw [Category.assoc, hG₂, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hLv]
  show (MorphismProperty.monomorphisms SSet.{u}).rlp G
  refine hG.rlp_monomorphisms_of_fibres fun t n u hu ↦ ?_
  let c : (Δ[0] : SSet.{u}) ⟶ pullback r pK := SSet.const t
  let b₀ : K'.left ⟶ W.left := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    (K'.left ◁ (c ≫ pullback.fst r pK)) ≫ mapOver.ev K'.hom W.hom
  let v₀ : K.left ⟶ V.left := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    (K.left ◁ (c ≫ pullback.snd r pK)) ≫ mapOver.ev K.hom V.hom
  let b : K' ⟶ W := Over.homMk b₀ (by
    simp only [b₀, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp])
  have hconst : ∀ {Z : SSet.{u}} (X : SSet.{u}),
      X ◁ (SSet.const t : Z ⟶ pullback r pK) =
        fst X Z ≫ lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ (X ◁ c) := fun {Z} X ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [SSet.comp_const, SSet.comp_const, SSet.comp_const]
  have hb : ∀ {Z : SSet.{u}}, (K'.left ◁ ((SSet.const t : Z ⟶ _) ≫ pullback.fst r pK)) ≫
      mapOver.ev K'.hom W.hom = fst _ _ ≫ b₀ := fun {Z} ↦ by
    simp only [b₀, MonoidalCategory.whiskerLeft_comp, hconst, Category.assoc]
  have hv : ∀ {Z : SSet.{u}}, (K.left ◁ ((SSet.const t : Z ⟶ _) ≫ pullback.snd r pK)) ≫
      mapOver.ev K.hom V.hom = fst _ _ ≫ v₀ := fun {Z} ↦ by
    simp only [v₀, MonoidalCategory.whiskerLeft_comp, hconst, Category.assoc]
  have hvb : v₀ ≫ f.left = g.left ≫ b₀ := by
    have e := hcomm (SSet.const t : (Δ[0] : SSet.{u}) ⟶ pullback r pK)
    rw [hb, hv, whiskerRight_fst_assoc] at e
    simpa using (congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·) e).symm
  have hn : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (restr (Over.homMk g.left rfl : Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left)
        (Over.mk f.left)) :=
    h b _ (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension hn
    ((K'.left ◁ u) ≫ mapOver.ev K'.hom V.hom) (fst _ _ ≫ v₀)
    (show _ ≫ f.left = fst _ _ ≫ b₀ by
      rw [Category.assoc, ← mapOver.whiskerLeft_postcomp_ev K'.hom f.left (Over.w f),
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hG₁, ← Category.assoc u, hu, hb])
    (show _ ≫ f.left = fst K.left _ ≫ g.left ≫ b₀ by rw [Category.assoc, hvb]; rfl)
    (by
      change (g.left ▷ _) ≫ _ = (K.left ◁ _) ≫ _
      rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev g.left (Over.w g) V.hom,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hG₂, ← Category.assoc u, hu, hv]
      exact (whiskerLeft_fst_assoc _ _ _).symm)
  have hw' : w ≫ f.left = fst _ _ ≫ b₀ := hw
  have hwV : w ≫ V.hom = fst _ _ ≫ K'.hom := by
    rw [← Over.w f, reassoc_of% hw']
    exact congrArg (fst _ _ ≫ ·) (Over.w b)
  refine ⟨mapOver.curry _ _ w hwV, mapOver.hom_ext _ _ ?_,
    pullback.hom_ext (mapOver.hom_ext _ _ ?_) (mapOver.hom_ext _ _ ?_)⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
    exact hwu
  · rw [Category.assoc, hG₁, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_postcomp_ev, ← Category.assoc, mapOver.whiskerLeft_curry_ev, hb]
    exact hw'
  · rw [Category.assoc, hG₂, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hv]
    exact hwv

/-- When restriction along a monomorphism `g` is a trivial fibration on maps into `W`, it is one on
maps into a left fibration `V` over `W` as soon as it is one along every lift of `g` to `W`. -/
theorem Restricts.of_lifts (f : V ⟶ W) (hf : SSet.leftFibrations f.left) (hg : Restricts g W)
    (h : ∀ b : K' ⟶ W, Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left) (Over.mk f.left)) :
    Restricts g V := by
  let r := restr g W
  let pK := mapOver.postcomp K.hom f.left (Over.w f)
  let G : mapOver K'.hom V.hom ⟶ pullback r pK :=
    pullback.lift (mapOver.postcomp K'.hom f.left (Over.w f)) (restr g V)
      (mapOver.postcomp_precomp g.left (Over.w g) f.left (Over.w f))
  have hG₂ : G ≫ pullback.snd r pK = mapOver.precomp g.left (Over.w g) V.hom :=
    pullback.lift_snd _ _ _
  have hfib : (MorphismProperty.monomorphisms SSet.{u}).rlp G :=
    rlp_pullback_lift_of_lifts f hf h
  have h₂ : (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.snd r pK) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback r pK) hg
  intro A B a ha
  have := hfib a ha
  have := h₂ a ha
  change HasLiftingProperty a (mapOver.precomp g.left (Over.w g) V.hom)
  rw [← hG₂]
  infer_instance

end InfinityCat.LeftLocalization
