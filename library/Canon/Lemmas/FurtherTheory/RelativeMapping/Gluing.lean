import Canon.Lemmas.FurtherTheory.RelativeMapping.Fibres
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres

/-!
# Gluing of relative families

For a map `f : X ⟶ S` of left fibrations over a quasicategory, the families over `S` out of a
pushout along a monomorphism form, on each fibre, a homotopy pullback of the families out of the
pieces. So those out of two contractible pieces glued along `A₀` are the self-intersection of the
constant families over `A₀`, and when `A₀` is two points they are the loops over `S`.

## Main results

* `FurtherTheory.RelativeMapping.isEquivalenceOver_constFamily`: contractible spaces.
* `FurtherTheory.RelativeMapping.exists_equivalence_glued`: two contractible pieces.
* `FurtherTheory.RelativeMapping.exists_equivalence_loops`: two arcs with common ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat InfinityCat

noncomputable section

namespace FurtherTheory.RelativeMapping

variable {B : SSet.{u}}

/-- Restriction of powers is natural in the object. -/
theorem map_precomp {K K' : SSet.{u}} (g : K ⟶ K') {X S : Over B} (f : X ⟶ S) :
    fibrewisePower.map K' f ≫ fibrewisePower.precomp g S =
      fibrewisePower.precomp g X ≫ fibrewisePower.map K f := by
  apply fibrewisePower.hom_ext
  simp only [fibrewisePower.map, fibrewisePower.precomp, Over.comp_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, fibrewisePower.lift_ev,
    fibrewisePower.lift_ev_assoc]
  rw [whisker_exchange_assoc, fibrewisePower.lift_ev]

/-- Restrictions of constant families are constant. -/
theorem const_precomp {K K' : SSet.{u}} (g : K ⟶ K') (S : Over B) :
    fibrewisePower.const K' S ≫ fibrewisePower.precomp g S = fibrewisePower.const K S := by
  apply fibrewisePower.hom_ext
  simp only [fibrewisePower.const, fibrewisePower.precomp, Over.comp_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, fibrewisePower.lift_ev]
  rw [whisker_exchange_assoc, fibrewisePower.lift_ev, whiskerRight_snd]

/-- Constant families are natural in the object. -/
theorem const_map (K : SSet.{u}) {X S : Over B} (f : X ⟶ S) :
    fibrewisePower.const K X ≫ fibrewisePower.map K f = f ≫ fibrewisePower.const K S := by
  apply fibrewisePower.hom_ext
  simp only [fibrewisePower.const, fibrewisePower.map, Over.comp_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, fibrewisePower.lift_ev,
    fibrewisePower.lift_ev_assoc, whiskerLeft_snd]

variable {X S : Over B} (f : X ⟶ S)

/-- The families over `S` parametrised by `K`. -/
abbrev families (K : SSet.{u}) : Over B :=
  pathFibreProduct (fibrewisePower.map K f) (fibrewisePower.const K S)

/-- Their map to `S`. -/
abbrev familiesProj (K : SSet.{u}) : families f K ⟶ S := pathFibreProduct.snd _ _

/-- Restriction of families. -/
def restrict {K K' : SSet.{u}} (g : K ⟶ K') : families f K' ⟶ families f K :=
  pathFibreProduct.mapTerms (fibrewisePower.precomp g X) (𝟙 S) (fibrewisePower.precomp g S)
    (map_precomp g f) ((const_precomp g S).trans (Category.id_comp _).symm)

/-- Restriction is over `S`. -/
@[reassoc]
theorem restrict_proj {K K' : SSet.{u}} (g : K ⟶ K') :
    restrict f g ≫ familiesProj f K = familiesProj f K' :=
  (pathFibreProduct.mapTerms_snd _ _ _ _ _).trans (Category.comp_id _)

/-- Restriction is functorial. -/
theorem restrict_comp {K K' K'' : SSet.{u}} (g : K ⟶ K') (g' : K' ⟶ K'') :
    restrict f (g ≫ g') = restrict f g' ≫ restrict f g := by
  have h : ∀ Y : Over B, fibrewisePower.precomp (g ≫ g') Y =
      fibrewisePower.precomp g' Y ≫ fibrewisePower.precomp g Y := fun Y => by
    apply fibrewisePower.hom_ext
    simp only [fibrewisePower.precomp, Over.comp_left, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, fibrewisePower.lift_ev]
    rw [whisker_exchange_assoc, fibrewisePower.lift_ev, comp_whiskerRight, Category.assoc]
  refine Eq.trans ?_ (pathFibreProduct.mapTerms_comp _ _ _ (map_precomp g' f)
    ((const_precomp g' S).trans (Category.id_comp _).symm) _ _ _ (map_precomp g f)
    ((const_precomp g S).trans (Category.id_comp _).symm))
  simp only [restrict, h, Category.comp_id]

/-- The constant families. -/
def constFamily (K : SSet.{u}) : X ⟶ families f K :=
  pathFibreProduct.lift (fibrewisePower.const K X) f (const_map K f)

/-- Constant families are over `S`. -/
@[reassoc]
theorem constFamily_proj (K : SSet.{u}) : constFamily f K ≫ familiesProj f K = f :=
  Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ (const_map K f)).2.1

/-- Constant families restrict to constant families. -/
theorem constFamily_restrict {K K' : SSet.{u}} (g : K ⟶ K') :
    constFamily f K' ≫ restrict f g = constFamily f K := by
  obtain ⟨a₁, a₂, a₃⟩ := pathFibreProduct.lift_projections _ _ (const_map K' f)
  obtain ⟨b₁, b₂, b₃⟩ := pathFibreProduct.lift_projections _ _ (const_map K f)
  refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
  · rw [constFamily, constFamily, b₁, ← Over.comp_left, Category.assoc, restrict,
      pathFibreProduct.mapTerms_fst, Over.comp_left, Over.comp_left, reassoc_of% a₁,
      ← Over.comp_left, const_precomp]
  · rw [constFamily, constFamily, b₂, ← Over.comp_left, Category.assoc, restrict,
      pathFibreProduct.mapTerms_snd, Category.comp_id, Over.comp_left, a₂]
  · rw [constFamily, constFamily, b₃, Over.comp_left, comp_whiskerRight, Category.assoc, restrict,
      pathFibreProduct.mapTerms_homotopy, reassoc_of% a₃]
    simp only [← Category.assoc, ← Over.comp_left, const_precomp, map_precomp]

/-- The families are a left fibration when the two terms are. -/
theorem leftFibrations_families (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    (K : SSet.{u}) : leftFibrations (families f K).hom :=
  pathFibreProduct.leftFibrations_hom _ _ (fibrewisePower.leftFibrations_hom hX K) hS
    (fibrewisePower.leftFibrations_hom hS K)

/-- The identity on fibres. -/
theorem fibreMapAt_id (Y : Over B) (s : B _⦋0⦌) : fibreMapAt (𝟙 Y) s = 𝟙 (fibreAt Y s) :=
  pullback.hom_ext (by simp [pullbackFibreMap_fst]) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Restriction of powers on fibres. -/
theorem fibrePowerIso_precomp {K K' : SSet.{u}} (g : K ⟶ K') (Y : Over B) (s : B _⦋0⦌) :
    fibreMapAt (fibrewisePower.precomp g Y) s ≫ (fibrePowerIso K Y s).hom =
      (fibrePowerIso K' Y s).hom ≫ (MonoidalClosed.pre g).app (fibreAt Y s) := by
  refine (isPullback_ihom_fibre K Y s).hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, fibrePowerIso_fst, Category.assoc, ← (MonoidalClosed.pre g).naturality,
    reassoc_of% (fibrePowerIso_fst K' Y s), pullbackFibreMap_fst_assoc, fibrewisePower.precomp,
    fibrewisePower.lift]
  congr 1
  refine ((fibrewisePower.isPullback K Y).lift_fst _ _ _).trans ?_
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
    fibrewisePower.ev]

/-- **Invariance**: restriction along a weak homotopy equivalence is one on fibres. -/
theorem isWeakEquivalence_restrict (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    {K K' : SSet.{u}} {g : K ⟶ K'} (hg : HigherCat.IsWeakEquivalence g) (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMapAt (restrict f g) s) := by
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hS s
  have kp : ∀ (L : SSet.{u}) {Y : Over B}, leftFibrations Y.hom →
      SSet.KanComplex (fibreAt (fibrewisePower L Y) s) := fun L _ hY =>
    kanComplex_fibre_of_leftFibration (fibrewisePower.leftFibrations_hom hY L) s
  have := kp K hX
  have := kp K' hX
  have := kp K hS
  have := kp K' hS
  have hp : ∀ Y : Over B, SSet.KanComplex (fibreAt Y s) →
      HigherCat.IsWeakEquivalence (fibreMapAt (fibrewisePower.precomp g Y) s) := fun Y _ =>
    IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso (fibrePowerIso K Y s).hom)
      (by rw [fibrePowerIso_precomp]
          exact (HigherCat.isWeakEquivalence_of_isIso _).comp (hg.pre_app _))
  refine IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback _ _ s)) ?_
  rw [restrict, pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst ..)
    (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..) (map_precomp g f)
    ((const_precomp g S).trans (Category.id_comp _).symm) s]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (hp X inferInstance)
    ((congrArg HigherCat.IsWeakEquivalence (fibreMapAt_id S s)).mpr (isWeakEquivalence_id _))
    (hp S inferInstance) _ _)

/-- Maps out of a pushout form a pullback. -/
theorem isPullback_pre_app {A₀ A₁ A₂ P : SSet.{u}} {i : A₀ ⟶ A₁} {j : A₀ ⟶ A₂} {p : A₁ ⟶ P}
    {q : A₂ ⟶ P} (sq : IsPushout i j p q) (W : SSet.{u}) :
    IsPullback ((MonoidalClosed.pre p).app W) ((MonoidalClosed.pre q).app W)
      ((MonoidalClosed.pre i).app W) ((MonoidalClosed.pre j).app W) := by
  let sw : ∀ {K T : SSet.{u}}, (T ⟶ (ihom K).obj W) → (K ⟶ (ihom T).obj W) := fun a =>
    curry ((β_ _ _).hom ≫ uncurry a)
  have sw_sw : ∀ {K T : SSet.{u}} (a : T ⟶ (ihom K).obj W), sw (sw a) = a := fun a => by
    simp only [sw, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have sw_pre : ∀ {K K' T : SSet.{u}} (g : K ⟶ K') (a : T ⟶ (ihom K').obj W),
      sw (a ≫ (MonoidalClosed.pre g).app W) = g ≫ sw a := fun g a => by
    simp only [sw]
    rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
      ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]
  have w : (MonoidalClosed.pre p).app W ≫ (MonoidalClosed.pre i).app W =
      (MonoidalClosed.pre q).app W ≫ (MonoidalClosed.pre j).app W := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, sq.w]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk _
    (fun c => sw (sq.desc (sw c.fst) (sw c.snd)
      (by rw [← sw_pre, ← sw_pre, c.condition])))
    (fun c => ?_) (fun c => ?_) (fun c m hm₁ hm₂ => ?_))
  · rw [← sw_sw (_ ≫ _), sw_pre, sw_sw, sq.inl_desc, sw_sw]
  · rw [← sw_sw (_ ≫ _), sw_pre, sw_sw, sq.inr_desc, sw_sw]
  · rw [← sw_sw m]
    congr 1
    apply sq.hom_ext
    · rw [sq.inl_desc, ← sw_pre, hm₁]
    · rw [sq.inr_desc, ← sw_pre, hm₂]

variable {A₀ A₁ A₂ P : SSet.{u}} {i : A₀ ⟶ A₁} {j : A₀ ⟶ A₂} {p : A₁ ⟶ P} {q : A₂ ⟶ P}

/-- The restrictions of a pushout commute. -/
theorem restrict_square (sq : IsPushout i j p q) :
    restrict f p ≫ restrict f i = restrict f q ≫ restrict f j := by
  rw [← restrict_comp, ← restrict_comp, sq.w]

/-- **Gluing on fibres**: a pushout along a monomorphism goes to a homotopy pullback. -/
theorem isHomotopyPullback_restrict (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    [Mono i] (sq : IsPushout i j p q) (s : B _⦋0⦌) :
    IsHomotopyPullback (fibreMapAt (restrict f p) s) (fibreMapAt (restrict f q) s)
      (fibreMapAt (restrict f i) s) (fibreMapAt (restrict f j) s) := by
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hS s
  have hid : IsHomotopyPullback (𝟙 (fibreAt S s)) (𝟙 _) (𝟙 _) (𝟙 _) :=
    .of_isWeakEquivalence_lift rfl (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (IsPullback.of_horiz_isIso ⟨rfl⟩))
  have hpre : ∀ W : SSet.{u}, SSet.KanComplex W →
      IsHomotopyPullback ((MonoidalClosed.pre p).app W) ((MonoidalClosed.pre q).app W)
        ((MonoidalClosed.pre i).app W) ((MonoidalClosed.pre j).app W) := fun W _ =>
    have := HigherCat.fibration_pre_app i W
    .of_isWeakEquivalence_lift (isPullback_pre_app sq W).w
      (isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_pre_app sq W))
  have nat : ∀ {K K' : SSet.{u}} (g : K ⟶ K'),
      (ihom K').map (fibreMapAt f s) ≫ (MonoidalClosed.pre g).app _ =
        (MonoidalClosed.pre g).app _ ≫ (ihom K).map (fibreMapAt f s) :=
    fun g => (MonoidalClosed.pre g).naturality _
  have cst : ∀ {K K' : SSet.{u}} (g : K ⟶ K'),
      curry (CartesianMonoidalCategory.snd K' (fibreAt S s)) ≫ (MonoidalClosed.pre g).app _ =
        𝟙 _ ≫ curry (CartesianMonoidalCategory.snd K (fibreAt S s)) := fun g => by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
      whiskerRight_snd, Category.id_comp, uncurry_curry]
  have hM := IsHomotopyPullback.hoPullback_map (hpre _ inferInstance) hid (hpre _ inferInstance)
    (nat p) (nat q) (nat i) (nat j) (cst p) (cst q) (cst i) (cst j)
  let Φ : ∀ K : SSet.{u}, fibreAt (families f K) s ⟶
      hoPullback ((ihom K).map (fibreMapAt f s))
        (curry (CartesianMonoidalCategory.snd K (fibreAt S s))) := fun K =>
    pathFibreProduct.toFibreHoPullback _ _ s ≫
      hoPullback.map (fibrePowerIso K X s).hom (𝟙 _) (fibrePowerIso K S s).hom
        (fibrePowerIso_map K f s) ((fibrePowerIso_const K S s).trans (Category.id_comp _).symm)
  have hΦ : ∀ K, HigherCat.IsWeakEquivalence (Φ K) := fun K =>
    (HigherCat.isWeakEquivalence_of_isIso _).comp (@HigherCat.isWeakEquivalence_of_isIso _ _ _
      (hoPullback.isIso_map _ _ _ _ _))
  have natΦ : ∀ {K K' : SSet.{u}} (g : K ⟶ K'), fibreMapAt (restrict f g) s ≫ Φ K = Φ K' ≫
      hoPullback.map ((MonoidalClosed.pre g).app _) (𝟙 _) ((MonoidalClosed.pre g).app _)
        (nat g) (cst g) := by
    intro K K' g
    simp only [Φ, restrict]
    rw [reassoc_of% (pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst ..)
      (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..) (map_precomp g f)
      ((const_precomp g S).trans (Category.id_comp _).symm) s), Category.assoc]
    congr 1
    refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_comp ..).symm)
    congr 1
    · exact fibrePowerIso_precomp g X s
    · exact congrArg (· ≫ 𝟙 _) (fibreMapAt_id S s)
    · exact fibrePowerIso_precomp g S s
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (hΦ P) (hΦ A₁) (hΦ A₂) (hΦ A₀)
    (natΦ p) (natΦ q) (natΦ i) (natΦ j)
    (pathFibreProduct.fibreMap_comm (restrict_square f sq) s) hM.w).2 hM

/-- A map of fibre products by paths with weak equivalences as terms is one on fibres. -/
theorem isWeakEquivalence_mapTerms {X₁ U₁ V₁ X₂ U₂ V₂ : Over B} {f₁ : X₁ ⟶ V₁} {g₁ : U₁ ⟶ V₁}
    {f₂ : X₂ ⟶ V₂} {g₂ : U₂ ⟶ V₂} (hX₁ : leftFibrations X₁.hom) (hU₁ : leftFibrations U₁.hom)
    (hV₁ : leftFibrations V₁.hom) (hX₂ : leftFibrations X₂.hom) (hU₂ : leftFibrations U₂.hom)
    (hV₂ : leftFibrations V₂.hom) (a : X₁ ⟶ X₂) (b : U₁ ⟶ U₂) (c : V₁ ⟶ V₂)
    (ha : f₁ ≫ c = a ≫ f₂) (hb : g₁ ≫ c = b ≫ g₂) (s : B _⦋0⦌)
    (wa : HigherCat.IsWeakEquivalence (fibreMapAt a s))
    (wb : HigherCat.IsWeakEquivalence (fibreMapAt b s))
    (wc : HigherCat.IsWeakEquivalence (fibreMapAt c s)) :
    HigherCat.IsWeakEquivalence (fibreMapAt (pathFibreProduct.mapTerms a b c ha hb) s) := by
  have := kanComplex_fibre_of_leftFibration hX₁ s
  have := kanComplex_fibre_of_leftFibration hU₁ s
  have := kanComplex_fibre_of_leftFibration hV₁ s
  have := kanComplex_fibre_of_leftFibration hX₂ s
  have := kanComplex_fibre_of_leftFibration hU₂ s
  have := kanComplex_fibre_of_leftFibration hV₂ s
  refine IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback _ _ s)) ?_
  rw [pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst ..)
    (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..) ha hb s]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence wa wb wc _ _)

/-- **Contractible spaces**: the constant families are a weak equivalence on fibres. -/
theorem isWeakEquivalence_constFamily (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    {K : SSet.{u}} (hK : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from K))
    (s : B _⦋0⦌) : HigherCat.IsWeakEquivalence (fibreMapAt (constFamily f K) s) := by
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hS s
  have := kanComplex_fibre_of_leftFibration (fibrewisePower.leftFibrations_hom hX K) s
  have := kanComplex_fibre_of_leftFibration (fibrewisePower.leftFibrations_hom hS K) s
  have hc : ∀ Y : Over B, SSet.KanComplex (fibreAt Y s) →
      HigherCat.IsWeakEquivalence (fibreMapAt (fibrewisePower.const K Y) s) := fun Y _ => by
    refine IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso (fibrePowerIso K Y s).hom) ?_
    rw [fibrePowerIso_const]
    have hpt : IsIso (curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (fibreAt Y s))) := by
      let sec : ∀ W : SSet.{u}, W ⟶ (Δ[0] : SSet.{u}) ⊗ W := fun W =>
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
      have hsec : ∀ W : SSet.{u}, CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) W ≫ sec W = 𝟙 _ :=
        fun W => CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp [sec])
      refine ⟨sec _ ≫ uncurry (𝟙 _), ?_, uncurry_injective ?_⟩
      · have e : curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (fibreAt Y s)) ≫ sec _ =
            sec _ ≫ Δ[0] ◁ curry (CartesianMonoidalCategory.snd _ _) :=
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp [sec])
        rw [reassoc_of% e, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
        exact CartesianMonoidalCategory.lift_snd _ _
      · rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, ← Category.assoc, hsec,
          Category.id_comp]
    have e : curry (CartesianMonoidalCategory.snd K (fibreAt Y s)) =
        curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) (fibreAt Y s)) ≫
          (MonoidalClosed.pre (stdSimplex.isTerminalObj₀.from K)).app _ := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
        uncurry_curry, whiskerRight_snd]
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp (hK.pre_app _)
  refine (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _
    (fibrewisePower.leftFibrations_hom hX K) hS (fibrewisePower.leftFibrations_hom hS K)
    _ _ (const_map K f) s).2 ?_
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id (fibreAt X s))
    (hc X inferInstance) (isWeakEquivalence_id (fibreAt S s)) (hc S inferInstance)
    (a := 𝟙 (fibreAt X s)) (b := fibreMapAt f s) (f := fibreMapAt f s) (g := 𝟙 _)
    ((Category.id_comp _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (pathFibreProduct.fibreMap_comm (const_map K f).symm s)
    rfl ((Category.id_comp _).trans (Category.comp_id _).symm)
    (pathFibreProduct.fibreMap_comm (const_map K f) s)).1 ?_
  refine IsHomotopyPullback.of_isWeakEquivalence_lift
    ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_fst_of_isIso (fibreMapAt f s) (𝟙 (fibreAt S s))) ?_
  rw [hoPullback.lift_fst]
  exact isWeakEquivalence_id _

variable [SSet.Quasicategory B]

/-- **Contractible spaces**: the constant families are an equivalence over the base. -/
theorem isEquivalenceOver_constFamily (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    {K : SSet.{u}} (hK : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from K)) :
    IsEquivalenceOver X.hom (families f K).hom (constFamily f K).left :=
  isEquivalenceOver_of_isWeakEquivalence_fibres hX (leftFibrations_families f hX hS K) _
    (isWeakEquivalence_constFamily f hX hS hK)

omit [SSet.Quasicategory B] in
/-- The comparison of the families out of a glued space with the fibre product, followed by a map
of the families on the common part. -/
theorem exists_glue (hX : leftFibrations X.hom) (hS : leftFibrations S.hom) [Mono i]
    (sq : IsPushout i j p q) {V : Over B} (hV : leftFibrations V.hom) (c : families f A₀ ⟶ V)
    (hc : ∀ s, HigherCat.IsWeakEquivalence (fibreMapAt c s)) :
    ∃ α : families f P ⟶ pathFibreProduct (restrict f i ≫ c) (restrict f j ≫ c),
      α ≫ pathFibreProduct.fst _ _ = restrict f p ∧
        ∀ s, HigherCat.IsWeakEquivalence (fibreMapAt α s) := by
  let L := pathFibreProduct.lift (restrict f p) (restrict f q) (restrict_square f sq)
  let T := pathFibreProduct.mapTerms (f := restrict f i) (g := restrict f j)
    (f' := restrict f i ≫ c) (g' := restrict f j ≫ c) (𝟙 _) (𝟙 _) c (Category.id_comp _).symm
    (Category.id_comp _).symm
  have h := leftFibrations_families f hX hS
  refine ⟨L ≫ T, ?_, fun s => ?_⟩
  · rw [Category.assoc, pathFibreProduct.mapTerms_fst, Category.comp_id]
    exact Over.OverMorphism.ext
      (pathFibreProduct.lift_projections _ _ (restrict_square f sq)).1
  · have hid : ∀ Y : Over B, HigherCat.IsWeakEquivalence (fibreMapAt (𝟙 Y) s) := fun Y => by
      rw [fibreMapAt_id]
      exact isWeakEquivalence_id _
    rw [show fibreMapAt (L ≫ T) s = _ from pathFibreProduct.fibreMap_comp L T s]
    exact ((pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (h A₁) (h A₂) (h A₀) _ _
      (restrict_square f sq) s).2 (isHomotopyPullback_restrict f hX hS sq s)).comp
      (isWeakEquivalence_mapTerms (h A₁) (h A₂) (h A₀) (h A₁) (h A₂) hV _ _ _ _ _ s
        (hid _) (hid _) (hc s))

/-- **Two contractible pieces**: the families out of them glued along `A₀` and the
self-intersection of the constant families over `A₀` are equivalent, by maps over `S` to one
object over `S`. -/
theorem exists_equivalence_glued (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    [Mono i] (sq : IsPushout i j p q)
    (h₁ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₁))
    (h₂ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₂)) :
    ∃ (G : Over B) (_ : leftFibrations G.hom) (g : G ⟶ S) (a : families f P ⟶ G)
      (b : pathFibreProduct (constFamily f A₀) (constFamily f A₀) ⟶ G),
      a ≫ g = familiesProj f P ∧ b ≫ g = pathFibreProduct.fst _ _ ≫ f ∧
        IsEquivalenceOver (families f P).hom G.hom a.left ∧
        IsEquivalenceOver (pathFibreProduct (constFamily f A₀) (constFamily f A₀)).hom G.hom
          b.left := by
  have h := leftFibrations_families f hX hS
  have hid : ∀ (Y : Over B) s, HigherCat.IsWeakEquivalence (fibreMapAt (𝟙 Y) s) := fun Y s => by
    rw [fibreMapAt_id]
    exact isWeakEquivalence_id _
  obtain ⟨α, hα, hα'⟩ := exists_glue f hX hS sq (h A₀) (𝟙 _) (hid _)
  let β := pathFibreProduct.mapTerms (f := constFamily f A₀) (g := constFamily f A₀)
    (f' := restrict f i ≫ 𝟙 _) (g' := restrict f j ≫ 𝟙 _) (constFamily f A₁) (constFamily f A₂)
    (𝟙 _) (by rw [Category.comp_id, Category.comp_id, constFamily_restrict])
    (by rw [Category.comp_id, Category.comp_id, constFamily_restrict])
  have hG := pathFibreProduct.leftFibrations_hom (restrict f i ≫ 𝟙 _) (restrict f j ≫ 𝟙 _)
    (h A₁) (h A₂) (h A₀)
  refine ⟨_, hG, pathFibreProduct.fst _ _ ≫ familiesProj f A₁, α, β, ?_, ?_,
    isEquivalenceOver_of_isWeakEquivalence_fibres (h P) hG α hα',
    isEquivalenceOver_of_isWeakEquivalence_fibres
      (pathFibreProduct.leftFibrations_hom _ _ hX hX (h A₀)) hG β fun s =>
      isWeakEquivalence_mapTerms hX hX (h A₀) (h A₁) (h A₂) (h A₀) _ _ _ _ _ s
        (isWeakEquivalence_constFamily f hX hS h₁ s) (isWeakEquivalence_constFamily f hX hS h₂ s)
        (hid _ s)⟩
  · rw [reassoc_of% hα, restrict_proj]
  · rw [pathFibreProduct.mapTerms_fst_assoc, constFamily_proj]

omit [SSet.Quasicategory B] in
/-- The families out of the empty space are the target, on fibres. -/
theorem isWeakEquivalence_familiesProj_of_isEmpty {E : SSet.{u}} (hE : ∀ c, IsEmpty (E.obj c))
    (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreMapAt (familiesProj f E) s) := by
  obtain ⟨e, he⟩ := nonempty_iso_familiesFibre E f s
  have ext : ∀ {T W : SSet.{u}} (a b : E ⊗ T ⟶ W), a = b := fun a b => by
    ext c x
    exact ((hE c).false x.1).elim
  let φ : E ⊗ (ihom E).obj (fibreAt S s) ⟶ fibreAt X s :=
    CartesianMonoidalCategory.fst _ _ ≫
      { app := fun c => ↾fun (x : E.obj c) => ((hE c).false x).elim
        naturality := fun c _ _ =>
          ConcreteCategory.hom_ext _ _ fun x => ((hE c).false x).elim }
  have : IsIso ((ihom E).map (fibreMapAt f s)) :=
    ⟨curry φ, uncurry_injective (ext _ _), uncurry_injective (ext _ _)⟩
  rw [← show e.hom ≫ hoPullback.snd _ _ = fibreMapAt (familiesProj f E) s from he]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_hoPullback_snd_of_isIso _ _)

/-- **The circle**: the families out of two contractible pieces glued along a space `A₀` made of
two contractible parts with empty common part are equivalent to the loops over `S`, by maps over
`S` to one object over `S`. -/
theorem exists_equivalence_loops (hX : leftFibrations X.hom) (hS : leftFibrations S.hom)
    [Mono i] (sq : IsPushout i j p q) {E B₁ B₂ : SSet.{u}} {i₀ : E ⟶ B₁} {j₀ : E ⟶ B₂}
    {p₀ : B₁ ⟶ A₀} {q₀ : B₂ ⟶ A₀} [Mono i₀] (sq₀ : IsPushout i₀ j₀ p₀ q₀)
    (hE : ∀ c, IsEmpty (E.obj c))
    (h₁ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₁))
    (h₂ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from A₂))
    (hB₁ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from B₁))
    (hB₂ : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from B₂)) :
    ∃ (G : Over B) (_ : leftFibrations G.hom) (g : G ⟶ S) (a : families f P ⟶ G)
      (b : pathFibreProduct (selfDiagonalMap f) (selfDiagonalMap f) ⟶ G),
      a ≫ g = familiesProj f P ∧ b ≫ g = pathFibreProduct.fst _ _ ≫ f ∧
        IsEquivalenceOver (families f P).hom G.hom a.left ∧
        IsEquivalenceOver (pathFibreProduct (selfDiagonalMap f) (selfDiagonalMap f)).hom G.hom
          b.left := by
  have h := leftFibrations_families f hX hS
  have hid : ∀ (Y : Over B) s, HigherCat.IsWeakEquivalence (fibreMapAt (𝟙 Y) s) := fun Y s => by
    rw [fibreMapAt_id]
    exact isWeakEquivalence_id _
  have hw₀ := (restrict_proj f p₀).trans (restrict_proj f q₀).symm
  let c := pathFibreProduct.lift (restrict f p₀) (restrict f q₀) hw₀
  have hV := pathFibreProduct.leftFibrations_hom (familiesProj f B₁) (familiesProj f B₂)
    (h B₁) (h B₂) hS
  have hc : ∀ s, HigherCat.IsWeakEquivalence (fibreMapAt c s) := fun s => by
    refine (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (h B₁) (h B₂) hS _ _ hw₀ s).2 ?_
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_id _)
      (isWeakEquivalence_familiesProj_of_isEmpty f hE s)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_
      (pathFibreProduct.fibreMap_comm (restrict_square f sq₀) s)
      (pathFibreProduct.fibreMap_comm hw₀ s)).1 (isHomotopyPullback_restrict f hX hS sq₀ s)
    · rw [Category.id_comp, ← pathFibreProduct.fibreMap_comp]
      congr 1
      rw [restrict_proj]
    · rw [Category.id_comp, ← pathFibreProduct.fibreMap_comp]
      congr 1
      rw [restrict_proj]
  obtain ⟨α, hα, hα'⟩ := exists_glue f hX hS sq hV c hc
  let T := pathFibreProduct.mapTerms (f := f) (g := f) (f' := familiesProj f B₁)
    (g' := familiesProj f B₂) (constFamily f B₁) (constFamily f B₂) (𝟙 S)
    (by rw [Category.comp_id, constFamily_proj]) (by rw [Category.comp_id, constFamily_proj])
  have key : ∀ {A : SSet.{u}} (w : A₀ ⟶ A),
      selfDiagonalMap f ≫ T = constFamily f A ≫ restrict f w ≫ c := fun w => by
    rw [← Category.assoc, constFamily_restrict]
    obtain ⟨a₁, a₂, a₃⟩ := pathFibreProduct.lift_projections (f := f) (g := f) (𝟙 X) (𝟙 X) rfl
    obtain ⟨b₁, b₂, b₃⟩ := pathFibreProduct.lift_projections _ _ hw₀
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
    · rw [← Over.comp_left, Category.assoc, pathFibreProduct.mapTerms_fst, Over.comp_left,
        Over.comp_left, reassoc_of% a₁, Over.comp_left, Category.assoc, b₁, ← Over.comp_left,
        ← Over.comp_left, Category.id_comp, constFamily_restrict]
    · rw [← Over.comp_left, Category.assoc, pathFibreProduct.mapTerms_snd, Over.comp_left,
        Over.comp_left, reassoc_of% a₂, Over.comp_left, Category.assoc, b₂, ← Over.comp_left,
        ← Over.comp_left, Category.id_comp, constFamily_restrict]
    · rw [Over.comp_left, comp_whiskerRight, Category.assoc, pathFibreProduct.mapTerms_homotopy,
        reassoc_of% a₃, Over.comp_left, comp_whiskerRight, Category.assoc, b₃,
        whiskerRight_fst_assoc]
      simp only [← Over.comp_left, Category.id_comp, Category.comp_id,
        restrict_proj, constFamily_proj]
  let β := pathFibreProduct.mapTerms (f := selfDiagonalMap f) (g := selfDiagonalMap f)
    (f' := restrict f i ≫ c) (g' := restrict f j ≫ c) (constFamily f A₁) (constFamily f A₂) T
    (key i) (key j)
  have hG := pathFibreProduct.leftFibrations_hom (restrict f i ≫ c) (restrict f j ≫ c)
    (h A₁) (h A₂) hV
  have hXX := pathFibreProduct.leftFibrations_hom f f hX hX hS
  refine ⟨_, hG, pathFibreProduct.fst _ _ ≫ familiesProj f A₁, α, β, ?_, ?_,
    isEquivalenceOver_of_isWeakEquivalence_fibres (h P) hG α hα',
    isEquivalenceOver_of_isWeakEquivalence_fibres
      (pathFibreProduct.leftFibrations_hom _ _ hX hX hXX) hG β fun s =>
      isWeakEquivalence_mapTerms hX hX hXX (h A₁) (h A₂) hV _ _ _ _ _ s
        (isWeakEquivalence_constFamily f hX hS h₁ s) (isWeakEquivalence_constFamily f hX hS h₂ s)
        (isWeakEquivalence_mapTerms hX hX hS (h B₁) (h B₂) hS _ _ _ _ _ s
          (isWeakEquivalence_constFamily f hX hS hB₁ s)
          (isWeakEquivalence_constFamily f hX hS hB₂ s) (hid _ s))⟩
  · rw [reassoc_of% hα, restrict_proj]
  · rw [pathFibreProduct.mapTerms_fst_assoc, constFamily_proj]

end FurtherTheory.RelativeMapping

end
