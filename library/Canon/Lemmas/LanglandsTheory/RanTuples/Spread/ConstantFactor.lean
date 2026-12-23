import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Mapping objects over a product, along arrows constant in the first factor

An arrow of `S` out of the image of a point of `Q ⊗ S` is an arrow of `Q ⊗ S` out of the point,
constant in `Q`.  So maps over `Q ⊗ S` out of the triples of `Q ◁ N` give maps over `S` out of
those of `N`, over the projection; at a point of `Q` this is restriction along its section.

## Main results

* `LanglandsTheory.RanTuples.dropFactor`: this map of mapping objects.
* `LanglandsTheory.RanTuples.comap_dropFactor`: after restriction along `E : Q ⊗ S ⟶ B` it is, at a
  point of `Q`, restriction along the composite with the section.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  InfinityCat

noncomputable section

namespace LanglandsTheory.RanTuples

variable {Q S : SSet.{u}} (N : Over S)

/-- `N` over a product with a factor. -/
abbrev timesFactor (Q : SSet.{u}) : Over (Q ⊗ S) :=
  Over.mk (Q ◁ N.hom)

variable {K : SSet.{u}} (ρ : K ⟶ Q ⊗ S) (σ : K ⟶ S)

/-- The point of a triple over `S`. -/
abbrev factorPoint : pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom ⟶ K :=
  pullback.fst _ _ ≫ pullback.fst σ (arrowSource S)

/-- The arrow of a triple, constant in the factor. -/
def constantFactorArrow : pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom ⟶
    (ihom (Δ[1] : SSet.{u})).obj (Q ⊗ S) :=
  MonoidalClosed.curry (lift (snd _ _ ≫ factorPoint N σ ≫ ρ ≫ fst Q S)
    (MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.snd σ (arrowSource S))))

theorem constantFactorArrow_evalAt (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    constantFactorArrow N ρ σ ≫ SSet.evalAt _ i = lift (factorPoint N σ ≫ ρ ≫ fst Q S)
      ((pullback.fst _ _ ≫ pullback.snd σ (arrowSource S)) ≫ SSet.evalAt S i) := by
  rw [← IsDiscreteLeftFibration.lift_const_uncurry, constantFactorArrow,
    MonoidalClosed.uncurry_curry, comp_lift, lift_snd_assoc, Category.id_comp,
    IsDiscreteLeftFibration.lift_const_uncurry]

theorem constantFactorArrow_source :
    constantFactorArrow N ρ σ ≫ arrowSource _ = lift (factorPoint N σ ≫ ρ ≫ fst Q S)
      ((pullback.fst _ _ ≫ pullback.snd σ (arrowSource S)) ≫ arrowSource S) :=
  constantFactorArrow_evalAt N ρ σ _

theorem constantFactorArrow_target :
    constantFactorArrow N ρ σ ≫ arrowTarget _ = lift (factorPoint N σ ≫ ρ ≫ fst Q S)
      ((pullback.fst _ _ ≫ pullback.snd σ (arrowSource S)) ≫ arrowTarget S) :=
  constantFactorArrow_evalAt N ρ σ _

/-- A triple over `S` as one over the product. -/
def constantFactorTriples (h : ρ ≫ snd Q S = σ) :
    pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom ⟶
      pullback (pullback.snd ρ (arrowSource (Q ⊗ S)) ≫ arrowTarget (Q ⊗ S))
        (timesFactor N Q).hom :=
  pullback.lift
    (pullback.lift (factorPoint N σ) (constantFactorArrow N ρ σ) (by
      rw [constantFactorArrow_source]
      refine hom_ext _ _ (by simp) ?_
      rw [lift_snd, Category.assoc, Category.assoc, Category.assoc, h, pullback.condition]))
    (lift (factorPoint N σ ≫ ρ ≫ fst Q S) (pullback.snd _ _))
    (by
      rw [pullback.lift_snd_assoc, constantFactorArrow_target]
      change _ = lift _ _ ≫ (Q ◁ N.hom)
      rw [lift_whiskerLeft, ← pullback.condition]
      simp only [Category.assoc])

theorem constantFactorTriples_natural (h : ρ ≫ snd Q S = σ) {K' : SSet.{u}} (t : K' ⟶ K) :
    triplesMap N t σ ≫ constantFactorTriples N ρ σ h =
      constantFactorTriples N (t ≫ ρ) (t ≫ σ) (by rw [Category.assoc, h]) ≫
        triplesMap (timesFactor N Q) t ρ := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [constantFactorTriples, triplesMap, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, factorPoint]
  · simp only [constantFactorTriples, triplesMap, Category.assoc, pullback.lift_snd,
      pullback.lift_fst, pullback.lift_fst_assoc]
    rw [constantFactorArrow, constantFactorArrow, ← MonoidalClosed.curry_natural_left,
      comp_lift, whiskerLeft_snd_assoc, ← MonoidalClosed.uncurry_natural_left]
    simp only [factorPoint, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
  · simp only [constantFactorTriples, triplesMap, Category.assoc, pullback.lift_snd, comp_lift]
    simp only [Category.assoc, pullback.lift_fst_assoc]

variable {N} {W : Over S} {W' : Over (Q ⊗ S)}

/-- A simplex over the product as one over `S`. -/
def dropSimplex (w : (Over.map (snd Q S)).obj W' ⟶ W) {n : SimplexCategoryᵒᵖ}
    (x : MappingSimplex (timesFactor N Q) W' n) (σ : SSet.stdSimplex.obj n.unop ⟶ S)
    (h : x.base ≫ snd Q S = σ) : MappingSimplex N W n :=
  MappingSimplex.mk σ <| Over.homMk
    (constantFactorTriples N x.base σ h ≫ x.map.left ≫ w.left)
    (by
      rw [Category.assoc, Category.assoc]
      erw [Over.w w, Over.w_assoc x.map]
      change constantFactorTriples N x.base σ h ≫ (pullback.snd _ _ ≫ (Q ◁ N.hom)) ≫ snd Q S = _
      rw [Category.assoc, whiskerLeft_snd, constantFactorTriples, pullback.lift_snd_assoc,
        lift_snd_assoc]
      rfl)

theorem dropSimplex_congr (w : (Over.map (snd Q S)).obj W' ⟶ W) {n : SimplexCategoryᵒᵖ}
    {x y : MappingSimplex (timesFactor N Q) W' n} {σ σ' : SSet.stdSimplex.obj n.unop ⟶ S}
    (hx : x = y) (hσ : σ = σ') {h : x.base ≫ snd Q S = σ} {h' : y.base ≫ snd Q S = σ'} :
    dropSimplex w x σ h = dropSimplex w y σ' h' := by
  subst hx hσ; rfl

/-- Forgetting the factor. -/
def dropFactor (w : (Over.map (snd Q S)).obj W' ⟶ W) :
    (Over.map (snd Q S)).obj (mappingFibration (timesFactor N Q) W') ⟶ mappingFibration N W :=
  Over.homMk
    { app n := ↾fun x : MappingSimplex (timesFactor N Q) W' n => dropSimplex w x _ rfl
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun x => by
        refine congrArg (fun f => (⟨_, f⟩ : MappingSimplex N W m)) (Over.OverMorphism.ext ?_)
        change _ = triplesMap N (SSet.stdSimplex.map θ.unop) (Sigma.fst x ≫ snd Q S) ≫
          constantFactorTriples N (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w.left
        refine Eq.trans ?_ (Category.assoc _ _ _)
        rw [constantFactorTriples_natural]
        rfl }
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      SSet.yonedaEquiv_comp _ _))

variable {B : SSet.{u}} {M V : Over B} (E : Q ⊗ S ⟶ B) {E' : S ⟶ B} (c : Q _⦋0⦌)

/-- The section at a point of the factor. -/
abbrev factorSection : S ⟶ Q ⊗ S :=
  lift (SSet.const c) (𝟙 S)

theorem constantFactorTriples_triplesAlong (hE : factorSection c ≫ E = E')
    (g : (Over.map E).obj (timesFactor N Q) ⟶ M) (q : (Over.map E').obj N ⟶ M)
    (hq : q.left = lift (SSet.const c) (𝟙 N.left) ≫ g.left) {K : SSet.{u}} (σ : K ⟶ S)
    (ρ : K ⟶ Q ⊗ S) (hρ : σ ≫ factorSection c = ρ) (hσ : ρ ≫ snd Q S = σ) (τ : K ⟶ B)
    (h₁ : σ ≫ E' = τ) (h₂ : ρ ≫ E = τ) :
    constantFactorTriples N ρ σ hσ ≫ mappingFibration.triplesAlong E g ρ τ h₂ =
      mappingFibration.triplesAlong E' q σ τ h₁ := by
  subst hE hρ
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [constantFactorTriples, mappingFibration.triplesAlong, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, factorPoint]
  · simp only [constantFactorTriples, mappingFibration.triplesAlong, Category.assoc,
      pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
    rw [(ihom (Δ[1] : SSet.{u})).map_comp, ← Category.assoc _ _ ((ihom _).map E),
      ← Category.assoc _ _ ((ihom _).map E)]
    refine congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map E) (MonoidalClosed.uncurry_injective ?_)
    rw [constantFactorArrow, MonoidalClosed.uncurry_curry,
      ← Category.assoc _ _ ((ihom _).map (factorSection c)), MonoidalClosed.uncurry_natural_right,
      comp_lift, Category.comp_id, SSet.comp_const]
    simp only [Category.assoc, lift_fst, SSet.comp_const, comp_lift, Category.comp_id]
  · simp only [constantFactorTriples, mappingFibration.triplesAlong, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, hq, comp_lift_assoc, Category.comp_id, lift_fst,
      SSet.comp_const]

/-- After restriction, at a point of the factor, forgetting it is restriction along the
section. -/
theorem comap_dropFactor (hE : factorSection c ≫ E = E')
    (g : (Over.map E).obj (timesFactor N Q) ⟶ M) (q : (Over.map E').obj N ⟶ M)
    (hq : q.left = lift (SSet.const c) (𝟙 N.left) ≫ g.left)
    (w : (Over.map (snd Q S)).obj ((Over.pullback E).obj V) ⟶ W)
    (w' : (Over.pullback E').obj V ⟶ W)
    (hw : pullback.lift (pullback.fst V.hom E') (pullback.snd V.hom E' ≫ factorSection c)
      (by rw [Category.assoc, hE]; exact pullback.condition) ≫ w.left = w'.left) :
    pullback.lift (pullback.fst (mappingFibration M V).hom E')
        (pullback.snd (mappingFibration M V).hom E' ≫ factorSection c)
        (by rw [Category.assoc, hE]; exact pullback.condition) ≫
      (mappingFibration.comap E g V).left ≫ (dropFactor w).left =
      (mappingFibration.comap E' q V).left ≫ (mappingFibration.postcomp N w').left := by
  subst hE
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  let σ := SSet.yonedaEquiv.symm
    ((pullback.snd (mappingFibration M V).hom (factorSection c ≫ E)).app n p)
  let x : MappingSimplex M V n :=
    (pullback.fst (mappingFibration M V).hom (factorSection c ≫ E)).app n p
  have hσ : σ ≫ factorSection c ≫ E = x.base := mappingFibration.pairBase_comp _ p
  have hσ' : (σ ≫ factorSection c) ≫ E = x.base := (Category.assoc _ _ _).trans hσ
  have hb : (σ ≫ factorSection c) ≫ snd Q S = σ := by simp
  have e : dropSimplex w (mappingFibration.comapSimplex E g (σ ≫ factorSection c) x hσ') σ hb =
      MappingSimplex.mk σ ((mappingFibration.comapSimplex _ q σ x hσ).map ≫ w') := by
    refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hw)
    refine (Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ w.left) ?_) (Category.assoc _ _ _))
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
      refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.map.left)
        (constantFactorTriples_triplesAlong E c rfl g q hq σ _ rfl hb x.base hσ hσ'))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ factorSection c) (pullback.lift_snd _ _ _))).symm
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Q ◁ N.hom)) (pullback.lift_snd _ _ _)).trans ?_)
      rw [lift_whiskerLeft]
      refine Eq.trans ?_ (comp_lift _ _ _).symm
      refine congrArg₂ lift ?_ (Category.comp_id _).symm
      change factorPoint N σ ≫ (σ ≫ factorSection c) ≫ fst Q S = _
      simp
  refine Eq.trans ?_ e
  have hp : pullback.fst (mappingFibration M V).hom (factorSection c ≫ E) ≫ _ =
      (pullback.snd _ _ ≫ factorSection c) ≫ E :=
    pullback.condition.trans (Category.assoc _ _ _).symm
  refine dropSimplex_congr w (mappingFibration.comapSimplex_congr E g ?_ ?_) ?_
  · refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
      (f := (mappingFibration M V).hom) (g := E) _ _ hp) n) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := (mappingFibration M V).hom) (g := E) _ _ hp) n) p
  · refine Eq.trans ?_ hb
    refine congrArg (· ≫ snd Q S) ?_
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
      (f := (mappingFibration M V).hom) (g := E) _ _ hp) n) p

end LanglandsTheory.RanTuples

end
