import Canon.Lemmas.DerivedGeometry.SmoothDescent.ElementTuples
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasLocal

/-!
# Tuples of maps out of charts as maps out of their coproducts

A tuple of maps out of the charts of the labels of a simplex is a map out of their coproduct `b`,
and a dg point with such a tuple and a map out of a point `a₀` is a dg point with a map out of
the coproduct of `a₀` and `b`, compatibly with the maps of labelled simplices.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.coproductTuples`, an isomorphism by
  `DerivedGeometry.ClassicalPrestack.isIso_coproductTuples`;
* `DerivedGeometry.ClassicalPrestack.pairTuples`, an isomorphism by
  `DerivedGeometry.ClassicalPrestack.isIso_pairTuples`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) {Λ : Type (u + 1)} (a : Λ → X.obj)

/-- A map out of `b` as a tuple of maps out of the charts. -/
def coproductTuples {j : LabelledSimplex Λ} {b : X.obj} (ι : ∀ p, a (j.label p) ⟶ b) :
    X.mapsFrom b ⟶ elementTuplesAt a j where
  app _ := ↾fun τ => ⟨fun p => ⟨j.label p, ι p ≫ τ.down⟩, fun _ => rfl⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun τ => Subtype.ext (funext fun p =>
    congrArg (Sigma.mk (j.label p)) (Category.assoc (ι p) τ.down f).symm)

/-- Out of a coproduct these are all the tuples. -/
theorem isIso_coproductTuples {j : LabelledSimplex Λ} {b : X.obj} (ι : ∀ p, a (j.label p) ⟶ b)
    (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p) :
    IsIso (coproductTuples X a ι) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun z => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro τ τ' h
    refine ULift.ext _ _ ((hι fun p => ι p ≫ τ'.down).unique (fun p => ?_) fun _ => rfl)
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun (congrArg Subtype.val h) p)).2
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, -⟩ := hι fun p => eqToHom (congrArg a (hs p).symm) ≫ (s p).2
    refine ⟨ULift.up t, Subtype.ext (funext fun p => ?_)⟩
    change (⟨j.label p, ι p ≫ t⟩ : Σ i, (a i ⟶ z)) = s p
    rw [ht p]
    have key : ∀ (x : Σ i, (a i ⟶ z)) (i : Λ) (h : x.1 = i),
        (⟨i, eqToHom (congrArg a h.symm) ≫ x.2⟩ : Σ i, (a i ⟶ z)) = x := by
      rintro ⟨i, g⟩ _ rfl
      exact congrArg (Sigma.mk i) (Category.id_comp g)
    exact key (s p) _ (hs p)

/-- The tuples follow a map of coproducts compatible with a map of labelled simplices. -/
theorem whiskerRight_coproductTuples {i j : LabelledSimplex Λ} (e : i ⟶ j) {bi bj : X.obj}
    (ιi : ∀ p, a (i.label p) ⟶ bi) (ιj : ∀ p, a (j.label p) ⟶ bj) (t : bi ⟶ bj)
    (ht : ∀ p, ιi p ≫ t =
      eqToHom (congrArg a (e.2 p).symm) ≫ ιj ((AsSmall.down.map e.1).toOrderHom p)) :
    Functor.whiskerRight (coyoneda.map t.op) uliftFunctor.{u + 1} ≫ coproductTuples X a ιi =
      coproductTuples X a ιj ≫ (elementTuples a).map e.op := by
  ext z τ
  refine Subtype.ext (funext fun p => ?_)
  change (⟨i.label p, ιi p ≫ t ≫ τ.down⟩ : Σ l, (a l ⟶ z)) =
    ⟨j.label _, ιj _ ≫ τ.down⟩
  rw [← Category.assoc, ht p, Category.assoc]
  have key : ∀ {l l' : Λ} (h : l' = l) (g : a l' ⟶ z),
      (⟨l, eqToHom (congrArg a h.symm) ≫ g⟩ : Σ l, (a l ⟶ z)) = ⟨l', g⟩ := by
    rintro l _ rfl g
    exact congrArg (Sigma.mk _) (Category.id_comp g)
  exact key (e.2 p) _

variable {a₀ : X.obj}

/-- The classical points of the dg points with a map from `a₀`. -/
abbrev slicePointsClassical (a₀ : X.obj) :
    (nerveElements (classicalPoints X) (X.mapsFrom a₀)).left ⟶ nerve X.obj :=
  slicePoints X a₀ ≫ classicalPoints X

/-- Tuples over the dg points with a map from `a₀`, as tuples over the dg points. -/
abbrev sliceTuplesMap (a₀ : X.obj) :
    tupleSlices a (slicePointsClassical X a₀) ⟶ tupleSlices a (classicalPoints X) :=
  tupleSlicesMap a (classicalPoints X) (slicePoints X a₀) _ rfl

variable {j : LabelledSimplex Λ} {b c : X.obj} (ι : ∀ p, a (j.label p) ⟶ b) (m₀ : a₀ ⟶ c)
  (m₁ : b ⟶ c)

/-- The points with a map from `b`, as points with a tuple. -/
abbrev pointTuples :
    (nerveElements (classicalPoints X) (X.mapsFrom b)).left ⟶
      (tupleSlices a (classicalPoints X)).obj (op j) :=
  (elementsOverMap (classicalPoints X) (coproductTuples X a ι)).left

/-- A map of slices followed by the tuples lies over the dg points. -/
theorem sliceMap_pointTuples_base :
    (sliceMap X m₁).left ≫ pointTuples X a ι ≫ pullback.fst _ _ =
      (nerveElements (classicalPoints X) (X.mapsFrom c)).hom :=
  (congrArg ((sliceMap X m₁).left ≫ ·)
    (Over.w (elementsOverMap (classicalPoints X) (coproductTuples X a ι)))).trans
      (Over.w (sliceMap X m₁))

/-- The points with a map from the coproduct `c` of `a₀` and `b`, as points with a map from `a₀`
and a tuple. -/
def pairTuples : (nerveElements (classicalPoints X) (X.mapsFrom c)).left ⟶
    (tupleSlices a (slicePointsClassical X a₀)).obj (op j) :=
  pullback.lift (sliceMap X m₀).left
    ((sliceMap X m₁).left ≫ pointTuples X a ι ≫ pullback.snd _ _)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ classicalPoints X)
      ((Over.w (sliceMap X m₀)).trans (sliceMap_pointTuples_base X a ι m₁).symm))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) pullback.condition))).trans (((congrArg (_ ≫ ·)
          (Category.assoc _ _ _)).symm).trans (Category.assoc _ _ _).symm))))

/-- Its points with a map from `a₀`. -/
theorem pairTuples_base :
    pairTuples X a ι m₀ m₁ ≫ (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j) =
      (sliceMap X m₀).left :=
  pullback.lift_fst _ _ _

/-- Its points with a tuple. -/
theorem pairTuples_tuples :
    pairTuples X a ι m₀ m₁ ≫ (sliceTuplesMap X a a₀).app (op j) =
      (sliceMap X m₁).left ≫ pointTuples X a ι := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (pairTuples X a ι m₀ m₁ ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ slicePoints X a₀) (pullback.lift_fst _ _ _)).trans ?_)))
    refine (Over.w (sliceMap X m₀)).trans ?_
    exact ((Category.assoc _ _ _).trans (sliceMap_pointTuples_base X a ι m₁)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (pairTuples X a ι m₀ m₁ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm

/-- Maps into the tuples over the points with a map from `a₀` are determined by their two
images. -/
theorem hom_ext_sliceTuples {T : SSet.{u + 1}}
    {f g : T ⟶ (tupleSlices a (slicePointsClassical X a₀)).obj (op j)}
    (h₁ : f ≫ (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j) =
      g ≫ (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j))
    (h₂ : f ≫ (sliceTuplesMap X a a₀).app (op j) = g ≫ (sliceTuplesMap X a a₀).app (op j)) :
    f = g := by
  refine pullback.hom_ext h₁ ?_
  have h := congrArg (· ≫ pullback.snd _ _) h₂
  exact ((congrArg (f ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm).trans
    (h.trans ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (pullback.lift_snd _ _ _))))

variable {ι m₀ m₁}

/-- Over a coproduct the pairs are all the points with a map from `a₀` and a tuple. -/
theorem isIso_pairTuples
    (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)
    (hc : ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) :
    IsIso (pairTuples X a ι m₀ m₁) := by
  have := isIso_coproductTuples X a ι hι
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨d⟩ := d
  · intro z z' h
    obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk (classicalPoints X) z
    obtain ⟨σ', x', rfl⟩ := exists_elementsOverMk (classicalPoints X) z'
    have h₀ : (sliceMap X m₀).left.app (op d) (elementsOverMk _ _ σ x) =
        (sliceMap X m₀).left.app (op d) (elementsOverMk _ _ σ' x') := by
      rw [← pairTuples_base X a ι m₀ m₁, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h]
    rw [sliceMap, elementsOverMap_mk, elementsOverMap_mk] at h₀
    obtain rfl : σ = σ' := by
      have := congrArg ((nerveElements (classicalPoints X) (X.mapsFrom a₀)).hom.app (op d)) h₀
      exact (fst_elementsOverMk _ _ _).symm.trans (this.trans (fst_elementsOverMk _ _ _))
    have h₁ : (pointTuples X a ι).app (op d) ((sliceMap X m₁).left.app (op d)
          (elementsOverMk _ _ σ x)) =
        (pointTuples X a ι).app (op d) ((sliceMap X m₁).left.app (op d)
          (elementsOverMk _ _ σ x')) := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
        ← pairTuples_tuples X a ι m₀ m₁, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h]
    rw [sliceMap, elementsOverMap_mk, elementsOverMap_mk] at h₁
    replace h₁ := (elementsOverMap_mk _ (coproductTuples X a ι) σ _).symm.trans
      (h₁.trans (elementsOverMap_mk _ (coproductTuples X a ι) σ _))
    have hb := congrArg ULift.down (((isIso_iff_bijective _).1 (inferInstance :
      IsIso ((coproductTuples X a ι).app _))).1 (elementsOverMk_injective _ h₁))
    refine congrArg (elementsOverMk _ _ σ) (ULift.ext _ _ ((hc _ _).unique ⟨rfl, rfl⟩
      ⟨(congrArg ULift.down (elementsOverMk_injective _ h₀)).symm, hb.symm⟩))
  · intro z
    obtain ⟨σ, f₀, hw⟩ := exists_elementsOverMk (classicalPoints X)
      (((tupleSlicesBase a (slicePointsClassical X a₀)).app (op j)).app (op d) z)
    obtain ⟨σ', y, hy⟩ := exists_elementsOverMk (classicalPoints X)
      (((sliceTuplesMap X a a₀).app (op j)).app (op d) z)
    obtain rfl : σ' = σ := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (tupleSlicesMap_base a
        (classicalPoints X) (slicePoints X a₀) (slicePointsClassical X a₀) rfl (op j)) (op d)) z
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
      refine (fst_elementsOverMk _ σ' y).symm.trans ((congrArg
        (((tupleSlicesBase a (classicalPoints X)).app (op j)).app (op d)) hy.symm).trans (h.trans ?_))
      exact (congrArg ((slicePoints X a₀).app (op d)) hw).trans (fst_elementsOverMk _ σ f₀)
    obtain ⟨f₁, rfl⟩ := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso ((coproductTuples X a ι).app _))).2 y
    obtain ⟨t, ⟨ht₀, ht₁⟩, -⟩ := hc f₀.down f₁.down
    refine ⟨elementsOverMk (classicalPoints X) (X.mapsFrom c) σ' (ULift.up t), ?_⟩
    refine SSet.yonedaEquiv.symm.injective (hom_ext_sliceTuples X a ?_ ?_) <;>
      refine SSet.yonedaEquiv.injective ?_ <;>
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← NatTrans.comp_app_apply]
    · rw [pairTuples_base]
      refine (elementsOverMap_mk _ _ σ' _).trans ?_
      exact (congrArg (elementsOverMk _ _ σ') (ULift.ext _ _ ht₀)).trans hw.symm
    · rw [pairTuples_tuples, NatTrans.comp_app_apply]
      refine ((congrArg ((pointTuples X a ι).app (op d)) (elementsOverMap_mk _ _ σ' _)).trans
        (elementsOverMap_mk _ _ σ' _)).trans ?_
      exact (congrArg (fun w => elementsOverMk _ _ σ' ((coproductTuples X a ι).app _ w))
        (ULift.ext _ _ ht₁)).trans hy.symm

/-- The pairs follow maps of coproducts compatible with a map of labelled simplices. -/
theorem sliceMap_pairTuples {i : LabelledSimplex Λ} (e : i ⟶ j) {bi ci : X.obj}
    {ιi : ∀ p, a (i.label p) ⟶ bi} {n₀ : a₀ ⟶ ci} {n₁ : bi ⟶ ci} (t : bi ⟶ b) (t₀ : ci ⟶ c)
    (ht : ∀ p, ιi p ≫ t =
      eqToHom (congrArg a (e.2 p).symm) ≫ ι ((AsSmall.down.map e.1).toOrderHom p))
    (h₀ : n₀ ≫ t₀ = m₀) (h₁ : n₁ ≫ t₀ = t ≫ m₁) :
    (sliceMap X t₀).left ≫ pairTuples X a ιi n₀ n₁ =
      pairTuples X a ι m₀ m₁ ≫ (tupleSlices a (slicePointsClassical X a₀)).map e.op := by
  have hcomp : ∀ {x y z : X.obj} (f : x ⟶ y) (g : y ⟶ z),
      (sliceMap X g).left ≫ (sliceMap X f).left = (sliceMap X (f ≫ g)).left := fun f g => by
    rw [sliceMap, sliceMap, sliceMap, ← Over.comp_left, ← elementsOverMap_comp]
    simp only [op_comp, Functor.map_comp, Functor.whiskerRight_comp]
  refine hom_ext_sliceTuples X a ?_ ?_
  · rw [Category.assoc, pairTuples_base, hcomp, h₀, Category.assoc]
    refine Eq.trans ?_ (congrArg (pairTuples X a ι m₀ m₁ ≫ ·)
      (((tupleSlicesBase a (slicePointsClassical X a₀)).naturality e.op).trans
        (Category.comp_id _))).symm
    exact (pairTuples_base X a ι m₀ m₁).symm
  · rw [Category.assoc, pairTuples_tuples, Category.assoc, (sliceTuplesMap X a a₀).naturality e.op,
      ← Category.assoc (pairTuples X a ι m₀ m₁), pairTuples_tuples, ← Category.assoc, hcomp, h₁,
      ← hcomp, Category.assoc, Category.assoc]
    refine congrArg ((sliceMap X m₁).left ≫ ·) ?_
    exact (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (whiskerRight_coproductTuples X a e ιi ι t ht)).trans
        (elementsOverMap_comp _ _ _))) :)

end DerivedGeometry.ClassicalPrestack

end
