import Canon.Lemmas.FurtherNotions.RanFactorisation.OutputValues

/-!
# The values of a relative nerve at its objects

The family given by a diagram on values of a functor has the value of the diagram at the image of
an object as its points over this object.  A map to a relative nerve, given by maps out of the
simplices over the objects, has over a constant chain the value of the component at its object.

## Main definitions and results

* `FurtherNotions.valueFamily.value`: the points over an object, with
  `FurtherNotions.valueFamily.isIso_value`.
* `FurtherNotions.comp_sectionsEquiv_symm`: the value of a map over a constant chain.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat.Monadicity InfinityCat.RelativeNerve

open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {C I : Type w} [Category.{0} C] [SmallCategory I] (G : C ⥤ I) (F : I ⥤ SSet.{w})
  {B Y Z : SSet.{w}} (ε : F ⟶ (Functor.const I).obj B)

/-- The inclusion of a value is a monomorphism. -/
theorem mono_valueIncl (i : I) : Mono (valueIncl F i) := by
  have h : (fibreValueIso F (𝟙 (nerve I)) i).hom ≫ (InfinityCat.fibre _ _).ι = valueIncl F i := rfl
  exact h ▸ mono_comp _ _

variable {F} in
/-- The points of the base of an included value. -/
theorem valueIncl_desc (i : I) : valueIncl F i ≫ relativeNerveDesc ε = ε.app i := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine (relativeNerveDesc_app ε (valueIncl F i) (valueIncl_proj i) k.unop a).trans ?_
  exact congrArg ((ε.app i).app k) (congrArg (fun φ : Family _ F => φ.val k.unop a)
    (constFamily F i).ofHom_toHom)

/-- The vertex of an object. -/
theorem const_largeNerveMap (c : C) :
    (SSet.const (nerveEquiv.symm c) : Y ⟶ nerve C) ≫ largeNerveMap G =
      SSet.const (objVertex (G.obj c)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

namespace valueFamily

/-- The points over an object. -/
abbrev pointsAt (c : C) : SSet.{w} :=
  pullback (SSet.const (nerveEquiv.symm c) : Δ[0] ⟶ nerve C) (index G F)

private theorem exists_value (c : C) : ∃ v : pointsAt G F c ⟶ F.obj (G.obj c),
    v ≫ valueIncl F (G.obj c) = pullback.snd _ _ ≫ pullback.snd _ _ := by
  refine exists_eq_comp_valueIncl _ ?_
  rw [Category.assoc, ← pullback.condition, ← pullback.condition_assoc]
  exact (congrArg (_ ≫ ·) (const_largeNerveMap G c)).trans (SSet.comp_const _ _)

/-- **The points over an object are those of the value** at its image. -/
def value (c : C) : pointsAt G F c ⟶ F.obj (G.obj c) :=
  (exists_value G F c).choose

theorem value_valueIncl (c : C) :
    value G F c ≫ valueIncl F (G.obj c) = pullback.snd _ _ ≫ pullback.snd _ _ :=
  (exists_value G F c).choose_spec

variable {F} in
theorem value_base (c : C) : value G F c ≫ ε.app (G.obj c) = pullback.snd _ _ ≫ base G ε := by
  rw [← valueIncl_desc, ← Category.assoc, value_valueIncl, Category.assoc]

theorem isIso_value (c : C) : IsIso (value G F c) := by
  have := mono_valueIncl F (G.obj c)
  have hc : (SSet.const (nerveEquiv.symm c) : F.obj (G.obj c) ⟶ nerve C) ≫ largeNerveMap G =
      valueIncl F (G.obj c) ≫ Export.relativeNerve.proj F :=
    (const_largeNerveMap G c).trans (valueIncl_proj _).symm
  let v : F.obj (G.obj c) ⟶ pointsAt G F c := pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (pullback.lift _ _ hc) ((SSet.comp_const _ _).trans (pullback.lift_fst _ _ _).symm)
  have hv : v ≫ value G F c = 𝟙 _ := by
    rw [← cancel_mono (valueIncl F (G.obj c)), Category.assoc, value_valueIncl,
      pullback.lift_snd_assoc, pullback.lift_snd, Category.id_comp]
  refine ⟨v, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (pullback.hom_ext ?_ ?_), hv⟩
  · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
      Category.id_comp]
    exact (SSet.comp_const _ _).trans ((SSet.comp_const _ _).symm.trans pullback.condition)
  · rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd,
      value_valueIncl, Category.id_comp]

end valueFamily

variable {F} {b : Z ⟶ nerve I} {i : I}

/-- Identifications before a composite. -/
private theorem eqToHom_comp_comp {x y z t v : I} (h : x = y) (h' : y = z) (f : z ⟶ t) (g : t ⟶ v) :
    (eqToHom (h.trans h') ≫ f) ≫ g = eqToHom h ≫ (eqToHom h' ≫ f) ≫ g := by
  subst h h'
  exact (Category.id_comp _).symm

/-- Simplices over an object go to simplices over it. -/
def overObjMap (d : Y ⟶ Z) (b : Z ⟶ nerve I) (i : I) : overObj (d ≫ b) i ⟶ overObj b i where
  app k := ↾fun y => ⟨d.app k y.simplex, y.hom⟩
  naturality k l f := ConcreteCategory.hom_ext _ _ fun y => by
    refine OverSimplex.ext (show d.app l (Y.map f y.simplex) = Z.map f (d.app k y.simplex) from
      NatTrans.naturality_apply d f y.simplex) ?_
    exact eqToHom_comp_comp _ _ _ _

/-- The simplices over a constant chain, over its object. -/
def constantOver {c : Y ⟶ nerve I} (h : c = SSet.const (objVertex i)) : Y ⟶ overObj c i where
  app k := ↾fun y => ⟨y, eqToHom (congrArg
    (fun σ : Y ⟶ nerve I => (σ.app k y : ComposableArrows I k.unop.len).obj (Fin.last _)) h)⟩
  naturality k l f := ConcreteCategory.hom_ext _ _ fun y => by
    subst h
    refine OverSimplex.ext rfl ?_
    exact (show 𝟙 i = 𝟙 i ≫ (𝟙 i ≫ 𝟙 i) ≫ 𝟙 i by simp only [Category.comp_id])

theorem constantOver_forget (d : Y ⟶ Z) (h : d ≫ b = SSet.const (objVertex i)) :
    constantOver h ≫ overObjMap d b i ≫ overObjForget = d :=
  rfl

section Chains

variable {G} {D : Type w} [Category.{0} D] {L : D ⥤ C} {n : ℕ} (hL : ∀ x, G.obj (L.obj x) = i)
  (hm : ∀ {x y : D} (f : x ⟶ y), G.map (L.map f) ≫ eqToHom (hL y) = eqToHom (hL x))

include hm in
/-- The chains under a functor with one value are constant. -/
theorem nerveMap_largeNerveMap :
    nerveMap L ≫ largeNerveMap G = SSet.const (objVertex i) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun
    (τ : ComposableArrows D k.unop.len) => ?_
  refine CategoryTheory.Functor.ext (fun j => hL (τ.obj j)) fun _ _ f => ?_
  refine ((comp_eqToHom_iff (hL _) _ _).1 (hm (τ.map f))).trans ?_
  exact congrArg (eqToHom (hL _) ≫ ·) (Category.id_comp _).symm

/-- A chain with one value, over it. -/
theorem chainOver_eqToHom {σ : ComposableArrows C n} (τ : ComposableArrows D n) (h : σ = τ ⋙ L)
    (e : G.obj (σ.obj (Fin.last n)) = i) :
    chainOver σ (eqToHom e) = τ ⋙ L.toCostructuredArrow G i (fun x => eqToHom (hL x)) hm := by
  subst h
  exact toCostructuredArrow_congr (H := τ ⋙ L) (fun _ => hm _) fun f => hm (τ.map f)

/-- **The chains of simplices with one value**, over it. -/
theorem constantOver_overChains {q : Z ⟶ nerve C} {d : Y ⟶ Z} {c : Y ⟶ nerve D}
    (hd : d ≫ q = c ≫ nerveMap L)
    (h : d ≫ q ≫ largeNerveMap G = SSet.const (objVertex i)) :
    constantOver h ≫ overObjMap d (q ≫ largeNerveMap G) i ≫ overChains G i q =
      c ≫ nerveMap (L.toCostructuredArrow G i (fun x => eqToHom (hL x)) hm) :=
  SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun y => chainOver_eqToHom hL hm
    (c.app k y : ComposableArrows D k.unop.len)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hd k) y) (congrArg (fun σ : Y ⟶ nerve I =>
        (σ.app k y : ComposableArrows I k.unop.len).obj (Fin.last _)) h)

end Chains

/-- **The value over a constant chain** is that of the component at its object. -/
theorem comp_sectionsEquiv_symm (α : overSimplices b ⟶ F) (d : Y ⟶ Z)
    (h : d ≫ b = SSet.const (objVertex i)) : d ≫ ((sectionsEquiv b F).symm α).1 =
      (constantOver h ≫ overObjMap d b i ≫ α.app i) ≫ valueIncl F i := by
  refine hom_ext (b := SSet.const (objVertex i)) ((Category.assoc _ _ _).trans
    ((congrArg (d ≫ ·) ((sectionsEquiv b F).symm α).2).trans h)) ?_ fun k y => ?_
  · rw [Category.assoc, valueIncl_proj, SSet.comp_const]
  · let σ := (sectionsEquiv b F).symm α
    let v := constantOver h ≫ overObjMap d b i ≫ α.app i
    refine (Family.ofHom_congr (d ≫ σ.1) ((Category.assoc _ _ _).trans
      (congrArg (d ≫ ·) σ.2)) _ k y).trans ?_
    refine (congrArg ((F.map _).app (op k)) (congrArg (fun φ : Family b F =>
      φ.val k (d.app _ y)) (familyOfNatTrans α).ofHom_toHom)).trans ?_
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (eqToHom _)) (op k))
      ⟨d.app _ y, 𝟙 _⟩).symm).trans (Eq.trans ?_ (congrArg (fun φ : Family _ F =>
        φ.val k (v.app _ y)) (constFamily F i).ofHom_toHom).symm)
    exact congrArg ((α.app i).app (op k)) (OverSimplex.ext rfl
      ((Category.id_comp _).trans (Category.id_comp _).symm))

end FurtherNotions

end
