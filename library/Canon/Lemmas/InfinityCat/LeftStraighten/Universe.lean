/-
The universe of families with a property on simplices.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.Family
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The universe of families

For a property `P` of families over simplices that is stable under restriction, the families with
`P` over the standard simplices form a large simplicial set, the operators acting by restriction.
Its maps out of a small simplicial set `K` are the families over `K` with `P` on every simplex,
naturally in `K`.  Being a left family is such a property.

## Main definitions and results

* `InfinityCat.LeftStraighten.Family.universeOf`: the simplicial set.
* `InfinityCat.LeftStraighten.Family.universeEquiv`: its maps out of a small simplicial set, with
  `universeEquiv_map` for naturality.
* `InfinityCat.LeftStraighten.Family.isLeft_iff_forall_simplex`: leftness is seen on simplices.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten.Family

variable {B B' : SSet.{u}}

/-- Operations of equal families on equal members over equal simplices agree. -/
theorem act_heq {e e' : Family B} (he : e = e') {d d' : SimplexCategoryᵒᵖ} {θ θ' : d ⟶ d'}
    (hθ : θ = θ') {b b₁ : B.obj d} {b' b₁' : B.obj d'} {h : B.map θ b = b'}
    {h₁ : B.map θ' b₁ = b₁'} {v : e.Fibre b} {v₁ : e'.Fibre b₁} (hb : b = b₁) (hb' : b' = b₁')
    (hv : HEq v v₁) : HEq (e.act θ h v) (e'.act θ' h₁ v₁) := by
  subst he hθ hb hb'
  rw [eq_of_heq hv]

/-- Two families are equal when their members and operations agree. -/
theorem ext_heq {e e' : Family B}
    (hF : ∀ {d : SimplexCategoryᵒᵖ} (b : B.obj d), e.Fibre b = e'.Fibre b)
    (hact : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {b : B.obj d} {b' : B.obj d'}
      (h : B.map θ b = b') (v : e.Fibre b) (v' : e'.Fibre b),
      HEq v v' → HEq (e.act θ h v) (e'.act θ h v')) : e = e' := by
  obtain ⟨F, a, _, _⟩ := e
  obtain ⟨F', a', _, _⟩ := e'
  obtain rfl : @F = @F' := funext fun d => funext fun b => hF b
  obtain rfl : @a = @a' := by
    funext d d' b b' θ h v
    exact eq_of_heq (hact θ h v v HEq.rfl)
  rfl

section Universe

variable (P : ∀ n : SimplexCategory, Family (SSet.stdSimplex.{u}.obj n) → Prop)
  (hP : ∀ {m n : SimplexCategory} (f : m ⟶ n) (e : Family (SSet.stdSimplex.{u}.obj n)),
    P n e → P m (e.pull (SSet.stdSimplex.map f)))

/-- The simplicial set of families over simplices with the property `P`. -/
def universeOf : SSet.{u + 1} where
  obj n := {e : Family (SSet.stdSimplex.{u}.obj n.unop) // P n.unop e}
  map θ := ↾fun e => ⟨e.1.pull (SSet.stdSimplex.map θ.unop), hP _ _ e.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext <| by
    exact (congrArg e.1.pull (SSet.stdSimplex.map_id n.unop)).trans (pull_id _)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun e => Subtype.ext <| by
    change e.1.pull (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) =
      (e.1.pull (SSet.stdSimplex.map θ.unop)).pull (SSet.stdSimplex.map θ'.unop)
    exact (congrArg e.1.pull (SSet.stdSimplex.map_comp _ _)).trans (pull_pull _ _ _).symm

variable {P} {K L : SSet.{u}}

/-- The map into the universe given by a family with the property on every simplex. -/
def classify (e : Family K)
    (he : ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d), P d.unop (e.pull (yonedaEquiv.symm b))) :
    SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP where
  app d := ↾fun b => ⟨e.pull (yonedaEquiv.symm b.down), he b.down⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun b => Subtype.ext <| by
    change e.pull (yonedaEquiv.symm (K.map θ b.down)) =
      (e.pull (yonedaEquiv.symm b.down)).pull (SSet.stdSimplex.map θ.unop)
    rw [pull_pull]
    exact congrArg e.pull (SSet.yonedaEquiv_symm_naturality_left θ.unop b.down).symm

variable {hP}

/-- The value at a simplex of a map into the universe. -/
def valueAt (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP) {d : SimplexCategoryᵒᵖ}
    (b : K.obj d) : Family (SSet.stdSimplex.{u}.obj d.unop) :=
  (F.app d (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).1

/-- The values of a map into the universe are compatible with the operators. -/
theorem valueAt_map (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {b : K.obj d} {b' : K.obj d'} (h : K.map θ b = b') :
    valueAt F b' = (valueAt F b).pull (SSet.stdSimplex.map θ.unop) := by
  subst h
  exact congrArg Subtype.val (NatTrans.naturality_apply F θ (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d))

/-- The tautological simplex of a standard simplex. -/
abbrev tautSimplex (d : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{u}.obj d.unop).obj d :=
  stdSimplex.objEquiv.symm (𝟙 d.unop)

/-- The image of the tautological simplex under a map of standard simplices. -/
theorem map_tautSimplex {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (SSet.stdSimplex.{u}.obj d.unop).map θ (tautSimplex d) =
      (SSet.stdSimplex.map θ.unop).app d' (tautSimplex d') := by
  rfl

/-- The members over a simplex of the base of the family of a map into the universe agree with
the members of its value at that simplex. -/
theorem valueAt_fibre_map (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {b : K.obj d} {b' : K.obj d'} (h : K.map θ b = b') :
    (valueAt F b).Fibre ((SSet.stdSimplex.{u}.obj d.unop).map θ (tautSimplex d)) =
      (valueAt F b').Fibre (tautSimplex d') := by
  rw [valueAt_map F θ h, map_tautSimplex]

/-- The family over `K` of a map from `K` into the universe. -/
def classified (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP) : Family K where
  Fibre {d} b := (valueAt F b).Fibre (tautSimplex d)
  act {d d' b b'} θ h v := cast (valueAt_fibre_map F θ h) ((valueAt F b).act θ rfl v)
  act_id {d b} h v := by
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    have hid : (SSet.stdSimplex.{u}.obj d.unop).map (𝟙 d) (tautSimplex d) = tautSimplex d :=
      Functor.map_id_apply _ d _
    exact (act_heq rfl rfl (h₁ := hid) rfl hid HEq.rfl).trans
      (heq_of_eq ((valueAt F b).act_id hid v))
  act_act {d d' d'' b b' b''} θ h θ' h' v := by
    refine eq_of_heq ((cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm))
    refine HEq.trans ?_ (heq_of_eq ((valueAt F b).act_act θ rfl θ'
      (Functor.map_comp_apply (SSet.stdSimplex.{u}.obj d.unop) θ θ' (tautSimplex d)).symm v))
    refine (act_heq (valueAt_map F θ h) rfl (e' := (valueAt F b).pull _)
      (v₁ := cast (congrArg (valueAt F b).Fibre (map_tautSimplex θ)) ((valueAt F b).act θ rfl v))
      rfl rfl ((cast_heq _ _).trans (cast_heq _ _).symm) (h₁ := rfl)).trans ?_
    refine act_heq rfl rfl (map_tautSimplex θ).symm ?_ (cast_heq _ _)
    rw [Functor.map_comp_apply]
    rfl

/-- The operations of the family of a map into the universe are those of its values. -/
theorem classified_act_heq (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') {b : K.obj d} {b' : K.obj d'} (h : K.map θ b = b')
    (v : (classified F).Fibre b) :
    HEq ((classified F).act θ h v) ((valueAt F b).act θ rfl v) :=
  cast_heq _ _

/-- The restriction to a simplex of the family of a map into the universe is the value there. -/
theorem classified_pull (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)
    {d : SimplexCategoryᵒᵖ} (x : K.obj d) :
    (classified F).pull (yonedaEquiv.symm x) = valueAt F x := by
  have hy : ∀ {m : SimplexCategoryᵒᵖ} (y : (SSet.stdSimplex.{u}.obj d.unop).obj m),
      valueAt F ((yonedaEquiv.symm x).app m y) =
        (valueAt F x).pull (SSet.stdSimplex.map (stdSimplex.objEquiv y)) := fun y =>
    valueAt_map F (stdSimplex.objEquiv y).op rfl
  have ht : ∀ {m : SimplexCategoryᵒᵖ} (y : (SSet.stdSimplex.{u}.obj d.unop).obj m),
      (SSet.stdSimplex.map (stdSimplex.objEquiv y)).app m (tautSimplex m) = y := fun {m} y =>
    stdSimplex.objEquiv.injective (by
      change 𝟙 m.unop ≫ stdSimplex.objEquiv y = _
      exact Category.id_comp _)
  refine ext_heq (fun {m} y => ?_) (fun {m m'} θ {y y'} h v v' hv => ?_)
  · change (valueAt F ((yonedaEquiv.symm x).app m y)).Fibre (tautSimplex m) = _
    rw [hy y]
    change (valueAt F x).Fibre ((SSet.stdSimplex.map (stdSimplex.objEquiv y)).app m _) = _
    rw [ht y]
  · change HEq ((classified F).act θ (by rw [← NatTrans.naturality_apply, h]) v) _
    refine (classified_act_heq F θ _ v).trans ?_
    refine (act_heq (hy y) rfl (e' := (valueAt F x).pull _)
      (v₁ := cast (congrArg (valueAt F x).Fibre (ht y).symm) v') rfl rfl
      (hv.trans (cast_heq _ _).symm) (h₁ := rfl)).trans ?_
    refine act_heq rfl rfl (ht y) ?_ (cast_heq _ _)
    rw [NatTrans.naturality_apply, ht y, h]

/-- A classifying map gives its family back. -/
theorem classified_classify (e : Family K)
    (he : ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d), P d.unop (e.pull (yonedaEquiv.symm b))) :
    classified (classify hP e he) = e := by
  have hb : ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d),
      (yonedaEquiv.symm b).app d (tautSimplex d) = b := fun {d} b => by
    exact Functor.map_id_apply K d b
  refine ext_heq (fun b => congrArg e.Fibre (hb b)) (fun {d d'} θ {b b'} h v v' hv => ?_)
  refine (classified_act_heq _ θ h v).trans ?_
  refine act_heq (h₁ := h) rfl rfl (hb b) ?_ hv
  rw [NatTrans.naturality_apply, hb b, h]

/-- The family of a map into the universe has the property on every simplex. -/
theorem classified_property (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP)
    {d : SimplexCategoryᵒᵖ} (b : K.obj d) :
    P d.unop ((classified F).pull (yonedaEquiv.symm b)) := by
  rw [classified_pull]
  exact (F.app d (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj d)).2

/-- Maps from a small simplicial set into the universe are the families over it with the
property on every simplex. -/
def universeEquiv :
    (SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP) ≃
      {e : Family K // ∀ {d : SimplexCategoryᵒᵖ} (b : K.obj d),
        P d.unop (e.pull (yonedaEquiv.symm b))} where
  toFun F := ⟨classified F, classified_property F⟩
  invFun e := classify hP e.1 e.2
  left_inv F := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun b =>
    Subtype.ext (classified_pull F b.down)
  right_inv e := Subtype.ext (classified_classify e.1 e.2)

/-- The family of a composite with a map of small simplicial sets is the restriction. -/
theorem universeEquiv_map (g : L ⟶ K) (F : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ universeOf P hP) :
    (universeEquiv (SSet.uliftFunctor.{u + 1, u}.map g ≫ F)).1 =
      (universeEquiv F).1.pull g := by
  have he : ∀ {d : SimplexCategoryᵒᵖ} (b : L.obj d),
      P d.unop (((classified F).pull g).pull (yonedaEquiv.symm b)) := fun b => by
    rw [pull_pull, yonedaEquiv_symm_comp]
    exact classified_property F _
  have : SSet.uliftFunctor.{u + 1, u}.map g ≫ F = classify hP ((classified F).pull g) he := by
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_
    change valueAt F (g.app d b.down) = ((classified F).pull g).pull (yonedaEquiv.symm b.down)
    rw [pull_pull, yonedaEquiv_symm_comp, classified_pull]
  rw [this]
  exact classified_classify _ he

end Universe

/-- A family is left as soon as its restrictions to all simplices are left. -/
theorem isLeft_iff_forall_simplex (e : Family B) :
    e.IsLeft ↔
      ∀ {d : SimplexCategoryᵒᵖ} (b : B.obj d), (e.pull (yonedaEquiv.symm b)).IsLeft := by
  refine ⟨fun he d b => he.pull _, fun h => ?_⟩
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {a t} sq => ?_⟩
  obtain ⟨b, rfl⟩ := yonedaEquiv.symm.surjective t
  have := h b _ (SSet.leftHornInclusions.intro i hi)
  let k := e.pullLift (yonedaEquiv.symm b) Λ[_, i].ι a sq.w
  have sq' : CommSq k Λ[_, i].ι (e.pull (yonedaEquiv.symm b)).proj (𝟙 _) :=
    ⟨by rw [pullLift_proj, Category.comp_id]⟩
  refine ⟨⟨⟨sq'.lift ≫ e.pullMap (yonedaEquiv.symm b), ?_, ?_⟩⟩⟩
  · rw [sq'.fac_left_assoc, pullLift_pullMap]
  · rw [Category.assoc, pullMap_proj, sq'.fac_right_assoc, Category.id_comp]

end InfinityCat.LeftStraighten.Family
