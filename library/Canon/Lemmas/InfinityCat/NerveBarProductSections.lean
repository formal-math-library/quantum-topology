import Canon.Lemmas.InfinityCat.NerveBarConstants
import Canon.Lemmas.InfinityCat.RelativeNerveConstants

/-!
# Sections of a relative nerve whose values are families of modules

Let the values of a diagram of simplicial sets be, naturally, the families of values of simplicial
diagrams of modules `G a`.  Then the sections over the nerve of its relative nerve are the
families of sections of the `G a`, and constants that correspond to constants of the `G a` give a
weak equivalence to the sections when those are acyclic and constant at some object.

## Main definitions and results

* `InfinityCat.RelativeNerve.valueDiagram`: the underlying sets of a diagram of modules.
* `InfinityCat.RelativeNerve.toProductSections`: sections as families of sections.
* `InfinityCat.RelativeNerve.isWeakEquivalence_constantsOver_of_values`.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat.Monadicity DerivedGeometry CategoryTheory.SimplicialObject Abelian

noncomputable section

namespace InfinityCat.RelativeNerve

open Export (relativeNerve)

variable {k : Type u} [Ring k] {I : Type (u + 1)} [SmallCategory I]

/-- The underlying simplicial sets of the values of a diagram of modules. -/
def valueDiagram (G : SimplicialObject (I ⥤ ModuleCat.{u + 1} k)) : I ⥤ SSet.{u + 1} where
  obj i := setOf (valuesAt G i)
  map g := setMap (valuesRestrict G g)
  map_id i := by
    ext d x
    exact congr($((G.obj d).map_id i) x)
  map_comp g g' := by
    ext d x
    exact congr($((G.obj d).map_comp g g') x)

section Product

variable {ι : Type u} (A : ι → SimplicialObject AddCommGrpCat.{u + 1})

/-- A product of simplicial groups, as families. -/
def familyGroup : SimplicialObject AddCommGrpCat.{u + 1} where
  obj n := AddCommGrpCat.of (∀ a, (A a).obj n)
  map φ := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun z a => (A a).map φ (z a))
      fun z z' => funext fun a => map_add ((A a).map φ).hom (z a) (z' a))
  map_id n := by
    refine AddCommGrpCat.ext fun z => funext fun a => ?_
    exact congr($((A a).map_id n) (z a))
  map_comp φ ψ := by
    refine AddCommGrpCat.ext fun z => funext fun a => ?_
    exact congr($((A a).map_comp φ ψ) (z a))

variable {A} {B : ι → SimplicialObject AddCommGrpCat.{u + 1}}

/-- A family of homomorphisms between products. -/
def familyMap (f : ∀ a, A a ⟶ B a) : familyGroup A ⟶ familyGroup B where
  app n := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun z a => (f a).app n (z a))
      fun z z' => funext fun a => map_add ((f a).app n).hom (z a) (z' a))
  naturality n n' φ := by
    ext z
    exact funext fun a => congr($((f a).naturality φ) (z a))

/-- A family has no faces exactly when its members have none. -/
theorem hasNoFaces_family_iff : ∀ {m : ℕ} (z : (familyGroup A) _⦋m⦌),
    HasNoFaces (A := familyGroup A) z ↔ ∀ a, HasNoFaces (A := A a) (z a)
  | 0, _ => iff_of_true trivial fun _ => trivial
  | _ + 1, _ => ⟨fun h a l => congrFun (h l) a, fun h l => funext fun a => h a l⟩

/-- A family bounds exactly when its members bound. -/
theorem bounds_family_iff {m : ℕ} (z : (familyGroup A) _⦋m⦌) :
    Bounds (A := familyGroup A) z ↔ ∀ a, Bounds (A := A a) (z a) := by
  refine ⟨fun ⟨e, he₀, he⟩ a => ⟨e a, congrFun he₀ a, fun l => congrFun (he l) a⟩, fun h => ?_⟩
  choose e he₀ he using h
  exact ⟨e, funext he₀, fun l => funext fun a => he a l⟩

/-- A family of homomorphisms bijective on classes is a weak equivalence of the products. -/
theorem isWeakEquivalence_familyMap (f : ∀ a, A a ⟶ B a)
    (hinj : ∀ a (m : ℕ) (x : (A a) _⦋m⦌), HasNoFaces (A := A a) x →
      Bounds (A := B a) ((f a).app _ x) → Bounds (A := A a) x)
    (hsurj : ∀ a (m : ℕ) (y : (B a) _⦋m⦌), HasNoFaces (A := B a) y →
      ∃ x : (A a) _⦋m⦌, HasNoFaces (A := A a) x ∧ Bounds (A := B a) (y - (f a).app _ x)) :
    HigherCat.IsWeakEquivalence (setMap (familyMap f)) := by
  refine isWeakEquivalence_setMap_of_classes _ (fun m x hx hfx => ?_) fun m y hy => ?_
  · exact (bounds_family_iff x).2 fun a =>
      hinj a m (x a) ((hasNoFaces_family_iff x).1 hx a) ((bounds_family_iff _).1 hfx a)
  · choose x hx hxy using fun a => hsurj a m (y a) ((hasNoFaces_family_iff y).1 hy a)
    exact ⟨x, (hasNoFaces_family_iff _).2 hx, (bounds_family_iff _).2 hxy⟩

end Product

section Sections

variable {ι : Type u} {G : ι → SimplicialObject (I ⥤ ModuleCat.{u + 1} k)}
  {P : I ⥤ SSet.{u + 1}} (v : ∀ a, P ⟶ valueDiagram (G a))

/-- The projection of the nerve times a simplex. -/
abbrev productBase (I : Type (u + 1)) [SmallCategory I] (n : SimplexCategory) :
    nerve I ⊗ stdSimplex.{u + 1}.obj n ⟶ nerve I :=
  fst (nerve I) _ ≫ 𝟙 _

/-- A chain over an object and an operator, as a simplex of the product over the object. -/
def pairSimplex {i : I} {m n : SimplexCategory} (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n) :
    OverSimplex (productBase I n) i m :=
  ⟨(x.simplex, stdSimplex.objEquiv.symm s), x.hom⟩

/-- Every simplex of the product over an object is such a pair. -/
theorem exists_pairSimplex_eq {i : I} {m n : SimplexCategory}
    (y : OverSimplex (productBase I n) i m) :
    ∃ (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n), pairSimplex x s = y := by
  obtain ⟨⟨a, t⟩, f⟩ := y
  obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  exact ⟨⟨a, f⟩, t, rfl⟩

/-- Restricting a pair restricts both. -/
theorem pairSimplex_restrict {i : I} {m m' n : SimplexCategory}
    (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n) (θ : m' ⟶ m) :
    (pairSimplex x s).restrict θ = pairSimplex (x.restrict θ) (θ ≫ s) :=
  rfl

variable {n : SimplexCategoryᵒᵖ}

/-- The value of a section at a chain over an object and an operator. -/
def sectionValue (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n)
    {i : I} {m : SimplexCategory} (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n.unop) :
    (P.obj i).obj (op m) :=
  ((sectionsEquiv (productBase I n.unop) P ⟨h.1, h.2⟩).app i).app (op m) (pairSimplex x s)

/-- The values of a section are natural in the object. -/
theorem map_sectionValue
    (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n) {i i' : I}
    (g : i ⟶ i') {m : SimplexCategory} (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n.unop) :
    (P.map g).app (op m) (sectionValue h x s) = sectionValue h ⟨x.simplex, x.hom ≫ g⟩ s :=
  (congr($(congr($((sectionsEquiv (productBase I n.unop) P ⟨h.1, h.2⟩).naturality g).app
    (op m))) (pairSimplex x s))).symm

/-- The values of a section are natural in the simplex. -/
theorem sectionValue_map
    (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n) {i : I}
    {m m' : SimplexCategory} (θ : m' ⟶ m) (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n.unop) :
    (P.obj i).map θ.op (sectionValue h x s) = sectionValue h (x.restrict θ) (θ ≫ s) :=
  (NatTrans.naturality_apply ((sectionsEquiv (productBase I n.unop) P ⟨h.1, h.2⟩).app i) θ.op
    (pairSimplex x s)).symm

/-- The values of a restricted section. -/
theorem sectionValue_restrict {n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n')
    (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n) {i : I}
    {m : SimplexCategory} (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n'.unop) :
    sectionValue ((InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).map φ h) x s =
      sectionValue h x (s ≫ φ.unop) :=
  rfl

/-- The section of the diagram `G a` of a section. -/
def componentSection (a : ι)
    (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n) :
    (sectionsGroup (G a)).obj (op n.unop) :=
  descBarTimes (fun m i x s => ((v a).app i).app (op m) (sectionValue h x s))
    (fun m _ i' g x s =>
      (congr($(congr($((v a).naturality g).app (op m))) (sectionValue h x s))).symm.trans
        (congrArg (((v a).app i').app (op m)) (map_sectionValue h g x s)))
    fun _ m' θ i x s =>
      (NatTrans.naturality_apply ((v a).app i) θ.op (sectionValue h x s)).symm.trans
      (congrArg (((v a).app i).app (op m')) (sectionValue_map h θ x s))

/-- The values of a component. -/
theorem value_componentSection (a : ι)
    (h : (InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P)).obj n) {i : I}
    {m : SimplexCategory} (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n.unop) :
    value (componentSection v a h) x s = ((v a).app i).app (op m) (sectionValue h x s) :=
  descBarTimes_gen _ _ _ x s

/-- **A section of the relative nerve, as a family of sections.** -/
def toProductSections :
    InfinityCat.mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P) ⟶
      setOf (familyGroup fun a => sectionsGroup (G a)) where
  app _ := ↾fun h a => componentSection v a h
  naturality n n' φ := by
    ext h
    refine funext fun a => section_ext fun m i x s => ?_
    refine (value_componentSection v a _ x s).trans (Eq.trans ?_
      (value_map φ.unop (componentSection v a h) x s).symm)
    exact (value_componentSection v a h x (s ≫ φ.unop)).symm

variable (hv : ∀ (i : I) (d : SimplexCategoryᵒᵖ),
  Function.Bijective fun (x : (P.obj i).obj d) a => ((v a).app i).app d x)

include hv in
/-- Values agree when all their components do. -/
theorem value_ext {i : I} {d : SimplexCategoryᵒᵖ} {x y : (P.obj i).obj d}
    (h : ∀ a, ((v a).app i).app d x = ((v a).app i).app d y) : x = y :=
  (hv i d).1 (funext h)

include hv in
/-- Every family of sections comes from exactly one section. -/
theorem toProductSections_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toProductSections v).app n) := by
  refine ⟨fun h h' e => ?_, fun z => ?_⟩
  · refine Subtype.ext ?_
    have e' : sectionsEquiv (productBase I n.unop) P ⟨h.1, h.2⟩ =
        sectionsEquiv (productBase I n.unop) P ⟨h'.1, h'.2⟩ := by
      refine NatTrans.ext (funext fun i => ?_)
      ext d y
      obtain ⟨x, s, rfl⟩ := exists_pairSimplex_eq y
      refine value_ext v hv fun a => ?_
      exact (value_componentSection v a h x s).symm.trans
        ((congrArg (fun w => value w x s) (congrFun e a)).trans (value_componentSection v a h' x s))
    exact congrArg Subtype.val ((sectionsEquiv (productBase I n.unop) P).injective e')
  · have hex : ∀ (i : I) (m : SimplexCategory) (y : OverSimplex (productBase I n.unop) i m),
        ∃ p : (P.obj i).obj (op m), ∀ a, ((v a).app i).app (op m) p =
          value (j := n.unop) (z a) ⟨y.simplex.1, y.hom⟩ (stdSimplex.objEquiv y.simplex.2) :=
      fun i m y => ((hv i (op m)).2 fun a =>
        value (j := n.unop) (z a) ⟨y.simplex.1, y.hom⟩ (stdSimplex.objEquiv y.simplex.2)).imp
          fun _ hp a => congrFun hp a
    choose w hw using hex
    let α : overSimplices (productBase I n.unop) ⟶ P :=
      { app := fun i =>
          { app := fun d => ↾fun y => w i d.unop y
            naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => by
              refine value_ext v hv fun a => ?_
              obtain ⟨x, s, rfl⟩ := exists_pairSimplex_eq y
              refine (hw i d'.unop _ a).trans (Eq.trans ?_
                (NatTrans.naturality_apply ((v a).app i) θ _).symm)
              refine Eq.trans ?_
                (congrArg ((valuesAt (G a) i).map θ) (hw i d.unop (pairSimplex x s) a)).symm
              exact ((congrArg₂ (fun x' s' => value (j := n.unop) (z a) x' s')
                (rfl : OverSimplex.mk _ _ = x.restrict θ.unop)
                (Equiv.apply_symm_apply _ _)).trans
                (map_value (j := n.unop) (z a) θ.unop x s).symm).trans
                (congrArg (fun s' => ((G a).map θ).app i (value (j := n.unop) (z a) x s'))
                  (Equiv.apply_symm_apply _ _).symm) }
        naturality := fun i i' g => by
          ext d y
          refine value_ext v hv fun a => ?_
          refine (hw i' d.unop _ a).trans (Eq.trans ?_
            (congr($(congr($((v a).naturality g).app d)) (w i d.unop y))).symm)
          refine Eq.trans ?_ (congrArg ((valuesRestrict (G a) g).app d) (hw i d.unop y a)).symm
          exact (obj_map_value (j := n.unop) (z a) g (n := d.unop) ⟨y.simplex.1, y.hom⟩
            (stdSimplex.objEquiv y.simplex.2)).symm }
    let σ := (sectionsEquiv (productBase I n.unop) P).symm α
    refine ⟨⟨σ.1, σ.2⟩, funext fun a => section_ext fun m i x s => ?_⟩
    refine (value_componentSection v a ⟨σ.1, σ.2⟩ x s).trans ?_
    have hσ : sectionsEquiv (productBase I n.unop) P ⟨σ.1, σ.2⟩ = α :=
      (sectionsEquiv (productBase I n.unop) P).apply_symm_apply α
    refine (congrArg (((v a).app i).app (op m))
      (congrArg (fun τ => (τ.app i).app (op m) (pairSimplex x s)) hσ)).trans ?_
    exact (hw i m (pairSimplex x s) a).trans
      (congrArg (fun s' => value (j := n.unop) (z a) x s') (Equiv.apply_symm_apply _ _))

variable {B₀ : SSet.{u + 1}} {c : (Functor.const I).obj B₀ ⟶ P}
  {B : ι → SimplicialObject (ModuleCat.{u + 1} k)} {cG : ∀ a, B a ⋙ Functor.const I ⟶ G a}
  {α : B₀ ⟶ setOf (familyGroup fun a => groupOf.{u, u + 1} (B a))}

/-- The values of a constant. -/
theorem sectionValue_constantsOver (b : B₀.obj n) {i : I} {m : SimplexCategory}
    (x : OverSimplex (𝟙 (nerve I)) i m) (s : m ⟶ n.unop) :
    sectionValue ((constantsOver c).app n b) x s = (c.app i).app (op m) (B₀.map s.op b) := by
  let g : nerve I ⊗ stdSimplex.{u + 1}.obj n.unop ⟶ nerve I ⊗ B₀ :=
    nerve I ◁ SSet.yonedaEquiv.symm b
  have h₁ : (Family.ofHom (g ≫ (constantFamily c).toHom)
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (constantFamily c).toHom_proj))).val m
        (x.simplex, stdSimplex.objEquiv.symm s) =
      (c.app (lastObj (𝟙 (nerve I)) x.simplex)).app (op m) (B₀.map s.op b) :=
    (Family.ofHom_comp (constantFamily c).toHom (constantFamily c).toHom_proj g m _).trans
      (congrArg (fun φ => φ.val m (g.app (op m) (x.simplex, stdSimplex.objEquiv.symm s)))
        (constantFamily c).ofHom_toHom)
  refine (congrArg ((P.map x.hom).app (op m)) h₁).trans ?_
  exact (congr($(congr($(c.naturality x.hom).app (op m))) (B₀.map s.op b))).symm

variable (hc : ∀ (a : ι) (i : I) (d : SimplexCategoryᵒᵖ) (b : B₀.obj d),
  ((v a).app i).app d ((c.app i).app d b) = (constantValue (cG a) i).app d (α.app d b a))

include hc in
/-- The constants correspond to the families of constant sections. -/
theorem constantsOver_toProductSections :
    constantsOver c ≫ toProductSections v =
      α ≫ setMap (familyMap fun a => constantSections (cG a)) := by
  ext n b
  refine funext fun a => section_ext fun m i x s => ?_
  refine (value_componentSection v a ((constantsOver c).app n b) x s).trans
    ((congrArg (((v a).app i).app (op m)) (sectionValue_constantsOver b x s)).trans
      ((hc a i (op m) (B₀.map s.op b)).trans (Eq.trans ?_
        (value_constantSection (cG a) (α.app n b a) x s).symm)))
  exact congrArg ((constantValue (cG a) i).app (op m))
    (congrFun (NatTrans.naturality_apply α s.op b) a)

variable [HasExt.{u + 1} (I ⥤ ModuleCat.{u + 1} k)]

include hv hc in
/-- **Constants into the sections are a weak equivalence**, when they correspond to constants of
acyclic diagrams of modules. -/
theorem isWeakEquivalence_constantsOver_of_values [IsIso α] {i₀ : I}
    (hG : ∀ a, IsAcyclicAt.{u + 1} (G a) i₀) (hconst : ∀ a, IsConstantAt (cG a) i₀) :
    HigherCat.IsWeakEquivalence (constantsOver c) := by
  have : ∀ n, IsIso ((toProductSections v).app n) := fun n =>
    (isIso_iff_bijective _).2 (toProductSections_bijective v hv n)
  have : IsIso (toProductSections v) := NatIso.isIso_of_isIso_app _
  refine (HigherCat.isWeakEquivalence_of_isIso (toProductSections v)).of_comp_right ?_
  rw [constantsOver_toProductSections v hc]
  exact (HigherCat.isWeakEquivalence_of_isIso α).comp
    (isWeakEquivalence_familyMap _ (fun a => (hconst a).bounds_constantSections)
      fun a => exists_constantSections_bounds (cG a) (hG a) (hconst a))

end Sections

end InfinityCat.RelativeNerve

end
