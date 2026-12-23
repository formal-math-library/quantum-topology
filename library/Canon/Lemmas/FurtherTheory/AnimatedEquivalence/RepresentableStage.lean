import Canon.Lemmas.InfinityCat.CoherentBottom
import Canon.Lemmas.InfinityCat.DiscreteCoproductCone
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.RelativeNerveArrows
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SectionKan.Stage
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Representable functors to spaces as Kan extensions

Let `G` be a functor from a category `J` to Kan complexes and `x` a point of `G a` such that every
simplex of every value `G b` comes from `x` by exactly one arrow `a ⟶ b`.  On the category with a
further object below `a` the functor `G` has an extension by the point, and its values are the
colimits of the value at the further object.  So the extension is initial over that value.

## Main definitions and results

* `AnimatedEquivalence.belowFunctor G x`: the extension.
* `AnimatedEquivalence.isColimitOver_belowFunctor`: its values as colimits.
* `AnimatedEquivalence.isInitialOver_of_isColimitOver`: functors with such values are initial over
  their value at the further object.
* `AnimatedEquivalence.isInitialOver_belowFunctor`: the case of this extension.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat InfinityCat.SectionKan

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

/-- Kan complexes. -/
abbrev KanComplexes : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y

/-- **A Kan complex is the coproduct of points** that hit every simplex exactly once, for the
enrichment in simplicial sets. -/
theorem bijective_sComp_constSimplex_points {K : Type*} {n : K → KanComplexes.{u}}
    {X : KanComplexes.{u}} [∀ k c, Unique ((n k).obj.obj c)] (p : ∀ k, n k ⟶ X)
    (hp : ∀ c, Function.Bijective fun k => (p k).hom.app c default) (y : KanComplexes.{u})
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (w : (sHom X y).obj d) k =>
      CoherentNerve.sComp (CoherentNerve.constSimplex (p k) d) w := by
  refine ⟨fun w w' h => ?_, fun z => ?_⟩
  · refine Functor.functorHom_ext fun c φ => ?_
    ext v
    obtain ⟨k, rfl⟩ := (hp c).2 v
    exact congrArg (fun ψ : (sHom (n k) y).obj d => ψ.app c φ default) (congrFun h k)
  · let e : ∀ c, K ≃ X.obj.obj c := fun c => Equiv.ofBijective _ (hp c)
    have he : ∀ {c c' : SimplexCategoryᵒᵖ} (g : c ⟶ c') (v : X.obj.obj c),
        (e c').symm (X.obj.map g v) = (e c).symm v := fun {c c'} g v => by
      obtain ⟨k, rfl⟩ := (e c).surjective v
      refine (Equiv.symm_apply_eq _).2 ?_
      rw [Equiv.symm_apply_apply]
      exact (NatTrans.naturality_apply (p k).hom g default).symm.trans
        (congrArg _ (Unique.eq_default _))
    refine ⟨(show (sHom X y).obj d from
      { app := fun c φ => ↾fun v => (show (sHom (n ((e c).symm v)) y).obj d from
          z ((e c).symm v)).app c φ default
        naturality := fun {c c'} g φ => by
          ext v
          have key : ∀ k k' (_ : k' = k), (show (sHom (n k') y).obj d from z k').app c' (φ ≫ g)
              default = y.obj.map g ((show (sHom (n k) y).obj d from z k).app c φ default) := by
            rintro _ k rfl
            refine Eq.trans ?_ (ConcreteCategory.congr_hom
              ((show (sHom (n k) y).obj d from z k).naturality g φ) default)
            exact congrArg _ (Unique.eq_default _).symm
          exact key _ _ (he g v) }), ?_⟩
    funext k
    refine Functor.functorHom_ext fun c φ => ?_
    ext v
    obtain rfl : v = default := Unique.eq_default _
    have key : ∀ k', k' = k → (show (sHom (n k') y).obj d from z k').app c φ default =
        (show (sHom (n k) y).obj d from z k).app c φ default := by
      rintro _ rfl
      rfl
    exact key _ ((e c).symm_apply_apply k)

variable {J : Type (u + 1)} [SmallCategory J]

/-- The class of the identities of a category. -/
def identityArrows (J : Type (u + 1)) [SmallCategory J] : MorphismProperty J := fun b c f =>
  ∃ h : b = c, f = eqToHom h

instance : (identityArrows J).IsMultiplicative where
  id_mem _ := ⟨rfl, rfl⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, Category.comp_id _⟩

/-- The category with a further object below `a`, with one endomorphism. -/
abbrev BelowObject (a : J) : Type (u + 1) :=
  Stage (fun b : J => b = a) (identityArrows J)

variable {a : J} (G : J ⥤ KanComplexes.{u}) {pt : KanComplexes.{u}} (x : pt ⟶ G.obj a)

open CoherentNerve.BottomTransfer (bottomObj)

/-- The arrows of the functor with the further value. -/
def belowMap (ε ε' : Fin 2) (h : ε ≤ ε') {b c : J} (hb : ε = 0 → b = a) (f : b ⟶ c) :
    bottomObj pt ε (G.obj b) ⟶ bottomObj pt ε' (G.obj c) :=
  match ε, ε', h, hb with
  | 0, 0, _, _ => 𝟙 pt
  | 0, 1, _, hb => x ≫ G.map (eqToHom (hb rfl).symm ≫ f)
  | 1, 0, h, _ => absurd h (by decide)
  | 1, 1, _, _ => G.map f

/-- The functor `G` with the further value `pt`, mapped to `G a` by `x`. -/
def belowFunctor : BelowObject a ⥤ KanComplexes.{u} where
  obj s := bottomObj pt s.time (G.obj s.obj)
  map {s t} f := belowMap G x s.time t.time f.2.1 s.mem f.1
  map_id := by
    rintro ⟨b, ε, hb⟩
    fin_cases ε
    · rfl
    · exact G.map_id b
  map_comp := by
    have key : ∀ {ε ε' : Fin 2}, ε = 1 → ε' = 0 → ¬ ε ≤ ε' := by
      rintro _ _ rfl rfl
      decide
    rintro ⟨b, ε, hb⟩ ⟨c, ε', hc⟩ ⟨d, ε'', hd⟩ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
    fin_cases ε <;> fin_cases ε' <;> fin_cases ε''
    · exact (Category.comp_id _).symm
    · obtain ⟨h, rfl⟩ := hf' rfl
      obtain rfl : b = c := h
      change x ≫ G.map (eqToHom (hb rfl).symm ≫ 𝟙 b ≫ g) =
        𝟙 pt ≫ x ≫ G.map (eqToHom (hb rfl).symm ≫ g)
      rw [Category.id_comp, Category.id_comp]
    · exact absurd hg (key rfl rfl)
    · change x ≫ G.map (eqToHom (hb rfl).symm ≫ f ≫ g) =
        (x ≫ G.map (eqToHom (hb rfl).symm ≫ f)) ≫ G.map g
      rw [Category.assoc, ← G.map_comp, Category.assoc]
    · exact absurd hf (key rfl rfl)
    · exact absurd hf (key rfl rfl)
    · exact absurd hg (key rfl rfl)
    · exact G.map_comp f g

variable (a) in
/-- The class of the further object. -/
abbrev IsFurther : BelowObject a → Prop :=
  Stage.IsBottom (fun b : J => b = a) (identityArrows J)

/-- The arrow out of `a` of an object over `s`. -/
def arrowOf {s : BelowObject a} (k : KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) :
    a ⟶ s.obj :=
  eqToHom (k.left.obj.mem k.left.property).symm ≫ k.hom.1

theorem injective_arrowOf {s : BelowObject a} : Function.Injective (arrowOf (s := s)) := by
  rintro ⟨⟨⟨b, ε, hb⟩, h⟩, ⟨⟨⟩⟩, f, hf⟩ ⟨⟨⟨b', ε', hb'⟩, h'⟩, ⟨⟨⟩⟩, f', hf'⟩ e
  obtain rfl : ε = 0 := h
  obtain rfl : ε' = 0 := h'
  obtain rfl : b = a := hb rfl
  obtain rfl : b' = b := hb' rfl
  obtain rfl : f = f' := (cancel_epi (eqToHom _)).1 e
  rfl

/-- The objects over an object of `J` are the arrows to it from `a`. -/
theorem bijective_arrowOf {s : BelowObject a} (hs : ¬ IsFurther a s) :
    Function.Bijective (arrowOf (s := s)) :=
  ⟨injective_arrowOf, fun f =>
    let y : ObjectProperty.FullSubcategory (IsFurther a) := ⟨⟨a, 0, fun _ => rfl⟩, rfl⟩
    ⟨CostructuredArrow.mk (S := ObjectProperty.ι (IsFurther a)) (Y := y)
      (show (ObjectProperty.ι (IsFurther a)).obj y ⟶ s from
        ⟨f, Fin.zero_le _, fun h => absurd h hs⟩), Category.id_comp f⟩⟩

/-- The objects over an object have no arrows but identities. -/
theorem eq_of_hom {s : BelowObject a} {k k' : KanExtension.Below.{u + 1, u + 1} (IsFurther a) s}
    (φ : k ⟶ k') : k = k' := by
  refine injective_arrowOf ?_
  obtain ⟨h, e⟩ := φ.left.hom.2.2 k'.left.property
  have w : φ.left.hom.1 ≫ k'.hom.1 = k.hom.1 := congrArg Subtype.val (CostructuredArrow.w φ)
  rw [arrowOf, arrowOf, ← w, e, eqToHom_trans_assoc]

instance {s : BelowObject a} : Quiver.IsThin (KanExtension.Below.{u + 1, u + 1} (IsFurther a) s) :=
  fun k k' => ⟨fun φ ψ => CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (Stage.hom_ext (by
      obtain ⟨h, e⟩ := φ.left.hom.2.2 k'.left.property
      obtain ⟨h', e'⟩ := ψ.left.hom.2.2 k'.left.property
      exact e.trans e'.symm)))⟩

open CoherentNerve in
/-- The functor has colimit cones at the objects of `J`. -/
theorem isColimitOver_belowFunctor [∀ b, Nonempty (a ⟶ b)] [∀ c, Unique (pt.obj.obj c)]
    [SSet.Quasicategory (SimplicialNerve KanComplexes.{u})]
    (hx : ∀ b c, Function.Bijective fun f : a ⟶ b => (x ≫ G.map f).hom.app c default)
    (s : BelowObject a) (hs : ¬ IsFurther a s) :
    NerveCone.IsColimitOver (Limits.terminal.from (SimplicialNerve KanComplexes.{u}))
      (nerveMap (KanExtension.cone.{u + 1, u + 1} (IsFurther a) (ComposableArrows.mk₀ s)) ≫
        nerveToCoherent (belowFunctor G x)) := by
  obtain ⟨b, ε, hb⟩ := s
  obtain rfl : ε = 1 := Fin.eq_one_of_ne_zero _ hs
  let f : KanExtension.Below.{u + 1, u + 1} (IsFurther a)
      ((ComposableArrows.mk₀ (⟨b, 1, hb⟩ : BelowObject a)).obj 0) → (a ⟶ b) := arrowOf
  have hf : Function.Bijective f := bijective_arrowOf hs
  have : Nonempty (KanExtension.Below.{u + 1, u + 1} (IsFurther a)
      ((ComposableArrows.mk₀ (⟨b, 1, hb⟩ : BelowObject a)).obj 0)) :=
    ⟨(hf.2 (Classical.arbitrary (a ⟶ b))).choose⟩
  refine CoherentNerve.Coproduct.isColimitOver_of_legs eq_of_hom (n := fun _ => pt)
    (n' := G.obj b) (fun k => x ≫ G.map (f k))
    (bijective_sComp_constSimplex_points _ fun c => (hx b c).comp hf) fun k => ?_
  obtain ⟨⟨⟨c, ε, hc⟩, h⟩, ⟨⟨⟩⟩, g⟩ := k
  obtain rfl : ε = 0 := h
  refine congrArg CoherentNerve.ofOrderFunctor (congrArg (CoherentNerve.down.{u} 1 ⋙ ·) ?_)
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun φ => (belowFunctor G x).map φ) (Category.comp_id g)

variable (a) in
/-- The further object, as a vertex. -/
abbrev further : (nerve (BelowObject a)) _⦋0⦌ :=
  ComposableArrows.mk₀ ⟨a, 0, fun _ => rfl⟩

theorem eq_further {s : BelowObject a} (hs : IsFurther a s) : s = ⟨a, 0, fun _ => rfl⟩ :=
  Stage.ext (s.mem hs) hs

theorem subsingleton_hom_of_isFurther {s t : BelowObject a} (ht : IsFurther a t) :
    Subsingleton (s ⟶ t) :=
  ⟨fun f g => Stage.hom_ext (by
    obtain ⟨h, e⟩ := f.2.2 ht
    obtain ⟨h', e'⟩ := g.2.2 ht
    exact e.trans e'.symm)⟩

/-- A chain in the further object is constant. -/
theorem eq_const_of_isFurther {d : SimplexCategoryᵒᵖ}
    (z : ComposableArrows (BelowObject a) d.unop.len) (hz : ∀ i, IsFurther a (z.obj i)) :
    (z : (nerve (BelowObject a)).obj d) =
      (nerve (BelowObject a)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (further a) :=
  CategoryTheory.Functor.ext (fun i => eq_further (hz i)) fun _ j _ =>
    (subsingleton_hom_of_isFurther (hz j)).elim _ _

open MonoidalCategory CartesianMonoidalCategory in
/-- **A functor with colimit cones at the objects of `J` is initial over its value at the further
object.** -/
theorem isInitialOver_of_isColimitOver {X : SSet.{u + 1}} [SSet.Quasicategory X]
    {F : nerve (BelowObject a) ⟶ X}
    (hF : ∀ s, ¬ IsFurther a s → NerveCone.IsColimitOver (Limits.terminal.from X)
      (nerveMap (KanExtension.cone.{u + 1, u + 1} (IsFurther a) (ComposableArrows.mk₀ s)) ≫ F)) :
    IsInitialOver (SSet.evalAt X (further a)) (SSet.diagramVertex F) := by
  intro n σ τ hστ hσ
  let P := MonoidalClosed.uncurry σ
  have hP : lift (SSet.const (further a)) (𝟙 _) ≫ P = ∂Δ[n + 1].ι ≫ τ :=
    (comp_evalAt σ _).symm.trans hστ
  obtain ⟨g, hg, hgτ, -⟩ := KanExtension.exists_extension_of_isColimitOver.{u + 1, u + 1}
    (IsFurther a) (q := Limits.terminal.from X) (Limits.terminal.from _) P (snd _ _ ≫ τ)
    (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
    (by
      ext d ⟨z, s⟩
      exact (congrArg (fun w => P.app d (w, s)) (eq_const_of_isFurther z.1 z.2)).trans
        (congrArg (fun φ => φ.app d s) hP))
    (fun b hb => by
      rw [← SSet.homOfVertex_app, hσ, SSet.homOfVertex_diagramVertex_eq]
      exact hF b hb)
  refine ⟨MonoidalClosed.curry g, MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, hg]
  · rw [SSet.curry_comp_evalAt]
    ext d s
    exact congrArg (fun φ => φ.app d ((⟨(nerve (BelowObject a)).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (further a), fun _ => rfl⟩ :
        (KanExtension.chainsIn.{u + 1, u + 1} fun b : (BelowObject a)ᵒᵖ => IsFurther a b.unop :
          SSet.{u + 1}).obj d), s)) hgτ

/-- **The functor is initial over its value at the further object.** -/
theorem isInitialOver_belowFunctor [∀ b, Nonempty (a ⟶ b)] [∀ c, Unique (pt.obj.obj c)]
    [SSet.Quasicategory (SimplicialNerve KanComplexes.{u})]
    (hx : ∀ b c, Function.Bijective fun f : a ⟶ b => (x ≫ G.map f).hom.app c default) :
    IsInitialOver (SSet.evalAt (SimplicialNerve KanComplexes.{u}) (further a))
      (SSet.diagramVertex (CoherentNerve.nerveToCoherent (belowFunctor G x))) :=
  isInitialOver_of_isColimitOver (isColimitOver_belowFunctor G x hx)

end FurtherTheory.AnimatedEquivalence
