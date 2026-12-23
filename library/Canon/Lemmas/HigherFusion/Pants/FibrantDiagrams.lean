/-
Restriction maps of injectively fibrant diagrams.
-/
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Restriction maps of injectively fibrant diagrams

An injectively fibrant diagram `Z` on a product `C × E` has, over every object of `C`, a diagram on
`E`. Maps to it extend along levelwise trivial cofibrations, with given images over a part of `C`.

## Main results

* `HigherFusion.Pants.exists_extension_rel`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat

noncomputable section

namespace HigherFusion.Pants

variable {C : Type*} [Category.{0} C] {E : Type*} [Category E] {c₀ : C} {B : E ⥤ SSet.{u}}

variable (B) in
/-- The diagram with, over `(c, e)`, a part of `B e` for every morphism from `c₀` to `c`. -/
def copies (S : ∀ {c : C}, (c₀ ⟶ c) → ∀ e : E, (B.obj e).Subcomplex)
    (hS : ∀ {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c') {e e' : E} (f : e ⟶ e') {l} (b : (B.obj e).obj l),
      b ∈ (S s e).obj l → (B.map f).app l b ∈ (S (s ≫ g) e').obj l) : C × E ⥤ SSet.{u} where
  obj d :=
    { obj l := {x : (c₀ ⟶ d.1) × (B.obj d.2).obj l // x.2 ∈ (S x.1 d.2).obj l}
      map θ := ↾fun x => ⟨(x.1.1, (B.obj d.2).map θ x.1.2), (S x.1.1 d.2).map θ x.2⟩
      map_id l := ConcreteCategory.hom_ext _ _ fun x => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        exacts [rfl, congrArg (fun t => t x.1.2) ((B.obj d.2).map_id l)]
      map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        exacts [rfl, congrArg (fun t => t x.1.2) ((B.obj d.2).map_comp θ θ')] }
  map g :=
    { app l := ↾fun x => ⟨(x.1.1 ≫ g.1, (B.map g.2).app l x.1.2), hS x.1.1 g.1 g.2 _ x.2⟩
      naturality l l' θ := ConcreteCategory.hom_ext _ _ fun x => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        exacts [rfl, NatTrans.naturality_apply (B.map g.2) θ x.1.2] }
  map_id d := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    exacts [Category.comp_id _, congrArg (fun t => t.app l x.1.2) (B.map_id d.2)])
  map_comp g g' := NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    exacts [(Category.assoc _ _ _).symm, congrArg (fun t => t.app l x.1.2) (B.map_comp g.2 g'.2)])

variable {S S' : ∀ {c : C}, (c₀ ⟶ c) → ∀ e : E, (B.obj e).Subcomplex}
  {hS : ∀ {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c') {e e' : E} (f : e ⟶ e') {l} (b : (B.obj e).obj l),
    b ∈ (S s e).obj l → (B.map f).app l b ∈ (S (s ≫ g) e').obj l}
  {hS' : ∀ {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c') {e e' : E} (f : e ⟶ e') {l} (b : (B.obj e).obj l),
    b ∈ (S' s e).obj l → (B.map f).app l b ∈ (S' (s ≫ g) e').obj l}

/-- The parts of `B e` over all morphisms. -/
def copiesSum (d : C × E) :
    sigmaSSet (fun s : ULift.{u} (c₀ ⟶ d.1) => (S s.down d.2 : SSet.{u})) ⟶
      (copies B S hS).obj d where
  app l := ↾fun x => ⟨(x.1.down, x.2.1), x.2.2⟩

instance (d : C × E) : IsIso (copiesSum (hS := hS) d) := by
  have (l : SimplexCategoryᵒᵖ) : IsIso ((copiesSum (hS := hS) d).app l) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun x => ⟨⟨⟨x.1.1⟩, x.1.2, x.2⟩, rfl⟩⟩
    obtain ⟨⟨s⟩, b, hb⟩ := x
    obtain ⟨⟨s'⟩, b', hb'⟩ := y
    cases congrArg (fun z => z.1) h
    rfl
  exact NatIso.isIso_of_isIso_app _

/-- The inclusion of smaller parts. -/
def copiesMap (h : ∀ {c : C} (s : c₀ ⟶ c) (e : E), S s e ≤ S' s e) :
    copies B S hS ⟶ copies B S' hS' where
  app d := { app l := ↾fun x => ⟨x.1, h x.1.1 d.2 l x.2⟩ }

theorem mono_copiesMap (h : ∀ {c : C} (s : c₀ ⟶ c) (e : E), S s e ≤ S' s e) :
    Mono (copiesMap (hS := hS) (hS' := hS') h) := by
  have (d : C × E) (l) : Mono (((copiesMap (hS := hS) (hS' := hS') h).app d).app l) :=
    (mono_iff_injective _).2 fun x y hxy => Subtype.ext (congrArg (fun z => z.1) hxy :)
  have (d : C × E) : Mono ((copiesMap (hS := hS) (hS' := hS') h).app d) :=
    NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The inclusion is a weak equivalence if those of the parts are. -/
theorem isWeakEquivalence_copiesMap (h : ∀ {c : C} (s : c₀ ⟶ c) (e : E), S s e ≤ S' s e)
    (hw : ∀ {c : C} (s : c₀ ⟶ c) (e : E), IsWeakEquivalence (SSet.Subcomplex.homOfLE (h s e)))
    (d : C × E) : IsWeakEquivalence ((copiesMap (hS := hS) (hS' := hS') h).app d) := by
  refine .of_comp_left (isWeakEquivalence_of_isIso (copiesSum (hS := hS) d)) ?_
  exact (isWeakEquivalence_sigmaMap _ fun s => hw s.down d.2).comp
    (isWeakEquivalence_of_isIso (copiesSum (hS := hS') d))

/-- **Maps to an injectively fibrant diagram extend** along levelwise trivial cofibrations, with
given images over a part of `C`. -/
theorem exists_extension_rel {Z : C ⥤ E ⥤ SSet.{u}}
    (hZ : Published3.IsInjectivelyFibrant (Functor.uncurry.obj Z)) {A : E ⥤ SSet.{u}} (i : A ⟶ B)
    [Mono i] (hi : ∀ e, IsWeakEquivalence (i.app e)) (Q : ∀ {c : C}, (c₀ ⟶ c) → Prop)
    (hQ : ∀ {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c'), Q s → Q (s ≫ g)) (u : A ⟶ Z.obj c₀)
    (v : ∀ {c : C} (s : c₀ ⟶ c), Q s → (B ⟶ Z.obj c))
    (hv : ∀ {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c') (h : Q s), v (s ≫ g) (hQ s g h) = v s h ≫ Z.map g)
    (hu : ∀ {c : C} (s : c₀ ⟶ c) (h : Q s), i ≫ v s h = u ≫ Z.map s) :
    ∃ w : B ⟶ Z.obj c₀, i ≫ w = u ∧ ∀ {c : C} (s : c₀ ⟶ c) (h : Q s), w ≫ Z.map s = v s h := by
  classical
  let S {c : C} (s : c₀ ⟶ c) (e : E) : (B.obj e).Subcomplex :=
    if Q s then ⊤ else SSet.Subcomplex.range (i.app e)
  have hx {c : C} {s : c₀ ⟶ c} {e : E} {l} {b : (B.obj e).obj l} :
      b ∈ (S s e).obj l ↔ Q s ∨ ∃ a, (i.app e).app l a = b := by
    by_cases h : Q s
    · simp [S, h]
    · simp [S, h]
  have hS {c c' : C} (s : c₀ ⟶ c) (g : c ⟶ c') {e e' : E} (f : e ⟶ e') {l} (b : (B.obj e).obj l)
      (h : b ∈ (S s e).obj l) : (B.map f).app l b ∈ (S (s ≫ g) e').obj l := by
    rw [hx] at h ⊢
    obtain h | ⟨a, rfl⟩ := h
    · exact .inl (hQ s g h)
    · exact .inr ⟨(A.map f).app l a, congrArg (fun t => t.app l a) (i.naturality f)⟩
  have hw {c : C} (s : c₀ ⟶ c) (e : E) : IsWeakEquivalence (S s e).ι := by
    by_cases h : Q s
    · rw [show S s e = ⊤ from if_pos h]
      exact isWeakEquivalence_of_isIso _
    · rw [show S s e = SSet.Subcomplex.range (i.app e) from if_neg h]
      exact .of_comp_left (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (i.app e))) (hi e)
  have hi' {e : E} {l} : Function.Injective ((i.app e).app l) :=
    (mono_iff_injective _).1 inferInstance
  have ht (d : C × E) (l) (x : ((copies B S hS).obj d).obj l) : ∃ z : ((Z.obj d.1).obj d.2).obj l,
      (∀ h : Q x.1.1, z = ((v x.1.1 h).app d.2).app l x.1.2) ∧
        ∀ a, (i.app d.2).app l a = x.1.2 →
          z = ((Z.map x.1.1).app d.2).app l ((u.app d.2).app l a) := by
    have h₁ (h : Q x.1.1) (a) := congrArg (fun t => (t.app d.2).app l a) (hu x.1.1 h)
    obtain h | ⟨a, ha⟩ := hx.1 x.2
    · refine ⟨((v x.1.1 h).app d.2).app l x.1.2, fun _ => rfl, fun a ha => ?_⟩
      rw [← ha]
      exact h₁ h a
    · refine ⟨((Z.map x.1.1).app d.2).app l ((u.app d.2).app l a), fun h => ?_, fun a' ha' => ?_⟩
      · rw [← ha]
        exact (h₁ h a).symm
      · rw [hi' (ha.trans ha'.symm)]
  choose t ht using ht
  let T : copies B S hS ⟶ Functor.uncurry.obj Z :=
    { app d :=
        { app l := ↾t d l
          naturality l l' θ := by
            ext x
            obtain h | ⟨a, ha⟩ := hx.1 x.2
            · exact ((ht d l' _).1 h).trans
                ((NatTrans.naturality_apply ((v x.1.1 h).app d.2) θ _).trans
                  (congrArg (((Z.obj d.1).obj d.2).map θ) ((ht d l x).1 h)).symm)
            · exact ((ht d l' (((copies B S hS).obj d).map θ x)).2 ((A.obj d.2).map θ a)
                ((NatTrans.naturality_apply (i.app d.2) θ a).trans
                  (congrArg ((B.obj d.2).map θ) ha))).trans
                ((NatTrans.naturality_apply ((u ≫ Z.map x.1.1).app d.2) θ a).trans
                  (congrArg (((Z.obj d.1).obj d.2).map θ) ((ht d l x).2 a ha)).symm) }
      naturality d d' g := by
        ext l x
        obtain h | ⟨a, ha⟩ := hx.1 x.2
        · refine ((ht d' l _).1 (hQ x.1.1 g.1 h)).trans (Eq.trans ?_ (congrArg
            (((Functor.uncurry.obj Z).map g).app l) ((ht d l x).1 h)).symm)
          exact (congrArg (fun t => (t.app d'.2).app l ((B.map g.2).app l x.1.2))
            (hv x.1.1 g.1 h)).trans (congrArg (fun t => t.app l x.1.2)
              ((v x.1.1 h ≫ Z.map g.1).naturality g.2))
        · refine ((ht d' l (((copies B S hS).map g).app l x)).2 ((A.map g.2).app l a)
            ((congrArg (fun t => t.app l a) (i.naturality g.2)).trans
              (congrArg ((B.map g.2).app l) ha))).trans (Eq.trans ?_ (congrArg
                (((Functor.uncurry.obj Z).map g).app l) ((ht d l x).2 a ha)).symm)
          have e := congrArg (fun t => t.app l a) ((u ≫ Z.map (x.1.1 ≫ g.1)).naturality g.2)
          refine e.trans ?_
          rw [Z.map_comp]
          rfl }
  obtain ⟨G, hG⟩ := @hZ _ _ (copiesMap (hS := hS) (S' := fun _ _ => ⊤)
    (hS' := fun _ _ _ _ _ _ _ _ => trivial) fun _ _ => le_top) (mono_copiesMap _)
      (isWeakEquivalence_copiesMap _ fun s e => .of_comp_right
        (isWeakEquivalence_of_isIso (⊤ : (B.obj e).Subcomplex).ι) (hw s e)) T
  let w : B ⟶ Z.obj c₀ :=
    { app e :=
        { app l := ↾fun b => (G.app (c₀, e)).app l ⟨(𝟙 _, b), trivial⟩
          naturality l l' θ := by
            ext b
            exact NatTrans.naturality_apply (G.app (c₀, e)) θ ⟨(𝟙 _, b), trivial⟩ }
      naturality e e' f := by
        ext l b
        have h := congrArg (fun t => t.app l ⟨(𝟙 _, b), trivial⟩)
          (G.naturality ((𝟙 c₀, f) : (c₀, e) ⟶ (c₀, e')))
        refine Eq.trans (congrArg ((G.app (c₀, e')).app l) ?_) (h.trans ?_)
        · exact Subtype.ext (Prod.ext (Category.comp_id _).symm rfl)
        · exact congrArg (fun t => ((Z.obj c₀).map f).app l ((t.app e).app l
            ((G.app (c₀, e)).app l ⟨(𝟙 _, b), trivial⟩))) (Z.map_id c₀) }
  have hwG {c : C} (s : c₀ ⟶ c) {e : E} {l} (b : (B.obj e).obj l) (h : b ∈ (S s e).obj l) :
      ((Z.map s).app e).app l ((w.app e).app l b) = t (c, e) l ⟨(s, b), h⟩ := by
    have h₁ := congrArg (fun t => t.app l ⟨(𝟙 _, b), trivial⟩)
      (G.naturality ((s, 𝟙 e) : (c₀, e) ⟶ (c, e)))
    refine Eq.trans ?_ (h₁.symm.trans (Eq.trans (congrArg ((G.app (c, e)).app l) ?_)
      (congrArg (fun t => (t.app (c, e)).app l ⟨(s, b), h⟩) hG)))
    · exact (congrArg (fun t => t.app l (((Z.map s).app e).app l ((w.app e).app l b)))
        ((Z.obj c).map_id e)).symm
    · exact Subtype.ext (Prod.ext (Category.id_comp _) (congrArg (fun t => t.app l b) (B.map_id e)))
  refine ⟨w, ?_, fun s h => ?_⟩
  · ext e l a
    have h := (hwG (𝟙 c₀) _ (hx.2 (.inr ⟨a, rfl⟩))).trans ((ht _ _ _).2 a rfl)
    rw [Z.map_id] at h
    exact h
  · ext e l b
    exact (hwG s b (hx.2 (.inl h))).trans ((ht _ _ _).1 h)

end HigherFusion.Pants

end
