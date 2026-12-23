import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex

/-!
# Sections of a family on correspondences from one map

A part of a chain of operators has a tuple of inputs, a tuple at the level, the tuple of the
output, two morphisms between them and an output.  All these triples form a category to which the
parts of every chain map, compatibly with restriction.  So one map on the points over the triples,
over the base and coCartesian where the middle tuple moves by an isomorphism, is a section of the
family on correspondences over the operators: the form in which a kernel can be given.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions

* `LanglandsTheory.FamilyTransform.UniversalPart π`: the triples, with `toOperation`, `toFinPtd`.
* `LanglandsTheory.FamilyTransform.sectionOfParts`: the section of a map on their points.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O : Type w} [Category.{0} O] (π : O ⥤ FinPtd.{w})

/-- An operation with a tuple in between. -/
structure UniversalPart : Type w where
  /-- The tuple of inputs. -/
  src : O
  /-- The tuple in between. -/
  mid : O
  /-- The tuple of the output. -/
  tgt : O
  /-- The morphism to the tuple in between. -/
  left : src ⟶ mid
  /-- The morphism from it. -/
  right : mid ⟶ tgt
  /-- The output. -/
  root : Fin (π.obj tgt).card

variable {π}

namespace UniversalPart

/-- A map of operations with tuples in between: inputs and middle move forward, the output
backward. -/
@[ext]
structure Hom (x y : UniversalPart π) : Type where
  /-- On the inputs. -/
  pre : x.src ⟶ y.src
  /-- On the middle. -/
  middle : x.mid ⟶ y.mid
  /-- On the outputs. -/
  post : y.tgt ⟶ x.tgt
  left_fac : pre ≫ y.left = x.left ≫ middle
  right_fac : middle ≫ y.right ≫ post = x.right
  map_root : positionMap π post y.root = some x.root

instance category : Category.{0} (UniversalPart π) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by rw [positionMap_id]⟩
  comp f g := ⟨f.pre ≫ g.pre, f.middle ≫ g.middle, g.post ≫ f.post,
    by rw [Category.assoc, g.left_fac, reassoc_of% f.left_fac],
    by simp only [Category.assoc, reassoc_of% g.right_fac, f.right_fac],
    by rw [positionMap_comp, g.map_root, Option.bind_some, f.map_root]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.comp_id _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.id_comp _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _).symm

variable (π) in
/-- The operation under a triple. -/
def toOperation : UniversalPart π ⥤ Operation π where
  obj x := ⟨x.src, x.tgt, x.left ≫ x.right, x.root⟩
  map {x y} f := ⟨f.pre, f.post,
    by rw [Category.assoc, ← Category.assoc f.pre, f.left_fac, Category.assoc, f.right_fac],
    f.map_root⟩
  map_id _ := Operation.Hom.ext rfl rfl
  map_comp _ _ := Operation.Hom.ext rfl rfl

/-- The positions in between that lie under the output. -/
def leaves (x : UniversalPart π) : Finset (Fin (π.obj x.mid).card) :=
  {a | positionMap π x.right a = some x.root}

lemma mem_leaves {x : UniversalPart π} {a : Fin (π.obj x.mid).card} :
    a ∈ x.leaves ↔ positionMap π x.right a = some x.root := by
  simp [leaves]

/-- The map of these positions. -/
def leavesMap {x y : UniversalPart π} (f : x ⟶ y) (i : Fin x.leaves.card) :
    Option (Fin y.leaves.card) :=
  (positionMap π f.middle (x.leaves.orderEmbOfFin rfl i)).bind fun b =>
    if h : b ∈ y.leaves then some ((y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩) else none

lemma mem_leaves_of_map {x y : UniversalPart π} (f : x ⟶ y) {a : Fin (π.obj x.mid).card}
    {b : Fin (π.obj y.mid).card} (hb : positionMap π f.middle a = some b) (h : b ∈ y.leaves) :
    a ∈ x.leaves := by
  rw [mem_leaves, ← f.right_fac, positionMap_comp, hb, Option.bind_some, positionMap_comp,
    mem_leaves.1 h, Option.bind_some, f.map_root]

variable (π) in
/-- The positions in between, as a functor to pointed finite sets. -/
def toFinPtd : UniversalPart π ⥤ FinPtd.{w} where
  obj x := FinPtd.of x.leaves.card
  map f := leavesMap f
  map_id x := by
    refine funext fun (i : Fin x.leaves.card) => ?_
    change leavesMap (𝟙 x) i = some i
    rw [leavesMap, show (𝟙 x : x ⟶ x).middle = 𝟙 _ from rfl, positionMap_id, Option.bind_some,
      dif_pos (x.leaves.orderEmbOfFin_mem rfl i), SubOperation.orderIsoOfFin_symm_orderEmbOfFin]
  map_comp {x y z} f g := by
    refine funext fun (i : Fin x.leaves.card) => ?_
    change leavesMap (f ≫ g) i = (leavesMap f i).bind (leavesMap g)
    simp only [leavesMap]
    rw [show (f ≫ g).middle = f.middle ≫ g.middle from rfl, positionMap_comp]
    rcases hb : positionMap π f.middle (x.leaves.orderEmbOfFin rfl i) with _ | b
    · rfl
    simp only [Option.bind_some]
    by_cases h : b ∈ y.leaves
    · rw [dif_pos h, Option.bind_some]
      have e : y.leaves.orderEmbOfFin rfl ((y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩) = b :=
        congrArg Subtype.val ((y.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨b, h⟩)
      rw [leavesMap, e]
    · rw [dif_neg h, Option.bind_none]
      rcases hc : positionMap π g.middle b with _ | c
      · rfl
      · rw [Option.bind_some, dif_neg fun hz => h (mem_leaves_of_map g hc hz)]

variable {n m : ℕ}

/-- The triple of a part of a chain. -/
def ofPart (σ : ComposableArrows O n) : SubOperation π σ ⥤ UniversalPart π where
  obj x := ⟨σ.obj x.first, σ.obj x.level, σ.obj x.last, σ.map (homOfLE x.first_le),
    σ.map (homOfLE x.le_last), x.root⟩
  map {x y} f := ⟨σ.map (homOfLE f.first_le), σ.map (homOfLE f.level_le),
    σ.map (homOfLE f.last_le), by rw [SubOperation.map_map, SubOperation.map_map],
    by rw [SubOperation.map_map, SubOperation.map_map], f.map_root⟩
  map_id x := Hom.ext (σ.map_id _) (σ.map_id _) (σ.map_id _)
  map_comp f g := Hom.ext (SubOperation.map_map _ _).symm (SubOperation.map_map _ _).symm
    (SubOperation.map_map _ _).symm

lemma ofPart_toOperation (σ : ComposableArrows O n) :
    ofPart σ ⋙ toOperation π = SubOperation.toOperation (π := π) σ := by
  have key : ∀ {A A' B B' : Operation π} (_ : A = B) (_ : A' = B') (f : A ⟶ A') (g : B ⟶ B'),
      HEq f.pre g.pre → HEq f.post g.post → HEq f g := by
    rintro _ _ _ _ rfl rfl f g h h'
    exact heq_of_eq (Operation.Hom.ext (eq_of_heq h) (eq_of_heq h'))
  have hobj : ∀ x, (ofPart σ ⋙ toOperation π).obj x = (SubOperation.toOperation σ).obj x :=
    fun x => by
      change (⟨_, _, σ.map (homOfLE x.first_le) ≫ σ.map (homOfLE x.le_last), _⟩ : Operation π) = _
      rw [SubOperation.map_map]
      rfl
  exact CategoryTheory.Functor.hext hobj fun x y _ => key (hobj x) (hobj y) _ _ HEq.rfl HEq.rfl

lemma ofPart_toFinPtd (σ : ComposableArrows O n) :
    ofPart σ ⋙ toFinPtd π = SubOperation.toFinPtd (π := π) σ :=
  rfl

lemma restrict_ofPart (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    SubOperation.restrict σ τ ⋙ ofPart σ = ofPart (π := π) (σ.whiskerLeft τ.monotone.functor) :=
  rfl

/-- The middle tuple moves by an isomorphism along the edge. -/
def IsLevelEdge (e : ComposableArrows (UniversalPart π) 1) : Prop :=
  IsIso e.hom.middle

end UniversalPart

variable {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}
  {n m : ℕ}

/-- The points over operations with tuples in between. -/
abbrev universalPoints : SSet.{w} :=
  pullback (nerveMap (UniversalPart.toOperation π)) ω

/-- They lie over the base and pointed finite sets. -/
def universalPoints.base : universalPoints ω ⟶ B ⊗ NFin.{w} :=
  lift (pullback.snd _ _ ≫ β)
    (pullback.fst _ _ ≫ (nerveMap (UniversalPart.toFinPtd π) : _ ⟶ NFin.{w}))

/-- The points over the parts of a chain among them. -/
def universalPoints.ofParts (σ : ComposableArrows O n) : partPoints ω σ ⟶ universalPoints ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (UniversalPart.ofPart σ)) (pullback.snd _ _)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans pullback.condition)
      exact congrArg nerveMap (UniversalPart.ofPart_toOperation σ))

lemma universalPoints.ofParts_base (σ : ComposableArrows O n) :
    universalPoints.ofParts ω σ ≫ universalPoints.base ω β = partPoints.base ω β σ := by
  rw [universalPoints.ofParts, universalPoints.base, comp_lift, pullback.lift_snd_assoc]
  refine congrArg (lift _) ?_
  erw [pullback.lift_fst_assoc, Category.assoc]

lemma universalPoints.restrict_ofParts (σ : ComposableArrows O n)
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω σ τ ≫ universalPoints.ofParts ω σ =
      universalPoints.ofParts ω (σ.whiskerLeft τ.monotone.functor) := by
  refine pullback.hom_ext (f := nerveMap (UniversalPart.toOperation π)) (g := ω) ?_ ?_
  · simp only [Category.assoc, partPoints.restrict, universalPoints.ofParts]
    erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
    rfl
  · simp only [Category.assoc, partPoints.restrict, universalPoints.ofParts]
    erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]

variable (s : universalPoints ω ⟶ E) (hs : s ≫ p = universalPoints.base ω β)
  (hc : ∀ e : (universalPoints ω) _⦋1⦌,
    UniversalPart.IsLevelEdge ((pullback.fst (nerveMap (UniversalPart.toOperation π)) ω).app _ e) →
      IsCoCartesianEdge p (s.app _ e))

include hs hc in
/-- On each chain it is a section. -/
theorem isCorrespondenceSection_ofParts (σ : ComposableArrows O n) :
    IsCorrespondenceSection ω β p σ (universalPoints.ofParts ω σ ≫ s) := by
  refine ⟨by rw [Category.assoc, hs, universalPoints.ofParts_base], fun e he => hc _ ?_⟩
  have h₁ : universalPoints.ofParts ω σ ≫ pullback.fst (nerveMap (UniversalPart.toOperation π)) ω =
      pullback.fst _ ω ≫ nerveMap (UniversalPart.ofPart σ) := pullback.lift_fst _ _ _
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  refine (congrArg UniversalPart.IsLevelEdge h₂).mpr ?_
  let c : ComposableArrows (SubOperation π σ) 1 :=
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e
  change IsIso (σ.map (homOfLE c.hom.level_le))
  have : IsIso (homOfLE c.hom.level_le) :=
    ⟨homOfLE (le_of_eq (Eq.symm he)), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  infer_instance

/-- **The section given by one map on the triples.** -/
def sectionOfParts : nerve O ⟶ correspondenceFamily ω β p where
  app d := ↾fun σ => ⟨σ, universalPoints.ofParts ω σ ≫ s,
    isCorrespondenceSection_ofParts ω β s hs hc σ⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun σ => by
    exact CorrespondenceSimplex.mk_congr
      (((universalPoints.restrict_ofParts ω σ θ.unop.toOrderHom).symm =≫ s).trans
        (Category.assoc _ _ _)) _ _

/-- It lies over the operators. -/
theorem sectionOfParts_proj :
    sectionOfParts ω β s hs hc ≫ correspondenceFamily.proj ω β p = 𝟙 _ := by
  ext d σ
  rfl

end LanglandsTheory.FamilyTransform
