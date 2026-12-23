import Canon.Lemmas.HigherCat.HomotopyColimitInvariance
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The resolution that computes the homotopy colimit

The values of a diagram map to its homotopy colimit, which maps to every cocone; at a terminal
object of the index category the inclusion of the value is a weak equivalence. The homotopy
colimit is the colimit of a resolution of the diagram, the homotopy colimits of its restrictions
to the categories over the objects, and the augmentation of the resolution is an objectwise weak
equivalence.

## Main results

* `HigherCat.homotopyColimit.isWeakEquivalence_ι_of_isTerminal`.
* `HigherCat.homotopyColimit.isColimitResolution`,
  `HigherCat.homotopyColimit.isWeakEquivalence_augmentation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace HigherCat.homotopyColimit

variable {J : Type u} [SmallCategory J]

/-- The inclusion of the value at `j` of a diagram into its homotopy colimit: a simplex `x` of
`F j` goes to the chain of identities of `j` with the simplex `x`. -/
def ι (F : J ⥤ SSet.{u}) (j : J) : F.obj j ⟶ (homotopyColimit J).obj F where
  app k := ↾fun x => (Functor.const _).obj (⟨j, x⟩ : (F.flip.obj k).Elements)
  naturality k k' θ := by
    ext x
    rfl

/-- The inclusions of the values are natural in the diagram. -/
theorem ι_naturality {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F') (j : J) :
    φ.app j ≫ ι F' j = ι F j ≫ (homotopyColimit J).map φ := by
  ext k x
  rfl

/-- The map from the homotopy colimit of a constant diagram to its value: a chain with a
simplex of the value goes to that simplex. -/
def toConst (K : SSet.{u}) : (homotopyColimit J).obj ((Functor.const J).obj K) ⟶ K where
  app k := ↾fun c => (c.obj 0).2
  naturality k k' θ := by
    ext c
    exact congrArg (K.map θ)
      ((c.map (homOfLE (Fin.zero_le
        ((SimplexCategory.toCat.map θ.unop).toFunctor.obj (0 : Fin (k'.unop.len + 1)))))).2).symm

/-- The value of a constant diagram is a retract of its homotopy colimit. -/
theorem ι_toConst (K : SSet.{u}) (j : J) : ι ((Functor.const J).obj K) j ≫ toConst K = 𝟙 K := by
  ext k x
  rfl

/-- A cocone under a diagram, a natural transformation `α` to a constant diagram, induces a map
from the homotopy colimit to the vertex of the cocone, and this map restricts on the value at
`j` to the leg of the cocone at `j`. -/
theorem ι_map_toConst {F : J ⥤ SSet.{u}} {K : SSet.{u}} (α : F ⟶ (Functor.const J).obj K)
    (j : J) : ι F j ≫ (homotopyColimit J).map α ≫ toConst K = α.app j := by
  rw [← Category.assoc, ← ι_naturality, Category.assoc, ι_toConst]
  exact Category.comp_id _

/-! ### The value at a terminal object -/

section Terminal

variable (F : J ⥤ SSet.{u}) {t : J} (ht : IsTerminal t)

/-- The cocone under a diagram on a category with a terminal object `t`, with vertex the value
at `t`. -/
def terminalCocone : F ⟶ (Functor.const J).obj (F.obj t) where
  app j := F.map (ht.from j)
  naturality j _ _ :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (ht.hom_ext _ _)).trans (Category.comp_id (F.map (ht.from j))).symm)

/-- The retraction of the homotopy colimit onto the value at a terminal object `t`: a chain
with a simplex `x` of the value at its first object `j₀` goes to the image of `x` under
`j₀ ⟶ t`. -/
def toTerminal : (homotopyColimit J).obj F ⟶ F.obj t :=
  (homotopyColimit J).map (terminalCocone F ht) ≫ toConst (F.obj t)

/-- The value at a terminal object is a retract of the homotopy colimit. -/
theorem ι_toTerminal : ι F t ≫ toTerminal F ht = 𝟙 (F.obj t) := by
  rw [toTerminal, ι_map_toConst]
  exact (congrArg F.map (ht.hom_ext _ _)).trans (F.map_id t)

/-- The functor on the category of elements of the `k`-simplices of a diagram that moves every
element to the value at the terminal object `t`. -/
def toTerminalElements (k : SimplexCategoryᵒᵖ) :
    (F.flip.obj k).Elements ⥤ (F.flip.obj k).Elements where
  obj e := ⟨t, (F.map (ht.from e.1)).app k e.2⟩
  map {e e'} f := ⟨𝟙 t, by
    have h1 : F.map f.1 ≫ F.map (ht.from e'.1) = F.map (ht.from e.1) :=
      (F.map_comp _ _).symm.trans (congrArg F.map (ht.hom_ext _ _))
    have h2 : (F.flip.obj k).map (𝟙 t) = 𝟙 _ := (F.flip.obj k).map_id t
    rw [h2, ← f.2]
    exact (congrArg (fun φ : F.obj e.1 ⟶ F.obj t => φ.app k e.2) h1).symm⟩
  map_id e := Subtype.ext rfl
  map_comp f g := Subtype.ext (Category.comp_id _).symm

/-- The morphisms from the elements of the `k`-simplices of a diagram to their images in the
value at the terminal object. -/
def toTerminalNatTrans (k : SimplexCategoryᵒᵖ) :
    𝟭 (F.flip.obj k).Elements ⟶ toTerminalElements F ht k where
  app e := ⟨ht.from e.1, rfl⟩
  naturality _ _ _ := Subtype.ext (ht.hom_ext _ _)

/-- The homotopy on the chains of elements of the `k`-simplices is compatible with the
simplicial operators. -/
theorem natTransCylinder_toTerminalNatTrans {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    natTransCylinder (toTerminalNatTrans F ht k) ⋙ NatTrans.mapElements (F.flip.map θ) =
      (𝟭 (Fin 2)).prod (NatTrans.mapElements (F.flip.map θ)) ⋙
        natTransCylinder (toTerminalNatTrans F ht k') := by
  have hobj : ∀ x : Fin 2 × (F.flip.obj k).Elements,
      (natTransCylinder (toTerminalNatTrans F ht k) ⋙
        NatTrans.mapElements (F.flip.map θ)).obj x =
      ((𝟭 (Fin 2)).prod (NatTrans.mapElements (F.flip.map θ)) ⋙
        natTransCylinder (toTerminalNatTrans F ht k')).obj x := by
    rintro ⟨i, e⟩
    fin_cases i
    · rfl
    · refine Sigma.ext rfl (heq_of_eq ?_)
      change (F.obj t).map θ ((F.map (ht.from e.1)).app k e.2) =
        (F.map (ht.from e.1)).app k' ((F.obj e.1).map θ e.2)
      exact (NatTrans.naturality_apply (F.map (ht.from e.1)) θ e.2).symm
  have key : ∀ {a b a' b' : (F.flip.obj k').Elements} (ha : a = a') (hb : b' = b) (m : a' ⟶ b'),
      (eqToHom ha ≫ m ≫ eqToHom hb).1 =
        eqToHom (congrArg Sigma.fst ha) ≫ m.1 ≫ eqToHom (congrArg Sigma.fst hb) := by
    intro a b a' b' ha hb m
    subst ha hb
    simp
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨i, e⟩ ⟨i', e'⟩ ⟨h, g⟩
  apply Subtype.ext
  fin_cases i <;> fin_cases i'
  · rw [key]
    have hl := natTransCylinder_map_zero (toTerminalNatTrans F ht k) g h
    have hr := natTransCylinder_map_zero (toTerminalNatTrans F ht k')
      ((NatTrans.mapElements (F.flip.map θ)).map g) h
    refine Eq.trans (congrArg (fun m => ((NatTrans.mapElements (F.flip.map θ)).map m).1) hl) ?_
    refine Eq.trans ?_ (congrArg (fun m => eqToHom _ ≫ Subtype.val m ≫ eqToHom _) hr).symm
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ht.hom_ext _ _
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
  · exact ht.hom_ext _ _

/-- The homotopy that moves the chains of the homotopy colimit to the terminal object: a chain
`c` with a simplex `s` of `Δ[1]` goes to the chain that follows `c` where `s` is `0` and stays
at the terminal object where `s` is `1`. -/
def terminalHomotopyMap :
    (homotopyColimit J).obj F ⊗ (Δ[1] : SSet.{u}) ⟶ (homotopyColimit J).obj F where
  app k := ↾fun p => nerveHomotopyApp (toTerminalNatTrans F ht k) k p
  naturality k k' θ := by
    ext p
    exact congrArg (fun X : Fin 2 × (F.flip.obj k).Elements ⥤ (F.flip.obj k').Elements =>
        (SimplexCategory.toCat.map θ.unop).toFunctor ⋙
          Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor
            (p.1 : ComposableArrows (F.flip.obj k).Elements k.unop.len) ⋙ X)
      (natTransCylinder_toTerminalNatTrans F ht θ).symm

/-- At the end `0` of the cylinder the homotopy is the identity. -/
theorem ι₀_terminalHomotopyMap :
    SSet.ι₀ ≫ terminalHomotopyMap F ht = 𝟙 ((homotopyColimit J).obj F) := by
  ext k c
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
    heq_of_eq (natTransCylinder_map_zero (toTerminalNatTrans F ht k)
      ((c : ComposableArrows (F.flip.obj k).Elements k.unop.len).map f) _)

/-- At the end `1` of the cylinder the homotopy is the retraction onto the value at the
terminal object, followed by the inclusion of this value. -/
theorem ι₁_terminalHomotopyMap :
    SSet.ι₁ ≫ terminalHomotopyMap F ht = toTerminal F ht ≫ ι F t := by
  ext k c
  refine CategoryTheory.Functor.ext (fun i => ?_) (fun i i' f => ?_)
  · refine Sigma.ext rfl (heq_of_eq ?_)
    change (F.map (ht.from ((c : ComposableArrows _ _).obj i).1)).app k
        ((c : ComposableArrows _ _).obj i).2 =
      (F.map (ht.from ((c : ComposableArrows _ _).obj 0).1)).app k
        ((c : ComposableArrows _ _).obj 0).2
    rw [← ((c : ComposableArrows _ _).map (homOfLE (Fin.zero_le i))).2]
    exact congrArg
      (fun φ : F.obj ((c : ComposableArrows _ _).obj 0).1 ⟶ F.obj t =>
        φ.app k ((c : ComposableArrows _ _).obj 0).2)
      ((F.map_comp _ _).symm.trans (congrArg F.map (ht.hom_ext _ _)))
  · apply Subtype.ext
    exact ht.hom_ext _ _

/-- On an index category with a terminal object `t`, the homotopy colimit of a diagram is its
value at `t`: the inclusion of this value is a weak homotopy equivalence, with the retraction
as inverse up to homotopy. -/
theorem isWeakEquivalence_ι_of_isTerminal {F : J ⥤ SSet.{u}} {t : J} (ht : IsTerminal t) :
    IsWeakEquivalence (ι F t) :=
  isWeakEquivalence_of_homotopyInverse (ι F t) (toTerminal F ht)
    (congrArg HomotopyClass.mk (ι_toTerminal F ht))
    (HomotopyClass.mk_eq_of_homotopy
      { h := terminalHomotopyMap F ht
        h₀ := ι₀_terminalHomotopyMap F ht
        h₁ := ι₁_terminalHomotopyMap F ht
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm

end Terminal

/-! ### The homotopy colimit is the colimit of a resolution -/

section Resolution

variable (F : J ⥤ SSet.{u})

/-- The bar resolution of a diagram, at an object `j`: a simplex is a simplex of the homotopy
colimit with a morphism from the last object of its chain to `j`. -/
def resolution : J ⥤ SSet.{u} where
  obj j :=
    { obj := fun k => Σ c : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements,
        (c.obj (Fin.last k.unop.len)).1 ⟶ j
      map := fun {k k'} θ => ↾fun a =>
        ⟨(((homotopyColimit J).obj F).map θ a.1 : Fin (k'.unop.len + 1) ⥤ (F.flip.obj k').Elements),
          (a.1.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))).1 ≫ a.2⟩
      map_id := fun k => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine Sigma.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (((homotopyColimit J).obj F).map_id k) a.1
        refine heq_of_eq ?_
        change (a.1.map (homOfLE _)).1 ≫ a.2 = a.2
        exact (congrArg (· ≫ a.2) (congrArg Subtype.val (a.1.map_id (Fin.last k.unop.len)))).trans
          (Category.id_comp a.2)
      map_comp := fun {k k' k''} θ θ' => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine Sigma.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (((homotopyColimit J).obj F).map_comp θ θ') a.1
        refine heq_of_eq ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine congrArg (· ≫ a.2) ?_
        refine Eq.trans ?_ (congrArg Subtype.val (a.1.map_comp
          (homOfLE (θ.unop.toOrderHom.monotone (Fin.le_last
            (θ'.unop.toOrderHom (Fin.last k''.unop.len)))))
          (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))))
        rfl }
  map f :=
    { app := fun k => ↾fun a => ⟨a.1, a.2 ≫ f⟩
      naturality := fun k k' θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine Sigma.ext ?_ ?_
        · rfl
        refine heq_of_eq ?_
        exact Category.assoc
          (a.1.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))).1 a.2 f }
  map_id j := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact Sigma.ext rfl (heq_of_eq (Category.comp_id a.2))
  map_comp f g := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact Sigma.ext rfl (heq_of_eq (Category.assoc a.2 f g).symm)

/-- The cocone from the resolution to the homotopy colimit: forget the last morphism. -/
def resolutionCocone : Cocone (resolution F) where
  pt := (homotopyColimit J).obj F
  ι :=
    { app := fun _ =>
        { app := fun _ => ↾fun a => a.1
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }

/-- The homotopy colimit of a diagram is the colimit of its bar resolution. -/
def isColimitResolution : IsColimit (resolutionCocone F) where
  desc s :=
    { app := fun k => ↾fun c => (s.ι.app _).app k ⟨c, 𝟙 _⟩
      naturality := fun k k' θ => by
        refine ConcreteCategory.hom_ext _ _ fun c => ?_
        let c₁ : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements := c
        let g := (c₁.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))).1
        refine Eq.trans ?_
          (NatTrans.naturality_apply (s.ι.app (c₁.obj (Fin.last k.unop.len)).1) θ ⟨c₁, 𝟙 _⟩)
        let c₂ : Fin (k'.unop.len + 1) ⥤ (F.flip.obj k').Elements :=
          ((homotopyColimit J).obj F).map θ c
        refine ((congrArg (fun φ => φ.app k'
          (⟨c₂, 𝟙 _⟩ : ((resolution F).obj _).obj k')) (s.w g)).symm.trans ?_)
        refine congrArg ((s.ι.app _).app k') (Sigma.ext rfl (heq_of_eq ?_))
        exact (Category.id_comp g).trans (Category.comp_id g).symm }
  fac s j := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine (congrArg (fun φ => φ.app k ⟨a.1, 𝟙 _⟩) (s.w a.2)).symm.trans ?_
    exact congrArg ((s.ι.app j).app k) (Sigma.ext rfl (heq_of_eq (Category.id_comp a.2)))
  uniq s m hm := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => ?_)
    exact congrArg (fun φ => φ.app k ⟨c, 𝟙 _⟩) (hm _)

/-- Chains in a category of elements over the objects over `j` are equal when they are equal on
objects and have the same underlying morphisms. -/
theorem overChain_ext {j : J} {P : Over j ⥤ Type u} {n : ℕ} (c c' : Fin n ⥤ P.Elements)
    (hobj : ∀ i, c.obj i = c'.obj i)
    (hmap : ∀ i i' (f : i ⟶ i'), (c.map f).1.left =
      eqToHom (congrArg (fun z => z.1.left) (hobj i)) ≫ (c'.map f).1.left ≫
        eqToHom (congrArg (fun z => z.1.left) (hobj i').symm)) :
    c = c' := by
  refine CategoryTheory.Functor.ext hobj fun i i' f =>
    (CategoryOfElements.π P ⋙ Over.forget j).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact hmap i i' f

/-- The resolution at an object, read over the category of objects over it. -/
def toOverColimit (j : J) :
    (resolution F).obj j ⟶ (homotopyColimit (Over j)).obj (Over.forget j ⋙ F) where
  app k := ↾fun a =>
    ({ obj := fun i =>
        ⟨Over.mk ((a.1.map (homOfLE (Fin.le_last i))).1 ≫ a.2), (a.1.obj i).2⟩
       map := fun {i i'} f =>
        ⟨Over.homMk (a.1.map f).1 (by
          refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.2) ?_)
          refine (congrArg Subtype.val (a.1.map_comp f (homOfLE (Fin.le_last i')))).symm.trans ?_
          rfl), (a.1.map f).2⟩
       map_id := fun i => Subtype.ext (Over.OverMorphism.ext
        (congrArg Subtype.val (a.1.map_id i) :))
       map_comp := fun f g => Subtype.ext (Over.OverMorphism.ext
        (congrArg Subtype.val (a.1.map_comp f g) :)) } :
      Fin (k.unop.len + 1) ⥤ ((Over.forget j ⋙ F).flip.obj k).Elements)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have hobj : ∀ i : Fin (k'.unop.len + 1),
        (a.1.map (homOfLE (θ.unop.toOrderHom.monotone (Fin.le_last i)))).1 ≫
          (a.1.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))).1 ≫ a.2 =
        (a.1.map (homOfLE (Fin.le_last (θ.unop.toOrderHom i)))).1 ≫ a.2 := fun i => by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.2) ?_)
      exact (congrArg Subtype.val (a.1.map_comp _ _)).symm
    refine overChain_ext (P := (Over.forget j ⋙ F).flip.obj k') _ _ ?_ ?_
    · intro i
      refine Sigma.ext ?_ ?_
      · exact congrArg Over.mk (hobj i)
      · exact HEq.rfl
    · intro i i' f
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The resolution at an object is the homotopy colimit over the objects over it. -/
theorem isIso_toOverColimit (j : J) : IsIso (toOverColimit F j) := by
  have : ∀ k, IsIso ((toOverColimit F j).app k) := fun k => by
    let back : ((homotopyColimit (Over j)).obj (Over.forget j ⋙ F)).obj k →
        ((resolution F).obj j).obj k := fun c =>
      let c₁ : Fin (k.unop.len + 1) ⥤ ((Over.forget j ⋙ F).flip.obj k).Elements := c
      ⟨{ obj := fun i => ⟨(c₁.obj i).1.left, (c₁.obj i).2⟩
         map := fun f => ⟨(c₁.map f).1.left, (c₁.map f).2⟩
         map_id := fun i => Subtype.ext (congrArg (fun m => m.1.left) (c₁.map_id i) :)
         map_comp := fun f g => Subtype.ext (congrArg (fun m => m.1.left) (c₁.map_comp f g) :) },
        (c₁.obj (Fin.last _)).1.hom⟩
    rw [isIso_iff_bijective]
    refine Function.bijective_iff_has_inverse.2 ⟨back, fun a => ?_, fun c => ?_⟩
    · refine Sigma.ext rfl (heq_of_eq ?_)
      exact (congrArg (· ≫ a.2) (congrArg Subtype.val (a.1.map_id (Fin.last k.unop.len)))).trans
        (Category.id_comp a.2)
    · let c₁ : Fin (k.unop.len + 1) ⥤ ((Over.forget j ⋙ F).flip.obj k).Elements := c
      refine overChain_ext (P := (Over.forget j ⋙ F).flip.obj k) _ _ ?_ ?_
      · intro i
        refine Sigma.ext ?_ ?_
        · exact (congrArg Over.mk (Over.w (c₁.map (homOfLE (Fin.le_last i))).1)).trans rfl
        · exact HEq.rfl
      · intro i i' f
        exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact NatIso.isIso_of_isIso_app _

/-- The augmentation of the resolution: a simplex goes to the image in the value at `j` of its
first simplex. -/
noncomputable def augmentation (j : J) : (resolution F).obj j ⟶ F.obj j :=
  toOverColimit F j ≫ toTerminal (Over.forget j ⋙ F) (Over.mkIdTerminal (X := j))

/-- The bar resolution is weakly equivalent to the diagram at every object, by its
augmentation. -/
theorem isWeakEquivalence_augmentation (j : J) : IsWeakEquivalence (augmentation F j) := by
  have := isIso_toOverColimit F j
  refine (isWeakEquivalence_of_isIso (toOverColimit F j)).comp ?_
  refine (isWeakEquivalence_ι_of_isTerminal (F := Over.forget j ⋙ F)
    (Over.mkIdTerminal (X := j))).of_comp_left ?_
  exact Eq.mpr (congrArg IsWeakEquivalence
    (ι_toTerminal (F := Over.forget j ⋙ F) (Over.mkIdTerminal (X := j))))
    (isWeakEquivalence_id _)

end Resolution

/-! ### Collapsing the resolution -/

/-- The augmentation of the resolution sends a chain with a morphism from its last object to the
image of its first simplex. -/
theorem augmentation_apply (F : J ⥤ SSet.{u}) (j : J) {k : SimplexCategoryᵒᵖ}
    (a : ((resolution F).obj j).obj k) :
    (augmentation F j).app k a =
      (F.map ((a.1.map (homOfLE (Fin.le_last (0 : Fin (k.unop.len + 1))))).1 ≫ a.2)).app k
        (a.1.obj 0).2 := by
  let m := (a.1.map (homOfLE (Fin.le_last (0 : Fin (k.unop.len + 1))))).1 ≫ a.2
  have h : ((Over.mkIdTerminal (X := j)).from (Over.mk m)).left = m := by
    simp
  exact congrArg (fun g : (a.1.obj 0).1 ⟶ j => (F.map g).app k (a.1.obj 0).2) h

/-- The augmentation of the resolution as a map of diagrams. -/
noncomputable def augmentationHom (F : J ⥤ SSet.{u}) : resolution F ⟶ F where
  app := augmentation F
  naturality j j' h := by
    ext k a
    let a₁ : Σ c : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements,
      (c.obj (Fin.last k.unop.len)).1 ⟶ j := a
    refine (augmentation_apply F j' (⟨a₁.1, a₁.2 ≫ h⟩ : ((resolution F).obj j').obj k)).trans ?_
    refine Eq.trans ?_ (congrArg ((F.map h).app k) (augmentation_apply F j a).symm)
    refine (congrArg (fun m => (F.map m).app k (a₁.1.obj 0).2) (Category.assoc _ a₁.2 h).symm).trans
      ?_
    exact congrArg (fun φ : F.obj (a₁.1.obj 0).1 ⟶ F.obj j' => φ.app k (a₁.1.obj 0).2)
      (F.map_comp _ h)

/-- The map from the homotopy colimit of the resolution to the homotopy colimit that keeps the
chain of the resolution and forgets the outer chain. -/
noncomputable def collapse (F : J ⥤ SSet.{u}) :
    (homotopyColimit J).obj (resolution F) ⟶ (homotopyColimit J).obj F :=
  (homotopyColimit J).map (resolutionCocone F).ι ≫ toConst ((homotopyColimit J).obj F)

/-- The two chains of a simplex of the homotopy colimit of the resolution, glued along a simplex
of the interval. -/
def glue {D : Type u} [Category.{u} D] {n : ℕ} {Z W : Fin (n + 1) ⥤ D} (α : Z ⟶ W)
    (τ : Fin (n + 1) ⥤ Fin 2) : Fin (n + 1) ⥤ D :=
  Functor.prod' τ (𝟭 (Fin (n + 1))) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α)

/-- Glued along the vertex `0`, the two chains give the first chain. -/
theorem glue_zero {D : Type u} [Category.{u} D] {n : ℕ} {Z W : Fin (n + 1) ⥤ D} (α : Z ⟶ W) :
    glue α ((Functor.const _).obj 0) = Z :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i i' f => heq_of_eq (by
    change 𝟙 _ ≫ Z.map f = Z.map f
    exact Category.id_comp _)

/-- Glued along the vertex `1`, the two chains give the second chain. -/
theorem glue_one {D : Type u} [Category.{u} D] {n : ℕ} {Z W : Fin (n + 1) ⥤ D} (α : Z ⟶ W) :
    glue α ((Functor.const _).obj 1) = W :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i i' f => heq_of_eq (by
    change 𝟙 _ ≫ W.map f = W.map f
    exact Category.id_comp _)

/-- Gluing commutes with functors. -/
theorem glue_comp {D D' : Type u} [Category.{u} D] [Category.{u} D'] {n : ℕ}
    {Z W : Fin (n + 1) ⥤ D} (α : Z ⟶ W) (τ : Fin (n + 1) ⥤ Fin 2) (P : D ⥤ D') :
    glue α τ ⋙ P = glue (Functor.whiskerRight α P) τ := by
  have e : Functor.uncurry.obj (ComposableArrows.mk₁ α) ⋙ P =
      Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight α P)) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨a, i⟩
      fin_cases a <;> rfl
    · rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨h, f⟩
      fin_cases a <;> fin_cases a'
      · exact heq_of_eq ((P.map_comp _ _).trans (congrArg (· ≫ P.map (Z.map f)) (P.map_id _)))
      · exact heq_of_eq (P.map_comp _ _)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
      · exact heq_of_eq ((P.map_comp _ _).trans (congrArg (· ≫ P.map (W.map f)) (P.map_id _)))
  exact congrArg (Functor.prod' τ (𝟭 (Fin (n + 1))) ⋙ ·) e

/-- Gluing commutes with simplicial operators. -/
theorem glue_restrict {D : Type u} [Category.{u} D] {n m : ℕ}
    {Z W : Fin (n + 1) ⥤ D} (α : Z ⟶ W) (θ : Fin (m + 1) ⥤ Fin (n + 1))
    (τ : Fin (n + 1) ⥤ Fin 2) :
    glue (Functor.whiskerLeft θ α) (θ ⋙ τ) = θ ⋙ glue α τ := by
  have e : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerLeft θ α)) =
      (𝟭 (Fin 2)).prod θ ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨a, i⟩
      fin_cases a <;> rfl
    · rintro ⟨a, i⟩ ⟨a', i'⟩ ⟨h, f⟩
      fin_cases a <;> fin_cases a'
      · exact HEq.rfl
      · exact HEq.rfl
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
      · exact HEq.rfl
  exact congrArg (Functor.prod' (θ ⋙ τ) (𝟭 (Fin (m + 1))) ⋙ ·) e

section Collapse

variable (F : J ⥤ SSet.{u}) {k : SimplexCategoryᵒᵖ}
  (c : Fin (k.unop.len + 1) ⥤ ((resolution F).flip.obj k).Elements)

/-- The chain kept by `collapse`. -/
def innerChain : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements :=
  (c.obj 0).2.1

/-- The outer chain with the images of the simplices under the augmentation. -/
noncomputable def outerChain : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements :=
  c ⋙ NatTrans.mapElements
    (((flipFunctor J SimplexCategoryᵒᵖ (Type u)).map (augmentationHom F)).app k)

/-- From the inner chain to the outer chain. -/
noncomputable def toOuterChain : innerChain F c ⟶ outerChain F c where
  app i := ⟨((innerChain F c).map (homOfLE (Fin.le_last i))).1 ≫ (c.obj 0).2.2 ≫
      (c.map (homOfLE (Fin.zero_le i))).1, by
    let Z := innerChain F c
    let g := (c.map (homOfLE (Fin.zero_le i))).1
    change (F.map _).app k (Z.obj i).2 = (augmentation F (c.obj i).1).app k (c.obj i).2
    refine (congrArg ((F.map _).app k) (Z.map (homOfLE (Fin.zero_le i))).2.symm).trans ?_
    refine Eq.trans ?_ (congrArg ((augmentation F (c.obj i).1).app k)
      (c.map (homOfLE (Fin.zero_le i))).2)
    refine Eq.trans ?_ (augmentation_apply F _
      (⟨Z, (c.obj 0).2.2 ≫ g⟩ : ((resolution F).obj (c.obj i).1).obj k)).symm
    refine (congrArg (fun φ : F.obj (Z.obj 0).1 ⟶ F.obj (c.obj i).1 => φ.app k (Z.obj 0).2)
      (F.map_comp _ _).symm).trans ?_
    refine congrArg (fun m => (F.map m).app k (Z.obj 0).2) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (c.obj 0).2.2 ≫ g)
      (congrArg Subtype.val (Z.map_comp (homOfLE (Fin.zero_le i)) (homOfLE (Fin.le_last i)))).symm)⟩
  naturality i i' f := Subtype.ext (by
    change ((innerChain F c).map f).1 ≫ ((innerChain F c).map (homOfLE (Fin.le_last i'))).1 ≫
        (c.obj 0).2.2 ≫ (c.map (homOfLE (Fin.zero_le i'))).1 =
      (((innerChain F c).map (homOfLE (Fin.le_last i))).1 ≫ (c.obj 0).2.2 ≫
        (c.map (homOfLE (Fin.zero_le i))).1) ≫ (c.map f).1
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (c.obj 0).2.2 ≫ (c.map (homOfLE (Fin.zero_le i'))).1)
      (congrArg Subtype.val ((innerChain F c).map_comp f (homOfLE (Fin.le_last i')))).symm).trans ?_
    exact congrArg (fun m => ((innerChain F c).map (homOfLE (Fin.le_last i))).1 ≫ (c.obj 0).2.2 ≫ m)
      (congrArg Subtype.val (c.map_comp (homOfLE (Fin.zero_le i)) f)))

/-- The homotopy from `collapse` to the map induced by the augmentation. -/
noncomputable def collapseHomotopyMap :
    (homotopyColimit J).obj (resolution F) ⊗ (Δ[1] : SSet.{u}) ⟶ (homotopyColimit J).obj F where
  app k := ↾fun p => glue (toOuterChain F p.1)
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor
  naturality k k' θ := by
    ext p
    obtain ⟨c, τ⟩ := p
    obtain ⟨σ, v, rfl⟩ : ∃ (σ : ComposableArrows J k.unop.len)
        (v : ((resolution F).obj (σ.obj 0)).obj k),
        homotopyColimit.pushChain (resolution F) σ k v =
          (c : Fin (k.unop.len + 1) ⥤ ((resolution F).flip.obj k).Elements) := by
      let c₁ : Fin (k.unop.len + 1) ⥤ ((resolution F).flip.obj k).Elements := c
      refine ⟨c₁ ⋙ CategoryOfElements.π _, (c₁.obj 0).2,
        homotopyColimit.elements_chain_ext _ _ rfl (Sigma.ext rfl (heq_of_eq ?_))⟩
      exact congrArg (fun φ : (resolution F).obj (c₁.obj 0).1 ⟶ (resolution F).obj (c₁.obj 0).1 =>
        φ.app k (c₁.obj 0).2) (((resolution F).congr_map (congrArg Subtype.val (c₁.map_id 0))).trans
          ((resolution F).map_id _))
    let c : Fin (k.unop.len + 1) ⥤ ((resolution F).flip.obj k).Elements :=
      homotopyColimit.pushChain (resolution F) σ k v
    let c' : Fin (k'.unop.len + 1) ⥤ ((resolution F).flip.obj k').Elements :=
      ((homotopyColimit J).obj (resolution F)).map θ c
    let t : Fin (k.unop.len + 1) ⥤ Fin 2 :=
      (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv τ)).toFunctor
    let s : Fin (k'.unop.len + 1) ⥤ Fin (k.unop.len + 1) :=
      (SimplexCategory.toCat.map θ.unop).toFunctor
    change glue (toOuterChain F c') (s ⋙ t) =
      s ⋙ glue (toOuterChain F c) t ⋙ NatTrans.mapElements (F.flip.map θ)
    refine homotopyColimit.elements_chain_ext _ _ ?_ ?_
    · refine (glue_comp (toOuterChain F c') (s ⋙ t) (CategoryOfElements.π _)).trans ?_
      refine Eq.trans ?_ (congrArg (s ⋙ ·)
        (glue_comp (toOuterChain F c) t (CategoryOfElements.π _)).symm)
      refine Eq.trans ?_ (glue_restrict _ s t)
      refine congrArg (fun α => glue α (s ⋙ t)) (NatTrans.ext (funext fun i => ?_))
      let Z : Fin (k.unop.len + 1) ⥤ (F.flip.obj k).Elements := v.1
      have hZ := congrArg Subtype.val (Z.map_comp
        (homOfLE (s.monotone (Fin.le_last i))) (homOfLE (Fin.le_last (s.obj (Fin.last _)))))
      have hσ : σ.map (homOfLE (Fin.zero_le (s.obj i))) =
          σ.map (homOfLE (Fin.zero_le (s.obj 0))) ≫
            σ.map (homOfLE (s.monotone (Fin.zero_le i))) :=
        σ.map_comp _ _
      change (Z.map (homOfLE (s.monotone (Fin.le_last i)))).1 ≫
          ((Z.map (homOfLE (Fin.le_last (s.obj (Fin.last _))))).1 ≫
            v.2 ≫ σ.map (homOfLE (Fin.zero_le (s.obj 0)))) ≫
          σ.map (homOfLE (s.monotone (Fin.zero_le i))) =
        (Z.map (homOfLE (Fin.le_last (s.obj i)))).1 ≫ (v.2 ≫ σ.map (homOfLE (Fin.zero_le 0))) ≫
          σ.map (homOfLE (Fin.zero_le (s.obj i)))
      have h₀ : σ.map (homOfLE (Fin.zero_le (0 : Fin (k.unop.len + 1)))) = 𝟙 _ := σ.map_id 0
      refine Eq.trans ?_ (congrArg
        (fun m => (Z.map (homOfLE (Fin.le_last (s.obj i)))).1 ≫ (v.2 ≫ m) ≫
          σ.map (homOfLE (Fin.zero_le (s.obj i)))) h₀).symm
      refine Eq.trans ?_ (congrArg₂ (fun m m' => m ≫ (v.2 ≫ 𝟙 _) ≫ m') hZ.symm hσ.symm)
      simp only [CategoryOfElements.comp_val, Category.comp_id, Category.assoc]
    · have key : ∀ a : Fin 2,
          (Functor.uncurry.obj (ComposableArrows.mk₁ (toOuterChain F c'))).obj (a, 0) =
            (NatTrans.mapElements (F.flip.map θ)).obj
              ((Functor.uncurry.obj (ComposableArrows.mk₁ (toOuterChain F c))).obj
                (a, s.obj 0)) := by
        intro a
        fin_cases a
        · rfl
        · exact Sigma.ext rfl (heq_of_eq (NatTrans.naturality_apply
            (augmentation F (σ.obj (s.obj 0))) θ _))
      exact key (t.obj (s.obj 0))

/-- Keeping the inner chain is a weak equivalence from the homotopy colimit of the resolution to
the homotopy colimit: it is homotopic to the map induced by the augmentation. -/
theorem isWeakEquivalence_collapse : IsWeakEquivalence (collapse F) := by
  refine IsWeakEquivalence.of_homotopyClass_eq
    (isWeakEquivalence_homotopyColimit_map (augmentationHom F) (isWeakEquivalence_augmentation F))
    (HomotopyClass.mk_eq_of_homotopy (f := collapse F)
      (g := (homotopyColimit J).map (augmentationHom F))
      { h := collapseHomotopyMap F
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  · ext k c
    exact (glue_zero (toOuterChain F c)).trans rfl
  · ext k c
    exact glue_one (toOuterChain F c)

end Collapse

end HigherCat.homotopyColimit
