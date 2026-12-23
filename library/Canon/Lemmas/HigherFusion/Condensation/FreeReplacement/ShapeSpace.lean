import Canon.Lemmas.HigherCat.CobarResolution
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# Spaces of maps out of diagrams of sets

For a diagram of sets `P` and a diagram of simplicial sets `H` on a small category, the space
`shapeSpace P H` has as `q`-simplices the maps from `P` to the diagram of `q`-simplices of `H`.
It is the strict mapping space out of `P`, a diagram of discrete simplicial sets: maps into it
from `K` are maps from the product of `P` with `K` to `H`.  It turns glued diagrams of sets into
pullbacks, and out of a corepresented diagram it is the value of `H`.

## Main definitions

* `HigherFusion.shapeSpace P H`, `HigherFusion.shapeProd P K`,
  `HigherFusion.shapeSpace.homEquiv`.
* `HigherFusion.shapeSpace.evalIso`: the space out of a corepresented diagram.

## Main results

* `HigherFusion.shapeSpace.isPullback_of_glued`: glued diagrams give pullbacks.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat

universe u

namespace HigherFusion

variable {D : Type} [SmallCategory D]

/-- The space of maps from a diagram of sets to a diagram of simplicial sets. -/
def shapeSpace (P : D ⥤ Type u) (H : D ⥤ SSet.{u}) : SSet.{u} :=
  H.flip ⋙ coyoneda.obj (op P)

/-- The product of a diagram of sets, seen as discrete simplicial sets, with a simplicial set. -/
def shapeProd (P : D ⥤ Type u) (K : SSet.{u}) : D ⥤ SSet.{u} :=
  (P ⋙ discrete) ⊗ (Functor.const D).obj K

namespace shapeSpace

variable {P Q S T : D ⥤ Type u} {H : D ⥤ SSet.{u}}

/-- Restriction along a map of diagrams of sets. -/
def res (α : P ⟶ Q) (H : D ⥤ SSet.{u}) : shapeSpace Q H ⟶ shapeSpace P H :=
  Functor.whiskerLeft H.flip (coyoneda.map α.op)

/-- Restrictions along composites of shapes compose. -/
theorem res_comp (α : P ⟶ Q) (β : Q ⟶ S) :
    res (α ≫ β) H = res β H ≫ res α H := by
  ext q s
  exact Category.assoc α β s

/-- The restriction along an identity is the identity. -/
theorem res_id : res (𝟙 P) H = 𝟙 _ := by
  ext q s
  exact Category.id_comp s

/-- The element of a simplex at an element of the shape. -/
abbrev value {q : SimplexCategoryᵒᵖ} (s : (shapeSpace P H).obj q) {d : D} (p : P.obj d) :
    (H.obj d).obj q :=
  (s : P ⟶ H.flip.obj q).app d p

/-- Simplices with equal values at every point of the shape are equal. -/
theorem hom_ext {q : SimplexCategoryᵒᵖ} {s t : (shapeSpace P H).obj q}
    (h : ∀ (d : D) (p : P.obj d), value s p = value t p) : s = t :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (h d))

/-- A map into a space of maps out of a shape, as a map out of the product. -/
def desc {K : SSet.{u}} (f : K ⟶ shapeSpace P H) : shapeProd P K ⟶ H where
  app d := discreteDesc fun p =>
    { app := fun q => ↾fun k => value (f.app q k) p
      naturality := fun q q' θ => by
        ext k
        exact congrArg (fun s : (shapeSpace P H).obj q' => value s p)
          (NatTrans.naturality_apply f θ k) }
  naturality d d' g := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (f.app q x.2 : P ⟶ H.flip.obj q) g x.1

/-- A map out of the product, as a map into the space of maps out of the shape. -/
def transpose {K : SSet.{u}} (φ : shapeProd P K ⟶ H) : K ⟶ shapeSpace P H where
  app q := ↾fun k =>
    { app := fun d => ↾fun p => (φ.app d).app q (p, k)
      naturality := fun d d' g => by
        ext p
        exact congrArg (fun t : (shapeProd P K).obj d ⟶ H.obj d' => t.app q (p, k))
          (φ.naturality g) }
  naturality q q' θ := by
    refine ConcreteCategory.hom_ext _ _ fun k => hom_ext fun d p => ?_
    exact NatTrans.naturality_apply (φ.app d) θ ((p, k) : ((shapeProd P K).obj d).obj q)

/-- Maps into the space of maps out of a shape are maps out of the product. -/
def homEquiv (P : D ⥤ Type u) (H : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ shapeSpace P H) ≃ (shapeProd P K ⟶ H) where
  toFun := desc
  invFun := transpose
  left_inv _ := rfl
  right_inv _ := rfl

/-- The transpose of a restriction is the restriction of the transpose. -/
theorem desc_res (α : P ⟶ Q) {K : SSet.{u}} (f : K ⟶ shapeSpace Q H) :
    desc (f ≫ res α H) = (Functor.whiskerRight α discrete ▷ _) ≫ desc f :=
  rfl

/-- The transpose is natural in the source. -/
theorem desc_comp {K L : SSet.{u}} (j : K ⟶ L) (f : L ⟶ shapeSpace P H) :
    desc (j ≫ f) = (_ ◁ (Functor.const D).map j) ≫ desc f :=
  rfl

/-- Glued shapes give pullbacks of spaces: if `P` is covered by the images of `Q` and `T`, both
injective, which meet exactly in the image of `S`. -/
theorem isPullback_of_glued (α : S ⟶ Q) (π : S ⟶ T) (β : Q ⟶ P) (γ : T ⟶ P)
    (w : α ≫ β = π ≫ γ) (hcov : ∀ d p, (∃ x, β.app d x = p) ∨ ∃ y, γ.app d y = p)
    (hβ : ∀ d, Function.Injective (β.app d)) (hγ : ∀ d, Function.Injective (γ.app d))
    (hinter : ∀ d x y, β.app d x = γ.app d y → ∃ s, α.app d s = x ∧ π.app d s = y) :
    IsPullback (res β H) (res γ H) (res α H) (res π H) := by
  refine IsPullback.of_forall_isPullback_app fun q => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext s
    refine hom_ext fun d z => ?_
    exact congrArg (value (P := P) (H := H) s) (congrArg (fun t : S ⟶ P => t.app d z) w)
  · rintro s t ⟨h₁, h₂⟩
    refine hom_ext fun d p => ?_
    rcases hcov d p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun r : (shapeSpace Q H).obj q => value r x) h₁
    · exact congrArg (fun r : (shapeSpace T H).obj q => value r y) h₂
  · intro a b hab
    let a' : Q ⟶ H.flip.obj q := a
    let b' : T ⟶ H.flip.obj q := b
    let V : ∀ d, P.obj d → (H.flip.obj q).obj d := fun d p =>
      open Classical in
      if h : ∃ x, β.app d x = p then a'.app d h.choose
      else b'.app d ((hcov d p).resolve_left h).choose
    have agree : ∀ d x y, β.app d x = γ.app d y → a'.app d x = b'.app d y := fun d x y e => by
      obtain ⟨s, rfl, rfl⟩ := hinter d x y e
      exact congrArg (fun r : (shapeSpace S H).obj q => value r s) hab
    have hV₁ : ∀ d x, V d (β.app d x) = a'.app d x := fun d x => by
      have h : ∃ x', β.app d x' = β.app d x := ⟨x, rfl⟩
      simp only [V, dif_pos h]
      exact congrArg (a'.app d) (hβ d h.choose_spec)
    have hV₂ : ∀ d y, V d (γ.app d y) = b'.app d y := fun d y => by
      by_cases h : ∃ x, β.app d x = γ.app d y
      · simp only [V, dif_pos h]
        exact agree d _ _ h.choose_spec
      · simp only [V, dif_neg h]
        exact congrArg (b'.app d) (hγ d ((hcov d (γ.app d y)).resolve_left h).choose_spec)
    let s : P ⟶ H.flip.obj q :=
      { app := fun d => ↾(V d)
        naturality := fun d d' g => by
          ext p
          change V d' (P.map g p) = (H.flip.obj q).map g (V d p)
          rcases hcov d p with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · rw [← NatTrans.naturality_apply β g x, hV₁, hV₁, NatTrans.naturality_apply a' g x]
          · rw [← NatTrans.naturality_apply γ g y, hV₂, hV₂, NatTrans.naturality_apply b' g y] }
    exact ⟨s, hom_ext fun d x => hV₁ d x, hom_ext fun d y => hV₂ d y⟩

/-- A cocartesian square of shapes gives a pullback of spaces. -/
theorem isPullback_of_isPushout {α : S ⟶ Q} {π : S ⟶ T} {β : Q ⟶ P} {γ : T ⟶ P}
    (h : IsPushout α π β γ) : IsPullback (res β H) (res γ H) (res α H) (res π H) := by
  refine IsPullback.of_forall_isPullback_app fun q => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext s
    exact (Category.assoc α β s).symm.trans ((congrArg (fun t => t ≫ s) h.w).trans
      (Category.assoc π γ s))
  · rintro s t ⟨h₁, h₂⟩
    exact h.hom_ext h₁ h₂
  · intro a b hab
    exact ⟨h.desc (a : Q ⟶ H.flip.obj q) b hab, h.inl_desc _ _ hab, h.inr_desc _ _ hab⟩

/-- The space of maps out of the diagram corepresented by `c` is the value at `c`. -/
def evalIso (c : D) (H : D ⥤ SSet.{u}) : shapeSpace (corepresented.{u} c) H ≅ H.obj c :=
  NatIso.ofComponents (fun q => Equiv.toIso
    { toFun := fun s => value s (d := c) (ULift.up (𝟙 c) : (corepresented.{u} c).obj c)
      invFun := fun x =>
        { app := fun d => ↾fun p => (H.map p.down).app q x
          naturality := fun d d' g => by
            ext p
            exact congrArg (fun t : H.obj c ⟶ H.obj d' => t.app q x) (H.map_comp p.down g) }
      left_inv := fun s => hom_ext fun d p => by
        refine Eq.trans (NatTrans.naturality_apply (s : corepresented.{u} c ⟶ H.flip.obj q) p.down
          (ULift.up (𝟙 c) : (corepresented.{u} c).obj c)).symm ?_
        refine congrArg (ConcreteCategory.hom ((s : corepresented.{u} c ⟶ H.flip.obj q).app d)) ?_
        exact ULift.ext _ _ (Category.id_comp p.down)
      right_inv := fun x => congrArg (fun t : H.obj c ⟶ H.obj c => t.app q x) (H.map_id c) })
    (fun θ => rfl)

/-- Restriction along an arrow between corepresented diagrams is the action of the arrow. -/
theorem res_map_evalIso {c c' : D} (f : c ⟶ c') :
    res (corepresented.map.{u} f) H ≫ (evalIso c' H).hom = (evalIso c H).hom ≫ H.map f := by
  ext q s
  refine Eq.trans ?_ (NatTrans.naturality_apply (s : corepresented.{u} c ⟶ H.flip.obj q) f
    (ULift.up (𝟙 c) : (corepresented.{u} c).obj c))
  refine congrArg (ConcreteCategory.hom ((s : corepresented.{u} c ⟶ H.flip.obj q).app c')) ?_
  exact ULift.ext _ _ ((Category.comp_id f).trans (Category.id_comp f).symm)

end shapeSpace

end HigherFusion
