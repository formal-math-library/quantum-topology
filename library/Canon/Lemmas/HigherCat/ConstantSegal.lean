import Canon.HigherCat.NUple
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.OneFold
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.ToInvSpace
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Constant simplicial spaces, products of discrete spaces, diagrams with two directions

The constant simplicial space on a simplicial set `K` is a Segal space exactly when `K` is a
Kan complex; all its arrows are identity arrows and hence invertible, so that it is then a
complete Segal space. This is the way a space is regarded as a complete Segal space.

The discrete simplicial set on a product of types is the product of the discrete simplicial
sets, and a map into such a product whose components come from functions is a weak homotopy
equivalence exactly when the function into the product of the types is bijective.

A simplicial space `X` gives two 2-uple simplicial spaces: `(k, l) ↦ X_l`, constant in the first
direction, and the extension `(k, l) ↦ X_k` of `X` by a constant second direction. Their slices
are `X` in one direction and constant in the other. These diagrams serve as examples that
separate conditions on the two directions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A square of Kan complexes whose left and right sides are identities is a homotopy pullback
square. -/
theorem isHomotopyPullback_id_left {X Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Z]
    (f : X ⟶ Z) : IsHomotopyPullback (𝟙 X) f f (𝟙 Z) :=
  .of_isWeakEquivalence_lift (by simp) (isWeakEquivalence_hoPullback_lift_id f)

variable (K : SSet.{u})

/-- The constant simplicial space on a Kan complex is a Segal space. -/
theorem isSegalSpace_const [SSet.KanComplex K] :
    IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) :=
  ⟨fun _ => ‹SSet.KanComplex K›, fun _ _ => isHomotopyPullback_id_left (𝟙 K)⟩

/-- The constant simplicial space on a simplicial set `K` is a Segal space exactly when `K` is
a Kan complex. -/
theorem isSegalSpace_const_iff :
    IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) ↔ SSet.KanComplex K :=
  ⟨fun h => h.1 0, fun _ => isSegalSpace_const K⟩

/-- The degenerate composition witness of a constant simplicial space on a point `e`: the point
`e` itself, regarded as a triangle, with constant paths. -/
noncomputable def constWitness (e : K _⦋0⦌) :
    (compSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) e e e) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := (SSet.const e : Δ[0] ⟶ K)) (b := 𝟙 Δ[0]) (by
    ext : 1
    · simp
    · ext : 1 <;> simp))

/-- The first arrow of the degenerate composition witness on `e` is the identity arrow. -/
theorem first_constWitness (e : K _⦋0⦌) :
    (compSpace.first ((Functor.const SimplexCategoryᵒᵖ).obj K) e e e).app (op ⦋0⦌)
      (constWitness K e) = mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e := by
  unfold constWitness mapSpace.idPoint
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans ?_
  congr 1
  dsimp only [compSpace.first]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ rfl (Category.comp_id _)

/-- The second arrow of the degenerate composition witness on `e` is the identity arrow. -/
theorem second_constWitness (e : K _⦋0⦌) :
    (compSpace.second ((Functor.const SimplexCategoryᵒᵖ).obj K) e e e).app (op ⦋0⦌)
      (constWitness K e) = mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e := by
  unfold constWitness mapSpace.idPoint
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans ?_
  congr 1
  dsimp only [compSpace.second]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ rfl (Category.comp_id _)

/-- The composite arrow of the degenerate composition witness on `e` is the identity arrow. -/
theorem composite_constWitness (e : K _⦋0⦌) :
    (compSpace.composite ((Functor.const SimplexCategoryᵒᵖ).obj K) e e e).app (op ⦋0⦌)
      (constWitness K e) = mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e := by
  unfold constWitness mapSpace.idPoint
  refine (SSet.yonedaEquiv_comp (hoPullback.lift _) _).symm.trans ?_
  congr 1
  dsimp only [compSpace.composite]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ rfl (Category.comp_id _)

/-- In a constant simplicial space every arrow is an identity arrow, hence invertible. -/
theorem isInvertible_const (e : K _⦋0⦌) :
    IsInvertible ((Functor.const SimplexCategoryᵒᵖ).obj K) e := by
  have h : IsComposite ((Functor.const SimplexCategoryᵒᵖ).obj K)
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e))
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e))
      (SSet.π₀.mk (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e)) :=
    ⟨constWitness K e, by rw [first_constWitness], by rw [second_constWitness],
      by rw [composite_constWitness]⟩
  exact ⟨⟨_, h⟩, ⟨_, h⟩⟩

/-- In a constant simplicial space every simplex of the level `1` lies in the space of
invertible arrows. -/
theorem invSpace_const : invSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) = ⊤ := by
  refine top_unique fun n s _ => ?_
  exact fun i => isInvertible_const K _

/-- The constant simplicial space on a simplicial set `K` is a complete Segal space exactly when
`K` is a Kan complex. -/
theorem isCompleteSegalSpace_const_iff :
    IsCompleteSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) ↔ SSet.KanComplex K := by
  constructor
  · intro h
    exact h.1.1 0
  · intro h
    rw [isCompleteSegalSpace_iff_exists]
    refine ⟨isSegalSpace_const K, ?_⟩
    rw [invSpace_const]
    refine ⟨(SSet.Subcomplex.topIso K).inv, ?_, isWeakEquivalence_of_isIso _⟩
    rfl

section DiscreteProduct

open Limits

variable {ι : Type} {T : ι → Type u} {S : Type u}

/-- The discrete simplicial set on a product of types, with the projections, is a product of
the discrete simplicial sets. -/
noncomputable def discretePiIsLimit (T : ι → Type u) :
    IsLimit (Fan.mk (discrete.obj (∀ i, T i)) fun i => discrete.map (↾fun x : ∀ i, T i => x i)) :=
  Fan.IsLimit.mk _
    (fun s =>
      { app := fun k => ↾fun x i => (s.proj i).app k x
        naturality := fun k l f => by
          ext x
          funext i
          exact discrete_app_map (s.proj i) f x })
    (fun s i => by
      ext k x
      rfl)
    (fun s m hm => by
      ext k x
      funext i
      exact congrArg (fun φ : s.pt ⟶ discrete.obj (T i) => φ.app k x) (hm i))

/-- The map into a product of discrete simplicial sets with components `discrete.map (g i)` is a
weak homotopy equivalence exactly when the function with components `g i` into the product of
the types is bijective. -/
theorem isWeakEquivalence_pi_lift_discrete_map_iff (g : ∀ i, S → T i) :
    IsWeakEquivalence (Pi.lift fun i => discrete.map (↾g i)) ↔
      Function.Bijective fun s i => g i s := by
  have e : Pi.lift (fun i => discrete.map (↾g i)) =
      discrete.map (↾fun s i => g i s) ≫
        ((discretePiIsLimit T).conePointUniqueUpToIso (limit.isLimit _)).hom := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Pi.lift_π, Category.assoc]
    erw [IsLimit.conePointUniqueUpToIso_hom_comp]
    rfl
  rw [e, ← isWeakEquivalence_discrete_map_iff]
  constructor
  · intro h
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h
  · intro h
    exact h.comp (isWeakEquivalence_of_isIso _)

end DiscreteProduct

/-! ### A simplicial space as a diagram with two directions -/

/-- A simplicial space whose structure maps are all the identity of one simplicial set `K` is
the constant simplicial space on `K`. -/
theorem eq_const_of_map_eq_id (Z : SimplicialObject SSet.{u}) (K : SSet.{u})
    (hobj : ∀ a, Z.obj a = K)
    (hmap : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b),
      Z.map f = eqToHom ((hobj a).trans (hobj b).symm)) :
    Z = (Functor.const SimplexCategoryᵒᵖ).obj K :=
  CategoryTheory.Functor.ext hobj fun a b f => by rw [hmap]; simp

/-- A map of simplicial sets that is an identity map is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_eq_id {K L : SSet.{u}} (f : K ⟶ L) (h : K = L)
    (hf : f = eqToHom h) : IsWeakEquivalence f := by
  subst h
  subst hf
  exact isWeakEquivalence_id _

/-- The degeneracy map from the objects to the arrows of the ordered set `Fin 2` is not
surjective: the arrow `0 ⟶ 1` is not an identity. -/
theorem not_surjective_nerve_fin_two_degeneracy :
    ¬ Function.Surjective
      ((nerve (Fin 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) := by
  intro h
  obtain ⟨x, hx⟩ := h (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))))
  have h0 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 0) hx
  have h1 := congrArg (fun s : (nerve (Fin 2)) _⦋1⦌ => s.obj 1) hx
  exact absurd (h0.symm.trans h1) (by decide)

namespace NUpleSimplicialSpace

/-- The 2-uple simplicial space `(k, l) ↦ X_l` of a simplicial space `X`: constant in the
first direction, and `X` in the second. -/
def vertical (X : SimplicialObject SSet.{u}) : NUpleSimplicialSpace.{u} 2 :=
  (Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙ X

variable (X : SimplicialObject SSet.{u})

/-- The slices of `(k, l) ↦ X_l` in the second direction are `X`. -/
theorem vertical_slice_one (k : Fin 2 → SimplexCategory) : (vertical X).slice 1 k = X :=
  rfl

/-- The slices of `(k, l) ↦ X_l` in the first direction are constant. -/
theorem vertical_slice_zero (k : Fin 2 → SimplexCategory) :
    (vertical X).slice 0 k = (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (k 1))) :=
  eq_const_of_map_eq_id _ _ (fun _ => rfl) fun _ => X.map_id _

/-- The degeneracy map of `(k, l) ↦ X_l` from the level `(0, 0)` to the level `k` is the
degeneracy map of `X` from the level `0` to the level `k 1`. -/
theorem vertical_map_toZero (k : Fin 2 → SimplexCategory) :
    (vertical X).map (toZero k).op = X.map ((k 1).const ⦋0⦌ 0).op :=
  rfl

/-- The slices in the first direction of the extension `(k, l) ↦ X_k` of a simplicial space by
a constant direction are `X`. -/
theorem extension_slice_zero (k : Fin 2 → SimplexCategory) :
    (ofSimplicial.obj X).extension.slice 0 k = X :=
  rfl

/-- The slices in the second direction of the extension `(k, l) ↦ X_k` are constant. -/
theorem extension_slice_one (k : Fin 2 → SimplexCategory) :
    (ofSimplicial.obj X).extension.slice 1 k =
      (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (k 0))) :=
  eq_const_of_map_eq_id _ _ (fun _ => rfl) fun _ => X.map_id _

end NUpleSimplicialSpace

end HigherCat
