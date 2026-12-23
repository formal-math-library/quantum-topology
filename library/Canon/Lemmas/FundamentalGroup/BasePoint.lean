/-
Change of base point in the fundamental group.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Change of base point and induced maps

Lemmas on Mathlib's `FundamentalGroup.fundamentalGroupMulEquivOfPath` (change of base point along a
path) and `FundamentalGroup.map` (the homomorphism induced by a continuous map): the change of base
point depends only on the homotopy class of the path, is compatible with concatenation, is a
conjugation for a loop, and commutes with induced maps; the induced map is functorial, and is
bijective for a homeomorphism.
-/

open CategoryTheory

namespace FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The change of base point along `p` sends the class of a loop `f` at `x` to the class of
`p⁻¹ · f · p`. -/
theorem fundamentalGroupMulEquivOfPath_apply {x y : X} (p : Path x y) (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p f =
      (Path.Homotopic.Quotient.mk p.symm).trans
        ((toPath f).trans (Path.Homotopic.Quotient.mk p)) :=
  rfl

/-- Homotopic paths give the same change of base point. -/
theorem fundamentalGroupMulEquivOfPath_congr {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    fundamentalGroupMulEquivOfPath p = fundamentalGroupMulEquivOfPath q := by
  have : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := Quotient.sound h
  unfold fundamentalGroupMulEquivOfPath
  exact congrArg (fun i => ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm i).conj) this

/-- The change of base point along a concatenation is the composite of the changes of base
point. -/
theorem fundamentalGroupMulEquivOfPath_trans {x y z : X} (p : Path x y) (q : Path y z)
    (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath (p.trans q) f =
      fundamentalGroupMulEquivOfPath q (fundamentalGroupMulEquivOfPath p f) := by
  have : (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk z)).symm
      (Path.Homotopic.Quotient.mk (p.trans q)) =
      (Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)).symm
        (Path.Homotopic.Quotient.mk p) ≪≫
      (Groupoid.isoEquivHom (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk z)).symm
        (Path.Homotopic.Quotient.mk q) := Iso.ext rfl
  exact (congrArg (fun i => Iso.conj i f) this).trans (Iso.trans_conj _ _ f)

/-- The change of base point along a loop is the conjugation by its class. -/
theorem fundamentalGroupMulEquivOfPath_loop {x : X} (l : Path x x) (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath l f =
      MulAut.conj (fromPath (Path.Homotopic.Quotient.mk l)) f := by
  simp only [fundamentalGroupMulEquivOfPath, MulAut.conj_apply]
  rw [Iso.conj_apply]
  rfl

/-- The change of base point along the constant path is the identity. -/
theorem fundamentalGroupMulEquivOfPath_refl {x : X} (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath (Path.refl x) f = f := by
  have h1 : ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)).symm
      (Path.Homotopic.Quotient.mk (Path.refl x))) = Iso.refl _ := Iso.ext rfl
  exact (congrArg (fun i => Iso.conj i f) h1).trans (Iso.refl_conj f)

/-- Carrying a class along a path and back along the reversed path gives the class back. -/
theorem fundamentalGroupMulEquivOfPath_symm_apply {x y : X} (p : Path x y)
    (f : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p.symm (fundamentalGroupMulEquivOfPath p f) = f := by
  rw [← fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_congr (q := Path.refl x)
      ⟨(Path.Homotopy.reflTransSymm p).symm⟩,
    fundamentalGroupMulEquivOfPath_refl]

/-- Induced maps commute with changes of base point: for a continuous map `f` and a path `p` from
`x` to `y`, carrying a class along `p` and then applying `f` is the same as applying `f` and then
carrying along the image path. -/
theorem map_fundamentalGroupMulEquivOfPath (f : C(X, Y)) {x y : X} (p : Path x y)
    (g : FundamentalGroup X x) :
    map f y (fundamentalGroupMulEquivOfPath p g) =
      fundamentalGroupMulEquivOfPath (p.map f.continuous) (map f x g) := by
  have h : ∀ (a b : FundamentalGroupoid X) (q : a ⟶ b) (l : a ⟶ a),
      (FundamentalGroupoid.map f).map (Groupoid.inv q ≫ l ≫ q) =
        Groupoid.inv ((FundamentalGroupoid.map f).map q) ≫ (FundamentalGroupoid.map f).map l ≫
          (FundamentalGroupoid.map f).map q := by
    intro a b q l
    rw [Functor.map_comp, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
      ← Groupoid.inv_eq_inv]
  exact h _ _ (Path.Homotopic.Quotient.mk p) g

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (x : X) (p : FundamentalGroup X x) :
    map (g.comp f) x p = map g (f x) (map f x p) := by
  induction p using Quotient.inductionOn with
  | _ l => rfl

/-- The map induced by the identity is the identity. -/
theorem map_id_apply (x : X) (p : FundamentalGroup X x) :
    map (ContinuousMap.id X) x p = p := by
  induction p using Quotient.inductionOn with
  | _ l => rfl

/-- A continuous map with a continuous left inverse induces an injective map of fundamental
groups. -/
theorem map_injective_of_comp_eq_id (f : C(X, Y)) (g : C(Y, X)) (h : g.comp f = ContinuousMap.id X)
    (x : X) : Function.Injective (map f x) := by
  have key : ∀ k : C(X, X), k = ContinuousMap.id X → Function.Injective (map k x) := by
    rintro k rfl
    intro p q hpq
    rwa [map_id_apply, map_id_apply] at hpq
  intro p q hpq
  apply key _ h
  rw [map_comp_apply, map_comp_apply, hpq]

/-- A continuous map with a continuous right inverse `g` induces a surjective map of fundamental
groups at every base point of the form `g y`. -/
theorem map_surjective_of_comp_eq_id (f : C(X, Y)) (g : C(Y, X)) (h : f.comp g = ContinuousMap.id Y)
    (y : Y) : Function.Surjective (map f (g y)) := by
  have key : ∀ k : C(Y, Y), k = ContinuousMap.id Y → ∀ p : FundamentalGroup Y (k y),
      ∃ q : FundamentalGroup Y y, map k y q = p := by
    rintro k rfl p
    exact ⟨p, map_id_apply y p⟩
  intro p
  obtain ⟨q, hq⟩ := key _ h p
  exact ⟨map g y q, by rw [← map_comp_apply, hq]⟩

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem map_homeomorph_bijective (h : X ≃ₜ Y) (x : X) :
    Function.Bijective (map (h : C(X, Y)) x) := by
  refine ⟨map_injective_of_comp_eq_id _ (h.symm : C(Y, X)) (by ext; simp) x, ?_⟩
  have hs := map_surjective_of_comp_eq_id (h : C(X, Y)) (h.symm : C(Y, X)) (by ext; simp) (h x)
  have key : ∀ x' : X, x' = x → Function.Surjective (map (h : C(X, Y)) x') →
      Function.Surjective (map (h : C(X, Y)) x) := by
    rintro x' rfl hx'
    exact hx'
  exact key _ (h.symm_apply_apply x) hs

end FundamentalGroup
