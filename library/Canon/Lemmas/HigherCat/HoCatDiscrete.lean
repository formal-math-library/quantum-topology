import Canon.Lemmas.HigherCat.HoCat

/-!
# Functors out of the homotopy category of a simplicial space with discrete levels

For the simplicial space with discrete levels of a simplicial set `N` the generators of the
homotopy category are the edges of `N` and the relations are given by the degenerate edges and
the triangles of `N`, so that an assignment on vertices and edges that sends degenerate edges to
identities and the long edge of every triangle to the composite of the two short ones extends to
a functor.

## Main definitions and results

* `HigherCat.discreteSpace.hoCatLift`: the functor out of the homotopy category of a simplicial
  set given by an assignment on vertices and edges.
* `HigherCat.discreteSpace.homMk_symm_comp_of_compStruct`: the morphisms given by the short
  edges of a triangle compose to the morphism given by its long edge.
-/

universe w v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

namespace discreteSpace

variable (N : SSet.{u}) {C : Type w} [Category.{v} C] (φ : N _⦋0⦌ → C)
  (ψ : ∀ x y : N _⦋0⦌, N.Edge x y → (φ x ⟶ φ y))

variable (hid : ∀ x : N _⦋0⦌, ψ x x (SSet.Edge.id x) = 𝟙 (φ x))
  (hcomp : ∀ (x y z : N _⦋0⦌) (e₀₁ : N.Edge x y) (e₁₂ : N.Edge y z) (e₀₂ : N.Edge x z),
    SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ → ψ x y e₀₁ ≫ ψ y z e₁₂ = ψ x z e₀₂)

/-- The functor out of the homotopy category of the simplicial space with discrete levels of a
simplicial set `N` given by an assignment `φ` on the vertices of `N` and an assignment `ψ` on
its edges, when `ψ` sends every degenerate edge to an identity and, for every triangle of `N`,
the long edge to the composite of the two short edges. -/
noncomputable def hoCatLift : hoCat (discreteSpace.obj N) ⥤ C :=
  hoCat.lift (X := discreteSpace.obj N) φ
    (fun x y => Quot.lift (fun a => ψ x y (homObjEquiv N x y a))
      (fun a b h => congrArg (ψ x y) ((π₀_mk_eq_iff N x y a b).1 h)))
    (fun x => (congrArg (ψ x x) (homObjEquiv_idHom N x)).trans (hid x))
    (fun x y z t => by
      obtain ⟨c⟩ := (exists_comp_iff N x y z _ _ _).1 ⟨t, rfl, rfl, rfl⟩
      exact hcomp x y z _ _ _ c)

/-- The functor given by an assignment on vertices and edges acts on objects as the
assignment on vertices. -/
theorem hoCatLift_obj_mk (x : N _⦋0⦌) :
    (hoCatLift N φ ψ hid hcomp).obj (hoCat.mk (X := discreteSpace.obj N) x) = φ x :=
  rfl

/-- The functor given by an assignment on vertices and edges sends the class of an arrow to the
value of the assignment at its underlying edge. -/
theorem hoCatLift_map_homMk {x y : N _⦋0⦌} (a : ((discreteSpace.obj N).homSpace x y).Obj) :
    (hoCatLift N φ ψ hid hcomp).map (hoCat.homMk a) = ψ x y (homObjEquiv N x y a) :=
  hoCat.lift_map_homMk (X := discreteSpace.obj N) φ _ _ _ a

/-- In the homotopy category of the simplicial space with discrete levels of `N`, the classes of
the two short edges of a triangle of `N` compose to the class of its long edge. -/
theorem homMk_comp_of_compStruct {x y z : N _⦋0⦌} {a : ((discreteSpace.obj N).homSpace x y).Obj}
    {b : ((discreteSpace.obj N).homSpace y z).Obj} {c : ((discreteSpace.obj N).homSpace x z).Obj}
    (h : SSet.Edge.CompStruct (homObjEquiv N x y a) (homObjEquiv N y z b) (homObjEquiv N x z c)) :
    hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c := by
  obtain ⟨t, h₁, h₂, h₃⟩ := (exists_comp_iff N x y z a b c).2 ⟨h⟩
  have e₁ : hoCat.homMk (objMap ((discreteSpace.obj N).compFirst x y z) t) = hoCat.homMk a :=
    hoCat.homMk_congr (Quot.sound h₁)
  have e₂ : hoCat.homMk (objMap ((discreteSpace.obj N).compSecond x y z) t) = hoCat.homMk b :=
    hoCat.homMk_congr (Quot.sound h₂)
  have e₃ : hoCat.homMk (objMap ((discreteSpace.obj N).compComposite x y z) t) = hoCat.homMk c :=
    hoCat.homMk_congr (Quot.sound h₃)
  rw [← e₁, ← e₂, ← e₃]
  exact hoCat.homMk_comp t

/-- In the homotopy category of the simplicial space with discrete levels of `N`, the morphisms
given by the two short edges of a triangle of `N` compose to the morphism given by its long
edge. -/
theorem homMk_symm_comp_of_compStruct {x y z : N _⦋0⦌} {e₀₁ : N.Edge x y} {e₁₂ : N.Edge y z}
    {e₀₂ : N.Edge x z} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    hoCat.homMk ((homObjEquiv N x y).symm e₀₁) ≫ hoCat.homMk ((homObjEquiv N y z).symm e₁₂) =
      hoCat.homMk ((homObjEquiv N x z).symm e₀₂) :=
  homMk_comp_of_compStruct N (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h)

end discreteSpace

end HigherCat
