import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.LeftFibrationVertices

/-!
# Sets of points over the nerve of a category closed under edges

In a left fibration over the nerve of a category let two edges leave a point over morphisms `f`
and `f ≫ h`.  A set of points closed under targets of edges that contains the end of the first
contains the end of the second.

## Main results

* `SSet.leftFibrations.mem_of_factor`.
-/

universe v u

open CategoryTheory Simplicial Opposite InfinityCat

namespace SSet.leftFibrations

variable {C : Type u} [Category.{v} C] {X : SSet.{max u v}} {q : X ⟶ nerve C}

/-- The end of an edge over `f ≫ h` receives, through a point of the fibre, an edge from the end
of an edge over `f` with the same start. -/
theorem mem_of_factor (hq : leftFibrations q) (Z : Set (X _⦋0⦌))
    (hZ : ∀ a b : X _⦋0⦌, Edge a b → a ∈ Z → b ∈ Z) {x x' z : X _⦋0⦌} (e : Edge x x')
    (d : Edge x z) (h : nerveEquiv (q.app _ x') ⟶ nerveEquiv (q.app _ z))
    (hh : nerve.homEquiv (e.map q) ≫ h = nerve.homEquiv (d.map q)) (hx' : x' ∈ Z) : z ∈ Z := by
  have := hq.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration q
  let g : Edge (q.app _ x') (q.app _ z) := nerve.homEquiv.symm h
  obtain ⟨e₂, he₂s, he₂, -⟩ := hq.isCoCartesianFibration.2 x' g.edge g.src_eq
  let e₂' : Edge x' (X.δ 0 e₂) := Edge.mk e₂ he₂s rfl
  have htgt : q.app _ (X.δ 0 e₂) = q.app _ z := by
    exact (δ_naturality_apply q 0 e₂).trans ((congrArg _ he₂).trans g.tgt_eq)
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct e e₂'
  have hc : q.app _ c.edge = q.app _ d.edge := by
    let c' : Edge (q.app _ x) (q.app _ z) :=
      Edge.mk (q.app _ c.edge) (c.map q).src_eq ((c.map q).tgt_eq.trans htgt)
    suffices c' = d.map q from congrArg Edge.edge this
    refine nerve.homEquiv.injective ?_
    have hs : Edge.CompStruct (e.map q) g c' :=
      Edge.CompStruct.mk (q.app _ s.simplex) (s.map q).d₂
        ((s.map q).d₀.trans he₂) (s.map q).d₁
    rw [← nerve.homEquiv_comp hs, Equiv.apply_symm_apply, hh]
  obtain ⟨l, -⟩ := exists_edge_of_equivalent (hq.areNaturallyEquivalentOver_of_edges c d hc)
  exact hZ _ _ l (hZ _ _ e₂' hx')

end SSet.leftFibrations
