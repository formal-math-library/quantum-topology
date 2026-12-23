import Canon.HigherCat.CoherentNat
import Canon.HigherCat.LoopAction

/-!
# The edge of a coherent transformation at an arrow

A homotopy coherent transformation from `F` to `G` gives, at an arrow `f : a ⟶ b` and a vertex
`x` of `F a`, an edge of `G b` from the image under `f` of the value at `x` to the value at the
image of `x` under `f`.

## Main definitions

* `HigherCat.CoherentFamily.edgeAt`: this edge.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The value of a family at an object and a vertex, as a vertex. -/
def CoherentFamily.pointAt (φ : CoherentFamily F G (Δ[0] : SSet.{u})) (a : D)
    (x : F.obj a _⦋0⦌) : G.obj a _⦋0⦌ :=
  SSet.yonedaEquiv (φ.evalAt a x)

/-- The edge of a family at an arrow and a vertex of its source. -/
def CoherentFamily.edgeAt (φ : CoherentFamily F G (Δ[0] : SSet.{u})) {a b : D} (f : a ⟶ b)
    (x : F.obj a _⦋0⦌) : Δ[1] ⟶ G.obj b :=
  lift (SSet.const x) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
    φ 1 (ComposableArrows.mk₁ f)

/-- The family at the constant chain of length zero on the unique vertices is the value. -/
theorem CoherentFamily.lift_comp_mk₀ (φ : CoherentFamily F G (Δ[0] : SSet.{u})) (a : D)
    (x : F.obj a _⦋0⦌) :
    lift (SSet.const x) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
      φ 0 (ComposableArrows.mk₀ a) = SSet.const (φ.pointAt a x) := by
  rw [← SSet.yonedaEquiv_symm_zero (φ.pointAt a x), CoherentFamily.pointAt,
    Equiv.symm_apply_apply, CoherentFamily.evalAt]
  congr 2
  congr 1 <;> exact Limits.IsTerminal.hom_ext SSet.stdSimplex.isTerminalObj₀ _ _

/-- The edge at an end is the family of the chain of length zero there, between the two maps
that lead to and from that end. -/
theorem CoherentFamily.IsCoherent.intervalVertex_edgeAt
    {φ : CoherentFamily F G (Δ[0] : SSet.{u})} (h : φ.IsCoherent) {a b : D} (f : a ⟶ b)
    (x : F.obj a _⦋0⦌) (i : Fin 2) :
    intervalVertex i ≫ φ.edgeAt f x =
      lift (SSet.const ((F.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le i)))).app
          (op ⦋0⦌) x)) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
        φ 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (ComposableArrows.mk₁ f)) ≫
          G.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.le_last i))) := by
  have hc := h 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (ComposableArrows.mk₁ f)
  have e : intervalVertex i ≫
      lift (SSet.const x) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) =
      lift (SSet.const x) (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ≫
        F.obj a ◁ (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ▷ Δ[0]) := by
    have hi : (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        intervalVertex i := rfl
    rw [hi]
    simp
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ 1 (ComposableArrows.mk₁ f)) e).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc.symm).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

/-- The edge starts at the image of the value. -/
theorem CoherentFamily.IsCoherent.intervalVertex_zero_edgeAt
    {φ : CoherentFamily F G (Δ[0] : SSet.{u})} (h : φ.IsCoherent) {a b : D} (f : a ⟶ b)
    (x : F.obj a _⦋0⦌) :
    intervalVertex 0 ≫ φ.edgeAt f x = SSet.const ((G.map f).app (op ⦋0⦌) (φ.pointAt a x)) := by
  refine (h.intervalVertex_edgeAt f x 0).trans ?_
  have key : φ 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op
      (ComposableArrows.mk₁ f)) = φ 0 (ComposableArrows.mk₀ a) :=
    eq_of_heq (congr_arg_heq (φ 0) (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ a) rfl))
  have hx : (F.map ((ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le (0 : Fin 2))))).app
      (op ⦋0⦌) x = x :=
    congrArg (fun g => g.app (op ⦋0⦌) x) (F.map_id a)
  rw [← SSet.const_comp, ← CoherentFamily.lift_comp_mk₀]
  exact (congr (congrArg (fun z g => lift (SSet.const z) _ ≫ g) hx)
    (congr (congrArg (fun k g => k ≫ g) key) (congrArg G.map (rfl : _ = f)))).trans
      (Category.assoc _ _ _).symm

/-- The edge ends at the value at the image. -/
theorem CoherentFamily.IsCoherent.intervalVertex_one_edgeAt
    {φ : CoherentFamily F G (Δ[0] : SSet.{u})} (h : φ.IsCoherent) {a b : D} (f : a ⟶ b)
    (x : F.obj a _⦋0⦌) :
    intervalVertex 1 ≫ φ.edgeAt f x = SSet.const (φ.pointAt b ((F.map f).app (op ⦋0⦌) x)) := by
  refine (h.intervalVertex_edgeAt f x 1).trans ?_
  have key : φ 0 ((nerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op
      (ComposableArrows.mk₁ f)) = φ 0 (ComposableArrows.mk₀ b) :=
    eq_of_heq (congr_arg_heq (φ 0) (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ b) rfl))
  rw [← CoherentFamily.lift_comp_mk₀]
  exact congrArg (_ ≫ ·) ((congr (congrArg (fun k g => k ≫ g) key) (G.map_id b)).trans
    (Category.comp_id _))

end HigherCat
