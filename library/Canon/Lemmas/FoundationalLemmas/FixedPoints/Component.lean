/-
Restriction of a map to path components.
-/
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint
import Mathlib.Analysis.Convex.PathConnected

/-!
# Maps of path components

A continuous map that is bijective on the homotopy groups of positive degree at a base point
restricts to a weak homotopy equivalence of the path components of the base point and of its
image.

## Main definitions and results

* `FoundationalLemmas.FixedPoints.componentMap`: the restriction to path components.
* `FoundationalLemmas.FixedPoints.isWeakHomotopyEquiv_componentMap`: it is a weak homotopy
  equivalence.
-/

open scoped Topology unitInterval Topology.Homotopy

universe u v

namespace FoundationalLemmas.FixedPoints

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The restriction of `f` to the path components of `x₀` and of `f x₀`. -/
def componentMap (f : C(X, Y)) (x₀ : X) : C(pathComponent x₀, pathComponent (f x₀)) :=
  ⟨fun x => ⟨f x, Joined.map x.2 f.continuous⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of the path component of `x₀`. -/
def componentIncl (x₀ : X) : C(pathComponent x₀, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A map from a path connected space lies in the path component of each of its values. -/
theorem range_subset_pathComponent {Z : Type*} [TopologicalSpace Z] [PathConnectedSpace Z]
    (g : C(Z, X)) {x₀ : X} {z₀ : Z} (h : g z₀ ∈ pathComponent x₀) (z : Z) :
    g z ∈ pathComponent x₀ :=
  Joined.trans h ((PathConnectedSpace.joined z₀ z).map g.continuous)

/-- The inclusion of a path component is bijective on the homotopy groups of positive degree. -/
theorem bijective_componentIncl (x₀ : X) (n : ℕ) [Nonempty (Fin n)] (x : pathComponent x₀) :
    Function.Bijective ((componentIncl x₀).onHomotopyGroup (Fin n) x) := by
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  have hbd : (0 : I^(Fin n)) ∈ Cube.boundary (Fin n) :=
    ⟨Classical.arbitrary _, Or.inl rfl⟩
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn' with
    | h p =>
      induction b using Quotient.inductionOn' with
      | h q =>
        intro hab
        obtain ⟨H⟩ := Quotient.exact hab
        have hH : ∀ z, H z ∈ pathComponent x₀ := range_subset_pathComponent H.toContinuousMap
          (z₀ := (0, 0)) (by
            change H (0, 0) ∈ _
            rw [H.apply_zero]
            exact (p.1 0).2)
        exact Quotient.sound
          ⟨{ toFun := fun z => ⟨H z, hH z⟩
             continuous_toFun := H.continuous.subtype_mk _
             map_zero_left := fun t => Subtype.ext (H.apply_zero t)
             map_one_left := fun t => Subtype.ext (H.apply_one t)
             prop' := fun t s hs => Subtype.ext (H.eq_fst t hs) }⟩
  · induction b using Quotient.inductionOn' with
    | h q =>
      have hq : ∀ t, q t ∈ pathComponent x₀ := range_subset_pathComponent q.1 (z₀ := 0) (by
        rw [q.2 0 hbd]
        exact x.2)
      exact ⟨Quotient.mk' ⟨⟨fun t => ⟨q t, hq t⟩, q.1.continuous.subtype_mk _⟩,
        fun t ht => Subtype.ext (q.2 t ht)⟩, rfl⟩

/-- A path component has one path component. -/
instance pathConnectedSpace_pathComponent (x₀ : X) : PathConnectedSpace (pathComponent x₀) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent

/-- A map bijective on the homotopy groups of positive degree at `x₀` restricts to a weak
homotopy equivalence of path components. -/
theorem isWeakHomotopyEquiv_componentMap (f : C(X, Y)) (x₀ : X)
    (h : ∀ (m : ℕ) [Nonempty (Fin m)], Function.Bijective (f.onHomotopyGroup (Fin m) x₀)) :
    (componentMap f x₀).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b =>
    ⟨ZerothHomotopy.mk ⟨x₀, mem_pathComponent_self x₀⟩, Subsingleton.elim _ _⟩⟩, fun n x => ?_⟩
  cases n with
  | zero =>
    have h1 : Subsingleton (HomotopyGroup (Fin 0) _ x) :=
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    have h2 : Subsingleton (HomotopyGroup (Fin 0) _ (componentMap f x₀ x)) :=
      HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b =>
      ⟨Quotient.mk' GenLoop.const, Subsingleton.elim _ _⟩⟩
  | succ m =>
    obtain ⟨γ⟩ := x.2.symm
    have hf : Function.Bijective (f.onHomotopyGroup (Fin (m + 1)) x.1) :=
      DeltaGeneratedQuillen.bijective_piMap_of_path f γ (m + 1) (h (m + 1))
    have e : (componentIncl (f x₀)).onHomotopyGroup (Fin (m + 1)) (componentMap f x₀ x) ∘
        (componentMap f x₀).onHomotopyGroup (Fin (m + 1)) x =
        f.onHomotopyGroup (Fin (m + 1)) x.1 ∘
          (componentIncl x₀).onHomotopyGroup (Fin (m + 1)) x := by
      funext a
      induction a using Quotient.inductionOn' with
      | h p => rfl
    exact ((bijective_componentIncl (f x₀) (m + 1) (componentMap f x₀ x)).of_comp_iff' _).1
      (e ▸ hf.comp (bijective_componentIncl x₀ (m + 1) x))

end FoundationalLemmas.FixedPoints
