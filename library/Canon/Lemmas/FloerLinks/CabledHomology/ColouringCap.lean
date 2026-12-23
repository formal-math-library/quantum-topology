/-
The sphere with an input ball in the theory of colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.EmptyFilling

/-!
# Colourings of the cap

In the theory of colourings a sphere with an input ball takes a class of the round unknot to the sum
of its values at the constant colourings, and the empty surface has the value `1`.

## Main results

* `FloerLinks.ColouringTheory.stateSum_of_isEmpty`: the empty surface.
* `FloerLinks.ColouringTheory.stateSum_of_connectedSpace`: a connected surface without output.
* `FloerLinks.ColouringTheory.exists_connected_cap`: a cap is connected.
* `FloerLinks.ColouringTheory.sum_values_of_cap`: a class that evaluates on the cap like the
  empty surface.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set

noncomputable section

namespace FloerLinks.ColouringTheory

variable {C : Type} {R : Type} [CommRing R]

/-- An empty space has exactly one colouring. -/
theorem nonempty_unique_colouring (X : Type) [TopologicalSpace X] [IsEmpty X] :
    Nonempty (Unique (LocallyConstant X C)) :=
  ⟨⟨⟨fun p => isEmptyElim p, fun s => by
    rw [Subsingleton.elim (_ ⁻¹' s) ∅]
    exact isOpen_empty⟩⟩, fun _ => LocallyConstant.ext fun p => isEmptyElim p⟩

variable {T K : SphereLink} [IsEmpty T.carrier]

/-- The empty surface has the value `1`. -/
theorem stateSum_of_isEmpty [Finite C] (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) T)
    [IsEmpty Z.surface.carrier]
    (u : ∀ e : Empty, LocallyConstant (e.elim : SphereLink).carrier C → R)
    (c : LocallyConstant T.carrier C) : stateSum Z u c = 1 := by
  obtain ⟨_⟩ := nonempty_unique_colouring (C := C) Z.surface.carrier
  obtain ⟨_⟩ := nonempty_unique_colouring (C := C) T.carrier
  rw [stateSum, show extensions Z c = {default} from
    Finset.eq_singleton_iff_unique_mem.2 ⟨(mem_extensions _).2 (Subsingleton.elim _ _),
      fun _ _ => Subsingleton.elim _ _⟩, Finset.sum_singleton]
  exact Fintype.prod_empty _

/-- A connected surface with one input ball and without output link has the sum of the values at the
constant colourings. -/
theorem stateSum_of_connectedSpace [Fintype C] (E : Diagram (fun _ : Unit => K) T)
    [ConnectedSpace E.surface.carrier] (u : LocallyConstant K.carrier C → R)
    (c : LocallyConstant T.carrier C) :
    stateSum E (fun _ => u) c = ∑ y, u (LocallyConstant.const _ y) := by
  classical
  obtain ⟨p₀⟩ : Nonempty E.surface.carrier := inferInstance
  obtain ⟨_⟩ := nonempty_unique_colouring (C := C) T.carrier
  refine (Finset.sum_bij (fun y _ => LocallyConstant.const _ y)
    (fun y _ => (mem_extensions E).2 (Subsingleton.elim _ _)) (fun y _ z _ hyz => ?_)
    (fun f _ => ⟨f p₀, Finset.mem_univ _, ?_⟩) fun y _ => ?_).symm
  · exact LocallyConstant.congr_fun hyz p₀
  · exact LocallyConstant.ext fun p => f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
  · rw [Fintype.prod_unique]
    rfl

/-- There is a connected cap. -/
theorem exists_connected_cap :
    ∃ E : Diagram (fun _ : Unit => roundUnknot)
        (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ((E.ball ()).toFun '' closedBall 0 1 ∩
          {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} =
          (E.ball ()).toFun '' flatDisc ∧
        E.surface.carrier = {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} \
          (E.ball ()).toFun '' Metric.ball 0 1) ∧
      ConnectedSpace E.surface.carrier := by
  obtain ⟨E, hball, hsurf⟩ := CapDiagram.exists_diagram CapDiagram.capSurface rfl rfl
    CapDiagram.crosses
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · rw [hball]
    exact CapDiagram.ballMap_image_inter
  · rw [hball, hsurf]
    exact CapDiagram.range_capDisc
  · rw [hsurf]
    have := CapDiagram.contractibleSpace_range_capDisc
    exact (inferInstance : ConnectedSpace (range CapDiagram.capDisc))

instance isEmpty_carrier_empty : IsEmpty (OrientedFramedLink.empty (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).carrier :=
  isEmpty_coe_sort.2 (by simp [OrientedFramedLink.empty, OrientedFramedLink.carrier])

/-- If a class evaluates on the caps like the empty surface, then its values at the constant
colourings have the sum `1`. -/
theorem sum_values_of_cap [Fintype C] {x : Part C R roundUnknot (0, ((1 : ℕ) : ℤ) - 1)}
    (h : ∀ E : Diagram (fun _ : Unit => roundUnknot)
        (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ((E.ball ()).toFun '' closedBall 0 1 ∩
          {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} =
          (E.ball ()).toFun '' flatDisc ∧
        E.surface.carrier = {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0} \
          (E.ball ()).toFun '' Metric.ball 0 1) →
      ∀ Z : Diagram (fun e : Empty => (e.elim : SphereLink))
          (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        Z.surface.carrier = ∅ →
        DirectSum.of (Part C R _) _
            ((colouringTheory C R).evaluate E (fun _ => (0, ((1 : ℕ) : ℤ) - 1)) fun _ => x) =
          DirectSum.of (Part C R _) _
            ((colouringTheory C R).evaluate Z (fun e => e.elim) fun e => e.elim)) :
    ∑ y, values C R roundUnknot _ x (LocallyConstant.const _ y) = 1 := by
  let Z : Diagram (fun e : Empty => (e.elim : SphereLink))
      (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    { ball := fun e => e.elim
      surface := Surface.empty
      disjoint' := fun e => e.elim
      inter_image' := fun e => e.elim
      crosses' := fun e => e.elim
      image_subset' := fun e => e.elim
      carrier_subset' := Set.empty_subset _
      crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
        by simp [OrientedFramedLink.empty]⟩
      boundary_eq' := by simp [Surface.empty] }
  obtain ⟨E, hE, _⟩ := exists_connected_cap
  have : IsEmpty Z.surface.carrier := isEmpty_coe_sort.2 rfl
  obtain ⟨_⟩ := nonempty_unique_colouring (C := C) (OrientedFramedLink.empty (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).carrier
  refine (stateSum_of_connectedSpace E _ default).symm.trans
    (((congrFun (values_evaluation E _ _) default).symm.trans (congrFun (values_eq_of_of_eq
      (h E hE Z rfl)) default)).trans ((congrFun (values_evaluation Z _ _) default).trans
        (stateSum_of_isEmpty Z _ default)))

end FloerLinks.ColouringTheory

end
