import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel

/-!
# Transport against a homotopy relative to a simplicial subset

In a Cartesian fibration a lift with Cartesian components of a homotopy of the base, given on a
simplicial subset, extends with any prescribed end.  The start of a homotopy with Cartesian
components carries an edge to a Cartesian edge as soon as its end does.

See more: Lurie, *Higher topos theory*, Proposition 2.4.1.8.

## Main results

* `FurtherNotions.exists_cartesian_transport_of_mono`
* `FurtherNotions.isCartesian_app_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

variable {X S A K : SSet.{u}} {q : X ⟶ S}

/-- **Transport against a homotopy, relative to a monomorphism.** -/
theorem exists_cartesian_transport_of_mono (hq : IsCoCartesianFibration (opFunctor.map q))
    (i : A ⟶ K) [Mono i] (a : K ⟶ X) (H : K ⊗ Δ[1] ⟶ S) (g : A ⊗ Δ[1] ⟶ X)
    (hH : ι₁ ≫ H = a ≫ q) (hg : g ≫ q = i ▷ Δ[1] ≫ H) (hg₁ : ι₁ ≫ g = i ≫ a)
    (hedge : ∀ k : A _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)))) :
    ∃ b : K ⊗ Δ[1] ⟶ X, b ≫ q = H ∧ i ▷ Δ[1] ≫ b = g ∧ ι₁ ≫ b = a ∧ ∀ k : K _⦋0⦌,
      IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) := by
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  have : Mono (opFunctor.map i) := inferInstanceAs (Mono (opEquivalence.functor.map i))
  obtain ⟨b', hb'q, hb'i, hb'₀, hb'e⟩ := hq.exists_coCartesian_homotopy_of_mono (opFunctor.map i)
    (opFunctor.map a) (opStdFamily K ⦋1⦌ ≫ opFunctor.map H) (opStdFamily A ⦋1⦌ ≫ opFunctor.map g)
    (by rw [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hH, Functor.map_comp])
    (by
      rw [Category.assoc, ← Functor.map_comp, hg, Functor.map_comp, ← Category.assoc,
        ← whiskerRight_opStdFamily, Category.assoc])
    (by rw [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hg₁,
      Functor.map_comp])
    (fun k => by
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      exact cast (congrArg (IsCoCartesianEdge _) (component_opStdFamily g k).symm) (hedge k))
  obtain ⟨b, rfl⟩ := exists_opStdFamily_comp_eq (A := K) (B := X) b'
  refine ⟨b, opStdFamily_comp_injective ?_, opStdFamily_comp_injective ?_,
    opFunctor.map_injective ?_, fun k => ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, hb'q]
  · rw [Functor.map_comp, ← Category.assoc, ← whiskerRight_opStdFamily, Category.assoc, hb'i]
  · rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, ← opStdFamily_one, hb'₀]
  · rw [← component_opStdFamily]
    exact hb'e _

/-- The start of a homotopy with Cartesian components carries an edge to a Cartesian edge if the
end does. -/
theorem isCartesian_app_start [Quasicategory S] (hq : InnerFibration (opFunctor.map q))
    (h : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌)
    (he : IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm ((ι₁ ≫ h).app _ e)))
    (hh : ∀ k : K _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))) :
    IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm ((ι₀ ≫ h).app _ e)) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have h₀ : ι₀ ≫ opStdFamily K ⦋1⦌ ≫ opFunctor.map h = opFunctor.map (ι₁ ≫ h) := by
    rw [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp]
  have h₁ : ι₁ ≫ opStdFamily K ⦋1⦌ ≫ opFunctor.map h = opFunctor.map (ι₀ ≫ h) := by
    rw [opStdFamily_one, reassoc_of% ι₁_opCylinder, ← Functor.map_comp]
  have key := isCoCartesianEdge_app_end hq (opStdFamily K ⦋1⦌ ≫ opFunctor.map h)
    (opObjEquiv.symm e) (by rw [h₀]; exact he) (fun k => by
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      exact cast (congrArg (IsCoCartesianEdge _) (component_opStdFamily h k).symm) (hh k))
  rw [h₁] at key
  exact key

end FurtherNotions
