/-
The parts of a map of a nodal curve to a toric threefold that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Vertices
import Canon.Lemmas.GromovWitten.ToricSpace.InvariantCurves

/-!
# The parts of a fixed map to a toric threefold

The torus that fixes the volume form of a toric threefold fixes a map of a nodal curve, up to
automorphisms of the curve.  Then the map contracts a component to the fixed point of a triangle, or
the component is a cover `z ↦ z ^ d` of the invariant curve of an interior side.  Nodes and marked
points lie over fixed points.

## Main results

* `GromovWitten.ToricTriangulation.exists_isDissection`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps GromovWitten.NodalMap
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

variable {n : ℕ} {A : NodalCurve n} {f : A.carrier → X.ComplexPoints}

/-- The torus fixes the map `f` of a nodal curve up to automorphisms of the curve. -/
def IsTorusFixed (f : A.carrier → X.ComplexPoints) : Prop :=
  ∀ s ∈ X.volumeTorus, ∃ e : RiemannSurface.Biholomorph A.carrier A.carrier,
    Sym2.map e.toEquiv '' A.nodePairs = A.nodePairs ∧ (∀ i, e.toEquiv (A.mark i) = A.mark i) ∧
      ∀ x, f (e.toEquiv x) = s • f x

namespace IsTorusFixed

variable (h : IsTorusFixed f)

include h

/-- The nodes and marked points lie over fixed points. -/
theorem mem_of_special {x : A.carrier} (hx : x ∈ A.specialSet) : f x ∈ range X.fixedPoint := by
  refine mem_range_fixedPoint_of_finite (A.finite_specialSet.image f) ?_ (mem_image_of_mem f hx)
  rintro s hs _ ⟨y, hy, rfl⟩
  obtain ⟨e, he, hm, hc⟩ := h s hs
  refine ⟨e.toEquiv y, ?_, hc y⟩
  rcases hy with hy | ⟨i, rfl⟩
  · exact .inl (FixedMaps.StableMap.apply_mem_branchSet he hy)
  · exact .inr ⟨i, (hm i).symm⟩

/-- The contracted components lie over fixed points. -/
theorem mem_of_contracted {x : A.carrier} (hx : x ∈ contracted f) :
    f x ∈ range X.fixedPoint := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  refine mem_range_fixedPoint_of_finite (B := f '' contracted f) ?_ ?_ (mem_image_of_mem f hx)
  · refine (finite_range fun K : ConnectedComponents A.carrier =>
      f (surjInv ConnectedComponents.surjective_coe K)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ConnectedComponents.mk y, hy _ (ConnectedComponents.coe_eq_coe'.1
      (surjInv_eq ConnectedComponents.surjective_coe _))⟩
  · rintro s hs _ ⟨y, hy, rfl⟩
    obtain ⟨e, -, -, hc⟩ := h s hs
    refine ⟨e.toEquiv y, fun z hz => ?_, hc y⟩
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective z
    rw [hc, hc, hy z]
    have h := (biholHomeomorph e).image_connectedComponentIn (mem_univ y)
    rw [connectedComponentIn_univ, image_univ, (biholHomeomorph e).range_coe,
      connectedComponentIn_univ] at h
    obtain ⟨w, hw, hwz⟩ := h.ge hz
    exact (biholHomeomorph e).injective hwz ▸ hw

end IsTorusFixed

/-- **The parts of a fixed map**: the components that it does not contract are covers of invariant
curves, and what remains lies over fixed points. -/
theorem exists_isDissection (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (A.node k).1 = f (A.node k).2) (h : IsTorusFixed f) :
    ∃ (e : ℕ) (j : Fin e → OnePoint ℂ → A.carrier) (side : Fin e → X.InteriorSide)
      (degree : Fin e → ℕ), (∀ k, 0 < degree k) ∧
        (∀ k z, f (j k z) = (side k).line (OnePoint.map (· ^ degree k) z)) ∧
          IsDissection f (range X.fixedPoint) j := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  let K : Set (ConnectedComponents A.carrier) := ConnectedComponents.mk '' (contracted f)ᶜ
  obtain ⟨e, ⟨ν⟩⟩ := Finite.exists_equiv_fin K
  choose x hx hxν using fun k => (ν.symm k).2
  choose side degree hd j hj ho hr hjf using fun k => exists_line_cover (x := x k) hf
    (fun s hs => (h s hs).imp fun _ he => he.2.2) (by simpa [contracted] using hx k)
  have hend (k) (z : OnePoint ℂ) (s : Bool) : OnePoint.map (· ^ degree k) z = endPoint s ↔
      z = endPoint s := map_pow_eq_endPoint_iff (hd k)
  refine ⟨e, j, side, degree, hd, hjf, hj, ho, ?_, fun k z => ?_, fun k s t hst => ?_,
    fun y hy => ?_, fun y => h.mem_of_contracted, fun y => h.mem_of_special, hn⟩
  · rintro ⟨k, z⟩ ⟨l, w⟩ hkl
    replace hkl : j k z = j l w := hkl
    have h1 (k) (z) : ConnectedComponents.mk (j k z) = (ν.symm k).1 :=
      (ConnectedComponents.coe_eq_coe'.2 (hr k ▸ mem_range_self z)).trans (hxν k)
    obtain rfl : k = l := ν.symm.injective (Subtype.ext ((h1 k z).symm.trans (hkl ▸ h1 l w)))
    rw [(ho k).injective hkl]
  · rw [hjf, InteriorSide.line_mem_range_fixedPoint_iff, Bool.exists_bool]
    exact or_congr (hend k z false) (hend k z true)
  · have h1 (s : Bool) : f (j k (endPoint s)) =
        X.fixedPoint (if s then (side k).target.1 else (side k).source.1) := by
      rw [hjf, (hend k _ s).2 rfl]
      cases s
      exacts [(side k).line_zero, rfl]
    replace hst : f (j k (endPoint s)) = f (j k (endPoint t)) := hst
    rw [h1, h1] at hst
    have h2 := injective_fixedPoint hst
    cases s <;> cases t
    exacts [rfl, absurd h2 (side k).source_ne_target, absurd h2.symm (side k).source_ne_target, rfl]
  · obtain ⟨k, hk⟩ := ν.symm.surjective ⟨ConnectedComponents.mk y, y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (hr k).ge (ConnectedComponents.coe_eq_coe'.1
      ((congrArg Subtype.val hk).symm.trans (hxν k).symm))
    exact ⟨k, z, hz⟩

end GromovWitten.ToricTriangulation
