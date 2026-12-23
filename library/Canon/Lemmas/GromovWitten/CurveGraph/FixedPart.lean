/-
The deformations of a joined curve that a torus fixes.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.CoverNodes
import Canon.Lemmas.GromovWitten.CurveGraph.TorusField
import Canon.Lemmas.GromovWitten.FixedMaps.FixedPart

/-!
# The part of weight zero of the deformations of a joined curve

A curve is put together along a graph from stable curves at the vertices and spheres at the edges.
A torus turns the spheres, and so it acts on the infinitesimal deformations of this curve.  Those
that it fixes are the deformations of the curves at the vertices.  So they are the tangent vectors
of the space of the curves that are put together along this graph.

## Main definition

* `GromovWitten.CurveGraph.IsJoined.fixedEquiv`: the deformations of the curves at the vertices are
  those that the torus fixes.

## Main result

* `GromovWitten.CurveGraph.JoinedCurve.Iso.fixedEquiv_map`: isomorphisms respect this.
-/

open Canon.Models.RiemannSphereOnePoint Function GromovWitten.FixedMaps RiemannSurface Set
  StableMappingClass.Moduli
open scoped OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n} {c : E → ℂ}

namespace IsJoined

variable {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  (hD : Γ.IsJoined C D i j) {ζ : atlas ℂ D.carrier → ℂ → ℂ} (hr : IsRotation D.specialSet j c ζ)
include hD hr

/-- **The torus fixes the nodes of the curves at the vertices**, and moves the other nodes. -/
theorem zeroWeight_eq_zero_iff (hc : ∀ x, Γ.nodeWeight c x ≠ 0) {l : Fin D.nodes} :
    zeroWeight ζ (D.node l).1 + zeroWeight ζ (D.node l).2 = 0 ↔
      ∃ (v : {v // ¬ Γ.IsPoint v}) (k : Fin (toNodalCurve (C v.1)).nodes),
        MapsNode (C' := D) (i v.1) k l := by
  constructor
  · intro hl
    obtain ⟨x, rfl⟩ | ⟨v, hv, hx⟩ := hD.exists_coverNode l
    · exact absurd ((hD.zeroWeight_coverNode hr x).symm.trans hl) (hc x)
    · have hc (s : E × Bool) : j s.1 (endPoint s.2) ∉ s((D.node l).1, (D.node l).2) := by
        intro h
        obtain ⟨x, hx⟩ | ⟨x, hx⟩ := (Sym2.mem_iff.1 h).imp (· ▸ hx.1) (· ▸ hx.2) <;>
        exact hD.curve_ne_cover hv x _ _ hx
      have hl : s((D.node l).1, (D.node l).2) ∈ D.nodePairs := ⟨l, rfl⟩
      obtain ⟨w, hw, _, ⟨k, rfl⟩, hk⟩ | ⟨w, y, s, -, -, hs⟩ | ⟨s, s', -, -, -, hs⟩ :=
        (hD.mem_nodePairs _).1 hl
      exacts [⟨⟨w, hw⟩, k, hk⟩, absurd (hs ▸ Sym2.mem_mk_right _ _) (hc s),
        absurd (hs ▸ Sym2.mem_mk_left _ _) (hc s)]
  · rintro ⟨v, k, hk⟩
    rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [← h1, ← h2, hD.zeroWeight_curve hr v.2, hD.zeroWeight_curve hr v.2, add_zero]

omit [Fintype E] in
/-- The quadratic differentials of a joined curve vanish off the curves of the vertices. -/
theorem quadraticDifferential_eq_zero {q : atlas ℂ D.carrier → ℂ → ℂ}
    (hq : q ∈ quadraticDifferentials D.specialSet) (F : atlas ℂ D.carrier) (z : ℂ)
    (hz : ∀ v : {v // ¬ Γ.IsPoint v}, F.1.symm z ∉ range (i v.1)) : q F z = 0 := by
  obtain ⟨⟨v, x⟩ | ⟨k, x⟩, hx⟩ := hD.bijective.2 (F.1.symm z)
  · exact absurd ⟨x, hx⟩ (hz v)
  · exact quadraticDifferential_cover (hr.mdifferentiable k) (hr.isOpenEmbedding k)
      D.finite_specialSet.isClosed (hr.preimage_subset k) hq ⟨x, hx⟩

/-- **The deformations of a joined curve that the torus fixes** are those of the curves at the
vertices. -/
def fixedEquiv [Fintype V] (hΓ : Γ.IsConnected) (hc : ∀ x, Γ.nodeWeight c x ≠ 0) :
    (∀ v : {v // ¬ Γ.IsPoint v}, Deformations (toNodalCurve (C v.1))) ≃ₗ[ℂ]
      LinearMap.ker (deformationAction ⟨ζ, hr.mem⟩) :=
  have hi (v : {v // ¬ Γ.IsPoint v}) := hD.isPart hΓ v.2
  have hd (v w : {v // ¬ Γ.IsPoint v}) (x : (C v.1).carrier) (y : (C w.1).carrier)
      (h : i v.1 x = i w.1 y) : v = w :=
    Subtype.ext (congrArg Sigma.fst (hD.curve_injective v.2 w.2 h))
  have hq := fun q hq => hD.quadraticDifferential_eq_zero hr (q := q) hq
  .trans (.ofInjective (IsPart.gluedDeformations hi)
    (IsPart.injective_gluedDeformations hi hd hq)) (.ofEq _ _ (Submodule.ext fun y => by
      rw [IsPart.mem_range_gluedDeformations hi hd hq, hr.mem_ker_deformationAction]
      refine forall_congr' fun k => imp_congr_left ?_
      rw [Ne, hD.zeroWeight_eq_zero_iff hr hc]
      simp only [not_exists]))

end IsJoined

/-- **Isomorphisms of joined curves** act on the deformations that the torus fixes as on those of
the curves at the vertices. -/
theorem JoinedCurve.Iso.fixedEquiv_map [Fintype V] {A A' : JoinedCurve Γ}
    [Nonempty A.domain.carrier] (I : A.Iso A') (hΓ : Γ.IsConnected)
    (hc : ∀ x, Γ.nodeWeight c x ≠ 0)
    (x : ∀ v : {v // ¬ Γ.IsPoint v}, Deformations (toNodalCurve (A.part v.1))) :
    (A'.isJoined.fixedEquiv (A'.isRotation hΓ c) hΓ hc fun v => (IsPart.of_biholomorph
      (C := toNodalCurve (A.part v.1)) (C' := toNodalCurve (A'.part v.1)) (I.isNodalIso v.1).1
        fun k => ((I.isNodalIso v.1).2 k).symm).pushDeformations (x v)).1 =
      I.isPart.pushDeformations (A.isJoined.fixedEquiv (A.isRotation hΓ c) hΓ hc x).1 := by
  have hi (v : {v // ¬ Γ.IsPoint v}) := A.isJoined.isPart hΓ v.2
  have hi' (v : {v // ¬ Γ.IsPoint v}) := A'.isJoined.isPart hΓ v.2
  have h1 := IsPart.gluedDeformations_apply hi x
  refine (IsPart.gluedDeformations_apply hi' _).trans (Eq.trans
    (Finset.sum_congr rfl fun v _ => ?_)
      ((congrArg I.isPart.pushDeformations h1).trans (map_sum _ _ _)).symm)
  have h := I.isPart.comp (hi v)
  have h2 := IsPart.pushDeformations_comp (hi v) I.isPart h (fun x => rfl) (x v)
  exact (IsPart.pushDeformations_comp _ (hi' v) h
    (fun x => (I.domain_curve v.1 v.2 x).symm) (x v)).trans h2.symm

end GromovWitten.CurveGraph
