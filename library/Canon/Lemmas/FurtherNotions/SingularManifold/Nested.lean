import Canon.Lemmas.FurtherNotions.SingularManifold.Near
import Canon.Lemmas.FurtherNotions.SingularManifold.WallMap

/-!
# The cones of different strata of a manifold with singularities

Near a deeper stratum the cones of a stratum are in the cones of the deeper one: a point of such a
cone is over the same point of the deeper stratum as the vertex, and at the same distance.  In the
link of that point the cone is given by the radial coordinate.

## Main results

* `ConeMaps.IsSingularManifold.hasLinkLabel`: the label of a point near a deeper stratum is that of
  the point of the link.
* `ConeMaps.IsSingularManifold.exists_forall_cone_eq`: the cones near a deeper stratum.
* `ConeMaps.IsSingularManifold.exists_cone_eq_cone`: they are at the distance of their vertices.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

namespace StratifiedFrames

variable (S : StratifiedFrames X M) {j : Fin (k + 1)} (x : S.Stratum j)

/-- The values of the vectors at a point are over its label. -/
theorem proj_frame (v : TangentSpace (𝓡 (n - (j : ℕ))) x) :
    (S.frame j ⟨x, v⟩).proj = S.label x := by
  obtain ⟨a, e, he⟩ := S.frame_linear j x
  rw [label, he, he]

/-- The value of the zero vector at a point is the zero vector at its label. -/
theorem frame_zero : S.frame j ⟨x, 0⟩ = ⟨S.label x, 0⟩ := by
  obtain ⟨a, e, he⟩ := S.frame_linear j x
  rw [label, he, map_zero]

end StratifiedFrames

namespace ConeMaps.IsSingularManifold

variable {S : ConeMaps X M} (hS : S.IsSingularManifold) {i : Fin k}

include hS

/-- The label of a point of a cone is that of the point of the link. -/
theorem hasLinkLabel {j : Fin ((i : ℕ) + 1)} {x : S.linkPoints i j}
    (hx : x ∈ S.openLinkPoints i j) {r : ℝ} (h0 : 0 < r) (hr : r < S.width x.1.2)
    {y : S.Stratum (linkCodim j)} (hy : y.1 = S.cone i (r, .mk j x)) :
    X.HasLinkLabel i j (S.label x.1.2) x.1.1 (S.label y) := by
  obtain ⟨height, foot, slide, hsm⟩ := hS.smooth i j ⟨x.1.2⟩
  obtain ⟨⟨⟨e, b, ⟨a, v⟩⟩, z⟩, hz, he⟩ := id x.2
  obtain ⟨z', hz'⟩ := X.exists_link_value i j hz 0 0
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
  obtain ⟨w, hw, -⟩ := hsm.frame_cone x hx r h0 hr y hy 0 0 0 z' (by rw [S.frame_zero]; exact hz')
  exact ⟨_, hz', rfl, rfl, by rw [← hw, S.proj_frame]⟩

variable {i' : Fin (i : ℕ)}

/-- Near a deeper stratum a cone of a stratum is on the cones over one point of that stratum, at the
distance of its vertex: it is given by the radial coordinate of the link of that point. -/
theorem exists_forall_cone_eq {j : Fin ((i' : ℕ) + 1)}
    (x' : S.linkPoints (i'.castLE i.isLt.le) j) (h : (x'.1.2 : M) ∈ S.near i) :
    ∃ x ∈ S.openLinkPoints i i'.succ, ∃ r, 0 < r ∧ r < S.width x.1.2 ∧
      (x'.1.2 : M) = S.cone i (r, .mk i'.succ x) ∧ ∃ e : ℕ → ℝ, e (radialCoord i i') = 0 ∧
        (stratumCoords i ((i' : ℕ) + 1)).indicator e = x.1.1 ∧
        ∀ t, 0 ≤ t → t < S.width x'.1.2 → ∃ h', S.cone (i'.castLE i.isLt.le) (t, .mk j x') =
          S.cone i (r, .mk (j.castLE (Nat.succ_le_succ i'.isLt.le))
            ⟨(Pi.single (radialCoord i i') t + e, x.1.2), h'⟩) := by
  obtain ⟨⟨e', y⟩, he'⟩ := x'
  obtain ⟨⟨⟨e, s⟩, hs⟩, hx, r, h0, hr, hy⟩ := hS.exists_cone (j := i'.succ) (y := y) h
  obtain ⟨p, hp⟩ := (hS.hasLinkLabel (y := y) hx h0 hr hy).exists_mem_linkWall he'
  obtain ⟨hp0, hpe, -⟩ := StructuredSingularityDatum.of_mem_linkWall hp
  have hwidth : S.width y = S.width s :=
    (congrArg S.width hy).trans (hS.width_cone i (r, .mk i'.succ ⟨(e, s), hs⟩) ⟨h0.le, hr⟩)
  refine ⟨_, hx, r, h0, hr, hy, p, hp0, hpe, fun t ht0 ht => ?_⟩
  obtain ⟨h', H⟩ := hS.nested i i' j s e e' p hs hx hp r t h0 hr ht0 (ht.trans_eq hwidth)
  exact ⟨h', (H y hy).2⟩

/-- The cones of a stratum at the points near a deeper stratum are in the cones of that stratum,
over the same point and at the same distance as their vertices. -/
theorem exists_cone_eq_cone {p : ℝ × S.Links (i'.castLE i.isLt.le)}
    (hp : p ∈ S.coneSet (i'.castLE i.isLt.le)) (h : (p.2.param : M) ∈ S.near i) :
    ∃ q ∈ S.coneSet i, ∃ q' ∈ S.coneSet i, S.cone (i'.castLE i.isLt.le) p = S.cone i q ∧
      (p.2.param : M) = S.cone i q' ∧ q.1 = q'.1 ∧ q.2.param = q'.2.param := by
  obtain ⟨t, z⟩ := p
  obtain ⟨⟨j, x'⟩, rfl⟩ := Quot.exists_rep z
  obtain ⟨x, -, r, h0, hr, hy, e, -, -, H⟩ := hS.exists_forall_cone_eq x' h
  obtain ⟨h', hc⟩ := H t hp.1 hp.2
  exact ⟨_, ⟨h0.le, hr⟩, _, ⟨h0.le, hr⟩, hc, hy, rfl, rfl⟩

end ConeMaps.IsSingularManifold

end CobordismSingularities
