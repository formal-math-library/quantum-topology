import Canon.Kirby.Surgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.TubeTrace

/-!
# The boundary of the trace and Dehn surgery

Let `T` be a tube of a link in the 3-sphere. The attaching maps `Kirby.attachingMap T` are
continuous and jointly injective, and the exterior of their open solid tori is the exterior of the
link with respect to `T`. The boundary of the trace `Kirby.Trace (Kirby.attachingMap T)` is the
result of the Dehn surgery on the link with the coefficients `0/1` measured in `T`: the meridians of
the new solid tori are glued to the parallels of the tube
(`FurtherProofs.DInvariant.Kirby.Trace.isDehnSurgeryVia_boundary_tube`). Hence a manifold obtained
by surgery on a framed link in the sense of `Kirby.IsSurgery` is a Dehn surgery on the link, with
coefficients `0/1` in a tube adapted to the framing
(`FurtherProofs.DInvariant.Kirby.IsSurgery.exists_isDehnSurgery`), and the map of the sphere in
the definition is the gluing map of the exterior
(`FurtherProofs.DInvariant.Kirby.IsSurgery.exists_isDehnSurgeryVia`). -/

open scoped Manifold ContDiff

open Metric Set

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube L)

/-- The attaching maps of a tube are continuous, although the angle is not. -/
theorem continuous_attachingMap (i : Fin n) : Continuous (attachingMap T i) :=
  Trace.continuous_tube_arg T i

/-- The attaching maps of a tube are jointly injective. -/
theorem attachingMap_injective (i j : Fin n) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : attachingMap T i p = attachingMap T j q) : i = j ∧ p = q :=
  Trace.tube_arg_injective T i j p q h

/-- The exterior of the open solid tori of the attaching maps of a tube is closed. -/
theorem isClosed_exterior_attachingMap : IsClosed (Trace.exterior (attachingMap T)) :=
  Trace.isClosed_exterior_tube_arg T

/-- A manifold obtained by surgery on a framed link in the 3-sphere, as the boundary of the trace,
is obtained from the sphere by the Dehn surgery on the link with coefficients `0/1`, measured in a
tube whose parallels have the framings as their linking numbers with the components.  The gluing
map of the exterior is the map `g` of the definition, which is smooth outside the closed solid
tori and carries the orientation of the sphere to that of the manifold there. -/
theorem IsSurgery.exists_isDehnSurgeryVia {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (h : IsSurgery L M o) :
    ∃ (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (γ : Fin n → closedBall (0 : ℂ) 1 × Circle → M),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      ContMDiffOn (𝓡 3) I ∞ g T.closedTubeᶜ ∧
      (∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) ∧
      Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (fun x : T.exterior => g x) γ := by
  obtain ⟨-, T, hfr, e, g, hg, hsm, hor⟩ := h
  obtain ⟨c, hc, hfill⟩ := Trace.isDehnSurgeryVia_boundary_tube T
  have h1 := hfill.of_homeomorph_right e.symm
  have hj : (fun x : T.exterior => g x) = e.symm ∘ fun x : T.exterior =>
      Trace.boundaryMk (fun (i : Fin n) (p : Circle × closedBall (0 : ℂ) 1) =>
        T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))
        (Sum.inl ⟨x.1, (Trace.exterior_tube_arg T).superset x.2⟩) :=
    funext fun x => e.eq_symm_apply.2 (Subtype.ext (hg x.1 x.2))
  rw [← hj] at h1
  exact ⟨T, g, _, hfr, hsm, hor, c, hc, h1⟩

end FurtherProofs.DInvariant.Kirby
