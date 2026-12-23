import Canon.Lemmas.FareySet.CuspPoint
import Canon.Lemmas.FareySet.TaggedExchanges
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.BoundarySuccessor
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners

/-!
# The rotation of the special points on the cusp flags

Let a triangulation of the surface lift to a Farey set.  The rotation image of a framed local
system has at every cusp the flag that the system has at the next cusp along the boundary, and at
a cusp off the boundary the same flag.  So the rotated system read on the lifted triangulation is
the system read on the triangulation with the cusps renamed.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isFollower_of_cornerTendsto`: the cusps over the start of
  a boundary side.
* `GarsideBaxter.DonaldsonThomas.isCuspFlag_iff_of_isRotationImage`: the flags.
-/

open FareySet FareySet.IdealTriangulation Surface FockGoncharov Filter Topology
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] {P : Finset M}
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  [MulAction G X] {cusp : C → Filter X} {ι : Type*} {n : ℕ}
  {T : FareySet.IdealTriangulation G p cusp ι}
  {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {L L' : FramedLocalSystem K m P}

omit [LocallyPathConnectedSpace X] in
/-- A cusp over the start of a boundary side has a cusp that follows it. -/
theorem exists_isFollower_of_cornerTendsto (hπ : IsCornerMap G T.label μ.side π)
    (hL : HasFaceLifts p cusp T.label μ π) {c : C} {q : P}
    (hq : Tendsto (fun z => (p z : M)) (cusp c) (𝓝 (q : M))) {g : Fin n} {l : Fin 3}
    (hb : μ.IsBoundaryEdge (μ.side g l)) (hg : CornerTendsto μ g l q) :
    ∃ x, IsFollower c x := by
  have := T.isFareyAction
  obtain ⟨x, y, hc⟩ := T.exists_isCorner c
  obtain ⟨Lf, -, hLp, hLc, -, -⟩ := hL c x y hc
  have hcq : CornerTendsto μ (π (c, x, y)).1 (π (c, x, y)).2 q := by
    rw [CornerTendsto, comap_single_eq]
    exact (hq.comp hLc).congr fun z => congrArg Subtype.val (hLp z)
  obtain ⟨c', x', y', hc', hcg⟩ := hπ.surj (g, l)
  obtain ⟨h, hh⟩ := T.exists_smul_eq_of_quot_eq hπ (vertex_eq_of_cornerTendsto hcq hg) hc hc'
    rfl hcg
  have hf : IsFollower c' x' := (isFollower_iff_isBoundaryEdge T hπ hc').2 (by rw [hcg]; exact hb)
  exact ⟨h • x', hh ▸ hf.smul h⟩

/-- **The rotation on the flags of the cusps.**  The rotation image has at each cusp the flag of
the system at its image under the rotation of the cusps along the boundary. -/
theorem isCuspFlag_iff_of_isRotationImage (hp : Continuous p) (hπ : IsCornerMap G T.label μ.side π)
    (hL : HasFaceLifts p cusp T.label μ π)
    {φ : C ≃ C} (hφ : ∀ v x, IsFollower v x → φ v = x) (hφ' : ∀ v, φ v ≠ v → IsFollower v (φ v))
    (hR : IsRotationImage μ L L') (c : C) (e : X) (Φ : Flag K m) :
    IsCuspFlag L' hp (cusp c) e Φ ↔ IsCuspFlag L hp (cusp (φ c)) e Φ := by
  have hend := isCuspEnd_cusp T
  have := fun c => T.cusp_neBot c
  obtain ⟨hls, hpunct, hbdry⟩ := hR
  have htr : ∀ z w, liftTransport L' hp z w = liftTransport L hp z w := fun z w => by
    rw [liftTransport, liftTransport, hls]
  -- both sides have one flag, so it is enough to find one flag that has both properties
  suffices h : ∃ e₀ Ψ, IsCuspFlag L' hp (cusp c) e₀ Ψ ∧ IsCuspFlag L hp (cusp (φ c)) e₀ Ψ by
    obtain ⟨e₀, Ψ, h', h⟩ := h
    have k' := h'.move e
    rw [htr] at k'
    refine ⟨fun hΦ => hΦ.unique k' ▸ h.move e, fun hΦ => hΦ.unique (h.move e) ▸ k'⟩
  by_cases hc : φ c = c
  · rw [hc]
    obtain ⟨Ψ, hΨ⟩ := exists_isCuspFlag L hp (hend c) e
    obtain ⟨q, hq, hqΨ⟩ := id hΨ
    have hnb : (q : M) ∉ TopManifold.boundary 2 M := fun hb => by
      obtain ⟨g, l, hgl, rfl⟩ := exists_boundaryEdge_start (T := μ) hb
      have hg := tendsto_cornerPoint μ g l
      obtain ⟨x, hx⟩ := exists_isFollower_of_cornerTendsto hπ hL hq hgl hg
      exact hx.1 (hc.symm.trans (hφ c x hx))
    refine ⟨e, Ψ, ⟨q, hq, ?_⟩, hΨ⟩
    filter_upwards [hqΨ, (tendsto_comap_iff.2 hq).eventually (hpunct q hnb)] with z h1 h2
    rw [h1, htr, h2]
  · have hf := hφ' c hc
    obtain ⟨a, b, d, hab, hbd', had⟩ := T.exists_three
    obtain ⟨w, hwc, hwx⟩ : ∃ w, w ≠ c ∧ w ≠ φ c := by
      by_contra! hno
      rcases eq_or_ne a c with ha | ha <;> rcases eq_or_ne b c with hb | hb <;>
        rcases eq_or_ne d c with hd | hd
      all_goals first
        | exact hab (ha.trans hb.symm)
        | exact hbd' (hb.trans hd.symm)
        | exact had (ha.trans hd.symm)
        | exact hab ((hno a ha).trans (hno b hb).symm)
        | exact hbd' ((hno b hb).trans (hno d hd).symm)
        | exact had ((hno a ha).trans (hno d hd).symm)
    have hw : sbtw (φ c) w c := by
      rcases sbtw_or_sbtw hf.1 hwc.symm hwx.symm with h | h
      · exact h.cyclic_left
      · exact absurd h (hf.2 w)
    obtain ⟨y, hy, hxy, hyc⟩ := T.exists_face
      (show T.IsEdge s(φ c, c) by rw [Sym2.eq_swap]; exact hf.isEdge T) hw
    have hcor : IsCorner T.label c (φ c) y :=
      ⟨hy.cyclic_right, hf.isEdge T, hxy, hyc⟩
    obtain ⟨Φ₀, hΦ₀, hΦ₀'⟩ :=
      hbdry _ _ ((isFollower_iff_isBoundaryEdge T hπ hcor).1 hf)
    obtain ⟨Lf, hLf, hLp, hLc, hLx, -⟩ := hL c (φ c) y hcor
    exact ⟨_, Φ₀, (isCornerFlag_iff_isCuspFlag (hend c) hLf hLp hLc _).1 hΦ₀',
      (isCornerFlag_iff_isCuspFlag (hend (φ c)) hLf hLp hLx _).1 hΦ₀⟩

end GarsideBaxter.DonaldsonThomas
