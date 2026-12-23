/-
The points of a page as functions of their explicit coordinates.
-/
import Canon.Lemmas.Knot.ThinTube
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedBook
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.NormalContact

/-!
# The inverse of explicit coordinates

An open book has a page with explicit coordinates in a disc with bands.  In the interior of the page
the points are smooth functions of their coordinates, with injective differential.

## Main results

* `FurtherProofs.ContactClass.contMDiffAt_pagePoint`: the points of the page.
-/

open Set Function Filter ContactClass Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {P : Type}
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [Nonempty P] {j : P → M} {d : ℕ}
  {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **The points of the page are smooth functions of their coordinates**, with injective
differential. -/
theorem contMDiffAt_pagePoint (h : IsBookPage o π T H j B lam φ) {p : P}
    (hp : j p ∉ ⋃ i, range (L i)) :
    ContMDiffAt (𝓡 2) (𝓡 3) ∞ (j ∘ invFun φ) (φ p) ∧
      Injective (mfderiv (𝓡 2) (𝓡 3) (j ∘ invFun φ) (φ p)) := by
  obtain ⟨r, hr, hr1, hpr⟩ := T.exists_notMem_closedTube_scale hp
  obtain ⟨α, C, hα, -, -, -, hW⟩ := (h.scale hr hr1).exists_isSlabChart
  have hpp : π (j p) = -1 := (h.range_page.subset ⟨p, rfl⟩).resolve_left hp
  set τ : M → ℝ := fun x => seamAngle (-Complex.I) (π x)
  set q : M → Y := pageCoord π H j φ (-Complex.I)
  have hI : ‖-Complex.I‖ = 1 := by simp
  have hτ : ∀ {x}, π x = -1 → τ x = 0 := fun {x} hx => by simp [τ, seamAngle, hx]
  have hq : ∀ {p}, j p ∉ ⋃ i, range (L i) → q (j p) = φ p := fun {p} hp => h.pageCoord_eq (by
    rw [show seamAngle (-Complex.I) (π (j p)) = 0 from
      hτ ((h.range_page.subset ⟨p, rfl⟩).resolve_left hp), neg_zero, h.turn_zero])
  have hx : j p ∈ {x | x ∉ ((T.scale r hr.ne').scale (1 / 2) (by norm_num)).closedTube ∧
      -1 / 2 < (π x).im} := ⟨fun h0 => hpr <| (Knot.Tube.closedTube_eq _).ge <| .inl <|
        Knot.Tube.closedTube_scale_subset_openTube _ _ (by norm_num [abs_of_pos]) h0, by
          rw [hpp]
          norm_num⟩
  have h1 : ∀ᶠ y in 𝓝 (j p), ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun x => (τ x, q x)) y := by
    filter_upwards [hW.isOpen.mem_nhds hx] with y hy
    exact (hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds hy)).prodMk
      (hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds hy))
  have h2 : Bijective (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun x => (τ x, q x)) (j p)) := by
    rw [mfderiv_prodMk ((hW.contMDiffOn_fst.contMDiffAt
      (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) ((hW.contMDiffOn_snd.contMDiffAt
      (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact hW.bijective hα h.isLiouville.isSmoothForm hx
  have hψ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h1 h2
  have h0 : (τ (j p), q (j p)) = (0, φ p) := Prod.ext (hτ hpp) (hq hp)
  have hg := hψ.localInverse_contMDiffAt
  have hgp : hψ.localInverse (0, φ p) = j p := by
    rw [← h0]
    exact hψ.localInverse_left_inv hψ.localInverse_mem_target
  have hs := hψ.localInverse.open_source.mem_nhds hψ.localInverse_mem_source
  beta_reduce at hg hs
  rw [h0] at hg hs
  have hi : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hc := hg.comp (φ p) hi.contMDiffAt
  -- the local inverse gives the points of the page
  have hev : ∀ᶠ y in 𝓝 (φ p), (j ∘ invFun φ) y = hψ.localInverse (0, y) ∧
      q ((j ∘ invFun φ) y) = y := by
    have h3 : ∀ᶠ y in 𝓝 (φ p), hψ.localInverse (0, y) ∉ ⋃ i, range (L i) :=
      hc.continuousAt.eventually (L.isClosed_carrier.isOpen_compl.mem_nhds (by
        rw [comp_apply, hgp]
        exact hp))
    filter_upwards [h3, (hi.continuous.tendsto _).eventually hs] with y h4 h5
    have h6 := hψ.localInverse_right_inv h5
    obtain ⟨p', h7, h8, -⟩ := h.exists_turn_eq hI h4
    have h9 : τ (hψ.localInverse (0, y)) = 0 := congrArg Prod.fst h6
    have h10 : q (hψ.localInverse (0, y)) = y := congrArg Prod.snd h6
    rw [show seamAngle (-Complex.I) (π (hψ.localInverse (0, y))) = 0 from h9, h.turn_zero] at h8
    have h11 : (j ∘ invFun φ) y = hψ.localInverse (0, y) := by
      rw [comp_apply, ← h8, ← leftInverse_invFun h.injective_coord p']
      exact congrArg (fun y => j (invFun φ y)) (h10.symm.trans h7.symm)
    exact ⟨h11, h11 ▸ h10⟩
  have hΘ := hc.congr_of_eventuallyEq (hev.mono fun y hy => hy.1)
  refine ⟨hΘ, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hqd : MDifferentiableAt (𝓡 3) (𝓡 2) q ((j ∘ invFun φ) (φ p)) := by
    rw [comp_apply, leftInverse_invFun h.injective_coord p]
    exact (hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp_apply (φ p) hqd (hΘ.mdifferentiableAt (by simp)) v
  rw [(show q ∘ (j ∘ invFun φ) =ᶠ[𝓝 (φ p)] id from hev.mono fun y hy => hy.2).mfderiv_eq,
    mfderiv_id, hv, map_zero] at h3
  exact h3

end FurtherProofs.ContactClass
