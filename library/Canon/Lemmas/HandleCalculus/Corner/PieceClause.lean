/-
The corner clause of a diagram from a map onto an opened piece.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap

/-!
# The corner clause from an opened piece

A diffeomorphism of the model onto the opened piece, bent back, is a map onto the piece, and the
half disc normal to the surface, read through it, is opened linearly in the angle to the sector.

* `HandleCalculus.IsSectorTube.exists_piece_clause`: the clause of `Trisection.IsDiagramOf`.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [T2Space M] {S : Type*}
  [TopologicalSpace S] [ChartedSpace E2 S] [CompactSpace S] {T : Fin 3 → Set M} {Φ : S × E2 → M}

/-- **The corner clause.**  A diffeomorphism of the model onto the opened piece gives the map of
the model onto the piece and the half disc along the surface. -/
theorem IsSectorTube.exists_piece_clause (h : IsSectorTube T Φ) {k : ℕ} (c : Fin 3)
    (hk : IsCompact (Trisection.model k)) {g : E4 → M}
    (hg : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ g (Trisection.model k))
    (hgi : InjOn g (Trisection.model k)) (hgD : g '' Trisection.model k = openedPiece Φ T c) :
    ∃ (f : E4 → M) (e : S × E2 → E4),
      ContinuousOn f (Trisection.model k) ∧ InjOn f (Trisection.model k) ∧
      f '' Trisection.model k = T c ∧
      IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model k \ e '' (univ ×ˢ {0})) ∧
      IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e (univ ×ˢ Trisection.halfDisc) ∧
      InjOn e (univ ×ˢ Trisection.halfDisc) ∧
      (∀ x w, w ∈ Trisection.halfDisc → e (x, w) ∈ Trisection.model k ∧
        (e (x, w) ∈ frontier (Trisection.model k) ↔ w 1 = 0)) ∧
      ∀ x r θ, 0 ≤ r → r < 1 → 0 ≤ θ → θ ≤ π →
        f (e (x, Trisection.polar r θ)) =
          Φ (x, Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  set P := sectorFamily c with hP
  have hinj := h.isOpenEmbedding.injective
  obtain ⟨U, hUo, hUk, hUi, hgU, hUg⟩ := exists_isOpen_injOn_superset hk hg hgi
  let e : S × E2 → E4 := fun q => invFunOn g U (Φ q)
  have hge : ∀ q, Φ q ∈ g '' U → e q ∈ U ∧ g (e q) = Φ q := fun q ⟨u, hu, hue⟩ =>
    ⟨invFunOn_mem ⟨u, hu, hue⟩, invFunOn_eq ⟨u, hu, hue⟩⟩
  have hmem : ∀ q, Φ q ∈ g '' U → ‖q.2‖ < 1 → (e q ∈ Trisection.model k ↔ 0 ≤ q.2 1) := by
    intro q hq hn
    rw [← mem_openedPiece_iff h.preimage_eq hinj c (y := q.1) hn.le, ← hgD, Prod.mk.eta]
    refine ⟨fun hm => ⟨e q, hm, (hge q hq).2⟩, fun ⟨u, hu, hue⟩ => ?_⟩
    rwa [← hUi (hUk hu) (hge q hq).1 (hue.trans (hge q hq).2.symm)]
  have hhalf : ∀ q : S × E2, q.2 ∈ Trisection.halfDisc → Φ q ∈ g '' U := fun q hq => by
    refine image_mono hUk (hgD ▸ ?_)
    exact (mem_openedPiece_iff h.preimage_eq hinj c (y := q.1) hq.1.le).2 hq.2
  have hloc : ∀ q, Φ q ∈ g '' U → IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ e q := by
    intro q hq
    obtain ⟨Ψ, hxΨ, hΨ⟩ := hUg _ (hge q hq).1
    have hqe : Φ q = Ψ.toPartialEquiv (e q) := (hge q hq).2.symm.trans (hΨ hxΨ)
    have hd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Ψ.symm (Φ q) :=
      ⟨Ψ.symm, hqe ▸ Ψ.map_source hxΨ, fun _ _ => rfl⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 4) E4 (h.isLocalDiffeomorph q) hd) ?_
    have hy : ∀ᶠ z in 𝓝 q, Φ z ∈ Ψ.toPartialEquiv '' (U ∩ Ψ.source) :=
      h.isOpenEmbedding.continuous.continuousAt.eventually_mem
        ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hUo.inter Ψ.open_source)
          inter_subset_right).mem_nhds ⟨e q, ⟨(hge q hq).1, hxΨ⟩, hqe.symm⟩)
    filter_upwards [hy] with z ⟨u, ⟨huU, hu⟩, hue⟩
    have hz : Φ z ∈ g '' U := ⟨u, huU, (hΨ hu).trans hue⟩
    rw [comp_apply, ← hue]
    exact (Ψ.left_inv hu).trans (hUi huU (hge z hz).1
      ((hΨ hu).trans (hue.trans (hge z hz).2.symm)))
  have hclosed : IsClosed (Trisection.model k) := hk.isClosed
  refine ⟨tubeBend Φ P ∘ g, e, ?_, ?_, ?_, ?_, fun q => hloc q.1 (hhalf q.1 q.2.2), ?_,
    fun x w hw => ⟨(hmem (x, w) (hhalf _ hw) hw.1).2 hw.2, ?_⟩, fun x r θ h0 h1 h2 h3 => ?_⟩
  · exact (continuous_tubeBend P h.isOpenEmbedding).comp_continuousOn
      fun x hx => ((hg ⟨x, hx⟩).contMDiffAt.continuousAt).continuousWithinAt
  · exact fun x hx y hy he => hgi hx hy ((tubeBendHomeomorph P h.isOpenEmbedding).injective he)
  · rw [image_comp, hgD, openedPiece, image_preimage_eq]
    exact (tubeBendHomeomorph P h.isOpenEmbedding).surjective
  · rintro ⟨x, hx, hx'⟩
    refine IsLocalDiffeomorphAt.comp (𝓡 4) M (hg ⟨x, hx⟩)
      (isLocalDiffeomorphAt_tubeBend P h.isOpenEmbedding h.isLocalDiffeomorph ?_)
    rintro ⟨q, hq, hqe⟩
    refine hx' ⟨q, hq, ?_⟩
    have hin : Φ q ∈ g '' U := ⟨x, hUk hx, hqe.symm⟩
    exact hUi (hge q hin).1 (hUk hx) ((hge q hin).2.trans hqe)
  · exact fun q hq q' hq' he => hinj (by
      rw [← (hge q (hhalf q hq.2)).2, he, (hge q' (hhalf q' hq'.2)).2])
  · have hq := hhalf (x, w) hw
    obtain ⟨Ψ, hs, hΨ⟩ := hloc (x, w) hq
    have hev : ∀ᶠ z : S × E2 in 𝓝 (x, w), ‖z.2‖ < 1 ∧ Φ z ∈ g '' U :=
      ((continuous_snd.norm.isOpen_preimage _ isOpen_Iio).inter
        (hgU.preimage h.isOpenEmbedding.continuous)).mem_nhds ⟨hw.1, hq⟩
    constructor
    · intro hf
      refine le_antisymm (le_of_not_gt fun hpos => ?_) hw.2
      have hN : IsOpen {z : S × E2 | 0 < z.2 1} :=
        isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev
      have himg := Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        ((hOo.inter hN).inter Ψ.open_source) inter_subset_right
      refine hf.2 (mem_interior.2 ⟨_, ?_, himg, (x, w), ⟨⟨hxO, hpos⟩, hs⟩, (hΨ hs).symm⟩)
      rintro _ ⟨z, ⟨⟨hzO, hz1⟩, hzs⟩, rfl⟩
      show Ψ.toPartialEquiv z ∈ _
      rw [← hΨ hzs]
      exact (hmem z (hO z hzO).2 (hO z hzO).1).2 (le_of_lt hz1)
    · intro h0
      rw [hclosed.frontier_eq]
      refine ⟨(hmem (x, w) hq hw.1).2 hw.2, fun hint => ?_⟩
      have hcont : ContinuousAt e (x, w) :=
        (hloc (x, w) hq).contMDiffAt.continuousAt
      obtain ⟨δ, hδ, hδsub⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ →
          ‖(w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2)‖ < 1 ∧
            Φ (x, w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ g '' U ∧
            e (x, w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈
              Trisection.model k := by
        have hc : Continuous fun s : ℝ =>
            (x, w + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by fun_prop
        have h' := (hc.tendsto' 0 (x, w) (by simp)).eventually
          (hev.and ((hcont.eventually_mem (isOpen_interior.mem_nhds hint)).mono
            fun z hz => interior_subset hz))
        obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 h'
        exact ⟨δ, hδ, fun s hs => by
          obtain ⟨⟨a, b⟩, d⟩ := hsub (y := s) (by simpa using hs)
          exact ⟨a, b, d⟩⟩
      obtain ⟨a, b, d⟩ := hδsub (-(δ / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
      have := (hmem _ b a).1 d
      simp [h0] at this
      linarith
  · have hw : Trisection.polar r θ ∈ Trisection.halfDisc := by
      refine ⟨by rw [norm_polar h0]; exact h1, ?_⟩
      simpa [Trisection.polar] using mul_nonneg h0 (Real.sin_nonneg_of_nonneg_of_le_pi h2 h3)
    rw [comp_apply, (hge (x, Trisection.polar r θ) (hhalf (x, Trisection.polar r θ) hw)).2, hP,
      tubeBend_apply _ hinj,
      bendPlane_sectorFamily c ⟨h0, h1.le⟩ ⟨h2, h3⟩]

end HandleCalculus

end
