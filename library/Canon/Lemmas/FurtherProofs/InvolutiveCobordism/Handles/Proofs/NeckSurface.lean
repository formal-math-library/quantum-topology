/-
The surface of a side with a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.CarriedSurface
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckCircles

/-!
# The surface of a side with a one-handle

Let a one-handle be attached to a three-manifold along two balls next to each other in a chart in
which a side of the manifold is a half-space. The surface of the side completed by half of the neck,
without two circles that cross once, is the surface of the side without a point: the point is opened
to the segment between the centres of the balls, and off the centres the surfaces correspond.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_neckIdentification`: the identification.
-/

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.InvolutiveCobordism

open RibbonDiagrams FloerAnalysis FloerAnalysis.MOV Canon Bridge.Stable

/-- **The surface of a side with a one-handle.**  The surface of a side without the middle of the
two balls of a neck is identified, preserving orientation, with the surface of the side completed by
half of the neck, without two circles crossing once: the equator of the middle sphere and a circle
which runs once along the neck. -/
theorem exists_neckIdentification {M N : Canon.ClosedOrientedManifold 3} {U : Set M.carrier}
    (hU : IsFlatSide U) {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) (heU : ∀ x ∈ e.source, x ∈ U ↔ e x 0 < 0)
    {d ρ : ℝ} (hd : 0 < d) (hρ : ρ ∈ Ioo 0 (d / 2)) (ht : closedBall 0 (4 * d) ⊆ e.target)
    {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
    (h : IsNeck i G (mirrorBalls e d ρ))
    (hi : ∀ x ∉ G '' ({0} ×ˢ univ), (_root_.Manifold.Orientation.ofOther N.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther M.orientation) i x)
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] {j : S₀ → M.carrier} (hemb₀ : Topology.IsEmbedding j)
    (hsm₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j)
    (himm₀ : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j x)) (hr₀ : range j = frontier U)
    (hor₀ : ∀ (x : S₀) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ G : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (j x) ∧
        (∀ᶠ y in nhds (j x), y ∈ U ↔ G y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G (j x) v) →
      IsPositiveFrame (M.orientation.orient (j x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [Nonempty S] {j' : S → N.carrier} (hemb : Topology.IsEmbedding j')
    (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j')
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j' x)) {V : Set N.carrier}
    (hV : V = {x | (x ∉ G '' ({0} ×ˢ univ) ∧ i x ∈ U) ∨
      ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x = G (0, v) ∧ v.1 0 < 0})
    (hr : range j' = frontier V)
    (hor : ∀ (x : S) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ G : N.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (j' x) ∧
        (∀ᶠ y in nhds (j' x), y ∈ V ↔ G y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G (j' x) v) →
      IsPositiveFrame (N.orientation.orient (j' x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j' x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j' x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i)) :
    ∃ (q : S₀) (φ : OpenPartialHomeomorph S₀ S) (a b : Circle → S) (c : S),
      j q = e.symm 0 ∧ φ.source = {q}ᶜ ∧ φ.target = (range a ∪ range b)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target ∧
      IsOrientationPreservingOn φ φ.source ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b ∧
      (∀ (u : Circle) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        v.1 = !₂[0, (u : ℂ).re, (u : ℂ).im] → j' (a u) = G (0, v)) ∧
      range a ∩ range b = {c} ∧
      (∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
        HeegaardFloer.velocity b t).im ≠ 0) ∧
      range b \ range a ⊆ closure φ.target ∧
      ∀ x, (j x ∈ e.source → 4 * d ≤ ‖e (j x)‖) →
        x ∈ φ.source ∧ j' (φ x) ∉ G '' ({0} ×ˢ univ) ∧ i (j' (φ x)) = j x := by
  obtain rfl : V = neckSide i G U := hV
  obtain ⟨f, g, hf, hg, hgf, hfg, hfs, hgs, hfar⟩ := exists_slitMaps hd
  obtain ⟨k, hk, hik⟩ := h.exists_smoothInverse
  have := hemb.t2Space
  have := hemb₀.t2Space
  have hj : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j :=
    _root_.Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm₀ hemb₀.injective himm₀
  have hj' : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j' :=
    _root_.Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hemb.injective himm
  have hfU : ∀ x ∈ e.source, x ∈ frontier U ↔ e x 0 = 0 := fun x hx =>
    ⟨apply_eq_zero_of_mem_frontier (L := fun p => p 0) (by fun_prop) heU hx,
      mem_frontier_of_apply_eq_zero heU hx⟩
  have htgt {t : ℝ} (h' : |t| ≤ d) : planePoint t ∈ e.target :=
    ht (mem_closedBall_zero_iff.2 (by
      rw [norm_planePoint, Complex.norm_real, Real.norm_eq_abs]
      linarith))
  have hfV {x : N.carrier} (hx : x ∉ G '' ({0} ×ˢ univ)) :=
    mem_frontier_neckSide_iff (U := U) h hx
  have hfV₀ := neck_mem_frontier_neckSide_iff h (fun c _ => mirrorBalls_mem_iff hd hρ ht heU c)
    (show (0 : ℝ) ∈ Ioo (-1) 1 by simp)
  -- the two circles
  obtain ⟨a, ha, haG⟩ := exists_equator h hj' fun u => hr.ge ((hfV₀ (equator u)).2 rfl)
  obtain ⟨b, hb, hbG, hbn⟩ := exists_coreCircle he h hd hρ ht hj' (hr.ge ((hfV₀ _).2 rfl))
    fun x hx t htd hxt => hr.ge ((hfV hx).2 (hxt ▸ (hfU _ (e.map_target (htgt htd.le))).2 (by
      rw [e.right_inv (htgt htd.le)]; rfl)))
  have hb1 : j' (b (-1)) = G (0, equator (-1)) := by simpa using hbn.self_of_nhds
  -- the centre and the two open parts
  have h0 : planePoint 0 ∈ e.target := by simpa using htgt (t := 0) (by simpa using hd.le)
  obtain ⟨q, hq⟩ : ∃ q, j q = e.symm (planePoint 0) :=
    hr₀.ge ((hfU _ (e.map_target h0)).2 (by rw [e.right_inv h0]; rfl))
  have hO (x : S₀) : x ∈ ({q}ᶜ : Set S₀) ↔
      (j x ∈ e.source → planeCoord (e (j x)) ∈ ({0}ᶜ : Set ℂ)) := by
    constructor
    · intro hx hs h1
      refine hx (hemb₀.injective ?_)
      rw [hq, ← mem_singleton_iff.1 h1,
        planePoint_planeCoord ((hfU _ hs).1 (hr₀ ▸ mem_range_self x)), e.left_inv hs]
    · rintro hx rfl
      refine hx (hq ▸ e.map_target h0) ?_
      rw [hq, e.right_inv h0, planeCoord_planePoint]
      rfl
  have hO' (y : S) : y ∈ (range a ∪ range b)ᶜ ↔ j' y ∉ G '' ({0} ×ˢ univ) ∧
      (i (j' y) ∈ e.source → planeCoord (e (i (j' y))) ∈ (Complex.ofReal '' Icc (-d) d)ᶜ) := by
    constructor
    · intro hy
      have h1 : j' y ∉ G '' ({0} ×ˢ univ) := by
        rintro ⟨⟨_, v⟩, ⟨rfl, -⟩, hv⟩
        obtain ⟨u, rfl⟩ := exists_equator_eq ((hfV₀ v).1 (hv ▸ hr ▸ mem_range_self y))
        exact hy (.inl ⟨u, hemb.injective ((haG u).trans hv)⟩)
      refine ⟨h1, fun hs => ?_⟩
      rintro ⟨t, htd, hty⟩
      have h2 : i (j' y) = e.symm (planePoint t) := by
        rw [hty, planePoint_planeCoord ((hfU _ hs).1 ((hfV h1).1 (hr ▸ mem_range_self y))),
          e.left_inv hs]
      have h3 := (hik _ h1).1
      rw [h2, symm_planePoint_mem_range_iff hd ht (htgt (abs_le.2 htd)), not_or] at h3
      obtain ⟨u, hu, hut⟩ := exists_mul_arg_div_pi_eq hd (t := t) (abs_lt.2
        ⟨htd.1.lt_of_ne fun h => h3.2 (by rw [← h, Complex.ofReal_neg]),
          htd.2.lt_of_ne fun h => h3.1 (by rw [h])⟩)
      refine hy (.inr ⟨u, hemb.injective (h.injOn_compl (hbG u hu).1 h1 ?_)⟩)
      rw [(hbG u hu).2, hut, h2]
    · rintro ⟨h1, h2⟩ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact h1 ⟨(0, equator u), ⟨rfl, mem_univ _⟩, (haG u).symm⟩
      · by_cases hu : u = -1
        · exact h1 ⟨(0, equator (-1)), ⟨rfl, mem_univ _⟩, by rw [hu, hb1]⟩
        · have h3 := abs_mul_arg_div_pi_lt hd hu
          have h4 := htgt h3.le
          rw [(hbG u hu).2, e.right_inv h4, planeCoord_planePoint] at h2
          exact h2 (e.map_target h4) ⟨_, abs_le.1 h3.le, rfl⟩
  -- the maps of the two open parts
  have hfar' (z : ℂ) (hz : 4 * d ≤ ‖z‖) := (hfar z hz).symm
  have hcl : IsClosed (range a ∪ range b) :=
    (isCompact_range ha.contMDiff.continuous).isClosed.union
      (isCompact_range hb.contMDiff.continuous).isClosed
  have hcen {z : M.carrier}
      (hz : z ∈ e.source → planeCoord (e z) ∈ (Complex.ofReal '' Icc (-d) d)ᶜ) :
      z ∉ range fun c => mirrorBalls e d ρ c 0 := by
    rintro ⟨c, rfl⟩
    obtain ⟨h1, h2⟩ := mirrorBalls_mem hd hρ ht c (y := 0) (by simp)
    refine hz h1 ⟨bif c then d else -d, ?_, ?_⟩
    · cases c <;> simp [hd.le]
    · rw [h2]
      cases c <;> simp [planeCoord, Complex.ext_iff]
  have hF {x : S₀} (hx : x ∈ ({q}ᶜ : Set S₀)) := planeMap_spec ht hfU hf hgf hfar
    (hr₀ ▸ mem_range_self x) ((hO x).1 hx)
  have hG {y : S} (hy : y ∈ (range a ∪ range b)ᶜ) := planeMap_spec ht hfU hg hfg hfar'
    ((hfV ((hO' y).1 hy).1).1 (hr ▸ mem_range_self y)) ((hO' y).1 hy).2
  obtain ⟨φ, hφs, hφt, hφ, hφ', hφj⟩ := exists_openPartialHomeomorph_of_maps hj hj'
    isClosed_singleton.isOpen_compl hcl.isOpen_compl (F := k ∘ planeMap e f)
    (G := planeMap e g ∘ i) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hF hx
      obtain ⟨-, h4, h5⟩ := hk _ (hcen h2)
      obtain ⟨y, hy⟩ := hr.ge ((hfV h4).2 (by rwa [h5]))
      refine ⟨by simp only [Function.comp_apply, h5, h3], y, (hO' y).2 ⟨hy ▸ h4, ?_⟩, hy⟩
      rwa [hy, h5])
    (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hG hy
      obtain ⟨x, hx⟩ := hr₀.ge h1
      refine ⟨by simp only [Function.comp_apply, h3, (hik _ ((hO' y).1 hy).1).2], x,
        (hO x).2 ?_, hx⟩
      rwa [hx])
    (fun x hx => ((hk _ (hcen (hF hx).2.1)).1.comp x (contMDiffAt_planeMap he ht hfU hgf hfar
      isClosed_singleton.isOpen_compl hfs (hsm₀ x) (.of_forall fun y => hr₀ ▸ mem_range_self y)
        ((hO x).1 hx))).contMDiffWithinAt)
    (fun y hy => (contMDiffAt_planeMap (j := i ∘ j') he ht hfU hfg hfar'
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl hgs
        ((h.isLocalDiffeomorphOn ⟨j' y, ((hO' y).1 hy).1⟩).contMDiffAt.comp y (hsm y)) (by
          filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
          exact (hfV ((hO' z).1 hz).1).1 (hr ▸ mem_range_self z))
        ((hO' y).1 hy).2).contMDiffWithinAt)
  -- far out in the chart and outside it nothing moves
  have hfix (x : S₀) (hx : j x ∈ e.source → 4 * d ≤ ‖e (j x)‖) :
      x ∈ φ.source ∧ j x ∉ (range fun c => mirrorBalls e d ρ c 0) ∧ j' (φ x) = k (j x) := by
    have h1 : planeMap e f (j x) = j x := planeMap_eq_self (fun z hz => (hfar z hz).1) hx
    have h2 : x ∈ ({q}ᶜ : Set S₀) := (hO x).2 fun hs h2 => by
      have h3 := planePoint_planeCoord ((hfU _ hs).1 (hr₀ ▸ mem_range_self x))
      have h4 := hx hs
      rw [← h3, norm_planePoint, mem_singleton_iff.1 h2, norm_zero] at h4
      linarith
    exact ⟨hφs ▸ h2, h1 ▸ hcen (hF h2).2.1, by rw [hφj x h2, Function.comp_apply, h1]⟩
  -- a point far out in the chart gives the orientation
  obtain ⟨x₀, hx₀, hx₀n⟩ : ∃ x₀, j x₀ ∈ e.source ∧ 4 * d < ‖e (j x₀)‖ := by
    obtain ⟨δ, hδ, hδt⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (4 * d)).exists_thickening_subset_open
        e.open_target ht
    rw [thickening_closedBall hδ (by linarith)] at hδt
    have hn : ‖planePoint ((4 * d + δ / 2 : ℝ) : ℂ)‖ = 4 * d + δ / 2 := by
      rw [norm_planePoint, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : planePoint ((4 * d + δ / 2 : ℝ) : ℂ) ∈ e.target :=
      hδt (mem_ball_zero_iff.2 (by rw [hn]; linarith))
    obtain ⟨x, hx⟩ := hr₀.ge ((hfU _ (e.map_target h1)).2 (by rw [e.right_inv h1]; rfl))
    exact ⟨x, hx ▸ e.map_target h1, by rw [hx, e.right_inv h1, hn]; linarith⟩
  have hpos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x₀ : ℂ →L[ℝ] ℂ).det := by
    obtain ⟨h1, h2, -⟩ := hfix x₀ fun _ => hx₀n.le
    obtain ⟨h3, h4, -⟩ := hk _ h2
    refine det_mfderiv_pos_of_preservesAt (U := U) (V := neckSide i G U)
      ((hsm₀ x₀).mdifferentiableAt (by simp)) hsm
      ((hφ.contMDiffAt (φ.open_source.mem_nhds h1)).mdifferentiableAt (by simp)) ?_
      (h3.mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphOn ⟨_, h4⟩).contMDiffAt.mdifferentiableAt (by simp)) ?_ ?_ ?_ (hi _ h4)
      (hor₀ x₀) (hor _) (exists_outward hU (hr₀ ▸ mem_range_self x₀))
    · have h5 : ∀ᶠ y in nhds (j x₀), 4 * d < ‖e y‖ :=
        (e.continuousAt hx₀).norm.eventually (eventually_gt_nhds hx₀n)
      filter_upwards [hsm₀.continuous.continuousAt.eventually h5] with x hx
      exact (hfix x fun _ => hx.le).2.2
    · filter_upwards [(finite_range _).isClosed.isOpen_compl.mem_nhds h2] with y hy
      exact (hk y hy).2.2
    · filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds h4] with z hz using (hik z hz).2
    · filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds h4] with z hz
      exact mem_neckSide_iff hz
  have hconn : IsPreconnected φ.source := by
    rw [hφs, compl_eq_univ_sdiff]
    exact isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ q
  have hab : a (-1) = b (-1) := hemb.injective (by rw [haG, hb1])
  have hcross {u v : Circle} (huv : a u = b v) : u = -1 ∧ v = -1 := by
    have hv : v = -1 := by
      by_contra hv
      exact (hbG v hv).1 (huv ▸ ⟨(0, equator u), ⟨rfl, mem_univ _⟩, (haG u).symm⟩)
    exact ⟨ha.isEmbedding.injective (by rw [huv, hv, hab]), hv⟩
  have hor := isOrientationPreservingOn_of_isPreconnected φ hφ hφ' hconn
    (hfix x₀ fun _ => hx₀n.le).1 hpos
  refine ⟨q, φ, a, b, a (-1), ?_, hφs, hφt, hφ, hφ', hor, ha, hb, fun u v hv => ?_, ?_,
    fun s t hst => ?_, ?_, fun x hx => ?_⟩
  · rw [hq]
    congr 1
    ext l
    fin_cases l <;> simp [planePoint]
  · rw [haG, show v = equator u from Subtype.ext hv]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self _, -1, hab.symm⟩)
    rintro _ ⟨⟨u, rfl⟩, v, hv⟩
    rw [(hcross hv.symm).1]
    rfl
  · obtain ⟨rfl, rfl⟩ := hcross hst
    exact im_conj_velocity_equator_mul_ne_zero h hsm ha haG hb.contMDiff
      (neg_ne_zero.2 (div_pos hd (mul_pos Real.pi_pos hρ.1)).ne') hbn hab
  · rw [hφt]
    exact sdiff_subset_closure_compl hb.contMDiff (isCompact_range ha.contMDiff.continuous).isClosed
  · obtain ⟨h1, h2, h3⟩ := hfix x hx
    exact ⟨h1, h3 ▸ (hk _ h2).2⟩

end FurtherProofs.InvolutiveCobordism
