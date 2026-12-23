/-
The paths of the points near the ends during an isotopy of simple arcs.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.EndChart
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog

/-!
# Paths of points near the ends of an arc

During an isotopy of simple arcs a point near an end moves near a marked point.  Near a marked
boundary point its path is null-homotopic.  Near an inner marked point it runs around the marked
point, and a motion that turns a neighbourhood of the marked point makes it null-homotopic.

## Main results

* `Published2.Links.ArcIsotopy.isNullSegment_of_lift`: a criterion.
* `Published2.Links.ArcIsotopy.ArcHomotopy.eventually_isNullSegment`: marked boundary points.
* `Published2.Links.ArcIsotopy.ArcHomotopy.eventually_exists_turn`: inner marked points.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon
open Skein.RelFibred (halfPoint halfPoint_eta)

/-- A path that lifts to a closed path in a convex set is null-homotopic. -/
theorem isNullSegment_of_lift {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set Y} {f : ℝ → Y} {l : ℝ → E} {g : E → Y} {C : Set E}
    (hC : Convex ℝ C) (hg : ContinuousOn g C) (hgP : MapsTo g C P) (hl : ContinuousOn l (Icc 0 1))
    (hlC : MapsTo l (Icc 0 1) C) (h01 : l 1 = l 0) (hf : EqOn f (g ∘ l) (Icc 0 1)) :
    IsNullSegment P f 0 1 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let m : ℝ × ℝ → E := fun p => (1 - p.1) • l p.2 + p.1 • l 0
  have hm : MapsTo m (Icc 0 1 ×ˢ uIcc 0 1) C := fun p hp =>
    hC (hlC (hI ▸ hp.2)) (hlC h0) (by linarith [hp.1.2]) hp.1.1 (by ring)
  have hmc : ContinuousOn m (Icc 0 1 ×ˢ uIcc 0 1) :=
    ((continuousOn_const.sub continuousOn_fst).smul (hl.comp continuousOn_snd
      fun p hp => hI ▸ hp.2)).add (continuousOn_fst.smul continuousOn_const)
  let G : ℝ → ℝ → Y := fun u t => g (m (u, t))
  have hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ uIcc 0 1) := hg.comp hmc hm
  have hGP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc (0 : ℝ) 1, G u t ∈ P := fun u hu t ht =>
    hgP (hm ⟨hu, ht⟩)
  let x₀ : P := ⟨G 0 0, hGP 0 h0 0 left_mem_uIcc⟩
  have hr : RunsIn x₀ (G 0) (uIcc 0 1) :=
    RunsIn.of_joined (hG.comp (Continuous.prodMk_right 0).continuousOn fun t ht => ⟨h0, ht⟩)
      isPreconnected_uIcc (fun t ht => hGP 0 h0 t ht) left_mem_uIcc (Joined.refl _)
  have hG0 : EqOn f (G 0) (Icc 0 1) := fun t ht => by simp [hf ht, G, m]
  have hGe : ∀ u, G u 0 = G 0 0 := fun u => by simp [G, m, ← add_smul]
  have hGe' : ∀ u, G u 1 = G 0 1 := fun u => by simp [G, m, h01, ← add_smul]
  have e := segmentValue_eq_of_homotopy hG hGP hr (fun u _ => hGe u) fun u _ => hGe' u
  have hr1 : RunsIn x₀ (G 1) (uIcc 0 1) := RunsIn.of_family hG hGP hr (right_mem_Icc.2 zero_le_one)
  rw [segmentValue_of_const hr1 fun t _ => by simp [G, m]] at e
  refine ⟨x₀, ⟨hr.1.congr fun t ht => hG0 (hI ▸ ht), fun t ht => ?_⟩, ?_, ?_⟩
  · rw [hG0 (hI ▸ ht)]
    exact hr.2 t ht
  · rw [hG0 h0, hG0 (right_mem_Icc.2 zero_le_one)]
    simp [G, m, h01]
  · rw [segmentValue_congr hr fun t ht => (hG0 (hI ▸ ht)).symm, e]

variable {S : Canon.MarkedSurface} {A B : SimpleArc S} (K : ArcHomotopy A B)

/-- During an isotopy of simple arcs the points near the start stay near the start. -/
theorem ArcHomotopy.eventually_mem {V : Set S.carrier} (hV : V ∈ 𝓝 (A.curve 0)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d, K.toFun u t ∈ V := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, K.toFun u t ∈ V :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
      (K.continuous.comp continuous_swap).continuousAt.eventually_mem
        (show V ∈ 𝓝 (K.toFun u 0) by rwa [K.start])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with d hd u hu t ht
  exact hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hd.2) u hu

/-- **Paths near a marked boundary point are null-homotopic.** -/
theorem ArcHomotopy.eventually_isNullSegment {q : EuclideanHalfSpace 2 → S.carrier}
    {U : Set S.carrier} (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U)
    (h0 : A.curve 0 = q (halfPoint 0 0)) (hAB : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.curve t = A.curve t) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), IsNullSegment S.freePoints (fun u => K.toFun u d) 0 1 := by
  have : Nonempty (EuclideanHalfSpace 2) := ⟨halfPoint 0 0⟩
  let e := hq.isOpenEmbedding.toOpenPartialHomeomorph q
  have he : ∀ x ∈ range q, q (e.symm x) = x := fun x hx =>
    e.right_inv (by rwa [hq.isOpenEmbedding.toOpenPartialHomeomorph_target])
  filter_upwards [K.eventually_mem (h0 ▸ hq.isOpenEmbedding.isOpen_range.mem_nhds
    (mem_range_self _)), hAB, Ioo_mem_nhdsGT one_pos] with d hd hdB hd1
  have hdr : ∀ u ∈ Icc (0 : ℝ) 1, K.toFun u d ∈ range q := fun u hu => hd u hu d ⟨hd1.1.le, le_rfl⟩
  refine isNullSegment_of_lift (l := fun u => (e.symm (K.toFun u d)).1)
    (g := fun x : EuclideanSpace ℝ (Fin 2) => q (halfPoint (x 0) (x 1))) (C := {x | 0 < x 0})
    (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 2)).isLinear 0) ?_ (fun x hx => ?_) ?_
    (fun u hu => ?_) ?_ fun u hu => ?_
  · exact (hq.isOpenEmbedding.continuous.comp (Skein.RelFibred.continuous_halfPoint.comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)))).continuousOn
  · refine ⟨(hq.isInteriorPoint_iff _).2 (lt_max_of_lt_left hx), fun h => ?_⟩
    have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) ((hq.mem_marked_iff _).1 h)
    exact hx.ne' ((le_max_left _ _).trans (this.trans (max_self 0)).le |>.antisymm hx.le)
  · refine continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.comp
      (K.continuous.comp (Continuous.prodMk_left d)).continuousOn fun u hu => ?_)
    rw [hq.isOpenEmbedding.toOpenPartialHomeomorph_target]
    exact hdr u hu
  · have h := (K.mem_freePoints u d hd1).1
    rw [← he _ (hdr u hu)] at h
    exact (hq.isInteriorPoint_iff _).1 h
  · have hd' : d ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hd1
    simp only [K.one hd', K.zero hd', hdB]
  · show _ = q (halfPoint _ _)
    rw [halfPoint_eta, he _ (hdr u hu)]

/-- **Turns around an inner marked point**: the unit disc of an end chart is turned, at the time `s`
by the angle `-s * α`. -/
theorem IsEndChart.exists_turn {q : ℂ → S.carrier} {U : Set S.carrier}
    (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) (α : ℝ) :
    ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧
      (∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ 1 → Ξ s (q z) = q (Complex.exp (-(s * α * Complex.I)) * z)) ∧
      ∀ s, ∀ x ∉ U, Ξ s x = x := by
  let χ : ℂ → ℝ := fun z => Real.smoothTransition (2 - ‖z‖ ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  let k : ℝ → ℝ → ℂ → ℂ := fun β s z => Complex.exp ((s * β * χ z : ℝ) * Complex.I) * z
  have hnorm : ∀ β s z, ‖k β s z‖ = ‖z‖ := fun β s z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hk : ∀ β, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => k β p.1 p.2 := by
    intro β
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1 * β * χ p.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.mul contDiff_const).mul (hχ.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => k β p.1 p.2 :=
      (Complex.contDiff_exp.comp (h1.mul contDiff_const)).mul contDiff_snd
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h2.contMDiff
  have hinv : ∀ β s z, k β s (k (-β) s z) = z := fun β s z => by
    have e : χ (k (-β) s z) = χ z := by simp only [χ, hnorm]
    show Complex.exp ((s * β * χ (k (-β) s z) : ℝ) * Complex.I) *
      (Complex.exp ((s * -β * χ z : ℝ) * Complex.I) * z) = z
    rw [e, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show s * β * χ z + s * -β * χ z = 0 by ring]
    simp
  obtain ⟨Ξ, h1, h2, h3⟩ := hq.exists_isMotion (isCompact_closedBall (0 : ℂ) 2) (hk (-α)) (hk α)
    (fun s z => by simpa using hinv (-α) s z) (hinv α) (fun z => by simp [k])
    (fun s z hz => by
      have : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : 2 < ‖z‖ := by simpa using hz
        nlinarith)
      simp [k, this]) fun s => by simp [k]
  refine ⟨Ξ, h1, fun s z hz => ?_, h3⟩
  have : χ z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z])
  rw [h2]
  simp [k, this]

/-- A path near an inner marked point that does not run around it: it has a closed logarithm in an
end chart. -/
def HasClosedLog (q : ℂ → S.carrier) (f : ℝ → S.carrier) : Prop :=
  ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0 1) ∧ l 1 = l 0 ∧
    EqOn f (fun u => q (Complex.exp (l u))) (Icc 0 1)

/-- A path that does not run around the marked point is null-homotopic. -/
theorem HasClosedLog.isNullSegment {q : ℂ → S.carrier} {U : Set S.carrier} {f : ℝ → S.carrier}
    (h : HasClosedLog q f) (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) :
    IsNullSegment S.freePoints f 0 1 := by
  obtain ⟨l, hl, h01, hf⟩ := h
  refine isNullSegment_of_lift (g := fun z => q (Complex.exp z)) convex_univ
    (hq.isOpenEmbedding.continuous.comp Complex.continuous_exp).continuousOn (fun z _ => ?_) hl
    (fun _ _ => mem_univ _) h01 hf
  exact ⟨((hq.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint,
    fun h => Complex.exp_ne_zero z ((hq.mem_marked_iff _).1 h)⟩

/-- **Paths near an inner marked point.**  When two isotopic arcs start along rays of an end chart,
some turn of the chart moves the second ray to the first one and keeps the path of a point near the
start from running around the marked point. -/
theorem ArcHomotopy.eventually_exists_turn {q : ℂ → S.carrier} {U : Set S.carrier}
    (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h0 : A.curve 0 = q 0) (hA : ∀ᶠ t : ℝ in 𝓝[>] 0, A.curve t = q (t * v))
    (hB : ∀ᶠ t : ℝ in 𝓝[>] 0, B.curve t = q (t * w)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ α : ℝ, Complex.exp (α * Complex.I) * v = w ∧
      ∀ Ξ : ℝ → S.carrier → S.carrier, (∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ 1 →
        Ξ s (q z) = q (Complex.exp (-(s * α * Complex.I)) * z)) →
          HasClosedLog q fun u => Ξ u (K.toFun u d) := by
  let e := hq.isOpenEmbedding.toOpenPartialHomeomorph q
  have he : ∀ z, e.symm (q z) = z := fun z => e.left_inv (mem_univ z)
  filter_upwards [K.eventually_mem (h0 ▸ hq.isOpenEmbedding.isOpenMap.image_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)), hA, hB, Ioo_mem_nhdsGT one_pos] with d hd hdA hdB hd1
  have hdr : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z ∈ Metric.ball (0 : ℂ) 1, q z = K.toFun u d := fun u hu =>
    hd u hu d ⟨hd1.1.le, le_rfl⟩
  let c : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hcI : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.prop _
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, c u = u := fun u hu => by simp [c, projIcc_of_mem _ hu]
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  let z : ℝ → ℂ := fun u => e.symm (K.toFun (c u) d)
  have hqz : ∀ u, q (z u) = K.toFun (c u) d ∧ ‖z u‖ < 1 := fun u => by
    obtain ⟨y, hy, hyu⟩ := hdr _ (hcI u)
    simp only [z, ← hyu, he]
    exact ⟨trivial, mem_ball_zero_iff.1 hy⟩
  have hzc : Continuous z := e.continuousOn_symm.comp_continuous
    (K.continuous.comp (hcc.prodMk continuous_const)) fun u => by
      rw [hq.isOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, (hqz u).1⟩
  have hz0 : ∀ u, z u ≠ 0 := fun u h => (K.mem_freePoints (c u) d hd1).2 (by
    rw [← (hqz u).1]
    exact (hq.mem_marked_iff _).2 h)
  obtain ⟨L, hL, hLz⟩ := exists_continuous_log hzc hz0
  have hd' : d ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hd1
  have e0 : Complex.exp (L 0) = d * v := by
    rw [hLz]
    simp only [z, hc 0 (left_mem_Icc.2 zero_le_one), K.zero hd', hdA, he]
  have e1 : Complex.exp (L 1) = d * w := by
    rw [hLz]
    simp only [z, hc 1 (right_mem_Icc.2 zero_le_one), K.one hd', hdB, he]
  have hre : (L 1).re = (L 0).re := by
    have h0 := congrArg (‖·‖) e0
    have h1 := congrArg (‖·‖) e1
    simp only [Complex.norm_exp, norm_mul, hv, hw, mul_one] at h0 h1
    exact Real.exp_injective (h1.trans h0.symm)
  set α := (L 1).im - (L 0).im with hα
  have hL1 : L 1 = L 0 + α * Complex.I := by
    apply Complex.ext <;> simp [hre, hα]
  refine ⟨α, ?_, fun Ξ hΞ => ⟨fun u => L u - u * α * Complex.I, by fun_prop, ?_, fun u hu => ?_⟩⟩
  · have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd1.1.ne'
    rw [hL1, Complex.exp_add, e0] at e1
    exact mul_left_cancel₀ hd0 (by rw [← e1]; ring)
  · simp [hL1]
  · have h := (hqz u).1
    rw [hc u hu] at h
    beta_reduce
    rw [← h, hΞ u _ (hqz u).2.le, ← hLz, ← Complex.exp_add]
    congr 2
    ring

end Published2.Links.ArcIsotopy

end
