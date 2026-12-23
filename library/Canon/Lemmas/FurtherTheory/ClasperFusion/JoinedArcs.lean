/-
Two strips in a three-manifold whose ends lie in one ball are joined by a push in the ball.
-/
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.HopfClasp.Coordinates
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Joining the ends of two strips

Let `f` and `g` be disjoint embedded strips in an oriented three-manifold whose ends lie in one
connected open set `B`.  A diffeomorphism with compact support in `B` carries the end of the second
strip onto that of the first, reversed, so that the two cores together form one embedded arc: the
disc theorem matches the germs at the ends, and a small push makes the cores disjoint elsewhere.

## Main results

* `FurtherTheory.ClasperFusion.exists_joining`: the diffeomorphism.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A map of boxes into the manifold is smooth at a point and preserves the orientation there. -/
def PosAt (o : Manifold.Orientation (𝓡 3) M) (f : ℝ × ℂ → M) (p : ℝ × ℂ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p ∧ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt o f p

omit [T2Space M] in
theorem posAt_of_mem {f : ℝ × ℂ → M} {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f U)
    (hfo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p) {p : ℝ × ℂ} (hp : p ∈ U) :
    PosAt o f p :=
  ⟨hf.contMDiffAt (hU.mem_nhds hp), hfo p hp⟩

omit [T2Space M] in
theorem PosAt.congr {f g : ℝ × ℂ → M} {p : ℝ × ℂ} (h : PosAt o f p) (e : f =ᶠ[𝓝 p] g) :
    PosAt o g p :=
  ⟨h.1.congr_of_eventuallyEq e.symm, h.2.congr_of_eventuallyEq e⟩

omit [T2Space M] in
theorem PosAt.comp {f : ℝ × ℂ → M} {e : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ} (h : PosAt o f (e p))
    (he : Clasper.SmoothPosAt e p) : PosAt o (f ∘ e) p :=
  ⟨h.1.comp p he.contMDiffAt, h.2.comp he.preservesAt (h.1.mdifferentiableAt (by simp))
    (he.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- Two germs of parametrised boxes with the same orientation and centres in a connected open set
correspond under a push in that set. -/
theorem exists_isPush_germ {B : Set M} (hB : IsOpen B) (hBc : IsPreconnected B)
    {f g : ℝ × ℂ → M} {U : Set (ℝ × ℂ)} (hU : U ∈ 𝓝 0)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f U) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g U)
    (hfo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f 0)
    (hgo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o g 0)
    (hfB : f 0 ∈ B) (hgB : g 0 ∈ B) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsPush o B Φ ∧ ∀ᶠ z in 𝓝 0, Φ (g z) = f z := by
  set L := Clasper.modelToEuclidean
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨s, hs, hsr⟩ := Metric.continuousAt_iff.1
    (L.symm.continuous.continuousAt (x := 0)) r hr
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  set u : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun v => b v • L.symm v with hu
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ u :=
    (b.contDiff.smul L.symm.contDiff).contMDiff
  have huU : ∀ v, u v ∈ U := fun v => hrU <| by
    rw [mem_ball_zero_iff, hu]
    by_cases hv : dist v 0 < s
    · have h1 := hsr hv
      rw [map_zero, dist_zero_right] at h1
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt h1
    · simp only [b.zero_of_le_dist (not_lt.1 hv), zero_smul, norm_zero]
      exact hr
  have hu1 : ∀ᶠ v in 𝓝 0, u v = L.symm v := by
    filter_upwards [b.eventuallyEq_one] with v hv
    rw [hu]
    simp [hv]
  have key : ∀ h : ℝ × ℂ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h U →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o h 0 →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (h ∘ u) ∧
        (Manifold.Orientation.euclidean 3).PreservesAt o (h ∘ u) 0 := fun h hh hho => by
    refine ⟨hh.comp_contMDiff hus huU, ?_⟩
    have h0 := Clasper.preserves_modelToEuclidean 0
    have h1 : L 0 = 0 := map_zero _
    have h2 := (L.continuous.tendsto' 0 0 h1).eventually hu1
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right (ψ := h ∘ u) h0
      (hho.congr_of_eventuallyEq (by filter_upwards [h2] with z hz; simp [L, hz]))
      ((hh.comp_contMDiff hus huU).mdifferentiable (by simp) _)
      (L.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) 0)
    rwa [h1] at h3
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.exists_isPush_comp_eventuallyEq hB hBc (o := o)
    (key g hg hgo).1 (key f hf hfo).1 (key g hg hgo).2 (key f hf hfo).2
    (by simpa [hu] using hgB) (by simpa [hu] using hfB)
  refine ⟨Φ, hΦ, ?_⟩
  have h1 := (L.continuous.tendsto' 0 0 (map_zero _)).eventually (hΦe.and hu1)
  filter_upwards [h1] with z hz
  simpa [hz.2] using hz.1

omit [T2Space M] in
/-- A smooth map of a box is a local diffeomorphism where it preserves orientation. -/
theorem isLocalDiffeomorphAt_of_preservesAt {f : ℝ × ℂ → M} {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f D) {p : ℝ × ℂ} (hp : p ∈ D)
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hD.mem_nhds hp] with q hq using hf.contMDiffAt (hD.mem_nhds hq)
  · obtain ⟨A, hA, -⟩ := h
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective

/-- The half turn about the vertical axis, followed by a translation along the strip, is smooth
with positive Jacobian. -/
theorem smoothPosAt_reverse (c : ℝ) (p : ℝ × ℂ) :
    Clasper.SmoothPosAt (fun z : ℝ × ℂ => (z.1, (c : ℂ) - z.2)) p := by
  have h : Clasper.SmoothPosAt (fun z : ℝ × ℂ => z + (0, (c : ℂ) - 26 / 5))
      (Clasper.stdFlip false p) := by
    refine ⟨(contDiff_id.add contDiff_const).contDiffAt, ?_⟩
    rw [fderiv_add_const, fderiv_fun_id]
    simp [ContinuousLinearMap.det]
  convert h.comp (Clasper.smoothPosAt_stdFlip p) using 1
  funext z
  refine Prod.ext (by simp [Clasper.stdFlip]) ?_
  simp only [Clasper.stdFlip, Bool.false_eq_true, if_false, Function.comp_apply, Prod.snd_add]
  ring

/-- A translation along the strip is smooth with positive Jacobian. -/
theorem smoothPosAt_shift (c : ℝ) (p : ℝ × ℂ) :
    Clasper.SmoothPosAt (fun z : ℝ × ℂ => (z.1, (c : ℂ) + z.2)) p := by
  have e : (fun z : ℝ × ℂ => (z.1, (c : ℂ) + z.2)) = fun z => z + (0, (c : ℂ)) := by
    funext z
    exact Prod.ext (by simp) (by simp [add_comm])
  rw [e]
  refine ⟨(contDiff_id.add contDiff_const).contDiffAt, ?_⟩
  rw [fderiv_add_const, fderiv_fun_id]
  simp [ContinuousLinearMap.det]

/-- **Joining two strips.** -/
theorem exists_joining {D : Set (ℝ × ℂ)} (hD : IsOpen D) {a c : ℝ}
    (hseg : ∀ t ∈ Icc a c, ((0 : ℝ), (t : ℂ)) ∈ D) (hac : a ≤ c) {f g : ℝ × ℂ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f D) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g D)
    (hfo : ∀ p ∈ D, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o f p)
    (hgo : ∀ p ∈ D, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o g p)
    (hfi : InjOn f D) (hgi : InjOn g D) (hfg : ∀ p ∈ D, ∀ q ∈ D, f p ≠ g q)
    {B : Set M} (hB : IsOpen B) (hBc : IsPreconnected B) (hfB : f (0, c) ∈ B)
    (hgB : g (0, c) ∈ B) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o Φ ∧ (∃ K, IsCompact K ∧ K ⊆ B ∧ ∀ x ∉ K, Φ x = x) ∧
      (∀ᶠ z in 𝓝 (0 : ℝ × ℂ), Φ (g (z.1, c - z.2)) = f (z.1, c + z.2)) ∧
      ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, Φ (g (0, (t : ℂ))) = f (0, (s : ℂ)) → s = c ∧ t = c := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 3)
  let pt : ℝ → ℝ × ℂ := fun t => (0, (t : ℂ))
  have hptd : ContDiff ℝ ∞ pt := contDiff_const.prodMk Complex.ofRealCLM.contDiff
  have hpt : Continuous pt := hptd.continuous
  have hcD : pt c ∈ D := hseg c ⟨hac, le_rfl⟩
  -- a ball around the end in the domain
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD _ hcD
  have hin : ∀ z : ℝ × ℂ, ‖z‖ < r → (z.1, (c : ℂ) + z.2) ∈ D ∧ (z.1, (c : ℂ) - z.2) ∈ D := by
    intro z hz
    constructor <;> refine hrD ?_ <;> rw [mem_ball_iff_norm] <;>
      simpa [pt, Prod.norm_def] using hz
  -- the germs at the ends
  have hgerm : ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsPush o B Φ ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℂ), Φ (g (z.1, c - z.2)) = f (z.1, c + z.2) := by
    have key : ∀ (h : ℝ × ℂ → M) (e : ℝ × ℂ → ℝ × ℂ), (∀ z, Clasper.SmoothPosAt e z) →
        (∀ z : ℝ × ℂ, ‖z‖ < r → e z ∈ D) → ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h D →
        (∀ p ∈ D, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o h p) →
        ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun z => h (e z)) (ball 0 r) ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex).PreservesAt o (fun z => h (e z)) 0 := by
      intro h e he heD hh hho
      have h0 := heD 0 (by simpa using hr)
      exact ⟨hh.comp (fun z _ => (he z).contMDiffAt.contMDiffWithinAt)
          fun z hz => heD z (mem_ball_zero_iff.1 hz),
        (hho _ h0).comp (he 0).preservesAt
          ((hh.contMDiffAt (hD.mem_nhds h0)).mdifferentiableAt (by simp))
          ((he 0).contMDiffAt.mdifferentiableAt (by simp))⟩
    obtain ⟨f1, f2⟩ := key f _ (smoothPosAt_shift c) (fun z hz => (hin z hz).1) hf hfo
    obtain ⟨g1, g2⟩ := key g _ (smoothPosAt_reverse c) (fun z hz => (hin z hz).2) hg hgo
    exact exists_isPush_germ hB hBc (ball_mem_nhds 0 hr) f1 g1 f2 g2 (by simpa using hfB)
      (by simpa using hgB)
  obtain ⟨Φ₀, hΦ₀, hev⟩ := hgerm
  obtain ⟨C, hC, hCB, hfix⟩ : ∃ C, IsCompact C ∧ C ⊆ B ∧ ∀ x ∉ C, Φ₀ x = x := by
    obtain ⟨ψ, -, -, -, -, h1, C, hC, hCB, hid⟩ := id hΦ₀
    exact ⟨C, hC, hCB, fun x hx => (h1 x).symm.trans (hid 1 x hx)⟩
  obtain ⟨C₁, hC₁, hCC₁, hC₁B⟩ := exists_compact_between hC hB hCB
  obtain ⟨C₂, hC₂, hC₁₂, hC₂B⟩ := exists_compact_between hC₁ hB hC₁B
  obtain ⟨ρ, hρ, hρr, hger⟩ : ∃ ρ > 0, ρ ≤ r ∧ ∀ z : ℝ × ℂ, ‖z‖ < ρ →
      Φ₀ (g (z.1, c - z.2)) = f (z.1, c + z.2) := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨min ρ r, lt_min hρ hr, min_le_right _ _, fun z hz =>
      h (by simpa using hz.trans_le (min_le_left _ _))⟩
  have hgerpt : ∀ t, |c - t| < ρ → Φ₀ (g (pt t)) = f (pt (2 * c - t)) ∧ pt (2 * c - t) ∈ D := by
    intro t ht
    have hz : ‖((0 : ℝ), ((c - t : ℝ) : ℂ))‖ < ρ := by
      rwa [Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs,
        max_eq_right (abs_nonneg _)]
    have h1 := hger _ hz
    have h2 := (hin _ (hz.trans_le hρr)).1
    have e1 : (c : ℂ) - ((c - t : ℝ) : ℂ) = t := by push_cast; ring
    have e2 : (c : ℂ) + ((c - t : ℝ) : ℂ) = ((2 * c - t : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2] at h1
    rw [e2] at h2
    exact ⟨h1, h2⟩
  -- the second strip after the push, away from its end
  set q : ℝ × ℂ → M := Φ₀ ∘ g with hq
  have hqs : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q D := Φ₀.contMDiff.comp_contMDiffOn hg
  have hqi : InjOn q D := fun x hx y hy h => hgi hx hy (Φ₀.injective h)
  set W : Set (ℝ × ℂ) := (D ∩ g ⁻¹' interior C₂) ∩ {z | ρ / 4 < ‖z - pt c‖} with hW
  have hWo : IsOpen W := (hg.continuousOn.isOpen_inter_preimage hD isOpen_interior).inter
    (isOpen_lt continuous_const (by fun_prop))
  have hWC : q '' W ⊆ C₂ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h : Φ₀ (g z) ∈ C
    · exact interior_subset (hC₁₂ (interior_subset (hCC₁ h)))
    · have h' : Φ₀ (g z) = g z := Φ₀.injective (hfix _ h)
      show Φ₀ (g z) ∈ C₂
      rw [h']
      exact interior_subset hz.1.2
  have hfar : ∀ z ∈ D, ‖z - pt c‖ ≤ ρ / 4 → q z ∉ q '' W := by
    rintro z hz hzc ⟨w, hw, e⟩
    obtain rfl := hqi hw.1.1 hz e
    exact (not_lt.2 hzc) hw.2
  have hnorm : ∀ t : ℝ, ‖pt t - pt c‖ = |c - t| := fun t => by
    simp only [pt, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right (abs_nonneg _),
      abs_sub_comm]
  have hgpt : ContinuousOn (g ∘ pt) (Icc a c) :=
    hg.continuousOn.comp hpt.continuousOn fun t ht => hseg t ht
  have hsub : Icc a (c - ρ / 2) ⊆ Icc a c := Icc_subset_Icc le_rfl (by linarith)
  set S₁ : Set ℝ := Icc a (c - ρ / 2) ∩ (g ∘ pt) ⁻¹' C₁
  set S₂ : Set ℝ := Icc a (c - ρ / 2) ∩ (g ∘ pt) ⁻¹' (interior C₁)ᶜ
  have hS₁ : IsCompact S₁ := isCompact_Icc.of_isClosed_subset
    ((hgpt.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hC₁.isClosed) inter_subset_left
  have hS₂ : IsCompact S₂ := isCompact_Icc.of_isClosed_subset
    ((hgpt.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
    inter_subset_left
  set S₃ : Set ℝ := Icc a c ∩ Icc (c - ρ / 2) (c - ρ / 4)
  have hS₃ : IsCompact S₃ := isCompact_Icc.inter isCompact_Icc
  have hS : ∀ t ∈ Icc a c, t ≤ c - ρ / 4 → t ∈ S₁ ∨ t ∈ S₂ ∪ S₃ := fun t ht h => by
    rcases le_total t (c - ρ / 2) with h' | h'
    · by_cases hg' : g (pt t) ∈ interior C₁
      · exact .inl ⟨⟨ht.1, h'⟩, (interior_subset hg' : g (pt t) ∈ C₁)⟩
      · exact .inr (.inl ⟨⟨ht.1, h'⟩, hg'⟩)
    · exact .inr (.inr ⟨ht, h', h⟩)
  have hfinj : ∀ s t : ℝ, pt s ∈ D → pt t ∈ D → f (pt s) = f (pt t) → s = t := fun s t hs ht h => by
    simpa [pt] using congrArg Prod.snd (hfi hs ht h)
  obtain ⟨T, hT, hT0, hTW, hTΓ⟩ := Manifold.exists_push_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) (q := q) hWo
    (fun z hz => isLocalDiffeomorphAt_of_preservesAt (o := o) hD hqs hz.1.1
      ((hΦ₀.preserves (g z)).comp (hgo z hz.1.1) (Φ₀.contMDiff.mdifferentiable (by simp) _)
        ((hg.contMDiffAt (hD.mem_nhds hz.1.1)).mdifferentiableAt (by simp))))
    (hqi.mono fun z hz => hz.1.1) (L := pt '' S₁) (hS₁.image hpt)
    (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨hseg t (hsub ht.1), hC₁₂ ht.2⟩, ?_⟩
      show ρ / 4 < ‖pt t - pt c‖
      rw [hnorm]
      exact lt_of_lt_of_le (by linarith [ht.1.2]) (le_abs_self _))
    (σ := pt) hptd (image_subset_range _ _) (ι := Unit) (Γ := (f ∘ pt) '' Icc a c)
    (isCompact_Icc.image_of_continuousOn
      (hf.continuousOn.comp hpt.continuousOn fun t ht => hseg t ht)).isClosed
    (c := fun _ => f ∘ pt) (D := fun _ => pt ⁻¹' D) (fun _ => hD.preimage hpt)
    (fun _ => hf.comp hptd.contMDiff.contMDiffOn fun t ht => ht)
    (by
      rintro _ ⟨⟨t, ht, rfl⟩, -⟩
      exact mem_iUnion.2 ⟨(), t, hseg t ht, rfl⟩)
    (K := (q ∘ pt) '' (S₂ ∪ S₃))
    ((hS₂.union hS₃).image_of_continuousOn (hqs.continuousOn.comp hpt.continuousOn fun t ht =>
      hseg t (ht.elim (fun h => hsub h.1) fun h => h.1)))
    (by
      rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
      rcases ht with ht | ht
      · have h1 : Φ₀ (g (pt t)) = g (pt t) := hfix _ fun h => ht.2 (hCC₁ h)
        exact hfg _ (hseg s hs) _ (hseg t (hsub ht.1)) (e.trans h1)
      · obtain ⟨h1, h2⟩ := hgerpt t (by rw [abs_lt]; constructor <;> linarith [ht.2.1, ht.2.2])
        have := hfinj _ _ (hseg s hs) h2 (e.trans h1)
        linarith [hs.2, ht.2.2])
  refine ⟨Φ₀.trans (T 1), (o.preserves_of_diffeomorph_family T hT hT0 1).comp hΦ₀.preserves
    ((T 1).contMDiff.mdifferentiable (by simp)) (Φ₀.contMDiff.mdifferentiable (by simp)),
    ⟨C₂, hC₂, hC₂B, fun x hx => ?_⟩, ?_, fun s hs t ht h => ?_⟩
  · show T 1 (Φ₀ x) = x
    rw [hfix x fun h => hx (interior_subset (hC₁₂ (interior_subset (hCC₁ h)))),
      hTW x fun h => hx (hWC h)]
  · filter_upwards [ball_mem_nhds (0 : ℝ × ℂ) (show 0 < ρ / 4 by positivity)] with z hz
    rw [mem_ball_zero_iff] at hz
    show T 1 (q (z.1, c - z.2)) = _
    rw [hTW _ (hfar _ (hin z (by linarith)).2 ?_)]
    · exact hger z (by linarith)
    · refine le_trans (le_of_eq ?_) hz.le
      simp [pt, Prod.norm_def]
  · have hΓ : f (pt s) ∈ (f ∘ pt) '' Icc a c := ⟨s, hs, rfl⟩
    have h' : T 1 (q (pt t)) = f (pt s) := h
    by_cases htc : t ≤ c - ρ / 4
    · exfalso
      refine hTΓ (q (pt t)) ?_ (h' ▸ hΓ)
      exact (hS t ht htc).imp (fun h => ⟨pt t, ⟨t, h, rfl⟩, rfl⟩) fun h => ⟨t, h, rfl⟩
    · push Not at htc
      have htc' : |c - t| < ρ / 4 := by rw [abs_lt]; constructor <;> linarith [ht.2]
      rw [hTW _ (hfar _ (hseg t ht) (by rw [hnorm]; exact htc'.le))] at h'
      obtain ⟨h1, h2⟩ := hgerpt t (by linarith)
      have := hfinj _ _ h2 (hseg s hs) (h1.symm.trans h')
      constructor <;> linarith [hs.2, ht.2]

end FurtherTheory.ClasperFusion
