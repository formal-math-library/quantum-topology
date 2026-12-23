/-
A contact isotopy that pushes a compact set from one page of an open book to the opposite one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BandedSkeleton
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookField

/-!
# The push

The flow of the contact field of `Im F`, where `F` is the book function, carries a compact set near
the page `F = -1` if the set misses the skeleton of the page `F = 1`.

## Main results

* `ContactClass.exists_forall_flow_lt`: the invariance principle for a function that falls along a
  flow.
* `ContactClass.BandedPlane.IsSlabChart.exists_push_isotopy`: the push as an isotopy.
* `ContactClass.BandedPlane.IsSlabChart.exists_push`: the push.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- **Invariance principle.**  Let a continuous function `G ≤ 1` on a compact space not grow along a
flow, and let it be constant along a forward orbit only with the values `1` and `-1`.  Then every
compact set of points whose forward orbits leave `{G = 1}` flows into `{G < -1 + η}`. -/
theorem exists_forall_flow_lt {X : Type*} [TopologicalSpace X] [CompactSpace X] {Θ : ℝ → X → X}
    (hΘ : Continuous fun p : ℝ × X => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {G : X → ℝ} (hG : Continuous G)
    (hG1 : ∀ x, G x ≤ 1) (hanti : ∀ x, Antitone fun t => G (Θ t x))
    (hconst : ∀ x, (∀ t, 0 ≤ t → G (Θ t x) = G x) → G x = 1 ∨ G x = -1)
    {K : Set X} (hK : IsCompact K) (hKG : ∀ x ∈ K, ∃ t, 0 ≤ t ∧ G (Θ t x) ≠ 1) {η : ℝ}
    (hη : 0 < η) : ∃ t₀, ∀ t, t₀ ≤ t → ∀ x ∈ K, G (Θ t x) < -1 + η := by
  have hΘt : ∀ t, Continuous (Θ t) := fun t => hΘ.comp (Continuous.prodMk_right t)
  have key : ∀ x ∈ K, ∃ t, G (Θ t x) < -1 + η := by
    intro x hx
    by_contra! hcon
    have hb : BddBelow (range fun t => G (Θ t x)) := ⟨-1 + η, by rintro _ ⟨t, rfl⟩; exact hcon t⟩
    have hlim : Tendsto (fun t => G (Θ t x)) atTop (𝓝 (⨅ t, G (Θ t x))) :=
      tendsto_atTop_ciInf (hanti x) hb
    set l := ⨅ t, G (Θ t x)
    have hl : -1 + η ≤ l := le_ciInf hcon
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun t => Θ t x) (by simp)
    have hval : ∀ s, G (Θ s y) = l := fun s => by
      have h1 : Tendsto (fun t => G (Θ s (Θ t x))) U (𝓝 (G (Θ s y))) :=
        ((hG.comp (hΘt s)).tendsto y).comp hy
      have h2 : Tendsto (fun t => G (Θ s (Θ t x))) U (𝓝 l) := by
        simp only [← hadd]
        exact (hlim.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).mono_left hU
      exact tendsto_nhds_unique h1 h2
    have hy0 : G y = l := by rw [← hval 0, h0]
    obtain ⟨t, -, ht⟩ := hKG x hx
    refine ht (le_antisymm (hG1 _) ?_)
    rcases hconst y fun t _ => (hval t).trans hy0.symm with h | h
    · rw [← h, hy0]
      exact ciInf_le hb t
    · linarith
  refine hK.induction_on (p := fun s => ∃ t₀, ∀ t, t₀ ≤ t → ∀ x ∈ s, G (Θ t x) < -1 + η)
    ⟨0, fun _ _ _ h => h.elim⟩ (fun s t hst ⟨t₀, h⟩ => ⟨t₀, fun u hu x hx => h u hu x (hst hx)⟩)
    (fun s t ⟨a, ha⟩ ⟨b, hb⟩ => ⟨max a b, fun u hu x hx => hx.elim
      (ha u ((le_max_left _ _).trans hu) x) (hb u ((le_max_right _ _).trans hu) x)⟩) fun x hx => ?_
  obtain ⟨t, ht⟩ := key x hx
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hG.comp (hΘt t)) continuous_const).mem_nhds ht),
    t, fun u hu y hy => (hanti y hu).trans_lt hy⟩

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M}
  {τ : M → ℝ} {q : M → Y} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **The push.**  The flow of the contact field of `Im (u F)` carries a compact set that misses the
skeleton of the page `u F = 1` near the opposite page, and `Re (u F)` does not grow along it. -/
theorem BandedPlane.IsSlabChart.exists_push_isotopy
    (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam)
    (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (huW : ∀ x, u * bookFunction π T x = 1 → x ∈ W)
    (huτ : ∀ x, u * bookFunction π T x = 1 → ∀ v : TangentSpace (𝓡 3) x,
      (u * dC (bookFunction π T) x v).im = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v))
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ x ∈ K, u * bookFunction π T x = 1 → q x ∉ B.skeleton) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧
      (∃ h m f, IsContactField α h m f ∧ ∀ x, IsMIntegralCurve (fun t => Φ t x) f) ∧
      (∀ x, Antitone fun t => (u * bookFunction π T (Φ t x)).re) ∧
      ∃ t₀, 0 ≤ t₀ ∧ ∀ x ∈ K, ‖u * bookFunction π T (Φ t₀ x) + 1‖ < η := by
  have hsm := fun x hx => (hB.1 x hx).1
  have hF := contMDiff_bookFunction hsm hπ
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => u * bookFunction π T y :=
    ((ContinuousLinearMap.mul ℝ ℂ) u).contMDiff.comp hF
  obtain ⟨m, f, hf⟩ := exists_isContactField hα (contMDiff_im hG)
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, hΘα⟩ := hf.exists_flow hα.1
  have hle : ∀ x, ‖u * bookFunction π T x‖ ≤ 1 := fun x => by
    rw [norm_mul, hu, one_mul]
    exact norm_bookFunction_le hB hπ x
  have hre : ∀ x, (u * bookFunction π T x).re = 1 → u * bookFunction π T x = 1 := fun x hx => by
    have h := Complex.sq_norm (u * bookFunction π T x)
    rw [Complex.normSq_apply, hx] at h
    have h1 : (u * bookFunction π T x).im = 0 := by
      have := pow_le_one₀ (n := 2) (norm_nonneg _) (hle x)
      nlinarith [sq_nonneg (u * bookFunction π T x).im]
    exact Complex.ext hx h1
  have him : ∀ x (v : TangentSpace (𝓡 3) x), (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => (u * bookFunction π T y).im) x v) = (u * dC (bookFunction π T) x v).im :=
    fun x v => by
      rw [← dC_const_mul hF, ← differential_im_apply hG, Manifold.differential_apply
        ((contMDiff_im hG).mdifferentiable (by simp) x)]
  -- the real part does not grow along the flow
  let g : M → ℝ := fun x => (dC (fun y => u * bookFunction π T y) x (f x)).re
  have hder : ∀ x t, HasDerivAt (fun t => (u * bookFunction π T (Θ t x)).re) (g (Θ t x)) t :=
    fun x t => by
      let A : Space3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (u * bookFunction π T y).re) (Θ t x)
      let v : Space3 := f (Θ t x)
      have h : HasFDerivAt (fun t => (u * bookFunction π T (Θ t x)).re)
          (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) t := hasMFDerivAt_iff_hasFDerivAt.1
        (HasMFDerivAt.comp (g := fun y => (u * bookFunction π T y).re) (f := fun t => Θ t x) t
          ((contMDiff_re hG (Θ t x)).mdifferentiableAt (by simp)).hasMFDerivAt (hΘc x t))
      exact h.hasDerivAt.congr_deriv ((congrArg A (one_smul ℝ v)).trans
        ((Manifold.differential_apply ((contMDiff_re hG).mdifferentiable (by simp) _) v).symm.trans
          (differential_re_apply hG _ _)))
  have hneg : ∀ x, u * bookFunction π T x ≠ 1 → u * bookFunction π T x ≠ -1 → g x < 0 := fun x =>
    re_dC_bookFunction_neg hB hα hα' hT hπ hpos hrot hu hf
  have hnonpos : ∀ x, g x ≤ 0 := fun x => by
    have h0 := hder x 0
    rw [hΘ0] at h0
    by_cases h1 : u * bookFunction π T x = 1
    · refine (IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun t => ?_) h0).le
      simp only [hΘ0, h1, Complex.one_re]
      exact (Complex.re_le_norm _).trans (hle _)
    by_cases h2 : u * bookFunction π T x = -1
    · refine (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t => ?_) h0).le
      simp only [hΘ0, h2, Complex.neg_re, Complex.one_re]
      have := (abs_le.1 (Complex.abs_re_le_norm (u * bookFunction π T (Θ t x)))).1
      linarith [hle (Θ t x)]
    exact (hneg x h1 h2).le
  obtain ⟨t₀, ht₀⟩ := exists_forall_flow_lt (G := fun x => (u * bookFunction π T x).re)
    (Θ := fun t => Θ t) hΘ.continuous hΘ0 hΘadd (Complex.continuous_re.comp hG.continuous)
    (fun x => (Complex.re_le_norm _).trans (hle x))
    (fun x => antitone_of_hasDerivAt_nonpos (hder x) fun t => hnonpos _)
    (fun x hx => by
      have h1 : g (Θ 1 x) = 0 := (hder x 1).unique ((hasDerivAt_const (1 : ℝ)
        (u * bookFunction π T x).re).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
          exact hx t ht.le))
      rw [← hx 1 zero_le_one]
      by_contra! hcon
      exact (hneg (Θ 1 x) (fun h => hcon.1 (by rw [h, Complex.one_re])) fun h => hcon.2 (by
        rw [h, Complex.neg_re, Complex.one_re])).ne h1) hK (fun x hx => by
      by_contra! hcon
      have h1 : ∀ t, 0 ≤ t → u * bookFunction π T (Θ t x) = 1 := fun t ht => hre _ (hcon t ht)
      have hqc : ∀ t, 0 ≤ t → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t => q (Θ t x)) t
          ((mfderiv (𝓡 3) (𝓡 2) q (Θ t x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (f (Θ t x)))) :=
        fun t ht => HasMFDerivAt.comp t ((hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds
          (huW _ (h1 t ht)))).mdifferentiableAt (by simp)).hasMFDerivAt (hΘc x t)
      have h2 := hlam.mem_skeleton (inv_pos.2 hW.pos) (y := fun t => q (Θ t x))
        (fun t ht => (hW.height_pos _ (huW _ (h1 t ht))).le)
        (fun t ht => (hqc t ht).mdifferentiableAt) fun t ht w => by
          rw [(hqc t ht).mfderiv]
          refine Eq.trans ?_ (hW.extDeriv_contactField hα hlam.isSmoothForm hf (huW _ (h1 t ht))
            (fun v => (him _ v).trans (huτ _ (h1 t ht) v)) w)
          exact congrArg (fun z => Manifold.extDeriv (𝓡 2) lam (q (Θ t x))
            ![mfderiv (𝓡 3) (𝓡 2) q (Θ t x) z, w]) (one_smul ℝ (f (Θ t x)))
      refine hKs x hx ?_ ?_
      · rw [← h1 0 le_rfl, hΘ0]
      · simpa only [hΘ0] using h2) (show 0 < η ^ 2 / 2 by positivity)
  refine ⟨Θ, ⟨hΘ, hΘ0, hΘα⟩, ⟨_, m, f, hf, hΘc⟩,
    fun x => antitone_of_hasDerivAt_nonpos (hder x) fun t => hnonpos _, max t₀ 0, le_max_right _ _,
    fun x hx => ?_⟩
  have h1 := ht₀ (max t₀ 0) (le_max_left _ _) x hx
  have h2 := pow_le_one₀ (n := 2) (norm_nonneg _) (hle (Θ (max t₀ 0) x))
  refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
  rw [Complex.sq_norm, Complex.normSq_apply] at h2 ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  nlinarith

/-- **The push.**  A compact set that misses the skeleton of the page `u F = 1` is carried by a
contact isotopy near the opposite page. -/
theorem BandedPlane.IsSlabChart.exists_push
    (hW : B.IsSlabChart lam α C W τ q) (hlam : B.IsLiouville lam)
    (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hα : IsContactForm o α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hpos : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      0 < α (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))])
    (hrot : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) α (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (huW : ∀ x, u * bookFunction π T x = 1 → x ∈ W)
    (huτ : ∀ x, u * bookFunction π T x = 1 → ∀ v : TangentSpace (𝓡 3) x,
      (u * dC (bookFunction π T) x v).im = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v))
    {K : Set M} (hK : IsCompact K)
    (hKs : ∀ x ∈ K, u * bookFunction π T x = 1 → q x ∉ B.skeleton) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x,
        α (Φ x) ![mfderiv (𝓡 3) (𝓡 3) Φ x v] = r * α x ![v]) ∧
      ∀ x ∈ K, ‖u * bookFunction π T (Φ x) + 1‖ < η := by
  obtain ⟨Φ, hΦ, -, -, t₀, -, h⟩ := hW.exists_push_isotopy hlam hB hα hα' hT hπ hpos hrot hu huW
    huτ hK hKs hη
  exact ⟨Φ t₀, hΦ.exists_pos t₀, h⟩

end ContactClass
