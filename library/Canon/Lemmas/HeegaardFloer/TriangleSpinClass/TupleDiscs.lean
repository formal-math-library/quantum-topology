/-
Fields without zeros off the points of a moving tuple.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.MovingDiscs

/-!
# Fields without zeros off a moving tuple

Let finitely many points of a surface move along disjoint circles.  They are the centres of discs
that move with them in bands about the circles.  So off a closed set about the points a field
without zeros continues to the surface less the points.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isClosed_extension`: the continuation.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.TransverseField FloerAnalysis.Isotopy

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The points where a continuous field is not zero form an open set. -/
theorem isOpen_ne_zero {V : S → ℂ} (hV : IsContinuousField V) : IsOpen {p | V p ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  set ψ := chartAt ℂ p
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := ψ.open_source.mem_nhds (mem_chart_source ℂ p)
  have h := ((hV ψ hψ).continuousAt hs).eventually_ne
    (by rw [component_chartAt]; exact hp : component V ψ p ≠ 0)
  filter_upwards [h] with q hq h0
  exact hq (by rw [component, h0, mul_zero])

/-- The field with the component `1` in a chart. -/
def chartFrame (ψ : OpenPartialHomeomorph S ℂ) (p : S) : ℂ :=
  (deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p))⁻¹

/-- It is continuous without zeros. -/
theorem chartFrame_spec {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    ContinuousVectorOn id (chartFrame ψ) ψ.source ∧ ∀ p ∈ ψ.source, chartFrame ψ p ≠ 0 := by
  have h0 : ∀ p ∈ ψ.source, deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hp
  refine ⟨fun φ hφ => (ChartChange.continuousOn_deriv hψ hφ).congr fun p hp => ?_,
    fun p hp => inv_ne_zero (h0 p hp)⟩
  show component (chartFrame ψ) φ p = _
  rw [component_change hψ hφ _ hp.1 hp.2, component, chartFrame, mul_inv_cancel₀ (h0 p hp.1),
    mul_one]

variable {T : Type*} [TopologicalSpace T]

omit [RiemannSurface S] in
/-- The discs of a band that move with its angle are open. -/
theorem isOpen_band_disc {G : ℝ × ℝ → S} (hG : IsBand G) {v : T → ℝ} (hv : Continuous v) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    IsOpen {x : S × T | ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ G (v x.2 + c * ζ.re, c * ζ.im) = x.1} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, t₀⟩ ⟨ζ₀, hζ₀, h⟩
  change G (v t₀ + c * ζ₀.re, c * ζ₀.im) = p at h
  subst h
  set δ := (1 - ‖ζ₀‖) / 2 with hδd
  have hδ : 0 < δ := by
    rw [hδd]
    linarith
  let e : ℝ × ℝ → ℂ := fun y => ((y.1 - v t₀) / c : ℝ) + (y.2 / c : ℝ) * Complex.I
  have he : Continuous e := by fun_prop
  have hN : IsOpen {y | ‖e y - ζ₀‖ < δ} :=
    isOpen_lt (he.sub continuous_const).norm continuous_const
  have hNs : {y | ‖e y - ζ₀‖ < δ} ⊆ bandStrip := fun y hy => by
    have h1 : ‖e y‖ < 1 := by
      have := norm_sub_norm_le (e y) ζ₀
      have hy' : ‖e y - ζ₀‖ < δ := hy
      linarith
    have h2 : |y.2 / c| < 1 := by
      refine lt_of_eq_of_lt ?_ ((Complex.abs_im_le_norm (e y)).trans_lt h1)
      simp [e]
    rw [abs_div, abs_of_pos hc, div_lt_one hc] at h2
    exact ⟨mem_univ _, abs_lt.1 (h2.trans_le hc1)⟩
  have hG' := (isBandSystem (n := Unit) (fun _ => hG) fun _ _ _ _ _ _ _ => rfl).isOpen_image ()
    _ hN hNs
  have hmem : G (v t₀ + c * ζ₀.re, c * ζ₀.im) ∈ G '' {y | ‖e y - ζ₀‖ < δ} := by
    refine ⟨_, ?_, rfl⟩
    have : e (v t₀ + c * ζ₀.re, c * ζ₀.im) = ζ₀ := by
      apply Complex.ext <;> simp [e, hc.ne']
    rw [mem_ofPred_eq, this, sub_self, norm_zero]
    exact hδ
  have hT : ∀ᶠ t in 𝓝 t₀, |v t - v t₀| < c * δ := by
    have := (hv.tendsto t₀).eventually (Metric.ball_mem_nhds (v t₀) (mul_pos hc hδ))
    filter_upwards [this] with t ht
    rwa [← Real.dist_eq]
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hG'.mem_nhds hmem) hT]
  rintro ⟨_, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
  have ht : |v t - v t₀| < c * δ := ht
  refine ⟨e y - ((v t - v t₀) / c : ℝ), ?_, ?_⟩
  · have h1 : ‖(((v t - v t₀) / c : ℝ) : ℂ)‖ < δ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
      linarith
    have h2 : ‖e y - ζ₀‖ < δ := hy
    calc ‖e y - ((v t - v t₀) / c : ℝ)‖ = ‖(e y - ζ₀) + ζ₀ - ((v t - v t₀) / c : ℝ)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖e y - ζ₀‖ + ‖ζ₀‖ + ‖(((v t - v t₀) / c : ℝ) : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < 1 := by linarith
  · change G _ = G y
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [e, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      field_simp
      ring
    · simp only [e, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      field_simp
      ring

/-- **Fields continued up to a moving tuple.**  Let points move along disjoint circles, and let `E`
be a closed set of points and times off them and off the point `z`.  There is such a set `O` about
`E` from which every field without zeros continues to all points off the moving ones and `z`. -/
theorem exists_isClosed_extension [CompactSpace S] [CompactSpace T] [T2Space T] {n : Type*}
    [Finite n] {γ : n → ℝ → S} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hper : ∀ i, Periodic (γ i) (2 * π)) (hne : ∀ i s, curveVelocity (γ i) s ≠ 0)
    (hinj : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * π))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {V : S → ℂ}
    (hV : IsContinuousField V) (hV0 : ∀ i s, V (γ i s) ≠ 0) {z : S} (hz : ∀ i, z ∉ range (γ i))
    {v : n → T → ℝ} (hv : ∀ k, Continuous (v k)) {E : Set (S × T)} (hE : IsClosed E)
    (hEv : ∀ x ∈ E, x.1 ∉ insert z (range fun k => γ k (v k x.2))) :
    ∃ O, IsClosed O ∧ E ⊆ O ∧ (∀ x ∈ O, x.1 ∉ insert z (range fun k => γ k (v k x.2))) ∧
      ∀ Y₀ : S × T → ℂ, ContinuousVectorOn Prod.fst Y₀ O → (∀ x ∈ O, Y₀ x ≠ 0) →
        ∃ Y : S × T → ℂ, ContinuousVectorOn Prod.fst Y
            {x | x.1 ∉ insert z (range fun k => γ k (v k x.2))} ∧
          (∀ x : S × T, x.1 ∉ insert z (range fun k => γ k (v k x.2)) → Y x ≠ 0) ∧
          EqOn Y Y₀ O := by
  -- bands about the circles, a disc about the other point
  have hcl : IsClosed (⋃ i, range (γ i)) := isClosed_iUnion_of_finite fun i =>
    ((hper i).compact_of_continuous Real.two_pi_pos.ne' (hγ i).continuous).isClosed
  obtain ⟨N, hNz, hNc, hN⟩ := exists_mem_nhds_isClosed_subset
    (hcl.isOpen_compl.mem_nhds (x := z) (by simpa using hz))
  obtain ⟨G, hG, hG0, hGN, hGd⟩ := exists_isBand hγ hper hne hinj hdis
    (hNc.union (isOpen_ne_zero hV).isClosed_compl) fun i => disjoint_left.2 <| by
      rintro _ ⟨s, rfl⟩ (h | h)
      · exact hN h (mem_iUnion.2 ⟨i, s, rfl⟩)
      · exact h (hV0 i s)
  set ψ := chartAt ℂ z
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) z
  have hzψ : z ∈ ψ.source := mem_chart_source ℂ z
  let P : ℝ → Option n → T × ℂ → S := fun c o y =>
    o.elim (ψ.symm (ψ z + c * y.2)) fun k => G k (v k y.1 + c * y.2.re, c * y.2.im)
  have hP0 : ∀ o y, P 0 o y = o.elim z fun k => γ k (v k y.1) := by
    rintro (_ | k) y
    · simp [P, hzψ]
    · simp [P, hG0]
  have hPc : ∀ o y, ContinuousAt (fun x : ℝ × T × ℂ => P x.1 o x.2) (0, y) := by
    rintro (_ | k) y
    · refine ContinuousAt.comp_of_eq (g := ψ.symm) (y := ψ z)
        (ψ.continuousAt_symm (ψ.map_source hzψ)) (by fun_prop) (by simp)
    · have h := (hG k).contMDiff.continuous
      have hvk := hv k
      exact Continuous.continuousAt (by
        change Continuous fun x : ℝ × T × ℂ => G k (v k x.2.1 + x.1 * x.2.2.re, x.1 * x.2.2.im)
        fun_prop)
  have hB : IsCompact (univ ×ˢ closedBall (0 : ℂ) 1 : Set (T × ℂ)) :=
    isCompact_univ.prod (isCompact_closedBall 0 1)
  have hmem : ∀ (o : Option n) (t : T), o.elim z (fun k => γ k (v k t)) ∈
      insert z (range fun k => γ k (v k t)) := by
    rintro (_ | k) t
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨k, rfl⟩
  have h1 : ∀ᶠ c : ℝ in 𝓝 0, ∀ o, ∀ y ∈ univ ×ˢ closedBall (0 : ℂ) 1, (P c o y, y.1) ∉ E :=
    eventually_all.2 fun o => hB.eventually_forall_of_forall_eventually fun y _ => by
      have h : ContinuousAt (fun x : ℝ × T × ℂ => (P x.1 o x.2, x.2.1)) (0, y) :=
        (hPc o y).prodMk (by fun_prop)
      refine h.eventually (hE.isOpen_compl.mem_nhds ?_)
      intro hy
      exact hEv _ hy (by
        simp only [hP0]
        exact hmem o y.1)
  have h2 : ∀ᶠ c : ℝ in 𝓝 0, ∀ ζ ∈ closedBall (0 : ℂ) 1,
      ψ z + c * ζ ∈ ψ.target ∩ ψ.symm ⁻¹' N := by
    refine (isCompact_closedBall 0 1).eventually_forall_of_forall_eventually fun ζ _ => ?_
    have h : ContinuousAt (fun x : ℝ × ℂ => ψ z + x.1 * x.2) (0, ζ) := by fun_prop
    refine h.eventually (inter_mem ?_ ?_)
    · simpa using ψ.open_target.mem_nhds (ψ.map_source hzψ)
    · have := (ψ.continuousAt_symm (ψ.map_source hzψ)).preimage_mem_nhds (t := N)
        (by rwa [ψ.left_inv hzψ])
      simpa using this
  obtain ⟨c, ⟨hcE, hcN⟩, hc0, hc1⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hstrip : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → |c * ζ.im| < 1 := fun ζ hζ => by
    rw [abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_right hc0.le ((Complex.abs_im_le_norm ζ).trans hζ)).trans_lt hc1
  have hNP : ∀ t ζ, ‖ζ‖ ≤ 1 → P c none (t, ζ) ∈ N := fun t ζ hζ =>
    (hcN ζ (mem_closedBall_zero_iff.2 hζ)).2
  have hGP : ∀ k t ζ, ‖ζ‖ ≤ 1 → P c (some k) (t, ζ) ∉ N ∪ {p | V p ≠ 0}ᶜ := fun k t ζ hζ =>
    hGN k _ (hstrip ζ hζ)
  have hi : ∀ t o l ζ ξ, ‖ζ‖ ≤ 1 → ‖ξ‖ ≤ 1 → P c o (t, ζ) = P c l (t, ξ) → o = l ∧ ζ = ξ := by
    rintro t (_ | k) (_ | l) ζ ξ hζ hξ e
    · have h := ψ.symm.injOn (hcN ζ (mem_closedBall_zero_iff.2 hζ)).1
        (hcN ξ (mem_closedBall_zero_iff.2 hξ)).1 e
      exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc0.ne') (add_left_cancel h)⟩
    · exact (hGP l t ξ hξ (.inl (e ▸ hNP t ζ hζ))).elim
    · exact (hGP k t ζ hζ (.inl (e ▸ hNP t ξ hξ))).elim
    · obtain rfl := hGd k l _ _ (hstrip ζ hζ) (hstrip ξ hξ) e
      have h := (hG k).eq_of_abs_lt (hstrip ζ hζ) (hstrip ξ hξ) e <| by
        have h1 := (abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ))
        have h2 := (abs_le.1 ((Complex.abs_re_le_norm ξ).trans hξ))
        rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hc0]
        have h3 : |ζ.re - ξ.re| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith [Real.two_le_pi]
      obtain ⟨hr, hm⟩ := Prod.ext_iff.1 h
      exact ⟨rfl, Complex.ext (mul_left_cancel₀ hc0.ne' (add_left_cancel hr))
        (mul_left_cancel₀ hc0.ne' hm)⟩
  have hU : ∀ o, IsOpen {x : S × T | ∃ ζ, ‖ζ‖ < 1 ∧ P c o (x.2, ζ) = x.1} := by
    rintro (_ | k)
    · have h : IsOpen (ψ.symm '' ((fun ζ : ℂ => ψ z + c * ζ) '' ball 0 1)) := by
        refine ψ.symm.isOpen_image_of_subset_source ?_ ?_
        · exact ((Homeomorph.addLeft (ψ z)).isOpenMap.comp
            (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc0.ne')).isOpenMap) _
              isOpen_ball
        · rintro _ ⟨ζ, hζ, rfl⟩
          exact (hcN ζ (ball_subset_closedBall hζ)).1
      convert h.preimage continuous_fst using 1
      ext x
      simp [P]
    · exact isOpen_band_disc (hG k) (hv k) hc0 hc1.le
  have hPcont : ∀ o, ContinuousOn (P c o) (univ ×ˢ closedBall 0 1) := by
    rintro (_ | k)
    · exact ψ.continuousOn_symm.comp (f := fun y : T × ℂ => ψ z + c * y.2) (by fun_prop)
        fun y hy => (hcN y.2 hy.2).1
    · have h := (hG k).contMDiff.continuous
      have hvk := hv k
      exact Continuous.continuousOn (by
        change Continuous fun y : T × ℂ => G k (v k y.1 + c * y.2.re, c * y.2.im)
        fun_prop)
  have hcen : ∀ x : S × T, x.1 ∉ insert z (range fun k => γ k (v k x.2)) ↔
      ∀ o, P c o (x.2, 0) ≠ x.1 := fun x => by
    simp [Option.forall, P, hzψ, hG0, eq_comm]
  refine ⟨{x | ∀ o ζ, ‖ζ‖ < 1 → P c o (x.2, ζ) ≠ x.1}, ?_, fun x hx o ζ hζ e => ?_,
    fun x hx => (hcen x).2 fun o => hx o 0 (by simp), fun Y₀ hY hY0 => ?_⟩
  · convert (isOpen_iUnion hU).isClosed_compl using 1
    ext x
    simp
  · refine hcE o (x.2, ζ) ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ.le⟩ ?_
    rwa [show (P c o (x.2, ζ), x.2) = x from Prod.ext e rfl]
  · have hX : ∀ o : Option n, ContinuousVectorOn id (o.elim (chartFrame ψ) fun _ => V)
        (o.elim ψ.source fun _ => {p | V p ≠ 0}) ∧
        ∀ p ∈ o.elim ψ.source fun _ => {p | V p ≠ 0}, o.elim (chartFrame ψ) (fun _ => V) p ≠ 0 := by
      rintro (_ | k)
      · exact chartFrame_spec hψ
      · exact ⟨fun φ hφ => (hV φ hφ).mono inter_subset_right, fun _ => id⟩
    have hPA : ∀ o t ζ, ‖ζ‖ ≤ 1 → P c o (t, ζ) ∈ o.elim ψ.source fun _ => {p | V p ≠ 0} := by
      rintro (_ | k) t ζ hζ
      · exact ψ.map_target (hcN ζ (mem_closedBall_zero_iff.2 hζ)).1
      · exact not_not.1 fun h => hGP k t ζ hζ (.inr h)
    obtain ⟨Y, h1, h2, h3⟩ := exists_continuousVectorOn_fill hPcont hi hU (fun o => (hX o).1)
      (fun o => (hX o).2) hPA hY hY0
    exact ⟨Y, h1.mono fun x hx => (hcen x).1 hx, fun x hx => h2 x ((hcen x).1 hx), h3⟩

end FloerAnalysis.TriangleSpinClass

end
