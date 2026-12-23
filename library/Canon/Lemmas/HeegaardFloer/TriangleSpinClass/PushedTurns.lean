/-
The turns of a field along the pushed circles of a handlebody.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleClassOfCoordinates
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.BandPush
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic
import Canon.Lemmas.Sutured.CountedSpinc.Bands

/-!
# Turns along pushed circles

The circles of a handlebody bound discs parallel to the core discs of its handles.  So a tangent
field of the boundary that crosses the circles turns once along them, pushed a little, against the
spinors of a gradient-like field over such discs.

## Main results

* `FloerAnalysis.TriangleSpinClass.eventually_winds_pushed`: the turns.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
open FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.SpinClass
open FloerAnalysis.SpinPairing FloerAnalysis.Isotopy

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ}

/-- The coordinate vectors of a positive band are positive. -/
theorem im_bandDeriv_pos {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : 0 < (conj (bandDeriv G p (1, 0)) * bandDeriv G p (0, 1)).im := by
  have h := hG.bandArea_pos hpos hp
  have hd := hG.hasFDerivAt_chartAt (IsManifold.chart_mem_maximalAtlas (G p)) (q := p)
    (mem_chart_source ℂ _)
  rw [ChartChange.deriv_self (mem_chart_source ℂ _), one_smul] at hd
  rw [HS.bandArea, hd.fderiv, signedArea] at h
  simpa [Complex.mul_im, sub_eq_add_neg, add_comm] using h

/-- A field to the left of a curve in the coordinates of a positive band about it. -/
theorem exists_bandDeriv_eq {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0) {p : ℝ × ℝ}
    (hp : |p.2| < 1) {x : ℂ} (hx : 0 < (conj (bandDeriv G p (1, 0)) * x).im) :
    ∃ v : ℝ × ℝ, x = bandDeriv G p v ∧ 0 < v.2 := by
  have hs : Surjective (bandDeriv G p) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (bandDeriv G p).toLinearMap) (by simp)).1 (hG.bandDeriv_injective hp)
  obtain ⟨v, rfl⟩ := hs x
  refine ⟨v, rfl, ?_⟩
  have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  have h := im_bandDeriv_pos hG hpos hp
  rw [e, map_add, map_smul, map_smul, mul_add, Complex.add_im, mul_smul_comm, mul_smul_comm,
    Complex.smul_im, Complex.smul_im, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im,
    smul_zero, zero_add, smul_eq_mul] at hx
  exact pos_of_mul_pos_left hx h.le

omit [T2Space M] [CompactSpace M] in
/-- **A line of a band joined to a graph.**  Along a horizontal line the horizontal vector turns
against spinors as a transverse vector does along a curve that is joined to the line in the band. -/
theorem winds_line_iff (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ)
    {K : Set M} {n : M → ℝ × ℂ} {s : M → ℂ × ℂ} (hs : ContinuousOn s K)
    (hsp : ∀ q ∈ K, IsSpinor (n q) (s q) ∧ s q ≠ 0) {T D : ℝ → ℝ} (hT : Continuous T)
    (hD : Continuous D) (hTp : ∀ t, T (t + 2 * π) = T t + 2 * π) (hDp : Periodic D (2 * π)) {h : ℝ}
    {X : ℝ × ℝ → ℝ × ℂ} (hX : Continuous X) (hXp : ∀ t y, X (t + 2 * π, y) = X (t, y))
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
      ι (Γ ((1 - τ) * t + τ * T t, (1 - τ) * h + τ * D t)) ∈ K ∧
      0 < triple (n (ι (Γ ((1 - τ) * t + τ * T t, (1 - τ) * h + τ * D t))))
        (bandVel ι L Γ ((1 - τ) * t + τ * T t, (1 - τ) * h + τ * D t) (1, 0))
        (X ((1 - τ) * t + τ * T t, (1 - τ) * h + τ * D t))) {m : ℤ} :
    Winds (fun t => normal (s (ι (Γ (t, h)))) (bandVel ι L Γ (t, h) (1, 0))) m ↔
      Winds (fun t => normal (s (ι (Γ (T t, D t)))) (X (T t, D t))) m := by
  set q : ℝ × ℝ → ℝ × ℝ := fun x => ((1 - x.1) * x.2 + x.1 * T x.2, (1 - x.1) * h + x.1 * D x.2)
  have hq : Continuous q := by fun_prop
  have hqp : ∀ τ t, q (τ, t + 2 * π) = ((q (τ, t)).1 + (1 : ℤ) * (2 * π), (q (τ, t)).2) :=
    fun τ t => Prod.ext (by simp only [q, hTp]; push_cast; ring) (by simp only [q, hDp t])
  have key := winds_iff_of_homotopy (n := m) (G := fun τ t => normal (s (ι (Γ (q (τ, t)))))
    ((1 - τ) • bandVel ι L Γ (q (τ, t)) (1, 0) + τ • X (q (τ, t)))) ?_ ?_ ?_
  · simpa [q] using key
  · have h1 : ContinuousOn (fun x : ℝ × ℝ => s (ι (Γ (q x)))) (Icc 0 1 ×ˢ univ) :=
      hs.comp (hι.continuous.comp (hΓ.contMDiff.continuous.comp hq)).continuousOn
        fun x hx => (hK x.1 hx.1 x.2).1
    have h2 : Continuous fun x : ℝ × ℝ => bandVel ι L Γ (q x) (1, 0) :=
      (continuous_bandVel hι hLc hΓ).comp (hq.prodMk continuous_const)
    have h3 : Continuous fun x : ℝ × ℝ => (1 - x.1) • bandVel ι L Γ (q x) (1, 0) + x.1 • X (q x) :=
      ((continuous_const.sub continuous_fst).smul h2).add (continuous_fst.smul (hX.comp hq))
    exact continuous_normal.comp_continuousOn (f := fun x : ℝ × ℝ => (s (ι (Γ (q x))),
      (1 - x.1) • bandVel ι L Γ (q x) (1, 0) + x.1 • X (q x))) (h1.prodMk h3.continuousOn)
  · intro τ hτ t
    obtain ⟨h1, h2⟩ := hK τ hτ t
    set N := n (ι (Γ (q (τ, t))))
    set b := bandVel ι L Γ (q (τ, t)) (1, 0)
    set x := X (q (τ, t))
    have h2' : 0 < triple N b x := h2
    have e1 : triple N ((1 - τ) • b + τ • x) x = (1 - τ) * triple N b x := by simp [triple]; ring
    have e2 : triple N b ((1 - τ) • b + τ • x) = τ * triple N b x := by simp [triple]; ring
    refine normal_ne_zero (v := N) (fun e => ?_) (hsp _ h1).1 (hsp _ h1).2 fun r e => ?_
    · rw [e] at h2'
      simp [triple] at h2'
    · rw [e] at e1 e2
      have e3 : triple N (r • N) x = 0 := by simp [triple]; ring
      have e4 : triple N b (r • N) = 0 := by simp [triple]; ring
      rw [e3] at e1
      rw [e4] at e2
      nlinarith
  · intro τ _ t
    show normal _ _ = normal _ _
    rw [hqp, hΓ.periodic_int, bandVel_periodic hΓ, Int.cast_one, one_mul, hXp]

/-- **The turns along the pushed circles.**  For a small push `r` to the left (`d = 1`) or to the
right (`d = -1`) there is a closed part `K` of the handlebody off the trajectories of the points of
the circles and of `z` such that against every lift of `w` over `K` to spinors the field `V` turns
`-d` times along the pushed circles. -/
theorem eventually_winds_pushed (F : LowerFlow w g) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = F.level) (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q))
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target, 0 < surfaceTriple ι L w (chartAt ℂ p₀) u)
    {a : Fin g → Circle → S} (ha : IsCurveFamily a) (hsm : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hFc : ∀ i, range (fun s => ι (a i s)) = F.circle i) {V : S → ℂ} (hV : IsContinuousField V)
    (hPa : PointsTo a (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V) {z : S}
    (hz : ∀ i, z ∉ range (a i)) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ K ⊆ F.below, IsClosed K ∧
      (∀ i s, ι (Φ (d * r) (a i s)) ∈ K) ∧
      (∀ p ∈ insert z (⋃ i, range (a i)), Disjoint K (trajectory w (ι p))) ∧
      ∀ s : M → ℂ × ℂ, ContinuousOn s K → (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) →
        ∀ i, Winds (fun θ => normal (s (ι (Φ (d * r) (a i (Circle.exp θ)))))
          (surfaceVel ι L (Φ (d * r) (a i (Circle.exp θ)))
            (V (Φ (d * r) (a i (Circle.exp θ)))))) (-d) := by
  have : T2Space S := hemb.t2Space
  have : CompactSpace S := ⟨hemb.isCompact_iff.2 (by
    rw [image_univ, hrange]; exact F.isClosed_level.isCompact)⟩
  have hl : ∀ p, ι p ∈ F.level := fun p => hrange.le (mem_range_self p)
  have hwc : Continuous fun p => L (ι p) (w (ι p)) :=
    (continuous_frame hLc F.field_smooth.continuous).comp hι.continuous
  -- the bands of the surface
  obtain ⟨Γ, hΓ, hΓ0, hΓp, hΓz, hΓd⟩ := Sutured.CountedSpinc.exists_positive_bands ha hsm
    (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (ha.contMDiff k)]
      exact ha.velocity_ne_zero k _) (U := {z}ᶜ) isOpen_compl_singleton
    (fun i x hx e => hz i ((show x = z from e) ▸ hx))
  have hξ : ∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < ((1 : ℤ) : ℝ) * triple (L (ι (Γ i p)) (w (ι (Γ i p))))
      (bandVel ι L (Γ i) p (1, 0)) (bandVel ι L (Γ i) p (0, 1)) := fun i p hp => by
    rw [triple_bandVel hι, Int.cast_one, one_mul]
    exact mul_pos (im_bandDeriv_pos (hΓ i) (hΓp i) hp) (hsign _ _ (mem_chart_target ℂ _))
  -- the bands of the flow
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hmem : ∀ {p : S} {i}, ι p ∈ F.circle i → p ∈ range (a i) := fun {p i} h => by
    obtain ⟨c, hc⟩ := (hFc i).ge h
    exact ⟨c, hemb.injective hc⟩
  obtain ⟨B₀, hB₀z, ε₁, hε₁, hthin⟩ := LowerFlow.Bands.exists_thinBands hι hemb hdι hrange hLc hLi
    hwc (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1) (fun p₀ u hu => by simpa using hsign p₀ u hu) ha
    hFc hΓ (f := fun _ _ => 0) (fun _ => differentiable_const _) (fun _ _ => rfl)
    (fun _ _ => by norm_num) (fun i t => (hΓ0 i t).symm) (fun _ => Or.inl rfl) hξ
    (isCompact_singleton (x := ι z)) fun i => disjoint_singleton_right.2 (mt hmem (hz i))
  obtain ⟨B, hBR, hBo, hBsub, hBε⟩ := B₀.exists_shrink hε₁
  have hturn := hthin B hBR hBo hBε
  -- the field crosses the lines near the circles
  set X : Fin g → ℝ × ℝ → ℝ × ℂ := fun i q => surfaceVel ι L (Γ i q) (V (Γ i q))
  have hX : ∀ i, Continuous (X i) := fun i => continuousOn_univ.1
    (continuousOn_surfaceVel hι hLc (P := Γ i) (hΓ i).contMDiff.continuous.continuousOn
      (U := fun q => V (Γ i q)) fun p₀ =>
        (hV _ (IsManifold.chart_mem_maximalAtlas p₀)).comp
          (hΓ i).contMDiff.continuous.continuousOn fun q hq => hq.2)
  have hvel : ∀ i t, 0 < (conj (bandDeriv (Γ i) (t, 0) (1, 0)) * V (Γ i (t, 0))).im := fun i t => by
    have h := hPa i (Circle.exp t)
    have e : velocity (a i) (Circle.exp t) = bandDeriv (Γ i) (t, 0) (1, 0) :=
      Surgery.TriangleFrame.velocity_eq_bandDeriv (ha.contMDiff i) (q := fun t => (t, (0 : ℝ)))
        ((hΓ i).contMDiff.mdifferentiableAt (by simp))
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℝ))) fun t => (hΓ0 i t).symm
    rwa [one_mul, e, ← hΓ0] at h
  have hXp : ∀ i t y, X i (t + 2 * π, y) = X i (t, y) := fun i t y => by
    simp only [X, (hΓ i).periodic]
  set N : Fin g → ℝ × ℝ → ℝ := fun i q =>
    triple (L (ι (Γ i q)) (w (ι (Γ i q)))) (bandVel ι L (Γ i) q (1, 0)) (X i q)
  have hN : ∀ i, Continuous (N i) := fun i => by
    have h1 : Continuous fun q => L (ι (Γ i q)) (w (ι (Γ i q))) :=
      hwc.comp (hΓ i).contMDiff.continuous
    have h2 : Continuous fun q => bandVel ι L (Γ i) q (1, 0) :=
      (continuous_bandVel hι hLc (hΓ i)).comp (continuous_id.prodMk continuous_const)
    have ht : Continuous fun q : (ℝ × ℂ) × (ℝ × ℂ) × (ℝ × ℂ) => triple q.1 q.2.1 q.2.2 := by
      unfold triple
      fun_prop
    exact ht.comp (h1.prodMk (h2.prodMk (hX i)))
  have hN0 : ∀ i t, 0 < N i (t, 0) := fun i t => by
    obtain ⟨v, hv, -⟩ := exists_bandDeriv_eq (hΓ i) (hΓp i) (p := (t, 0)) (by simp) (hvel i t)
    have e : X i (t, 0) = bandVel ι L (Γ i) (t, 0) v := by
      simp only [X, surfaceVel, bandVel, hv]
    simp only [N]
    rw [e, triple_bandVel hι, ← hv]
    exact mul_pos (hvel i t) (hsign _ _ (mem_chart_target ℂ _))
  obtain ⟨ε₂, hε₂, hε₂', hNp⟩ : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ 1 / 4 ∧
      ∀ i t y, |y| ≤ ε₂ → 0 < N i (t, y) := by
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ i, ∀ t ∈ Icc 0 (2 * π), 0 < N i (t, y) :=
      eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun y t => 0 < N i (t, y)) fun t _ =>
          ((hN i).comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually_const_lt
            (hN0 i t)
    obtain ⟨e, he, hh⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (e / 2) (1 / 4), lt_min (half_pos he) (by norm_num), min_le_right _ _,
      fun i t y hy => ?_⟩
    have hmod := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    have h := hh (y := y) (by
      rw [Real.dist_eq, sub_zero]
      linarith [hy.trans (min_le_left _ _)]) i (toIcoMod Real.two_pi_pos 0 t)
      ⟨hmod.1, by linarith [hmod.2]⟩
    rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t, zsmul_eq_mul]
    have e := (hΓ i).periodic_int (toIcoDiv Real.two_pi_pos 0 t) (toIcoMod Real.two_pi_pos 0 t) y
    exact h.trans_eq (congr (congr (congrArg triple (congrArg (fun p => L (ι p) (w (ι p))) e))
      (bandVel_periodic (hΓ i) (p := (_, y)) _ _))
      (congrArg (fun p => surfaceVel ι L p (V p)) e)).symm
  -- the pushed circles
  have hdr : Tendsto (fun r : ℝ => (d : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => (d : ℝ) * r) (𝓝 0) (𝓝 ((d : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd2 : (d : ℝ) * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  filter_upwards [hdr.eventually (eventually_all.2 fun i => eventually_push_band (hΓ i) hΦ (o := 1)
    (fun t => by simpa using exists_bandDeriv_eq (hΓ i) (hΓp i) (p := (t, 0)) (by simp) (hvel i t))
    hε₂), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  choose T D hT hD hTp hDp hTD using fun i => hr i (by
    rcases hd with rfl | rfl <;> simp [hr0.ne'])
  have hDpos : ∀ i t, 0 < d * D i t := fun i t => by
    have h := (hTD i t).2.1
    rw [mul_one, mul_assoc, mul_left_comm] at h
    exact pos_of_mul_pos_right h hr0.le
  -- the height of the lines
  obtain ⟨h, ⟨hh, hhD⟩, hh0⟩ : ∃ h : ℝ, ((∀ i, B.TurnsAsSides i ι (Γ i) (fun _ => 0) 1 h) ∧
      ∀ i t, h ≤ d * D i t) ∧ 0 < h := by
    refine ((hturn.and (eventually_all.2 fun i => ?_)).and self_mem_nhdsWithin).exists
    obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
      ⟨0, left_mem_Icc.2 Real.two_pi_pos.le⟩ (continuous_const.mul (hD i)).continuousOn
    filter_upwards [Ioo_mem_nhdsGT (hDpos i t₀)] with h hh t
    obtain ⟨t', ht', e⟩ := (hDp i).exists_mem_Ico₀ Real.two_pi_pos t
    rw [e]
    exact hh.2.le.trans (ht₀ (Ico_subset_Icc_self ht'))
  -- the set
  set A : Set ℝ := {y | h ≤ |y| ∧ |y| ≤ 1 / 4}
  have hA : IsCompact A := by
    refine (isCompact_Icc (a := (-(1 / 4) : ℝ)) (b := 1 / 4)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs
        continuous_const)) fun y hy => abs_le.1 hy.2
  set K : Set M := (⋃ i, B.caps i) ∪ ⋃ i, (fun q => ι (Γ i q)) '' (Icc 0 (2 * π) ×ˢ A) with hK
  have hstrip : ∀ i t, ∀ y ∈ A, ι (Γ i (t, y)) ∈ K := fun i t y hy => by
    obtain ⟨t', ht', e⟩ := (show Periodic (fun u => Γ i (u, y)) (2 * π) from
      fun u => (hΓ i).periodic u y).exists_mem_Ico₀ Real.two_pi_pos t
    exact Or.inr (mem_iUnion.2 ⟨i, (t', y), ⟨Ico_subset_Icc_self ht', hy⟩, congrArg ι e.symm⟩)
  have hDA : ∀ i t, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) * (d * h) + τ * D i t ∈ A ∧
      |(1 - τ) * (d * h) + τ * D i t| ≤ ε₂ := fun i t τ hτ => by
    have e : d * ((1 - τ) * (d * h) + τ * D i t) = (1 - τ) * h + τ * (d * D i t) := by
      linear_combination (1 - τ) * h * hd2
    have e' : |(1 - τ) * (d * h) + τ * D i t| = (1 - τ) * h + τ * (d * D i t) := by
      rw [← e, ← abs_of_pos (show 0 < d * ((1 - τ) * (d * h) + τ * D i t) by
        rw [e]; nlinarith [hτ.1, hτ.2, hhD i t]), abs_mul,
        show |(d : ℝ)| = 1 by rcases hd with rfl | rfl <;> norm_num, one_mul]
    have h1 : d * D i t ≤ ε₂ := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, show |(d : ℝ)| = 1 by rcases hd with rfl | rfl <;> norm_num, one_mul]
      exact (hTD i t).1.le
    have h2 := hhD i t
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [e'] <;> nlinarith [hτ.1, hτ.2]
  refine ⟨K, ?_, ?_, fun i s => ?_, fun p hp => ?_, fun s hs hsp i => ?_⟩
  · refine union_subset (iUnion_subset fun i q hq => ((B.caps_spec i (hC i) (hne i)).2 q hq).1)
      (iUnion_subset fun i => image_subset_iff.2 fun q _ => F.mem_below_of_level (hl _))
  · exact ((isCompact_iUnion fun i => (B.caps_spec i (hC i) (hne i)).1).union (isCompact_iUnion
      fun i => (isCompact_Icc.prod hA).image
        (hι.continuous.comp (hΓ i).contMDiff.continuous))).isClosed
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [← hΓ0, (hTD i t).2.2]
    exact hstrip i _ _ (by simpa using (hDA i t 1 (right_mem_Icc.2 zero_le_one)).1)
  · refine disjoint_left.2 fun q hq ⟨γ, hγ, h0, hqc⟩ => disjoint_left.1
      (F.disjoint_trajectory hγ (h0 ▸ hl p) fun q' hq' => ?_) hq hqc
    rw [h0]
    rcases hq' with hq' | hq'
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
      obtain ⟨-, hw0, hexit⟩ := (B.caps_spec j (hC j) (hne j)).2 q' hj
      refine ⟨hw0, fun hcr e => ?_⟩
      obtain ⟨hb, hnc⟩ := hexit hcr
      rw [e] at hb hnc
      rcases hp with rfl | hp
      · exact disjoint_left.1 (hB₀z j) rfl (hBsub j hb)
      · obtain ⟨i, c, rfl⟩ := mem_iUnion.1 hp
        have hci : ι (a i c) ∈ F.circle i := (hFc i).le ⟨c, rfl⟩
        by_cases hij : i = j
        · exact hnc (hij ▸ hci)
        · exact disjoint_left.1 (B.disjoint hij) (B.circle_subset_band hC hne i hci) hb
    · obtain ⟨j, ⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 hq'
      refine ⟨F.ne_zero_of_level (hl _), fun _ e => ?_⟩
      rw [F.exit_level (hl _)] at e
      have hy1 : |y| < 1 := hy.2.trans_lt (by norm_num)
      obtain rfl := hemb.injective e
      rcases hp with hp | hp
      · exact hΓz j (t, y) hy1 hp
      · obtain ⟨i, c, hc⟩ := mem_iUnion.1 hp
        obtain ⟨t', rfl⟩ := Circle.exp_surjective c
        rw [← hΓ0] at hc
        obtain rfl := hΓd i j _ (t, y) (by simp) hy1 hc
        have h2 := ((hΓ i).injective _ (t, y) (by simp) hy1 hc).1
        have h3 := hy.1
        rw [← h2, abs_zero] at h3
        exact hh0.not_ge h3
  · have hside := FloerTheory.NegativeDefinite.hasSideTurns_of_eqOn B hLc hLi (hh i) hs hsp
      (fun q hq => ⟨Or.inl (mem_iUnion.2 ⟨i, hq⟩), rfl⟩) fun t l e σ _ he hσ => ⟨?_, rfl⟩
    · have key := (winds_line_iff hι hLc (hΓ i) (n := fun q => L q (w q)) hs hsp (hT i) (hD i)
        (hTp i) (hDp i) (hX i) (hXp i) fun τ hτ t => ⟨hstrip i _ _ (hDA i t τ hτ).1,
          hNp i _ _ (hDA i t τ hτ).2⟩).1 (hside d hd)
      rw [mul_one] at key
      have e : ∀ t, Φ (d * r) (a i (Circle.exp t)) = Γ i (T i t, D i t) := fun t => by
        rw [← hΓ0]
        exact (hTD i t).2.2
      simpa only [e] using key
    · rw [mul_zero, zero_add]
      refine hstrip i _ _ ?_
      have e1 : |(σ : ℝ) * e| = e := by
        rw [abs_mul, abs_of_nonneg (hh0.le.trans he.1)]
        rcases hσ with rfl | rfl <;> norm_num
      exact ⟨he.1.trans_eq e1.symm, e1.trans_le he.2⟩

end FloerAnalysis.TriangleSpinClass

end
