/-
Collar coordinates and a thin tube for the band of a surface.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Knot.CollarCoordinates
import Canon.Lemmas.Knot.HalfSolvable.Slice.BandCoords
import Canon.Lemmas.Knot.SeifertEdgeAnnulus
import Canon.Lemmas.Knot.Signature.NormalPush
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Skein.BandPatching

/-!
# Collar coordinates and a thin tube for the band

A collar of the boundary knot of a surface extends to a smooth map of the plane, periodic in the
parameter of the knot.  With the normal field it gives a tube of the knot in which the surface is
the half-line `y = 0 ≤ x` of every disc; a small radius then gives coordinates of a band
(`Knot.SliceBand.exists_coords`).
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.SliceBand

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A smooth map of a closed half-open strip with period `2π` extends from a narrower closed strip
to a smooth map of the plane with the same period. -/
theorem exists_periodic_extension {ε : ℝ} (hε : 0 < ε) {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiffOn ℝ ∞ c (Ico 0 ε ×ˢ univ))
    (hper : ∀ s t, c (s, t + 2 * Real.pi) = c (s, t)) :
    ∃ C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ C ∧
        (∀ x t, C (x, t + 2 * Real.pi) = C (x, t)) ∧
      ∀ x t, 0 ≤ x → x ≤ ε / 2 → C (x, t) = c (x, t) := by
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_strip
    (f := fun q : ℝ × ℝ => c (ε / 4 * (q.2 + 1), 2 * Real.pi * q.1)) (by
      refine hc.comp (by fun_prop) fun q hq => ⟨⟨?_, ?_⟩, mem_univ _⟩
      · nlinarith [hq.2.1]
      · nlinarith [hq.2.2])
  obtain ⟨G, hG, hGp, hGg⟩ := Skein.exists_contDiff_periodic_eqOn_strip hg fun s t ht => by
    rw [hgf _ t ht, hgf _ t ht, show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring,
      hper]
  refine ⟨fun q => G (q.2 / (2 * Real.pi), 4 * q.1 / ε - 1), hG.comp (by fun_prop),
    fun x t => ?_, fun x t h0 h1 => ?_⟩
  · show G _ = G _
    rw [add_div, div_self hπ, hGp]
  · have ht : |4 * x / ε - 1| ≤ 1 := by
      rw [abs_le]
      constructor
      · have : 0 ≤ 4 * x / ε := by positivity
        linarith
      · have : 4 * x / ε ≤ 2 := by
          rw [div_le_iff₀ hε]
          linarith
        linarith
    show G _ = _
    rw [hGg _ _ ht, hgf _ _ ht]
    congr 2
    · field_simp
      ring
    · field_simp

/-- The derivative of the disc map at the knot is invertible. -/
theorem exists_equiv_fderiv_disc (hF : IsSeifertMatrix.IsOrientedSurface k F ν)
    {C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C) (hcore : ∀ t, C (0, t) = k 0 t)
        {a : ℝ} (ha : 0 < a)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hmem : ∀ x t, 0 ≤ x → x ≤ a → C (x, t) ∈ F ∧ h (C (x, t)) = x) (t : ℝ) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)), (e : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) =
      fderiv ℝ (fun p : ℝ × ℂ => push ν (C (p.2.re, p.1), p.2.im)) (t, 0) := by
  have hν : ContDiff ℝ ∞ ν := hF.2.2.2.1
  set Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => push ν (C (p.2.re, p.1), p.2.im) with hΦd
  have hC' : ContDiff ℝ ∞ fun p : ℝ × ℂ => C (p.2.re, p.1) :=
    hC.comp ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk contDiff_fst)
  have hΦ : ContDiff ℝ ∞ Φ :=
    hC'.add ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hν.comp hC'))
  set L := fderiv ℝ Φ (t, 0) with hL
  have hLd : HasFDerivAt Φ L (t, 0) := (hΦ.differentiable (by simp) _).hasFDerivAt
  have hk : ∀ t, k 0 t ∈ F := hF.apply_mem 0
  have hkd : HasDerivAt (k 0) (L (1, 0)) t := by
    have h1 := hLd.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℂ))) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [hΦd, push, hcore])
  have hxd : HasDerivAt (fun x => C (x, t)) (L (0, 1)) 0 := by
    have h2 := (hasDerivAt_const (0 : ℝ) t).prodMk (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at h2
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (t, (x : ℂ))) (0 : ℝ)
      (by simpa using hLd) h2
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [hΦd, push])
  have hyd : L (0, Complex.I) = ν (k 0 t) := by
    have h1 : HasDerivAt (fun y : ℝ => (t, (y : ℂ) * Complex.I)) ((0 : ℝ), Complex.I) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) t).prodMk
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I)
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (t, (y : ℂ) * Complex.I)) (0 : ℝ)
      (by simpa using hLd) h1
    have h3 : HasDerivAt (fun y : ℝ => k 0 t + y • ν (k 0 t)) (ν (k 0 t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν (k 0 t))).const_add (k 0 t)
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [hΦd, push, hcore])).unique h3
  have hnt : inner ℝ (ν (k 0 t)) (L (1, 0)) = 0 := by
    rw [← hkd.deriv]
    exact hF.inner_deriv_eq_zero 0 t
  have hnx : inner ℝ (ν (k 0 t)) (L (0, 1)) = 0 := by
    have hγ : HasDerivWithinAt (fun s => C (min s a, t)) (L (0, 1)) (Ici 0) 0 := by
      refine hxd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [ha.le])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with s hs
      rw [min_eq_left (le_of_lt hs)]
    have h1 := (hF.2.2.2.2.2 (fun s => C (min s a, t)) _
      (fun s hs => (hmem _ t (le_min hs ha.le) (min_le_right _ _)).1) hγ).1
    simpa [ha.le, hcore] using h1
  have hdh : DifferentiableAt ℝ h (k 0 t) := hh.differentiable (by simp) _
  have hht : fderiv ℝ h (k 0 t) (L (1, 0)) = 0 := by
    refine (hdh.hasFDerivAt.comp_hasDerivAt t hkd).unique ?_
    have : h ∘ k 0 = fun _ => (0 : ℝ) := funext fun s => by
      show h (k 0 s) = 0
      rw [← hcore s]
      exact (hmem 0 s le_rfl ha.le).2
    rw [this]
    exact hasDerivAt_const _ _
  have hhx : fderiv ℝ h (k 0 t) (L (0, 1)) = 1 := by
    have h1 : HasDerivWithinAt (h ∘ fun x => C (x, t)) (fderiv ℝ h (k 0 t) (L (0, 1)))
        (Icc 0 a) 0 := by
      refine HasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) ?_ hxd.hasDerivWithinAt
      rw [hcore]
      exact hdh.hasFDerivAt
    exact UniqueDiffWithinAt.eq_deriv (s := Icc 0 a)
      (uniqueDiffOn_Icc ha 0 (left_mem_Icc.2 ha.le)) h1
      ((hasDerivWithinAt_id 0 _).congr (fun x hx => (hmem x t hx.1 hx.2).2)
        (hmem 0 t le_rfl ha.le).2)
  have hne : L (1, 0) ≠ 0 := by
    rw [← hkd.deriv]
    exact k.deriv_ne_zero 0 t
  have hνne : ‖ν (k 0 t)‖ = 1 := hF.2.2.2.2.1 _ (hk t)
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hdec : v = v.1 • ((1 : ℝ), (0 : ℂ)) + v.2.re • ((0 : ℝ), (1 : ℂ)) +
        v.2.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp) ?_
      simp [Complex.re_add_im]
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, hyd] at hv
    have h3 : v.2.im = 0 := by
      simpa [inner_add_right, inner_smul_right, hnt, hnx, real_inner_self_eq_norm_sq, hνne] using
        congrArg (inner ℝ (ν (k 0 t))) hv
    rw [h3, zero_smul, add_zero] at hv
    have h2 : v.2.re = 0 := by
      simpa [map_add, map_smul, hht, hhx] using congrArg (fderiv ℝ h (k 0 t)) hv
    rw [h2, zero_smul, add_zero, smul_eq_zero] at hv
    exact Prod.ext (hv.resolve_right hne) (Complex.ext h2 h3)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact ⟨(LinearMap.linearEquivOfInjective (L : ℝ × ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) hinj
    hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

/-- The standard diffeomorphism of the plane onto a disc. -/
theorem univBall_apply_eq {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) ε w = ((ε / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hε]
  show (OpenPartialHomeomorph.unitBallBall (0 : ℂ) ε hε)
    (OpenPartialHomeomorph.univUnitBall w) = _
  simp [OpenPartialHomeomorph.univUnitBall_apply, div_eq_mul_inv, mul_assoc]

/-- **Coordinates of a band.**  A surface has band coordinates with a tube in their discs, thinner
than any given bound, which avoid a given compact set off the knot. -/
theorem exists_coords (hF : IsSeifertMatrix.IsOrientedSurface k F ν) (hFc : IsCompact F)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q) (hQk : Disjoint Q k.carrier) {δ₀ : ℝ}
        (hδ₀ : 0 < δ₀) :
    ∃ (D : Coords k F ν) (T : Tube k), D.radius ≤ δ₀ ∧
      (∀ (t : ℝ) (w : ℂ), ∃ z : ℂ,
        z = ((√2 * D.radius / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w ∧
          T 0 (t, w) = push ν (D.collar (z.re, t), z.im)) ∧
      (∀ q ∈ Q, q ∈ F → q ∈ D.dom → D.width ≤ D.height q) ∧
      ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ D.radius → push ν (D.collar (z.re, t), z.im) ∉ Q := by
  classical
  have hν : ContDiff ℝ ∞ ν := hF.2.2.2.1
  obtain ⟨εc, c, h, U, hεc, hUo, hcs, hcper, hc0, hcmem, hcinj, hh, hcloc⟩ :=
    exists_collarCoordinates hF.2.2.1
  obtain ⟨C, hC, hCper, hCc⟩ := exists_periodic_extension hεc hcs hcper
  have ha : (0 : ℝ) < εc / 2 := by linarith
  have hcore : ∀ t, C (0, t) = k 0 t := fun t => (hCc 0 t le_rfl ha.le).trans (hc0 t)
  have hmem : ∀ x t, 0 ≤ x → x ≤ εc / 2 → C (x, t) ∈ F ∩ U ∧ h (C (x, t)) = x := fun x t h0 h1 =>
    hCc x t h0 h1 ▸ hcmem x t h0 (by linarith)
  have hangle : ∀ p ∈ F ∩ U, h p ≤ εc / 2 → ∃ V ∈ 𝓝 p, ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContinuousOn θ V ∧
      ∀ y ∈ F ∩ V, h y ≤ εc / 2 → C (h y, θ y) = y := by
    intro p hp _
    obtain ⟨-, -, V, hV, θ, hθ, hθe⟩ := hcloc p hp
    refine ⟨V ∩ U, inter_mem hV (hUo.mem_nhds hp.2), θ, hθ.continuousOn.mono inter_subset_left,
      fun y hy hyh => ?_⟩
    rw [hCc _ _ (hcloc y ⟨hy.1, hy.2.2⟩).1 hyh]
    exact hθe y ⟨hy.1, hy.2.1⟩
  -- the disc map and a first tube
  set Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => push ν (C (p.2.re, p.1), p.2.im) with hΦd
  have hC' : ContDiff ℝ ∞ fun p : ℝ × ℂ => C (p.2.re, p.1) :=
    hC.comp ((Complex.reCLM.contDiff.comp contDiff_snd).prodMk contDiff_fst)
  have hΦ : ContDiff ℝ ∞ Φ :=
    hC'.add ((Complex.imCLM.contDiff.comp contDiff_snd).smul (hν.comp hC'))
  have hΦper : ∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z) := fun t z => by
    simp only [hΦd, hCper]
  have hΦcore : ∀ t, Φ (t, 0) = k 0 t := fun t => by simp [hΦd, push, hcore]
  have hΦinv := exists_equiv_fderiv_disc hF hC hcore ha hh
    fun x t h0 h1 => ⟨(hmem x t h0 h1).1.1, (hmem x t h0 h1).2⟩
  have hker : ∀ i : Fin 1, ∀ t, Φ (t, 0) = k i t := fun i t => by
    rw [Subsingleton.elim i 0]; exact hΦcore t
  obtain ⟨ε₀, hε₀, -, T₀, hT₀⟩ := Tube.exists_eq_comp_univBall k (fun _ => Φ) (fun _ => hΦ)
    (fun _ => hΦper) hker (fun _ => hΦinv) one_pos
  have hsurj : ∀ z : ℂ, ‖z‖ < ε₀ → ∃ w, OpenPartialHomeomorph.univBall (0 : ℂ) ε₀ w = z :=
    fun z hz => ⟨_, (OpenPartialHomeomorph.univBall (0 : ℂ) ε₀).right_inv
      (by rw [OpenPartialHomeomorph.univBall_target _ hε₀]; simpa using hz)⟩
  have hΦinj : ∀ s t (z z' : ℂ), ‖z‖ < ε₀ → ‖z'‖ < ε₀ → Φ (s, z) = Φ (t, z') → z = z' := by
    intro s t z z' hz hz' he
    obtain ⟨w, rfl⟩ := hsurj z hz
    obtain ⟨w', rfl⟩ := hsurj z' hz'
    have : T₀ 0 (s, w) = T₀ 0 (t, w') := by rw [hT₀, hT₀]; exact he
    rw [(T₀.injective this).2.1]
  have hΦopen : ∀ (t : ℝ) (z : ℂ), ‖z‖ < ε₀ → 𝓝 (Φ (t, z)) ≤ map Φ (𝓝 (t, z)) := by
    intro t z hz
    obtain ⟨w, rfl⟩ := hsurj z hz
    have hψ : Continuous fun p : ℝ × ℂ => (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε₀ p.2) :=
      continuous_fst.prodMk ((OpenPartialHomeomorph.continuous_univBall _ _).comp continuous_snd)
    have he : T₀ 0 = Φ ∘ fun p : ℝ × ℂ => (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε₀ p.2) :=
      funext fun p => hT₀ 0 p
    calc 𝓝 (Φ (t, OpenPartialHomeomorph.univBall (0 : ℂ) ε₀ w)) = 𝓝 (T₀ 0 (t, w)) := by rw [hT₀]
      _ ≤ map (T₀ 0) (𝓝 (t, w)) := (T₀.isOpenMap 0).nhds_le (t, w)
      _ ≤ _ := by
        rw [he, ← map_map]
        exact map_mono (hψ.tendsto (t, w))
  -- the thresholds
  have hkQ : ∀ t, Φ (t, 0) ∈ Qᶜ := fun t hQt =>
    hQk.le_bot ⟨hQt, mem_iUnion.2 ⟨0, t, (hΦcore t).symm⟩⟩
  obtain ⟨rQ, hrQ, hrQ'⟩ := ThinTube.exists_pos_forall_mem hΦ.continuous hΦper
    hQ.isClosed.isOpen_compl hkQ
  obtain ⟨η, hη, hpush⟩ := exists_pos_injOn_normalPush hFc hF.2.1 hF.2.2.1 hν hF.2.2.2.2.1
    fun γ w hγ hw => (hF.2.2.2.2.2 γ w hγ hw).1
  obtain ⟨b, hb, hb1, hb2, hb3⟩ : ∃ b > 0, 3 * b ≤ εc / 2 ∧ 3 * b < ε₀ ∧ 3 * b < rQ :=
    ⟨min (εc / 6) (min (ε₀ / 4) (rQ / 4)), by positivity,
      by linarith [min_le_left (εc / 6) (min (ε₀ / 4) (rQ / 4))],
      by linarith [min_le_right (εc / 6) (min (ε₀ / 4) (rQ / 4)), min_le_left (ε₀ / 4) (rQ / 4)],
      by linarith [min_le_right (εc / 6) (min (ε₀ / 4) (rQ / 4)), min_le_right (ε₀ / 4) (rQ / 4)]⟩
  set K : Set (EuclideanSpace ℝ (Fin 3)) := F ∩ (U ∩ h ⁻¹' Iio (2 * b))ᶜ with hK
  have hKc : IsCompact K :=
    hFc.inter_right (hUo.inter (isOpen_Iio.preimage hh.continuous)).isClosed_compl
  have hkU : ∀ p ∈ k.carrier, p ∈ U ∧ h p = 0 := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    rw [Subsingleton.elim i 0, ← hcore]
    exact ⟨(hmem 0 t le_rfl ha.le).1.2, (hmem 0 t le_rfl ha.le).2⟩
  have hKk : Disjoint K k.carrier := disjoint_left.2 fun p hp hpk =>
    hp.2 ⟨(hkU p hpk).1, by show h p < 2 * b; rw [(hkU p hpk).2]; linarith⟩
  obtain ⟨W, O, hW, hO, hKW, hkO, hWO⟩ :=
    SeparatedNhds.of_isCompact_isCompact hKc k.isCompact_carrier hKk
  obtain ⟨r₁, hr₁, hr₁'⟩ := ThinTube.exists_pos_forall_mem hΦ.continuous hΦper hO
    fun t => hkO (mem_iUnion.2 ⟨0, t, (hΦcore t).symm⟩)
  have hpc : Continuous (push ν) :=
    continuous_fst.add (continuous_snd.smul (hν.continuous.comp continuous_fst))
  obtain ⟨r₂, hr₂, hr₂'⟩ : ∃ r₂ > 0, ∀ y : ℝ, |y| < r₂ → ∀ q ∈ K, push ν (q, y) ∈ W := by
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ q ∈ K, push ν (q, y) ∈ W :=
      hKc.eventually_forall_of_forall_eventually fun q hq =>
        ((hpc.comp continuous_swap).continuousAt (x := ((0 : ℝ), q))).eventually
          (hW.mem_nhds (by simpa [push] using hKW hq))
    obtain ⟨r₂, hr₂, h'⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r₂, hr₂, fun y hy => h' (by simpa [Real.dist_eq] using hy)⟩
  -- the radius of the boxes away from the knot
  have hbox : ∀ q : ↥(F \ k.carrier), ∃ r > 0, IsNormalPushBox F k.carrier ν q r := fun q =>
    exists_isNormalPushBox k.isCompact_carrier.isClosed hν
      (fun γ w hγ hw => (hF.2.2.2.2.2 γ w hγ hw).1) q (hF.2.1 q q.2) fun h0 => by
        simpa [h0] using hF.2.2.2.2.1 q q.2.1
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ q : ↥(F \ k.carrier), (q : EuclideanSpace ℝ (Fin 3)) ∈ K →
      ρ ≤ normalPushRadius F k.carrier ν q := by
    set K' : Set ↥(F \ k.carrier) := Subtype.val ⁻¹' K
    have hK' : IsCompact K' := by
      have hsub : K ⊆ F \ k.carrier := fun p hp => ⟨hp.1, fun hpk => hKk.le_bot ⟨hp, hpk⟩⟩
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_self_of_subset_right hsub]
      exact hKc
    obtain ⟨ρ, hρ, h'⟩ := hK'.exists_forall_le' (continuous_normalPushRadius hbox).continuousOn
      (a := 0) fun q _ => normalPushRadius_pos (hbox q)
    exact ⟨ρ, hρ, fun q hq => h' q hq⟩
  -- the thin tube
  set δ := min (min δ₀ η) (min (min r₁ r₂) (min ρ b)) with hδd
  have hδ : 0 < δ := by rw [hδd]; positivity
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Tube.exists_eq_comp_univBall k (fun _ => Φ) (fun _ => hΦ)
    (fun _ => hΦper) hker (fun _ => hΦinv) hδ
  have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  set r := ε / √2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrδ : r < δ := lt_of_lt_of_le (by rw [hr]; exact div_lt_self hε h2) hεδ
  have hrε : √2 * r = ε := mul_div_cancel₀ _ (by positivity)
  have hrb : r < b :=
    hrδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrη : r < η := hrδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r < r₁ :=
    hrδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr2 : r < r₂ :=
    hrδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hrρ : r < ρ :=
    hrδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcol : ∀ q ∈ F, q ∈ U → h q < 2 * b → ∃ t, C (h q, t) = q := by
    intro q hq hqU hqh
    obtain ⟨V, hV, θ, -, hθ⟩ := hangle q ⟨hq, hqU⟩ (by linarith)
    exact ⟨θ q, hθ q ⟨hq, mem_of_mem_nhds hV⟩ (by linarith)⟩
  have hcol' : ∀ q ∈ F, q ∈ U → h q < 2 * b → ∀ y : ℝ, |y| ≤ r → ‖(⟨h q, y⟩ : ℂ)‖ < ε₀ := by
    intro q hq hqU hqh y hy
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [abs_of_nonneg (hcloc q ⟨hq, hqU⟩).1]
    linarith
  let D : Coords k F ν :=
    { collar := C
      height := h
      dom := U
      width := b
      radius := r
      radius_pos := hr0
      radius_lt := hrb
      isCompact_surface := hFc
      continuous_normal := hν.continuous
      continuous_collar := hC.continuous
      periodic := hCper
      collar_zero := hcore
      isOpen_dom := hUo
      continuous_height := hh.continuous
      height_nonneg := fun p hp => (hcloc p hp).1
      collar_mem := fun x t h0 h1 => hmem x t h0 (h1.trans hb1)
      injective_level := fun x t t' h0 h1 he => hcinj x t t' h0 (by linarith)
        (by rwa [hCc x t h0 (by linarith), hCc x t' h0 (by linarith)] at he)
      exists_angle := fun p hp hph => by
        obtain ⟨V, hV, θ, hθ, hθe⟩ := hangle p hp (hph.trans hb1)
        exact ⟨V, hV, θ, hθ, fun y hy hyh => hθe y hy (hyh.trans hb1)⟩
      injOn_push := hpush.mono (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) hrη.le))
      nhds_le_map_push := ?_
      sep := ?_ }
  rotate_left
  · intro q hq hqk y hy
    by_cases hc : q ∈ U ∧ h q < 2 * b
    · obtain ⟨t, ht⟩ := hcol q hq hc.1 hc.2
      have h0 : 0 < h q := (hcloc q ⟨hq, hc.1⟩).1.lt_of_ne fun h0 => hqk (by
        rw [← ht, ← h0, hcore]
        exact mem_iUnion.2 ⟨0, t, rfl⟩)
      set z₀ : ℂ := ⟨h q, y⟩ with hz₀
      set γ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p => (C (p.2.re, p.1), p.2.im) with hγ
      have hγt : Tendsto γ (𝓝 (t, z₀)) (𝓝[F ×ˢ univ] (q, y)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hγc : Continuous γ :=
            hC'.continuous.prodMk (Complex.continuous_im.comp continuous_snd)
          have h' := hγc.tendsto (t, z₀)
          simpa [hγ, hz₀, ht] using h'
        · filter_upwards [((Complex.continuous_re.comp continuous_snd).continuousAt
            (x := (t, z₀))).eventually (Ioo_mem_nhds (a := 0) (b := 3 * b) h0
              (by simpa [hz₀] using show h q < 3 * b by linarith [hc.2]))] with p hp
          exact ⟨(hmem _ _ hp.1.le (hp.2.le.trans hb1)).1.1, mem_univ _⟩
      calc 𝓝 (push ν (q, y)) = 𝓝 (Φ (t, z₀)) := by simp [hΦd, hz₀, ht]
        _ ≤ map Φ (𝓝 (t, z₀)) := hΦopen t z₀ (hcol' q hq hc.1 hc.2 y hy.le)
        _ = map (push ν) (map γ (𝓝 (t, z₀))) := by rw [map_map]; rfl
        _ ≤ _ := map_mono hγt
    · set q' : ↥(F \ k.carrier) := ⟨q, hq, hqk⟩ with hq'
      have hyρ : |y| < normalPushRadius F k.carrier ν q' :=
        (hy.trans hrρ).trans_le (hρK q' ⟨hq, fun hh' => hc hh'⟩)
      obtain ⟨r', hr'1, hr'2⟩ := exists_between hyρ
      have hB := isNormalPushBox_of_lt_normalPushRadius (hbox q') hr'2
      set B := normalPushBox F k.carrier q' r' with hBd
      have hBo : IsOpen B := isOpen_normalPushBox q' r'
      have hmemB : (q', y) ∈ B := ⟨by simpa using (abs_nonneg y).trans_lt hr'1, hr'1⟩
      intro S hS
      have hι : Tendsto (fun a : ↥(F \ k.carrier) × ℝ => ((a.1 : EuclideanSpace ℝ (Fin 3)), a.2))
          (𝓝 (q', y))
          (𝓝[F ×ˢ univ] (q, y)) :=
        tendsto_nhdsWithin_iff.2
          ⟨((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto _,
            Eventually.of_forall fun a => ⟨a.1.2.1, mem_univ _⟩⟩
      obtain ⟨V, hVS, hVo, hVm⟩ := _root_.mem_nhds_iff.1 (hι (mem_map.1 hS))
      refine mem_of_superset ((hB.2 (V ∩ B) inter_subset_right (hVo.inter hBo)).mem_nhds
        ⟨(q', y), ⟨hVm, hmemB⟩, rfl⟩) ?_
      rintro - ⟨a, ha', rfl⟩
      exact hVS ha'.1
  · intro q hq y hy t z hz he
    by_cases hc : q ∈ U ∧ h q < 2 * b
    · obtain ⟨s, hs⟩ := hcol q hq hc.1 hc.2
      have he' : Φ (s, ⟨h q, y⟩) = Φ (t, z) := by simpa [hΦd, hs] using he
      have hzz := hΦinj s t _ z (hcol' q hq hc.1 hc.2 y hy) (by linarith) he'
      exact ⟨hc.1, congrArg Complex.re hzz, congrArg Complex.im hzz⟩
    · exact absurd ⟨hr₂' y (hy.trans_lt hr2) q ⟨hq, fun hh' => hc hh'⟩,
        he ▸ hr₁' t z (hz.trans_lt hr1)⟩ (fun hh' => hWO.le_bot hh')
  refine ⟨D, T, (hrδ.le.trans ((min_le_left _ _).trans (min_le_left _ _))), fun t w => ?_,
    fun q hqQ hqF hqd => ?_, fun t z hz => hrQ' t z (by linarith [hz, show D.radius = r from rfl])⟩
  · refine ⟨_, rfl, ?_⟩
    rw [hT, univBall_apply_eq hε, ← hrε]
  · by_contra hlt
    have hlt : h q < b := not_le.1 hlt
    obtain ⟨s, hs⟩ := hcol q hqF hqd (by linarith)
    refine hrQ' s (h q : ℂ) ?_ ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcloc q ⟨hqF, hqd⟩).1]
      linarith
    · simpa [hΦd, push, hs] using hqQ

end Knot.SliceBand
