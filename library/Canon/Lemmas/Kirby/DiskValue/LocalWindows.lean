/-
The disks of a Kirby tangle get windows inside a given open set.
-/
import Canon.Lemmas.Kirby.DiskValue.LevelRings
import Canon.Lemmas.Kirby.DiskValue.Uniqueness
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Windows in a given open set

An isotopy carries a Kirby tangle to a ribbon diagram with windows for its disks.  The isotopy and
the windows may be taken inside any open set that contains the disks, so that the tangle stays as it
is elsewhere.

## Main results

* `Kirby.DiskValue.IsWindow.exists_round`: windows that do not reach the edges.
* `Kirby.CubeTangle.exists_windows`: windows in a given open set.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB TangleB Manifold
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- **A round embedding of the cube** keeps the heights, and it fixes the points near the axis. -/
theorem exists_round_map {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) : ∃ σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ∞ σ ∧ Function.Injective σ ∧
      (∀ u, 0 < det3 (fderiv ℝ σ u (1, 0, 0)) (fderiv ℝ σ u (0, 1, 0)) (fderiv ℝ σ u (0, 0, 1))) ∧
      (∀ u, (σ u).2.2 = u.2.2 ∧ ‖planeCLM (σ u - middle)‖ < 1 / 2) ∧
      ∀ u : ℝ × ℝ × ℝ, ‖planeCLM (u - middle)‖ ≤ r → σ u = u := by
  obtain ⟨ψ, ρ, hψ, hρ, hψb, hρψ, -, hfix, -⟩ := exists_radialSqueeze (E := ℂ) hr.1.le hr.2
  let w (u : ℝ × ℝ × ℝ) : ℂ := planeCLM (u - middle)
  let ext (f : ℂ → ℂ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
    middle + ((f (w u)).re, (f (w u)).im, (u - middle).2.2)
  have hw : ContDiff ℝ ∞ w := planeCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hext : ∀ {f : ℂ → ℂ} {s : Set ℂ}, ContDiffOn ℝ ∞ f s → ContDiffOn ℝ ∞ (ext f) (w ⁻¹' s) :=
    fun {f s} hf => by
      have h1 : ContDiffOn ℝ ∞ (f ∘ w) (w ⁻¹' s) := hf.comp hw.contDiffOn fun u hu => hu
      exact contDiffOn_const.add ((Complex.reCLM.contDiff.comp_contDiffOn h1).prodMk
        ((Complex.imCLM.contDiff.comp_contDiffOn h1).prodMk
          (contDiff_snd.snd.comp (contDiff_id.sub contDiff_const)).contDiffOn))
  have hwe : ∀ (f : ℂ → ℂ) u, w (ext f u) = f (w u) := fun f u => by
    simp only [w, ext, add_sub_cancel_left]
    rfl
  have hσ : ContDiff ℝ ∞ (ext ψ) := by
    have := hext hψ.contDiffOn (s := univ)
    rwa [preimage_univ, contDiffOn_univ] at this
  have hfix' : ∀ (f : ℂ → ℂ) u, f (w u) = w u → ext f u = u := fun f u h => by
    simp only [ext, h]
    exact add_sub_cancel middle u
  have hleft : Function.LeftInverse (ext ρ) (ext ψ) := fun u => by
    have h : ext ρ (ext ψ u) = ext (ρ ∘ ψ) u := by
      simp only [ext, hwe, add_sub_cancel_left, Function.comp_apply]
    rw [h, hfix' _ _ (hρψ _)]
  have hopen : IsOpen (w ⁻¹' ball 0 (1 / 2)) := isOpen_ball.preimage hw.continuous
  have hdet : ∀ u, (fderiv ℝ (ext ψ) u).det ≠ 0 := fun u h => by
    have h1 := ((hext hρ).contDiffAt (hopen.mem_nhds (x := ext ψ u) (by
      rw [mem_preimage, hwe]
      exact mem_ball_zero_iff.2 (hψb _)))).differentiableAt (by simp)
    have h2 := (h1.hasFDerivAt.comp u (hσ.differentiable (by simp) u).hasFDerivAt).unique
      ((hasFDerivAt_id u).congr_of_eventuallyEq (.of_forall hleft))
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2
      (Function.LeftInverse.injective (g := fderiv ℝ (ext ρ) (ext ψ u))
        fun v => DFunLike.congr_fun h2 v))
  have hmid : (fderiv ℝ (ext ψ) middle).det = 1 := by
    have h1 : ext ψ =ᶠ[𝓝 middle] id := by
      filter_upwards [(isOpen_ball.preimage hw.continuous).mem_nhds (x := middle)
        (s := w ⁻¹' ball 0 r) (by simpa [w] using hr.1)] with u hu
      exact hfix' _ _ (hfix _ (mem_ball_zero_iff.1 hu).le)
    rw [h1.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  refine ⟨ext ψ, hσ, hleft.injective, fun u => ?_, fun u => ⟨?_, ?_⟩, fun u hu =>
    hfix' _ _ (hfix _ hu)⟩
  · rw [det3_eq_det]
    by_contra! h
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge
      (ContinuousLinearMap.continuous_det.comp (hσ.continuous_fderiv (by simp))) ⟨u, h⟩
      ⟨middle, zero_le_one.trans_eq hmid.symm⟩
    exact hdet v hv
  · exact add_sub_cancel _ _
  · rw [← show w (ext ψ u) = planeCLM (ext ψ u - middle) from rfl, hwe]
    exact hψb _

theorem sq_norm_planeCLM (u : ℝ × ℝ × ℝ) :
    ‖planeCLM (u - middle)‖ ^ 2 = (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl

/-- Thin boxes about a flat disk, without their edges, lie near the disk. -/
theorem eventually_levelBox_mem {ζ x r : ℝ} (hr : 0 < r) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (h : levelDisk ζ x r ⊆ N) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ‖planeCLM (u - middle)‖ < 1 / 2 → levelBox ζ x r ε u ∈ toCube '' N := by
  have hc : IsCompact (levelDisk ζ x r) :=
    (isCompact_closedBall _ _).image (by unfold discCoords; fun_prop)
  obtain ⟨δ, hδ, hδN⟩ := hc.exists_thickening_subset_open hN h
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε u hu hu'
  refine ⟨(x + 2 * (r + ε) * (u.2.1 - 1 / 2), -(2 * (r + ε) * (u.1 - 1 / 2)),
    ζ + 2 * ε * (u.2.2 - 1 / 2)), hδN (mem_thickening_iff.2 ⟨_, ⟨x + 2 * r *
      ⟨u.2.1 - 1 / 2, -(u.1 - 1 / 2)⟩, ?_, rfl⟩, ?_⟩), ?_⟩
  · have h1 : ‖(⟨u.2.1 - 1 / 2, -(u.1 - 1 / 2)⟩ : ℂ)‖ = ‖planeCLM (u - middle)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_planeCLM, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_of_nonneg hr.le, h1]
    nlinarith
  · have h1 : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → |2 * ε * (t - 1 / 2)| < δ := fun t ht => by
      rw [abs_mul, abs_of_pos (mul_pos two_pos hε.1)]
      have := abs_le.2 (show -(1 / 2) ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ 1 / 2 by
        constructor <;> linarith [ht.1, ht.2])
      nlinarith [hε.1, hε.2]
    simp only [discCoords_apply, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    refine ⟨(congrArg abs ?_).trans_lt (h1 u.2.1 ⟨hu.1.2.1, hu.2.2.1⟩),
      (congrArg abs ?_).trans_lt ((abs_neg _).trans_lt (h1 u.1 ⟨hu.1.1, hu.2.1⟩)),
      (congrArg abs ?_).trans_lt (h1 u.2.2 ⟨hu.1.2.2, hu.2.2.2⟩)⟩ <;> simp <;> ring
  · rw [levelBox_apply, toCube]
    ring_nf

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {T : Figure V}
  {Δ : Set (ℝ × ℝ × ℝ)} {Ω Ω' G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V}

/-- **Windows near the disk.**  Every window contains a window of the same disk that does not reach
the edges. -/
theorem IsWindow.exists_round (h : IsWindow T Δ Ω X) : ∃ σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    IsWindow T Δ (Ω ∘ σ) X ∧
      ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, σ u ∈ Icc 0 1 ∧ ‖planeCLM (σ u - middle)‖ < 1 / 2 := by
  obtain ⟨r, hr, hΔ, hX⟩ := h.disk
  obtain ⟨σ, hσ, hσi, hσd, hσm, hσf⟩ := exists_round_map hr
  have hmem : ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, σ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := hσm u
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2.le)
    have h4 := abs_le.1 ((Complex.abs_im_le_norm _).trans h2.le)
    simp only [planeCLM_apply, middle, Prod.fst_sub, Prod.snd_sub] at h3 h4
    refine ⟨⟨?_, ?_, h1.symm ▸ hu.1.2.2⟩, ?_, ?_, h1.symm ▸ hu.2.2.2⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith
  have hσ' : ∀ u : ℝ × ℝ × ℝ, (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 → σ u = u :=
    fun u hu => hσf u ((sq_le_sq₀ (norm_nonneg _) hr.1.le).1 ((sq_norm_planeCLM u).trans_le hu))
  have hcyl : MeetsIn X.cylinder σ X.cylinder := by
    have h1 : ∀ z ∈ X.cylinder.1, σ =ᶠ[𝓝 z.1] id := by
      rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      have h2 : ‖planeCLM ((a.1.1, a.1.2, t) - middle)‖ < r := by
        rw [← sq_lt_sq₀ (norm_nonneg _) hr.1.le, sq_norm_planeCLM, (h.isCentred a ha).1, sub_self,
          zero_pow two_ne_zero, zero_add]
        exact sq_lt_sq' (abs_lt.1 (hX a ha)).1 (abs_lt.1 (hX a ha)).2
      filter_upwards [(isOpen_lt (planeCLM.continuous.comp (continuous_id.sub
        continuous_const)).norm continuous_const).mem_nhds h2] with u hu using hσf u (le_of_lt hu)
    have h2 : X.cylinder.map σ = X.cylinder :=
      (Figure.map_congr h1 fun w hw => hw.elim).trans X.cylinder.map_id
    rw [MeetsIn, h2]
    refine ⟨Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, z.1, ?_, (h1 z hz).self_of_nhds⟩⟩,
      Set.ext fun w => ⟨fun hw => hw.1, fun hw => hw.elim⟩⟩
    rw [← Boundary.figure_cylinderDiagram] at hz
    exact X.cylinderDiagram.mem_Icc_of_mem_figure.1 z hz
  refine ⟨σ, ⟨h.contDiff.comp hσ, h.injOn.comp hσi.injOn hmem,
    fun u hu => h.mem_openCube _ (hmem u hu), fun u hu => ?_, ?_, h.isCentred,
    h.meetsIn.comp hcyl (h.contDiff.differentiable (by simp)) (hσ.differentiable (by simp)) h.injOn
      (image_subset_iff.2 hmem) ?_, r, hr, ?_, hX⟩, fun u hu => ⟨hmem u hu, (hσm u).2⟩⟩
  · exact det3_comp_pos (hσ.differentiable (by simp) u) (h.contDiff.differentiable (by simp) _)
      (hσd u) (h.det_pos _ (hmem u hu))
  · obtain ⟨a, s, hs, h1⟩ := h.level
    exact ⟨a, s, hs, fun u => by rw [Function.comp_apply, h1, (hσm u).1]⟩
  · rw [← Boundary.figure_cylinderDiagram]
    exact X.cylinderDiagram.mem_Icc_of_mem_figure
  · rw [image_comp, image_congr (f := σ) (g := id) fun u hu => hσ' u hu.1, image_id]
    exact hΔ

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- In the box, a window keeps the orientation, also after a motion. -/
theorem IsWindow.det_fderiv_ofCube_pos {N : Set (ℝ × ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsWindow T Δ Ω X) (hΘ : IsSupportedFamily N Θ) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    0 < (fderiv ℝ (Θ 1 ∘ ofCube ∘ Ω) u).det := by
  have h1 := h.contDiff.differentiable (by simp) u
  have h2 := contDiff_ofCube.differentiable (by simp) (Ω u)
  rw [ContinuousLinearMap.det, ← det3_eq_det]
  refine det3_comp_pos (h2.comp u h1) ((hΘ.contDiff 1).differentiable (by simp) _)
    (det3_comp_pos h1 h2 (h.det_pos u hu) ?_) ?_
  · have h3 := hasFDerivAt_id (𝕜 := ℝ) (Ω u)
    have h4 : HasFDerivAt ofCube _ (Ω u) :=
      h3.snd.fst.prodMk (((h3.fst.const_mul 2).const_sub 1).prodMk h3.snd.snd)
    rw [h4.fderiv]
    simp [det3]
  · rw [det3_eq_det]
    exact hΘ.det_fderiv_pos 1 _

/-- **Windows that are moved.**  A diffeomorphism carries a window to one if it keeps the levels in
the window. -/
theorem IsWindow.moved (h : IsWindow T Δ Ω X) (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGm : MapsTo G openCube openCube)
    (hGd : ∀ p, 0 < det3 (fderiv ℝ G p (1, 0, 0)) (fderiv ℝ G p (0, 1, 0)) (fderiv ℝ G p (0, 0, 1)))
    (e : ∀ᶠ u in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), G (Ω u) = Ω' u) (hΩ' : ContDiff ℝ ∞ Ω')
    (hl : ∃ l r : ℝ, 0 < r ∧ ∀ u, (Ω' u).2.2 = l + r * u.2.2) :
    IsWindow (T.map G) (G '' Δ) Ω' X := by
  have e' := eventually_nhdsSet_iff_forall.1 e
  have he : EqOn (G ∘ Ω) Ω' (Icc 0 1) := fun u hu => (e' u hu).self_of_nhds
  refine ⟨hΩ', (hGi.comp_injOn h.injOn).congr he, fun u hu => he hu ▸ hGm (h.mem_openCube u hu),
    fun u hu => ?_, hl, h.isCentred, ?_, ?_⟩
  · rw [← EventuallyEq.fderiv_eq (f₁ := G ∘ Ω) (f := Ω') (e' u hu)]
    exact det3_comp_pos (h.contDiff.differentiable (by simp) u) (hG.differentiable (by simp) _)
      (h.det_pos u hu) (hGd _)
  · rw [← Boundary.figure_cylinderDiagram]
    refine MeetsIn.congr ?_ e
    rw [Boundary.figure_cylinderDiagram]
    exact h.meetsIn.map (h.contDiff.differentiable (by simp)) (hG.differentiable (by simp)) hGi
  · obtain ⟨r, hr, hΔ, hX⟩ := h.disk
    refine ⟨r, hr, ?_, hX⟩
    rw [hΔ, ← image_comp]
    exact image_congr fun u hu => he (openCube_subset_Icc (mem_openCube_of_disk hr hu.1 hu.2))

end Kirby.DiskValue

namespace Kirby

open DiskValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Windows near the disks** of a tangle in level position. -/
theorem IsInLevels.exists_windows {ι : Type} [Finite ι] {a c : ℕ} {T : FramedTangleB a c}
    {H x r : ι → ℝ} (h : IsInLevels T H x r) (S : V) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hLN : ∀ k, levelDisk (H k) (x k) (r k) ⊆ N) :
    ∃ (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : ι → Boundary V),
      (∀ k, IsWindow ((ribbons T S).map toCube) (toCube '' levelDisk (H k) (x k) (r k)) (Ω k)
        (Z k) ∧ MapsTo (Ω k) (Icc 0 1) (toCube '' N)) ∧
          Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1) := by
  obtain ⟨ε, ⟨hw, hd⟩, hε⟩ := ((h.eventually_windows S).and (eventually_all.2 fun k =>
    eventually_levelBox_mem (h.radius_mem k).1.1 hN (hLN k))).exists
  choose Z hZ using hw
  choose σ hσ hσm using fun k => (hZ k).exists_round
  refine ⟨_, Z, fun k => ⟨hσ k, fun u hu => hε k _ (hσm k u hu).1 (hσm k u hu).2⟩,
    hd.mono fun k l hkl => hkl.mono ?_ ?_⟩ <;> rw [image_comp] <;>
    exact image_mono (image_subset_iff.2 fun u hu => (hσm _ u hu).1)

/-- **Windows in a given open set.**  An isotopy with support in an open set that contains the disks
of a Kirby tangle carries it to a ribbon diagram with windows of the disks in this set. -/
theorem CubeTangle.exists_windows {X Y : Finset ℝ} (K : CubeTangle X Y) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hKO : ∀ Δ ∈ K.disks, Δ ⊆ O) {S : V} (hS : Sᘁ = S) :
    ∃ (m : ℕ) (Δ : Fin m → Set (ℝ × ℝ × ℝ)) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : Boundary V)
      (D : Diagram A B) (Ω : Fin m → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : Fin m → Boundary V),
      K.disks = range Δ ∧ IsSupportedFamily (O ∩ openBox 1 1) Θ ∧ A.IsCentred ∧ B.IsCentred ∧
        D.graph.coupons = 0 ∧ IsColoured S D ∧ framedPoints D.figure =
          pushPair (toCube ∘ Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB ∧
        (∀ k, IsWindow D.figure (toCube ∘ Θ 1 '' Δ k) (Ω k) (Z k) ∧
          MapsTo (Ω k) (Icc 0 1) (toCube '' O)) ∧
        Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1) := by
  obtain ⟨a, c, m, T, H, x, r, h, -, -, Φ, hΦ, -, hp, hd⟩ := K.exists_isInLevels
  rw [K.width_eq, K.height_eq] at hΦ
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  have hO' := hO.inter (isOpen_openBox 1 1)
  let Δ (k : Fin m) : Set (ℝ × ℝ × ℝ) := Φ' 1 '' levelDisk (H k) (x k) (r k)
  have hΔ : K.disks = range Δ := by
    have e : K.disks = (Φ' 1 '' ·) '' ((Φ 1 '' ·) '' K.disks) := by simp [image_image, hinv]
    rw [e, hd, ← range_comp]
    rfl
  obtain ⟨Ω, Z, hΩ, hdisj⟩ := h.exists_windows S (hO'.preimage (hΦ'.contDiff 1).continuous)
    fun k p hp => ⟨hKO _ (hΔ ▸ mem_range_self k) (mem_image_of_mem _ hp), hΦ'.mapsTo 1 (by
      obtain ⟨v, hv, rfl⟩ := hp
      exact discCoords_mem_openBox.2 ⟨closedBall_subset_boxSection (h.radius_mem k).2.1
        (h.radius_mem k).2.2 hv, h.level_mem k⟩)⟩
  -- the windows become small and straight
  let f (k : Fin m) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := Φ' 1 (ofCube (Ω k u))
  have hfO : ∀ k, MapsTo (f k) (Icc 0 1) (O ∩ openBox 1 1) := fun k u hu => by
    obtain ⟨p, hp, e⟩ := (hΩ k).2 hu
    simp only [f, ← e, ofCube_toCube]
    exact hp
  have hfi : ∀ k l, ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ v ∈ Icc (0 : ℝ × ℝ × ℝ) 1, f k u = f l v →
      k = l ∧ u = v := fun k l u hu v hv e => by
    have e' := congrArg toCube ((hΦ'.bijective 1).1 e)
    rw [toCube_ofCube, toCube_ofCube] at e'
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (hdisj hkl) ⟨u, hu, rfl⟩ ⟨v, hv, e'.symm⟩
    exact ⟨rfl, (hΩ k).1.injOn hu hv e'⟩
  obtain ⟨Θ, ε, hΘ, hε⟩ := exists_isSupportedFamily_homotheties hO' isCompact_Icc middle_mem
    ((convex_Icc _ _).starConvex middle_mem)
    (fun k => (hΦ'.contDiff 1).comp (contDiff_ofCube.comp (hΩ k).1.contDiff)) hfi
    (fun k u hu => (hΩ k).1.det_fderiv_ofCube_pos hΦ' hu) hfO
  let Ω' (k : Fin m) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := toCube (f k middle + ε k • (u - middle))
  have hΩ' : ∀ k, ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ω' k u = toCube (Θ 1 (f k u)) := fun k u hu =>
    congrArg toCube ((hε k).2.self_of_nhdsSet u hu).symm
  -- the diagram
  obtain ⟨A, B, D₀, hA, hB, h0, hc, hD₀, hf₀⟩ := exists_diagram hS h.width_eq h.height_eq
    fun z hz => h.isVerticalAt z (hz.imp_right Or.inl)
  obtain ⟨G, hG, e⟩ := exists_motion_of_cube hΦ (hΘ.mono inter_subset_right)
  have hGΘ : ∀ p, G 1 (toCube p) = toCube (Θ 1 (Φ' 1 p)) := fun p => by
    have := congrFun e (Φ' 1 p)
    rwa [Function.comp_apply, Function.comp_apply, (hinv 1 p).2] at this
  obtain ⟨D, h0', hc', hD⟩ := exists_moved h0 hc hG
  refine ⟨m, Δ, Θ, A, B, D, Ω', Z, hΔ, hΘ, hA, hB, h0', hc', ?_, fun k => ⟨?_, fun u hu => ?_⟩,
    fun k l hkl => disjoint_left.2 ?_⟩
  · have hcd := contDiff_toCube.differentiable (by simp)
    have hΦd := (hΦ.contDiff 1).differentiable (by simp)
    rw [hD, framedPoints_map, hf₀, ← hp, ← e, pushPair_comp (hcd.comp hΦd)
      ((hG.contDiff 1).differentiable (by simp)), pushPair_comp hΦd hcd, image_comp, image_comp]
    rfl
  · have e : toCube ∘ Θ 1 '' Δ k = G 1 '' (toCube '' levelDisk (H k) (x k) (r k)) := by
      simp only [Δ, image_image, hGΘ, Function.comp_apply]
    rw [e, hD, hD₀]
    refine (hΩ k).1.moved (hG.contDiff 1) (hG.bijective 1).1 (hG.mapsTo 1) (fun p => ?_)
      ((hε k).2.mono fun u hu => ?_) (contDiff_toCube.comp
        (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _)))
      ⟨(f k middle).2.2 - ε k * (1 / 2), ε k, (hε k).1, fun u => ?_⟩
    · rw [det3_eq_det]
      exact hG.det_fderiv_pos 1 p
    · rw [← toCube_ofCube (Ω k u), hGΘ]
      exact congrArg toCube hu
    · simp only [Ω', toCube, middle, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      ring
  · rw [hΩ' k u hu]
    exact mem_image_of_mem _ (hΘ.mapsTo 1 (hfO k hu)).1
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    rw [hΩ' k u hu, hΩ' l v hv] at e
    have e' := congrArg ofCube e
    rw [ofCube_toCube, ofCube_toCube] at e'
    exact hkl (hfi k l u hu v hv ((hΘ.bijective 1).1 e'.symm)).1

end Kirby

end
