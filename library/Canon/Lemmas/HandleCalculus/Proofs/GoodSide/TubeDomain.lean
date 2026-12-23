/-
The good domain of a family of tubes.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeCoordinates
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Basic
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes

/-!
# The good domain of tubes

For tubes in a closed three-manifold and a radius `ρ` between `1 / 2` and `1` the closed tubes of
radius `ρ` are the good domain of the functions which on the open tubes are
`‖w‖² - ρ²` plus a term near the cores making one minimum and one point of index one on each, and
which are positive elsewhere.

## Main definitions

* `HandleCalculus.tubeGerm ρ`, `HandleCalculus.tubeDomain T ρ`, `HandleCalculus.IsTubeFun T ρ g`.

## Main results

* `HandleCalculus.exists_isTubeFun`: existence;
* `HandleCalculus.IsTubeFun.isGoodDomain`: the good domain.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Cerf Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One near the core, zero from the radius `1 / 2` on. -/
def coreProfile (u : ℝ) : ℝ := smoothTransition (2 - 8 * u)

/-- The model function of a tube of radius `ρ`. -/
def tubeGerm (ρ : ℝ) (p : ℝ × ℂ) : ℝ :=
  ‖p.2‖ ^ 2 - ρ ^ 2 + coreProfile (‖p.2‖ ^ 2) * (cos p.1 - 1)

/-- The profile is smooth. -/
theorem contDiff_coreProfile : ContDiff ℝ ∞ coreProfile :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- The model is smooth. -/
theorem contDiff_tubeGerm (ρ : ℝ) : ContDiff ℝ ∞ (tubeGerm ρ) :=
  (((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_const).add
    ((contDiff_coreProfile.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)).mul
      ((contDiff_cos.comp contDiff_fst).sub contDiff_const))

/-- The model has the period `2π`. -/
theorem tubeGerm_add_int (ρ : ℝ) (n : ℤ) (s : ℝ) (w : ℂ) :
    tubeGerm ρ (s + n * (2 * π), w) = tubeGerm ρ (s, w) := by
  simp [tubeGerm, cos_add_int_mul_two_pi]

/-- The model is at most `‖w‖² - ρ²`. -/
theorem tubeGerm_le (ρ : ℝ) (p : ℝ × ℂ) : tubeGerm ρ p ≤ ‖p.2‖ ^ 2 - ρ ^ 2 :=
  add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
    (sub_nonpos.2 (cos_le_one _)))

/-- Outside the radius `1 / 2` the model is `‖w‖² - ρ²`. -/
theorem tubeGerm_eq {ρ : ℝ} {p : ℝ × ℂ} (hp : 1 / 4 ≤ ‖p.2‖ ^ 2) :
    tubeGerm ρ p = ‖p.2‖ ^ 2 - ρ ^ 2 := by
  simp [tubeGerm, coreProfile, smoothTransition.zero_of_nonpos (x := 2 - 8 * ‖p.2‖ ^ 2)
    (by linarith)]

/-- The model is not positive exactly on the closed tube of radius `ρ`. -/
theorem tubeGerm_nonpos_iff {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) {p : ℝ × ℂ} :
    tubeGerm ρ p ≤ 0 ↔ ‖p.2‖ ≤ ρ := by
  refine ⟨fun h => ?_, fun h => (tubeGerm_le ρ p).trans ?_⟩
  · by_contra! hlt
    rw [tubeGerm_eq (by nlinarith)] at h
    nlinarith
  · nlinarith [norm_nonneg p.2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {m : ℕ}
  {T : Fin m → ℝ × ℂ → M} {ρ : ℝ} {g : M → ℝ}

/-- The closed tubes of radius `ρ`. -/
def tubeDomain (T : Fin m → ℝ × ℂ → M) (ρ : ℝ) : Set M :=
  ⋃ l, T l '' (univ ×ˢ closedBall (0 : ℂ) ρ)

omit [ChartedSpace E3 M] in
/-- The closed tubes are compact. -/
theorem isCompact_tube_image {T : ℝ × ℂ → M} (hT : Continuous T)
    (hper : ∀ t w, T (t + 2 * π, w) = T (t, w)) (ρ : ℝ) :
    IsCompact (T '' (univ ×ˢ closedBall (0 : ℂ) ρ)) := by
  have h : T '' (univ ×ˢ closedBall (0 : ℂ) ρ) =
      T '' (Icc 0 (0 + 2 * π) ×ˢ closedBall (0 : ℂ) ρ) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨⟨s, w⟩, hw, rfl⟩
    refine ⟨(toIcoMod two_pi_pos 0 s, w),
      ⟨Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ s), hw.2⟩, ?_⟩
    rw [← apply_add_int hper (toIcoDiv two_pi_pos 0 s) (toIcoMod two_pi_pos 0 s) w,
      show toIcoMod two_pi_pos 0 s + (toIcoDiv two_pi_pos 0 s : ℝ) * (2 * π) = s by
        rw [← toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 s, zsmul_eq_mul]; simp]
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hT

/-- The tube read in space. -/
def windowMap (T : Fin m → ℝ × ℂ → M) (l : Fin m) (y : E3) : M := T l (tubeCoords y)

/-- The window of one period about `a`. -/
def periodWindow (a : ℝ) : Set E3 := {y | |y 0 - a| < π}

/-- The window is open. -/
theorem isOpen_periodWindow (a : ℝ) : IsOpen (periodWindow a) :=
  isOpen_lt (f := fun y : E3 => |y 0 - a|) (by fun_prop) continuous_const

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The tube read in space is smooth. -/
theorem contMDiff_windowMap (hT : IsTubes T) (l : Fin m) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (windowMap T l) :=
  (hT.contMDiff l).comp (tubeCoords.contDiff.fst.contMDiff.prodMk
    tubeCoords.contDiff.snd.contMDiff)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Its differentials are bijective. -/
theorem bijective_mfderiv_windowMap (hT : IsTubes T) (l : Fin m) (y : E3) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (windowMap T l) y) := by
  have hc : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) tubeCoords y
      (tubeCoords : E3 →L[ℝ] ℝ × ℂ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact tubeCoords.hasFDerivAt.hasMFDerivAt
  have h := ((hT.contMDiff l).mdifferentiable (by simp) (tubeCoords y)).hasMFDerivAt.comp y hc
  rw [show windowMap T l = T l ∘ tubeCoords from rfl, h.mfderiv]
  exact (hT.mfderiv_bijective l _).comp tubeCoords.bijective

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace E3 M] [TopologicalSpace M] in
/-- It is injective on a window. -/
theorem injOn_windowMap {l : Fin m} (hinj : ∀ s t w w', T l (s, w) = T l (t, w') →
    w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π)) (a : ℝ) : InjOn (windowMap T l) (periodWindow a) := by
  intro y hy y' hy' h
  obtain ⟨hw, n, hn⟩ := hinj (y 0) (y' 0) _ _ h
  have h₁ := abs_lt.1 (show |y 0 - a| < π from hy)
  have h₂ := abs_lt.1 (show |y' 0 - a| < π from hy')
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      nlinarith [pi_pos]
  refine tubeCoords.injective (Prod.ext ?_ hw)
  subst hn0
  simpa [sub_eq_zero] using hn

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace E3 M] [TopologicalSpace M] in
/-- The value of the coordinates. -/
theorem windowMap_symm_apply (l : Fin m) (s : ℝ) (w : ℂ) :
    windowMap T l (tubeCoords.symm (s, w)) = T l (s, w) := by
  simp [windowMap]

/-- Smooth, the model on the open tubes, and positive outside them. -/
structure IsTubeFun (T : Fin m → ℝ × ℂ → M) (ρ : ℝ) (g : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  eq_germ : ∀ l s w, ‖w‖ < 1 → g (T l (s, w)) = tubeGerm ρ (s, w)
  pos_outside : ∀ x, (∀ l s w, ‖w‖ < 1 → T l (s, w) ≠ x) → 0 < g x

omit [IsManifold (𝓡 3) ∞ M] in
/-- The closed tubes are where such a function is not positive. -/
theorem IsTubeFun.eq_sublevel (hg : IsTubeFun T ρ g) (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    tubeDomain T ρ = {x | g x ≤ 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    have hw' := mem_closedBall_zero_iff.1 hw
    show g _ ≤ 0
    rw [hg.eq_germ l s w (hw'.trans_lt hρ.2)]
    exact (tubeGerm_nonpos_iff hρ.1.le).2 hw'
  · intro hx
    by_cases h : ∃ l s w, ‖w‖ < 1 ∧ T l (s, w) = x
    · obtain ⟨l, s, w, hw, rfl⟩ := h
      have hx' : tubeGerm ρ (s, w) ≤ 0 := (hg.eq_germ l s w hw).symm.trans_le hx
      exact mem_iUnion.2 ⟨l, (s, w),
        ⟨trivial, mem_closedBall_zero_iff.2 ((tubeGerm_nonpos_iff hρ.1.le).1 hx')⟩, rfl⟩
    · push Not at h
      exact absurd hx (not_le.2 (hg.pos_outside x h))

variable [T2Space M] [CompactSpace M]

/-- Tubes have functions which are the model on them. -/
theorem exists_isTubeFun (hT : IsTubes T) (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ g, IsTubeFun T ρ g := by
  set K : Fin m → Set M := fun l => T l '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hK : ∀ l, IsClosed (K l) := fun l =>
    (isCompact_tube_image (hT.contMDiff l).continuous (hT.periodic l) 1).isClosed
  have hgerm : ∀ l s t w w', T l (s, w) = T l (t, w') → tubeGerm ρ (s, w) = tubeGerm ρ (t, w') := by
    intro l s t w w' e
    obtain ⟨-, rfl, n, hn⟩ := hT.injective _ _ _ _ _ _ e
    rw [show s = t + n * (2 * π) by linarith, tubeGerm_add_int]
  set t : M → Set ℝ := fun x => {v | (∀ l s w, ‖w‖ ≤ 1 → T l (s, w) = x → v = tubeGerm ρ (s, w)) ∧
    ((∀ l s w, ‖w‖ < 1 → T l (s, w) ≠ x) → 0 < v)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨fun l s w hw e => by rw [hu.1 l s w hw e, hv.1 l s w hw e, ← add_smul, hab, one_smul],
      fun h => convex_Ioi (0 : ℝ) (hu.2 h) (hv.2 h) ha hb hab⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x₀ => by
    by_cases hx : ∃ l, x₀ ∈ K l
    · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hx
      have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      set y₀ : E3 := tubeCoords.symm (s, w)
      have hy₀ : y₀ 0 = s := by rw [← tubeCoords_fst y₀]; simp [y₀]
      have hW := isOpen_periodWindow s
      have hinj : InjOn (windowMap T l) (periodWindow s) :=
        injOn_windowMap (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) s
      obtain ⟨ψ, hψ, hsrc, -, hval, -⟩ := exists_chart_of_injOn hW
        (contMDiff_windowMap hT l).contMDiffOn hinj fun y _ => bijective_mfderiv_windowMap hT l y
      refine ⟨ψ.source ∩ (⋃ j : {j // j ≠ l}, K j)ᶜ, Filter.inter_mem
        (ψ.open_source.mem_nhds ?_)
        ((isClosed_iUnion_of_finite fun j => hK _).isOpen_compl.mem_nhds fun h => ?_),
        fun x => tubeGerm ρ (tubeCoords (ψ x)), ?_, fun x hx => ?_⟩
      · exact hsrc ▸ ⟨y₀, by simp [periodWindow, hy₀, pi_pos], windowMap_symm_apply l s w⟩
      · obtain ⟨j, ⟨s', w'⟩, -, e⟩ := mem_iUnion.1 h
        exact j.2 (hT.injective _ _ _ _ _ _ e).1
      · exact (((contDiff_tubeGerm ρ).comp tubeCoords.contDiff).contMDiff.comp_contMDiffOn
          (contMDiffOn_of_mem_maximalAtlas hψ)).mono inter_subset_left
      · obtain ⟨hxs, hxK⟩ := hx
        rw [hsrc] at hxs
        obtain ⟨y, hy, rfl⟩ := hxs
        simp only [hval y hy]
        refine ⟨fun j s' w' hw'' e => ?_, fun h => ?_⟩
        · obtain rfl : j = l := by
            by_contra hj
            exact hxK (mem_iUnion.2
              ⟨⟨j, hj⟩, (s', w'), ⟨trivial, mem_closedBall_zero_iff.2 hw''⟩, e⟩)
          exact (hgerm j _ _ _ _ e).symm
        · have h1 : 1 ≤ ‖(tubeCoords y).2‖ := not_lt.1 fun hlt => h l _ _ hlt rfl
          rw [tubeGerm_eq (by nlinarith)]
          nlinarith [hρ.1, hρ.2]
    · refine ⟨(⋃ l, K l)ᶜ, (isClosed_iUnion_of_finite hK).isOpen_compl.mem_nhds
        (fun h => hx (mem_iUnion.1 h)), fun _ => 1, contMDiffOn_const, fun x hx' =>
          ⟨fun l s w hw e => (hx' (mem_iUnion.2 ⟨l, ?_⟩)).elim, fun _ => one_pos⟩⟩
      exact ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, e⟩
  exact ⟨g, g.contMDiff, fun l s w hw => (hg _).1 l s w hw.le rfl, fun x => (hg x).2⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace E3 M]
  [TopologicalSpace M] in
/-- A critical point of the model read in space is on the core over a multiple of `π`. -/
theorem eq_zero_of_fderiv_tubeGerm_eq_zero {y : E3}
    (h : fderiv ℝ (fun z => tubeGerm ρ (tubeCoords z)) y = 0) :
    (tubeCoords y).2 = 0 ∧ sin (y 0) = 0 := by
  have hF : DifferentiableAt ℝ (fun z => tubeGerm ρ (tubeCoords z)) y :=
    (((contDiff_tubeGerm ρ).comp tubeCoords.contDiff).differentiable (by simp)) y
  have hline : ∀ v : E3, HasDerivAt (fun t : ℝ => tubeGerm ρ (tubeCoords (y + t • v))) 0 0 := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h2 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    rw [h] at h2
    exact h2
  set s := (tubeCoords y).1
  set w := (tubeCoords y).2
  have hw : w = 0 := by
    by_contra hw
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    have hu : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖w‖ ^ 2) (2 * ‖w‖ ^ 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖w‖ ^ 2)
    set χ' := deriv coreProfile (‖w‖ ^ 2)
    have hχ : HasDerivAt (fun t : ℝ => coreProfile ((1 + t) ^ 2 * ‖w‖ ^ 2))
        (χ' * (2 * ‖w‖ ^ 2)) 0 :=
      ((contDiff_coreProfile.differentiable (by simp)) _).hasDerivAt.comp_of_eq 0 hu (by simp)
    have hd := (hu.sub_const (ρ ^ 2)).add (hχ.mul_const (cos s - 1))
    have e : (fun t : ℝ => tubeGerm ρ (tubeCoords (y + t • tubeCoords.symm ((0 : ℝ), w)))) =
        fun t : ℝ => (1 + t) ^ 2 * ‖w‖ ^ 2 - ρ ^ 2 +
          coreProfile ((1 + t) ^ 2 * ‖w‖ ^ 2) * (cos s - 1) := funext fun t => by
      have hn : ‖w + t • w‖ ^ 2 = (1 + t) ^ 2 * ‖w‖ ^ 2 := by
        rw [show w + t • w = (1 + t) • w by module, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [tubeGerm, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, hn, w, s]
    have h0 := hline (tubeCoords.symm ((0 : ℝ), w))
    rw [e] at h0
    have hzero := hd.unique h0
    have hχ' : χ' ≤ 0 := by
      have hanti : Antitone coreProfile := fun a b hab =>
        smoothTransition.monotone (by linarith)
      exact hanti.deriv_nonpos
    nlinarith [mul_nonneg (neg_nonneg.2 hχ') (sub_nonneg.2 (cos_le_one s))]
  refine ⟨hw, ?_⟩
  have hd : HasDerivAt (fun t : ℝ => -ρ ^ 2 + (cos (s + t) - 1)) (-sin s) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_add s).cos).sub_const 1).const_add (-ρ ^ 2)
  have e : (fun t : ℝ => tubeGerm ρ (tubeCoords (y + t • tubeCoords.symm ((1 : ℝ), 0)))) =
      fun t : ℝ => -ρ ^ 2 + (cos (s + t) - 1) := funext fun t => by
    simp only [tubeGerm, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_one]
    rw [show (tubeCoords y).2 = 0 from hw]
    simp [coreProfile, smoothTransition.one_of_one_le, s]
  have h0 := hline (tubeCoords.symm ((1 : ℝ), 0))
  rw [e] at h0
  simpa [s] using hd.unique h0

omit [T2Space M] [CompactSpace M] in
/-- A smooth function which is the model plus a constant near a point of a tube has there no other
critical points than those on the core over multiples of `π`, and these are non-degenerate and
low. -/
theorem isNondegenerate_isLow_of_tubeGerm (hT : IsTubes T) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {l : Fin m} {s c : ℝ} {w : ℂ}
    (hev : ∀ᶠ p in 𝓝 (s, w), f (T l p) = tubeGerm ρ p + c)
    (hc : IsCriticalPoint (𝓡 3) f (T l (s, w))) :
    w = 0 ∧ IsNondegenerateCriticalPoint (𝓡 3) f (T l (s, w)) ∧
      IsLowCritical f (T l (s, w)) := by
  set y : E3 := tubeCoords.symm (s, w)
  have hy : windowMap T l y = T l (s, w) := windowMap_symm_apply l s w
  have hy0 : y 0 = s := by rw [← tubeCoords_fst y]; simp [y]
  have hinj : InjOn (windowMap T l) (periodWindow s) :=
    injOn_windowMap (fun _ _ _ _ e => (hT.injective _ _ _ _ _ _ e).2) s
  have hmem : y ∈ periodWindow s := by simp [periodWindow, hy0, pi_pos]
  have hev' : f ∘ windowMap T l =ᶠ[𝓝 y] fun z => tubeGerm ρ (tubeCoords z) + c := by
    have : Tendsto tubeCoords (𝓝 y) (𝓝 (s, w)) :=
      tubeCoords.continuous.tendsto' _ _ (by simp [y])
    exact this.eventually hev
  rw [← hy] at hc ⊢
  have h0 := (isCriticalPoint_iff_of_param (isOpen_periodWindow s)
    (contMDiff_windowMap hT l).contMDiffOn hinj (fun z _ => bijective_mfderiv_windowMap hT l z)
    hf hmem).1 hc
  rw [hev'.fderiv_eq] at h0
  have h0' : fderiv ℝ (fun z => tubeGerm ρ (tubeCoords z)) y = 0 := by
    rwa [fderiv_add_const] at h0
  obtain ⟨hw, hs⟩ := eq_zero_of_fderiv_tubeGerm_eq_zero h0'
  simp only [y, ContinuousLinearEquiv.apply_symm_apply] at hw
  rw [hy0] at hs
  subst hw
  refine ⟨rfl, isNondegenerate_isLow_of_param (isOpen_periodWindow s)
    (contMDiff_windowMap hT l).contMDiffOn hinj (fun z _ => bijective_mfderiv_windowMap hT l z)
    hf hmem hev' h0 (d := ![-cos s, 2, 2]) (fun k => ?_) (fun u v => ?_)
    ⟨1, 2, by decide, by simp, by simp⟩⟩
  · have hcs : cos s ≠ 0 := fun hc0 => by
      have := sin_sq_add_cos_sq s
      simp [hs, hc0] at this
    fin_cases k <;> simp [hcs]
  · have hcore : ∀ᶠ z in 𝓝 y, ‖(tubeCoords z).2‖ ^ 2 < 1 / 8 :=
      ((tubeCoords.continuous.snd.norm.pow 2).tendsto' y 0 (by
        show ‖(tubeCoords y).2‖ ^ 2 = 0
        rw [show tubeCoords y = (s, 0) from tubeCoords.apply_symm_apply _, norm_zero,
          zero_pow two_ne_zero])).eventually
        (eventually_lt_nhds (by norm_num))
    have hF : ∀ᶠ z in 𝓝 y, HasFDerivAt (fun z => tubeGerm ρ (tubeCoords z) + c)
        (∑ k, ![-sin (z 0), 2 * z 1, 2 * z 2] k • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) z := by
      filter_upwards [hcore.eventually_nhds] with z hz
      have hp : ∀ k : Fin 3, HasFDerivAt (fun z : E3 => z k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)
          z := fun k => (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
      have hd := ((((hp 1).pow 2).add ((hp 2).pow 2)).add ((hp 0).cos)).sub_const (ρ ^ 2 + 1 - c)
      refine (hd.congr_of_eventuallyEq (hz.mono fun a ha => ?_)).congr_fderiv ?_
      · have hn : ‖(tubeCoords a).2‖ ^ 2 = a 1 ^ 2 + a 2 ^ 2 := by
          rw [norm_sq_tubeCoords, radialSq]
        simp only [tubeGerm, coreProfile, Pi.add_apply]
        rw [smoothTransition.one_of_one_le (by linarith), hn, tubeCoords_fst]
        ring
      · simp [Fin.sum_univ_three]
        module
    rw [fderiv_fderiv_eq_of_coordinates (G := fun k z => ![-sin (z 0), 2 * z 1, 2 * z 2] k)
      (G' := fun k => ![-cos s, 2, 2] k • (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) hF fun k => ?_]
    · simp
    · fin_cases k
      · have h := (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).sin).neg
        refine h.congr_fderiv ?_
        simp [hy0]
      · simpa using
          ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul 2
      · simpa using
          ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul 2

omit [T2Space M] [CompactSpace M] in
/-- The closed tubes are a good domain. -/
theorem IsTubeFun.isGoodDomain (hT : IsTubes T) (hg : IsTubeFun T ρ g)
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) : IsGoodDomain g (tubeDomain T ρ) := by
  have hcrit : ∀ x ∈ tubeDomain T ρ, IsCriticalPoint (𝓡 3) g x →
      g x ≠ 0 ∧ IsNondegenerateCriticalPoint (𝓡 3) g x ∧ IsLowCritical g x := by
    intro x hx hc
    obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    have hlt : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hρ.2
    have hev : ∀ᶠ p in 𝓝 (s, w), g (T l p) = tubeGerm ρ p + 0 :=
      eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hlt)
        fun p hp => by rw [add_zero, ← hg.eq_germ l p.1 p.2 hp]
    obtain ⟨rfl, h⟩ := isNondegenerate_isLow_of_tubeGerm hT hg.contMDiff hev hc
    refine ⟨?_, h⟩
    rw [hg.eq_germ l s 0 hlt]
    have := tubeGerm_le ρ (s, 0)
    simp only [norm_zero] at this
    nlinarith [hρ.1]
  refine ⟨hg.contMDiff, hg.eq_sublevel hρ, fun x hx hc => ?_, fun x hx hc => (hcrit x hx hc).2.1,
    fun x hx hc => (hcrit x hx hc).2.2⟩
  exact (hcrit x ((hg.eq_sublevel hρ).symm ▸ hx.le) hc).1 hx

end HandleCalculus

end
