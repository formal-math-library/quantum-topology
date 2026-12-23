/-
Smooth families of diagrams with straight ends.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Box.FlatGlue
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.AssemblyEnds
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary

/-!
# Families of diagrams with straight ends

The ribbons of a smooth family of diagrams over `[0, 1]` are reparametrised, smoothly in the time,
so that at every time every free end is a vertical line run through at unit speed. Beyond the
ends the new curves are the lines themselves.

## Main results

* `LatticeConjectures.Skein.exists_end_profile`: a family of increasing profiles is straightened
  near `0`.
* `LatticeConjectures.Skein.exists_straightFamily`: families with straight ends.
* `LatticeConjectures.Skein.exists_family_const`: constant families.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB

/-- A smooth cut-off: `1` near `0`, `0` away from it and falling on both sides. -/
private theorem exists_cutoff {η : ℝ} (hη : 0 < η) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ τ, η ≤ |τ| → w τ = 0) ∧ (∀ τ, |τ| ≤ η / 2 → w τ = 1) ∧
      (∀ τ, w τ ∈ Icc (0 : ℝ) 1) ∧ ∀ τ, τ * deriv w τ ≤ 0 := by
  set c : ℝ := 2 / η ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun τ => Real.smoothTransition (c * (η ^ 2 - τ ^ 2)),
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))),
    fun τ hτ => Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc0.le
      (by nlinarith [sq_abs τ, abs_nonneg τ])),
    fun τ hτ => Real.smoothTransition.one_of_one_le ?_,
    fun τ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun τ => ?_⟩
  · rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs τ, abs_nonneg τ]
  · have hd : HasDerivAt (fun τ => Real.smoothTransition (c * (η ^ 2 - τ ^ 2)))
        (deriv Real.smoothTransition (c * (η ^ 2 - τ ^ 2)) * (c * -(2 * τ))) τ :=
      ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp τ
        ((((hasDerivAt_pow 2 τ).const_sub (η ^ 2)).const_mul c).congr_deriv (by ring))
    rw [hd.deriv]
    have h : 0 ≤ deriv Real.smoothTransition (c * (η ^ 2 - τ ^ 2)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    nlinarith [mul_nonneg (mul_nonneg h hc0.le) (mul_self_nonneg τ)]

/-- Increasing profiles that are linear outside a bounded set have smooth inverses. -/
private theorem exists_inverse_profiles {Y : ℝ × ℝ → ℝ} (hY : ContDiff ℝ ∞ Y)
    (hpos : ∀ t τ, 0 < deriv (fun τ => Y (t, τ)) τ) {M η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (hlin : ∀ t τ, η ≤ |τ| → Y (t, τ) = M * τ) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t u, Y (t, G (t, u)) = u) ∧
      ∀ t τ, G (t, Y (t, τ)) = τ := by
  have hmono : ∀ t, StrictMono fun τ => Y (t, τ) := fun t => strictMono_of_deriv_pos (hpos t)
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, Y p) with hΦ
  have hinj : Function.Injective Φ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ((hmono p.1).injective ?_)
    show Y (p.1, p.2) = Y (p.1, q.2)
    rw [h2]
    exact congrArg Y (Prod.ext h1.symm rfl)
  have hsurj : ∀ z : ℝ × ℝ, z ∈ Φ '' univ := fun z => by
    set K : ℝ := max (|z.2| / M) η with hK
    have hKη : η ≤ |K| := (le_max_right _ _).trans (le_abs_self _)
    have hz : |z.2| ≤ M * K := by
      have h := le_max_left (|z.2| / M) η
      rw [div_le_iff₀ hM] at h
      linarith [mul_comm M K]
    have hK0 : 0 ≤ K := le_trans hη.le (le_max_right _ _)
    obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc (show -K ≤ K by linarith)
      (hY.continuous.comp (Continuous.prodMk_right z.1)).continuousOn
      (show z.2 ∈ Icc (Y (z.1, -K)) (Y (z.1, K)) by
        rw [hlin _ _ (by rwa [abs_neg]), hlin _ _ hKη]
        constructor <;> linarith [abs_le.1 hz])
    exact ⟨(z.1, τ), mem_univ _, Prod.ext rfl hτ⟩
  have hder : ∀ p ∈ univ, Bijective (fderiv ℝ Φ p) := fun p _ => by
    have hfd : fderiv ℝ Φ p = (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ Y p) := by
      rw [hΦ, DifferentiableAt.fderiv_prodMk differentiableAt_fst
        (hY.differentiable (by simp) p), fderiv_fst]
    have hone : fderiv ℝ Y p (0, 1) = deriv (fun τ => Y (p.1, τ)) p.2 :=
      (((hY.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv).symm
    have hi : Function.Injective (fderiv ℝ Φ p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      change fderiv ℝ Φ p v = 0 at hv
      rw [hfd] at hv
      obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      have hv1 : v.1 = 0 := h1
      have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hv1]
      change fderiv ℝ Y p v = 0 at h2
      rw [hv', map_smul, smul_eq_mul, hone, mul_eq_zero] at h2
      exact Prod.ext hv1 (h2.resolve_right (hpos _ _).ne')
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨-, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ
    (contDiff_fst.prodMk hY).contDiffOn hinj.injOn hder
  rw [show Φ '' univ = univ from eq_univ_of_forall hsurj, contDiffOn_univ] at hinv
  refine ⟨fun z => (invFunOn Φ univ z).2, contDiff_snd.comp hinv, fun t u => ?_, fun t τ => ?_⟩
  · have h : Φ (invFunOn Φ univ (t, u)) = (t, u) := invFunOn_eq (hsurj (t, u))
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [show (t, (invFunOn Φ univ (t, u)).2) = invFunOn Φ univ (t, u) from Prod.ext h1.symm rfl]
    exact h2
  · exact congrArg Prod.snd (hinj (invFunOn_eq (hsurj (Φ (t, τ)))))

/-- **Straightening a family of profiles.** Profiles `y (t, ·)` that vanish at `0` and have
slopes in `[m, M]` near `0` have smooth changes of parameter `G (t, ·)` that turn them into the
identity near `0` and are linear of slope `1 / M` away from it. -/
theorem exists_end_profile {y : ℝ × ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (h0 : ∀ t, y (t, 0) = 0)
    {m M η : ℝ} (hm : 0 < m) (hη : 0 < η)
    (hbd : ∀ t, ∀ τ ∈ Icc (-η) η, fderiv ℝ y (t, τ) (0, 1) ∈ Icc m M) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, G (t, 0) = 0) ∧
      (∀ t u, 0 < deriv (fun u => G (t, u)) u) ∧
      (∀ t u, M * η ≤ |u| → G (t, u) = u / M) ∧
      ∀ t, ∀ᶠ u in 𝓝 (0 : ℝ), y (t, G (t, u)) = u := by
  have hM : 0 < M := by
    obtain ⟨h1, h2⟩ := hbd 0 0 ⟨by linarith, hη.le⟩
    linarith
  have hyd : ∀ t τ, HasDerivAt (fun τ => y (t, τ)) (fderiv ℝ y (t, τ) (0, 1)) τ := fun t τ =>
    (hy.differentiable (by simp) (t, τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ t).prodMk (hasDerivAt_id τ))
  obtain ⟨w, hwsm, hw0, hw1, hwI, hwd⟩ := exists_cutoff hη
  set Y : ℝ × ℝ → ℝ := fun p => M * p.2 + w p.2 * (y p - M * p.2) with hY
  have hYsm : ContDiff ℝ ∞ Y :=
    (contDiff_const.mul contDiff_snd).add
      ((hwsm.comp contDiff_snd).mul (hy.sub (contDiff_const.mul contDiff_snd)))
  have hlin : ∀ t τ, η ≤ |τ| → Y (t, τ) = M * τ := fun t τ h => by simp [hY, hw0 τ h]
  have hYd : ∀ t τ, HasDerivAt (fun τ => Y (t, τ))
      (M + (deriv w τ * (y (t, τ) - M * τ) + w τ * (fderiv ℝ y (t, τ) (0, 1) - M))) τ :=
    fun t τ => by
      have h1 : HasDerivAt (fun τ : ℝ => M * τ) M τ := by
        simpa using (hasDerivAt_id τ).const_mul M
      exact h1.add ((hwsm.differentiable (by simp) τ).hasDerivAt.mul ((hyd t τ).sub h1))
  have hYpos : ∀ t τ, 0 < deriv (fun τ => Y (t, τ)) τ := fun t τ => by
    rcases le_or_gt |τ| η with hτ | hτ
    · rw [(hYd t τ).deriv]
      have hanti : AntitoneOn (fun τ => y (t, τ) - M * τ) (Icc (-η) η) := by
        have hd : ∀ s, HasDerivAt (fun τ => y (t, τ) - M * τ)
            (fderiv ℝ y (t, s) (0, 1) - M) s := fun s => by
          have h := (hyd t s).sub ((hasDerivAt_id s).const_mul M)
          rw [mul_one] at h
          exact h
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun s _ => (hd s).continuousAt.continuousWithinAt)
          (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hd s).deriv, sub_nonpos]
        exact (hbd t s (interior_subset hs)).2
      have hzero : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
      have hsign : 0 ≤ deriv w τ * (y (t, τ) - M * τ) := by
        rcases lt_trichotomy τ 0 with h | h | h
        · have h2 := hanti (abs_le.1 hτ) hzero h.le
          simp only [h0, mul_zero, sub_zero] at h2
          exact mul_nonneg (by nlinarith [hwd τ]) h2
        · subst h; simp [h0]
        · have h2 := hanti hzero (abs_le.1 hτ) h.le
          simp only [h0, mul_zero, sub_zero] at h2
          exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hwd τ]) h2
      have hb := hbd t τ (abs_le.1 hτ)
      rcases eq_or_lt_of_le (hwI τ).1 with h | h
      · rw [← h]; linarith
      · nlinarith [hb.1, mul_pos h hm, mul_nonneg (sub_nonneg.2 (hwI τ).2) hM.le]
    · have he : (fun τ => Y (t, τ)) =ᶠ[𝓝 τ] fun τ => M * τ := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hτ] with s hs
        exact hlin t s (le_of_lt (show η < |s| from hs))
      rw [he.deriv_eq, show deriv (fun τ : ℝ => M * τ) τ = M by simp]
      exact hM
  obtain ⟨G, hGsm, hYG, hGY⟩ := exists_inverse_profiles hYsm hYpos hM hη hlin
  have hG0 : ∀ t, G (t, 0) = 0 := fun t => by
    have h := hGY t 0
    rwa [show Y (t, 0) = 0 by simp [hY, h0]] at h
  refine ⟨G, hGsm, hG0, fun t u => ?_, fun t u hu => ?_, fun t => ?_⟩
  · have hg : HasDerivAt (fun u => G (t, u)) (deriv (fun u => G (t, u)) u) u :=
      ((hGsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u).hasDerivAt
    have hcomp : HasDerivAt (fun u => Y (t, G (t, u)))
        (deriv (fun τ => Y (t, τ)) (G (t, u)) * deriv (fun u => G (t, u)) u) u :=
      HasDerivAt.comp (h₂ := fun τ => Y (t, τ)) u (hYd t (G (t, u))).differentiableAt.hasDerivAt hg
    simp only [hYG] at hcomp
    have h1 := hcomp.unique (hasDerivAt_id u)
    by_contra hneg
    nlinarith [not_lt.1 hneg, hYpos t (G (t, u))]
  · have hu' : η ≤ |u / M| := by
      rw [abs_div, abs_of_pos hM, le_div_iff₀ hM]
      linarith
    have h := hGY t (u / M)
    rwa [hlin t _ hu', mul_div_cancel₀ _ hM.ne'] at h
  · have hev : ∀ᶠ u in 𝓝 (0 : ℝ), |G (t, u)| < η / 2 :=
      ((hGsm.continuous.comp (Continuous.prodMk_right t)).abs.continuousAt (x := 0)).eventually
        (gt_mem_nhds (by simp [hG0, hη]))
    filter_upwards [hev] with u hu
    have h := hYG t u
    simp only [hY, hw1 _ hu.le, one_mul] at h
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

section Diagrams

open RibbonGraphB.Diagram

/-- A ribbon runs out of the cube at its free ends. -/
theorem outward_mul_deriv_pos (L : Diagram A B) {r : Fin L.graph.ribbons} {e top : Bool}
    {p v : ℝ × ℝ} (hv : IsVerticalEnd (L.strand r) (L.framing r) e top p v) :
    0 < outward top * (outward e * (deriv (L.strand r) (level e)).2.2) := by
  have hs := (L.strand_contDiff r).differentiable (by simp)
  set μ := (deriv (L.strand r) (level e)).2.2
  have hd : deriv (L.strand r) (level e) = (0, 0, μ) := hv.deriv_eq hs
  have hne : μ ≠ 0 := fun h0 =>
    (L.framing_independent r _ (level_mem_Icc e)).ne_zero 0 (by simp [hd, h0])
  have hg : HasDerivAt (fun τ => outward top * ((L.strand r (fromEnd e τ)).2.2 - level top))
      (outward top * (outward e * μ)) 0 := by
    have h1 := HasDerivAt.scomp_of_eq (𝕜 := ℝ) (0 : ℝ) (hs (level e)).hasDerivAt
      (hasDerivAt_fromEnd e 0) (fromEnd_zero e).symm
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)).sub_const
        _).const_mul _
  refine lt_of_le_of_ne ?_
    (mul_ne_zero (outward_ne_zero top) (mul_ne_zero (outward_ne_zero e) hne)).symm
  refine ge_of_tendsto (hg.tendsto_slope.mono_left
    (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Iio (0 : ℝ)) => ne_of_lt hx)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
  obtain ⟨h0, h1⟩ := (L.mem_openSquare_and_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2
    ⟨r, mem_image_of_mem _ (fromEnd_mem (e := e) ⟨hτ.1.le, hτ.2.le⟩)⟩))).2
  rw [slope_def_field]
  refine div_nonneg_of_nonpos ?_ (by linarith [hτ.2])
  simp only [fromEnd_zero, hv.1]
  cases top <;> simp [outward, level] <;> linarith

section Families

open RibbonGraphB.Diagram.Family

variable (F : Family A B (Icc (0 : ℝ) 1))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The smooth step takes all its values on `[0, 1]`. -/
private theorem smoothTransition_proj (t : ℝ) :
    Real.smoothTransition (max 0 (min t 1)) = Real.smoothTransition t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), Real.smoothTransition.zero,
      Real.smoothTransition.zero_of_nonpos h]
  rcases le_total t 1 with h' | h'
  · rw [min_eq_left h', max_eq_right h]
  · rw [min_eq_right h', max_eq_right zero_le_one, Real.smoothTransition.one,
      Real.smoothTransition.one_of_one_le h']

/-- The data of an end of a family are the same at all times. -/
theorem isVerticalEnd_extendTime {r : Fin F.graph.ribbons} {e : Bool}
    (hb : F.graph.IsFree (r, e)) {t t' : ℝ} {top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
      (fun s => F.extendTime.framing r (t, s)) e top p v) :
    IsVerticalEnd (fun s => F.extendTime.strand r (t', s))
      (fun s => F.extendTime.framing r (t', s)) e top p v := by
  obtain ⟨top₀, a, ha, -, -, h₀⟩ := (F.extendTime.diagram t trivial).free_end (r, e) hb
  obtain ⟨top', a', ha', -, -, h'⟩ := (F.extendTime.diagram t' trivial).free_end (r, e) hb
  obtain ⟨h1, h2, h3⟩ := h.unique h₀
  have hpos := h₀.1.symm.trans
    ((F.extendTime.strand_free_eq isPreconnected_univ hb (mem_univ t) (mem_univ t')).trans h'.1)
  simp only [Prod.mk.injEq] at hpos
  obtain rfl := level_injective hpos.2.2
  obtain rfl := Boundary.position_injective _ _ ha _ ha' (Prod.ext hpos.1 hpos.2.1)
  subst h1 h2 h3
  exact h'

/-- The slopes of the height at a free end are bounded near it, uniformly in the time. -/
theorem exists_slope_bounds (r : Fin F.graph.ribbons) (e : Bool) :
    ∃ M₀ η₀ : ℝ, 0 < η₀ ∧ ∀ M η, M₀ ≤ M → 0 < η → η ≤ η₀ → ∃ G : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ G ∧ (∀ t, G (t, 0) = 0) ∧ (∀ t u, 0 < deriv (fun u => G (t, u)) u) ∧
      (∀ t u, M * η ≤ |u| → G (t, u) = u / M) ∧
      (F.graph.IsFree (r, e) → ∀ t top p v, IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
        (fun s => F.extendTime.framing r (t, s)) e top p v → ∀ᶠ τ in 𝓝 (0 : ℝ),
          (F.extendTime.strand r (t, fromEnd e (G (t, τ)))).2.2 =
            level top + outward top * τ) := by
  by_cases hb : F.graph.IsFree (r, e)
  swap
  · refine ⟨1, 1, one_pos, fun M η hM hη _ => ⟨fun z => z.2 / M, contDiff_snd.div_const M,
      fun t => zero_div M, fun t u => ?_, fun t u _ => rfl, fun h => absurd h hb⟩⟩
    rw [show deriv (fun u : ℝ => u / M) u = 1 / M by simp]
    positivity
  obtain ⟨top, a, -, -, -, hv₀⟩ := (F.extendTime.diagram 0 trivial).free_end (r, e) hb
  have hv : ∀ t, IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
      (fun s => F.extendTime.framing r (t, s)) e top a.1 a.2.1 := fun t =>
    isVerticalEnd_extendTime F hb hv₀
  have hsm : ContDiff ℝ ∞ (F.extendTime.strand r) :=
    contDiffOn_univ.1 (by simpa using F.extendTime.strand_contDiffOn r)
  set y : ℝ × ℝ → ℝ := fun z =>
    outward top * ((F.extendTime.strand r (z.1, fromEnd e z.2)).2.2 - level top) with hy
  have hysm : ContDiff ℝ ∞ y := contDiff_const.mul
    ((contDiff_snd.comp (contDiff_snd.comp
      (hsm.comp (contDiff_fst.prodMk ((contDiff_fromEnd e).comp contDiff_snd))))).sub
        contDiff_const)
  have hline : ∀ t τ, HasDerivAt (fun τ => y (t, τ)) (fderiv ℝ y (t, τ) (0, 1)) τ := fun t τ =>
    (hysm.differentiable (by simp) (t, τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ t).prodMk (hasDerivAt_id τ))
  have h0 : ∀ t, y (t, 0) = 0 := fun t => by
    have h : F.extendTime.strand r (t, level e) = (a.1.1, a.1.2, level top) := (hv t).1
    simp [hy, fromEnd_zero, h]
  set d : ℝ × ℝ → ℝ := fun z => fderiv ℝ y z (0, 1) with hd
  have hdc : Continuous d :=
    ((hysm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hproj : ∀ t τ, d (t, τ) = d (max 0 (min t 1), τ) := fun t τ => by
    refine (hline t τ).unique ((hline (max 0 (min t 1)) τ).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
    change outward top * ((F.strand r (Real.smoothTransition t, fromEnd e s)).2.2 - _) =
      outward top * ((F.strand r (Real.smoothTransition _, fromEnd e s)).2.2 - _)
    rw [smoothTransition_proj]
  have hpos : ∀ t, 0 < d (t, 0) := fun t => by
    have h := outward_mul_deriv_pos (F.extendTime.diagram t trivial) (r := r) (hv t)
    have hds : HasDerivAt (fun τ => y (t, τ)) (outward top * (outward e *
        (deriv ((F.extendTime.diagram t trivial).strand r) (level e)).2.2)) 0 := by
      have h1 := HasDerivAt.scomp_of_eq (𝕜 := ℝ) (0 : ℝ)
        (((F.extendTime.diagram t trivial).strand_contDiff r).differentiable (by simp)
          (level e)).hasDerivAt (hasDerivAt_fromEnd e 0) (fromEnd_zero e).symm
      exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          h1)).sub_const _).const_mul _
    change 0 < fderiv ℝ y (t, 0) (0, 1)
    rwa [(hline t 0).unique hds]
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, 0 < d (t, τ) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((hdc.comp continuous_swap).continuousAt (x := ((0 : ℝ), t))).eventually
        (lt_mem_nhds (hpos t))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(δ / 2)) (δ / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (-(δ / 2)) (δ / 2)).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hne hdc.continuousOn
  obtain ⟨zmax, -, hmax⟩ := hK.exists_isMaxOn hne hdc.continuousOn
  have hm : 0 < d zmin := by
    refine hball ?_ zmin.1 hzmin.1
    rw [Real.dist_0_eq_abs, abs_lt]
    constructor <;> linarith [hzmin.2.1, hzmin.2.2]
  refine ⟨d zmax, δ / 2, by linarith, fun M η hM hη hη' => ?_⟩
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_end_profile hysm h0 hm hη (M := M) fun t τ hτ => by
    have hmem : (max 0 (min t 1), τ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(δ / 2)) (δ / 2) :=
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, by linarith [hτ.1],
        by linarith [hτ.2]⟩
    change d (t, τ) ∈ Icc (d zmin) M
    rw [hproj t τ]
    exact ⟨isMinOn_iff.1 hmin _ hmem, (isMaxOn_iff.1 hmax _ hmem).trans hM⟩
  refine ⟨G, g1, g2, g3, g4, fun _ t top' p v hv' => ?_⟩
  obtain ⟨rfl, -, -⟩ := hv'.unique (hv t)
  filter_upwards [g5 t] with τ hτ
  have h2 : (outward top') * (outward top' *
      ((F.extendTime.strand r (t, fromEnd e (G (t, τ)))).2.2 - level top')) =
      outward top' * τ := congrArg _ hτ
  rw [← mul_assoc, outward_mul_self, one_mul] at h2
  linarith

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two families of increasing changes of parameter, the first below the second in the middle,
are joined to one that agrees with each near its end of `[0, 1]`. -/
private theorem exists_blend {g : Bool → ℝ × ℝ → ℝ} (hg : ∀ e, ContDiff ℝ ∞ (g e))
    (hpos : ∀ e t s, 0 < deriv (fun s => g e (t, s)) s)
    (hle : ∀ t, ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), g false (t, s) ≤ g true (t, s)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t s, 0 < deriv (fun s => φ (t, s)) s) ∧
      ∀ e t, ∀ᶠ s in 𝓝 (level e), φ (t, s) = g e (t, s) := by
  set w : ℝ → ℝ := smoothStep (1 / 3) (2 / 3) with hw
  have hwsm : ContDiff ℝ ∞ w := contDiff_smoothStep _ _
  have h13 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  refine ⟨fun z => (1 - w z.2) * g false z + w z.2 * g true z,
    ((contDiff_const.sub (hwsm.comp contDiff_snd)).mul (hg _)).add
      ((hwsm.comp contDiff_snd).mul (hg _)), fun t s => ?_, fun e t => ?_⟩
  · have hgd : ∀ e, HasDerivAt (fun s => g e (t, s)) (deriv (fun s => g e (t, s)) s) s := fun e =>
      (((hg e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
    have hd : HasDerivAt (fun s => (1 - w s) * g false (t, s) + w s * g true (t, s))
        ((1 - w s) * deriv (fun s => g false (t, s)) s + w s * deriv (fun s => g true (t, s)) s +
          deriv w s * (g true (t, s) - g false (t, s))) s := by
      have hws := (hwsm.differentiable (by simp) s).hasDerivAt
      refine (((hws.const_sub 1).mul (hgd false)).add (hws.mul (hgd true))).congr_deriv ?_
      ring
    rw [hd.deriv]
    have hsum : 0 < (1 - w s) * deriv (fun s => g false (t, s)) s +
        w s * deriv (fun s => g true (t, s)) s := by
      have h1 : 0 ≤ w s := smoothStep_nonneg _ _ _
      have h2 : w s ≤ 1 := smoothStep_le_one _ _ _
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]; linarith [hpos false t s]
      · nlinarith [mul_pos h (hpos true t s), mul_nonneg (sub_nonneg.2 h2) (hpos false t s).le]
    have hmix : 0 ≤ deriv w s * (g true (t, s) - g false (t, s)) := by
      rcases lt_or_ge s (1 / 3) with hs | hs
      · rw [hw, deriv_smoothStep_of_lt h13 hs, zero_mul]
      rcases lt_or_ge (2 / 3) s with hs' | hs'
      · rw [hw, deriv_smoothStep_of_gt h13 hs', zero_mul]
      exact mul_nonneg (deriv_smoothStep_nonneg h13 s) (sub_nonneg.2 (hle t s ⟨hs, hs'⟩))
    linarith
  · cases e
    · filter_upwards [gt_mem_nhds (show level false < (1 / 3 : ℝ) by norm_num [level])] with s hs
      rw [hw, smoothStep_of_le h13 hs.le]
      ring
    · filter_upwards [lt_mem_nhds (show (2 / 3 : ℝ) < level true by norm_num [level])] with s hs
      rw [hw, smoothStep_of_ge h13 hs.le]
      ring

/-- **The change of parameter of a ribbon.** A smooth change of parameter of `[0, 1]` after
which the height grows at unit speed near every free end. -/
theorem exists_endParameter (r : Fin F.graph.ribbons) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, φ (t, 0) = 0 ∧ φ (t, 1) = 1) ∧
      (∀ t s, 0 < deriv (fun s => φ (t, s)) s) ∧ (F.graph.annular r = true → φ = Prod.snd) ∧
      ∀ e, F.graph.IsFree (r, e) → ∀ t top p v,
        IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
          (fun s => F.extendTime.framing r (t, s)) e top p v → ∀ᶠ τ in 𝓝 (0 : ℝ),
          (F.extendTime.strand r (t, φ (t, fromEnd e τ))).2.2 = level top + outward top * τ := by
  cases hr : F.graph.annular r
  swap
  · exact ⟨Prod.snd, contDiff_snd, fun t => ⟨rfl, rfl⟩, fun t s => by simp, fun _ => rfl,
      fun e he => absurd hr (by rw [he.1]; simp)⟩
  choose M₀ η₀ hη₀ hG using exists_slope_bounds F r
  set M : ℝ := max 1 (max (M₀ false) (M₀ true)) with hM
  set η : ℝ := min (1 / (3 * M)) (min (η₀ false) (η₀ true)) with hη
  have hM1 : 1 ≤ M := le_max_left _ _
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (hη₀ _) (hη₀ _))
  have hMη : M * η ≤ 1 / 3 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans ?_
    field_simp
    norm_num
  choose G hGsm hG0 hGpos hGlin hGend using fun e : Bool => hG e M η
    ((show M₀ e ≤ max (M₀ false) (M₀ true) by cases e <;> simp).trans (le_max_right _ _)) hη0
    ((min_le_right _ _).trans (by cases e <;> simp))
  set g : Bool → ℝ × ℝ → ℝ := fun e z => fromEnd e (G e (z.1, toEnd e z.2)) with hg
  have hgsm : ∀ e, ContDiff ℝ ∞ (g e) := fun e => (contDiff_fromEnd e).comp
    ((hGsm e).comp (contDiff_fst.prodMk ((contDiff_toEnd e).comp contDiff_snd)))
  have hgd : ∀ e t s, HasDerivAt (fun s => g e (t, s))
      (deriv (fun u => G e (t, u)) (toEnd e s)) s := fun e t s => by
    have h1 : HasDerivAt (fun u => G e (t, u)) (deriv (fun u => G e (t, u)) (toEnd e s))
        (toEnd e s) :=
      (((hGsm e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt
    refine ((hasDerivAt_fromEnd e _).comp s (h1.comp s (hasDerivAt_toEnd e s))).congr_deriv ?_
    rw [mul_comm (deriv _ _), ← mul_assoc, outward_mul_self, one_mul]
  have hlo : ∀ t s, 1 / 3 ≤ s → g false (t, s) = s / M := fun t s hs => by
    have h := hGlin false t (toEnd false s) (by
      simp only [toEnd, outward, level, Bool.false_eq_true, if_false, sub_zero, neg_mul, one_mul,
        abs_neg]
      rw [abs_of_pos (by linarith)]
      linarith)
    simp only [hg, h]
    simp [fromEnd, toEnd, outward, level, neg_div]
  have hhi : ∀ t s, s ≤ 2 / 3 → g true (t, s) = 1 - (1 - s) / M := fun t s hs => by
    have h := hGlin true t (toEnd true s) (by
      simp only [toEnd, outward, level, if_true, one_mul]
      rw [abs_of_neg (by linarith)]
      linarith)
    simp only [hg, h]
    simp [fromEnd, toEnd, outward, level]
    field_simp
    ring
  obtain ⟨φ, hφ, hφpos, hφe⟩ := exists_blend hgsm (fun e t s => by
      rw [(hgd e t s).deriv]
      exact hGpos e t (toEnd e s)) fun t s hs => by
    rw [hlo t s hs.1, hhi t s hs.2]
    have : (1 : ℝ) / M ≤ 1 := (div_le_one (by linarith)).2 hM1
    have e1 : 1 - (1 - s) / M - s / M = 1 - 1 / M := by ring
    linarith
  refine ⟨φ, hφ, fun t => ⟨?_, ?_⟩, hφpos, fun h => by simp at h, fun e he t top p v hv => ?_⟩
  · have h := (hφe false t).self_of_nhds
    simpa [hg, toEnd, level, hG0, fromEnd] using h
  · have h := (hφe true t).self_of_nhds
    simpa [hg, toEnd, level, hG0, fromEnd] using h
  · filter_upwards [((continuous_fromEnd e).tendsto' 0 _ (fromEnd_zero e)).eventually (hφe e t),
      hGend e he t top p v hv] with τ h1 h2
    rw [h1]
    simp only [hg, toEnd_fromEnd]
    exact h2

section Glue

variable {X : Type*}

/-- A map of a time and a parameter, continued by other maps beyond the parameters `0` and `1`. -/
private def glueEnds (f₀ f f₁ : ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  if z.2 ≤ 0 then f₀ z else if z.2 ≤ 1 then f z else f₁ z

private theorem glueEnds_of_mem {f₀ f f₁ : ℝ × ℝ → X}
    (h₀ : ∀ t, ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), f₀ (t, s) = f (t, s)) {t s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : glueEnds f₀ f f₁ (t, s) = f (t, s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | h
  · simpa [glueEnds] using (h₀ t).self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩
  · simp [glueEnds, not_le.2 h, hs.2]

private theorem eventually_glueEnds {f : ℝ × ℝ → X} {g : Bool → ℝ × ℝ → X}
    (h : ∀ e t, ∀ᶠ s in 𝓝[Icc 0 1] level e, g e (t, s) = f (t, s)) (e : Bool) (t : ℝ) :
    ∀ᶠ s in 𝓝 (level e), glueEnds (g false) f (g true) (t, s) = g e (t, s) := by
  have h' := eventually_nhdsWithin_iff.1 (h e t)
  cases e
  · filter_upwards [h', gt_mem_nhds (show level false < (1 : ℝ) by simp [level])] with s hs hs1
    by_cases h0 : s ≤ 0
    · simp [glueEnds, h0]
    · simp [glueEnds, h0, hs1.le, hs ⟨(not_le.1 h0).le, hs1.le⟩]
  · filter_upwards [h', lt_mem_nhds (show (0 : ℝ) < level true by simp [level])] with s hs hs0
    by_cases h1 : s ≤ 1
    · simp [glueEnds, not_le.2 hs0, h1, hs ⟨hs0.le, h1⟩]
    · simp [glueEnds, not_le.2 hs0, h1]

private theorem contDiff_glueEnds [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × ℝ → X}
    {g : Bool → ℝ × ℝ → X} (hf : ContDiff ℝ ∞ f) (hg : ∀ e, ContDiff ℝ ∞ (g e))
    (h : ∀ e t, ∀ᶠ s in 𝓝[Icc 0 1] level e, g e (t, s) = f (t, s)) :
    ContDiff ℝ ∞ (glueEnds (g false) f (g true)) := by
  have hcl : ∀ e : Bool, level e ∈ closure (Ioo (0 : ℝ) 1) := fun e => by
    rw [closure_Ioo (zero_ne_one' ℝ)]
    exact level_mem_Icc e
  have hin : ∀ e t, ∀ᶠ s in 𝓝[Ioo 0 1] level e, g e (t, s) = f (t, s) := fun e t =>
    (h e t).filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
  refine contDiff_ite_of_eventuallyEq (hg false)
    (contDiff_ite_of_eventuallyEq hf (hg true) isOpen_Ioo (hcl true)
      fun t => (hin true t).mono fun s hs => hs.symm) isOpen_Ioo (hcl false) fun t => ?_
  filter_upwards [hin false t, self_mem_nhdsWithin] with s hs hs'
  rw [if_pos (show s ≤ level true by simpa [level] using hs'.2.le)]
  exact hs

end Glue

/-- Beyond a free end a ribbon, after a change of parameter with height of unit speed there, goes
on as the vertical line at that end. -/
private theorem exists_endLine {r : Fin F.graph.ribbons} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmaps : ∀ t, MapsTo (fun s => φ (t, s)) (Icc 0 1) (Icc 0 1))
    (hlevel : ∀ t e, φ (t, level e) = level e) (e : Bool)
    (hφz : F.graph.IsFree (r, e) → ∀ t top p v,
      IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
        (fun s => F.extendTime.framing r (t, s)) e top p v → ∀ᶠ τ in 𝓝 (0 : ℝ),
          (F.extendTime.strand r (t, φ (t, fromEnd e τ))).2.2 = level top + outward top * τ)
    {mid : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hmidsm : ContDiff ℝ ∞ mid)
    (hmid : mid = fun z =>
      (F.extendTime.strand r (z.1, φ z), F.extendTime.framing r (z.1, φ z))) :
    ∃ X : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ContDiff ℝ ∞ X ∧
      (∀ t, ∀ᶠ s in 𝓝[Icc 0 1] level e, X (t, s) = mid (t, s)) ∧
      (F.graph.annular r = true → X = mid) ∧
      (F.graph.IsFree (r, e) → ∀ t top p v, IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
        (fun s => F.extendTime.framing r (t, s)) e top p v → ∀ τ, X (t, fromEnd e τ) =
          ((p.1, p.2, level top + outward top * τ), (v.1, v.2, 0))) := by
  by_cases hb : F.graph.IsFree (r, e)
  swap
  · exact ⟨mid, hmidsm, fun t => Eventually.of_forall fun _ => rfl, fun _ => rfl,
      fun h => absurd h hb⟩
  obtain ⟨top, a, -, -, -, hv₀⟩ := (F.extendTime.diagram 0 trivial).free_end (r, e) hb
  have hv : ∀ t, IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
      (fun s => F.extendTime.framing r (t, s)) e top a.1 a.2.1 := fun t =>
    isVerticalEnd_extendTime F hb hv₀
  refine ⟨fun z => ((a.1.1, a.1.2, level top + outward top * toEnd e z.2),
    (a.2.1.1, a.2.1.2, 0)), ?_, fun t => ?_, fun h => absurd h (by rw [hb.1]; simp), ?_⟩
  · exact (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.add
      (contDiff_const.mul ((contDiff_toEnd e).comp contDiff_snd))))).prodMk contDiff_const
  · have ht : Tendsto (fun s => φ (t, s)) (𝓝[Icc 0 1] level e) (𝓝[Icc 0 1] level e) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,
        eventually_nhdsWithin_of_forall fun s hs => hmaps t hs⟩
      have h := ((hφ.continuous.comp (Continuous.prodMk_right t)).continuousAt
        (x := level e)).tendsto
      simp only [comp_apply, hlevel t e] at h
      exact h.mono_left nhdsWithin_le_nhds
    have ht' : Tendsto (toEnd e) (𝓝[Icc 0 1] level e) (𝓝 0) := by
      have h := (continuous_toEnd e).continuousAt (x := level e)
      rw [ContinuousAt, toEnd_level] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (hv t).2.2,
      ht'.eventually (hφz hb t top a.1 a.2.1 (hv t))] with s hs hz
    rw [fromEnd_toEnd] at hz
    obtain ⟨hx, hy, hn⟩ := hs
    rw [hmid]
    refine Prod.ext (Prod.ext hx.symm (Prod.ext hy.symm hz.symm)) ?_
    exact ((hn.trans (hv t).2.1)).symm
  · intro _ t top' p v hv' τ
    obtain ⟨rfl, rfl, rfl⟩ := hv'.unique (hv t)
    simp [toEnd_fromEnd]

/-- **Families with straight ends.** A family over `[0, 1]`, followed by the smooth step of the
time, has the figures of a family whose diagrams are straight. -/
theorem exists_straightFamily :
    ∃ F' : Family A B univ, (∀ t ht, (F'.diagram t ht).IsStraight) ∧
      ∀ t ht, (F'.diagram t ht).figure = (F.extendTime.diagram t trivial).figure := by
  choose φ hφ hφend hφpos hφann hφz using exists_endParameter F
  have hsm : ∀ r, ContDiff ℝ ∞ (F.extendTime.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.extendTime.strand_contDiffOn r)
  have hsm' : ∀ r, ContDiff ℝ ∞ (F.extendTime.framing r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.extendTime.framing_contDiffOn r)
  set mid : Fin F.graph.ribbons → ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun r z =>
    (F.extendTime.strand r (z.1, φ r z), F.extendTime.framing r (z.1, φ r z)) with hmid
  have hmidsm : ∀ r, ContDiff ℝ ∞ (mid r) := fun r =>
    ((hsm r).comp (contDiff_fst.prodMk (hφ r))).prodMk
      ((hsm' r).comp (contDiff_fst.prodMk (hφ r)))
  have hlevel : ∀ r t e, φ r (t, level e) = level e := fun r t e => by
    cases e
    · exact (hφend r t).1
    · exact (hφend r t).2
  have hφd : ∀ r t s, HasDerivAt (fun s => φ r (t, s)) (deriv (fun s => φ r (t, s)) s) s :=
    fun r t s => (((hφ r).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) s).hasDerivAt
  have hbij : ∀ r t, BijOn (fun s => φ r (t, s)) (Icc 0 1) (Icc 0 1) := fun r t =>
    bijOn_Icc_of_deriv_pos (fun s => (hφd r t s).differentiableAt) (hφpos r t)
      (hφend r t).1 (hφend r t).2
  have hext := fun r e => exists_endLine F (hφ r) (fun t => (hbij r t).mapsTo)
    (fun t e => hlevel r t e) e (hφz r e) (hmidsm r) rfl
  choose X hXsm hXmid hXann hXfree using hext
  set Γ : Fin F.graph.ribbons → ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun r =>
    glueEnds (X r false) (mid r) (X r true) with hΓ
  have hΓsm : ∀ r, ContDiff ℝ ∞ (Γ r) := fun r =>
    contDiff_glueEnds (hmidsm r) (hXsm r) (hXmid r)
  have hΓt : ∀ r t, ContDiff ℝ ∞ fun s => Γ r (t, s) := fun r t =>
    (hΓsm r).comp (contDiff_const.prodMk contDiff_id)
  have hΓmid : ∀ r t, ∀ s ∈ Icc (0 : ℝ) 1, Γ r (t, s) = mid r (t, s) := fun r t s hs =>
    glueEnds_of_mem (hXmid r false) hs
  have hstraight : ∀ r e, F.graph.IsFree (r, e) → ∀ t top p v,
      IsVerticalEnd (fun s => F.extendTime.strand r (t, s))
        (fun s => F.extendTime.framing r (t, s)) e top p v →
        IsStraightEnd (fun s => (Γ r (t, s)).1) (fun s => (Γ r (t, s)).2) e top p v := by
    intro r e hb t top p v hv
    have ht : Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) :=
      (continuous_fromEnd e).tendsto' 0 _ (fromEnd_zero e)
    filter_upwards [ht.eventually (eventually_glueEnds (hXmid r) e t)] with τ hτ
    simp only [hΓ, hτ, hXfree r e hb t top p v hv τ, and_self]
  have hQ : ∀ t, ∃ D : Diagram A B, D.shape = ⟨F.graph, F.colouring, fun r s => (Γ r (t, s)).1,
      fun r s => (Γ r (t, s)).2, fun c q => F.extendTime.plaque c (t, q)⟩ ∧ D.IsStraight ∧
      D.figure = (F.extendTime.diagram t trivial).figure := by
    intro t
    let Q : (F.extendTime.diagram t trivial).Reparam :=
      { strand := fun r s => (Γ r (t, s)).1
        framing := fun r s => (Γ r (t, s)).2
        φ := fun r s => φ r (t, s)
        strand_contDiff := fun r => contDiff_fst.comp (hΓt r t)
        framing_contDiff := fun r => contDiff_snd.comp (hΓt r t)
        bijOn := fun r => hbij r t
        φ_zero := fun r => (hφend r t).1
        φ_one := fun r => (hφend r t).2
        strand_eq := fun r s hs => congrArg Prod.fst (hΓmid r t s hs)
        framing_eq := fun r s hs => congrArg Prod.snd (hΓmid r t s hs)
        deriv_eq := fun r s hs => by
          refine ⟨deriv (fun s => φ r (t, s)) s, hφpos r t s, ?_⟩
          have h1 : HasDerivAt (fun s => (mid r (t, s)).1) (deriv (fun s => φ r (t, s)) s •
              deriv ((F.extendTime.diagram t trivial).strand r) (φ r (t, s))) s :=
            HasDerivAt.scomp (g₁ := (F.extendTime.diagram t trivial).strand r) s
              ((((F.extendTime.diagram t trivial).strand_contDiff r).differentiable
                (by simp) _).hasDerivAt) (hφd r t s)
          exact (deriv_eq_of_eqOn_Icc (g₁ := fun s => (Γ r (t, s)).1) zero_lt_one
            ((contDiff_fst.comp (hΓt r t)).differentiable (by simp) s) h1.differentiableAt
            (fun u hu => congrArg Prod.fst (hΓmid r t u hu)) hs).trans h1.deriv
        periodic := fun r hr => by
          obtain ⟨hp, hp'⟩ := (F.extendTime.diagram t trivial).annular_periodic r hr
          have e : Γ r = fun z => (F.extendTime.strand r z, F.extendTime.framing r z) := by
            funext z
            simp only [hΓ, glueEnds, hXann r false hr, hXann r true hr]
            simp only [ite_self, hmid, hφann r hr, Prod.mk.eta]
          simp only [e]
          exact ⟨hp, hp'⟩
        vertical := fun b hb top p v h =>
          (hstraight b.1 b.2 hb t top p v h).isVerticalEnd }
    refine ⟨Q.diagram, rfl, fun b hb => ?_, Q.figure_diagram⟩
    obtain ⟨top, a, ha, hc, hd, hv⟩ := (F.extendTime.diagram t trivial).free_end b hb
    exact ⟨top, a, ha, hc, hd, hstraight b.1 b.2 hb t top a.1 a.2.1 hv⟩
  choose D hD hDs hDfig using hQ
  let F' : Family A B univ :=
    { graph := F.graph
      colouring := F.colouring
      strand := fun r z => (Γ r z).1
      framing := fun r z => (Γ r z).2
      plaque := F.extendTime.plaque
      strand_contDiffOn := fun r => (contDiff_fst.comp (hΓsm r)).contDiffOn
      framing_contDiffOn := fun r => (contDiff_snd.comp (hΓsm r)).contDiffOn
      plaque_contDiffOn := F.extendTime.plaque_contDiffOn
      exists_diagram := fun t _ => ⟨D t, hD t⟩ }
  refine ⟨F', fun t ht => ?_, fun t ht => ?_⟩ <;> rw [← F'.eq_diagram ht (hD t)]
  · exact hDs t
  · exact hDfig t

end Families

/-- A diagram has a constant family over `[0, 1]`. -/
theorem exists_family_const (D : Diagram A B) :
    ∃ F : Diagram.Family A B (Icc (0 : ℝ) 1), ∀ t ht, F.diagram t ht = D := by
  let F : Diagram.Family A B (Icc (0 : ℝ) 1) :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => D.strand r z.2
      framing := fun r z => D.framing r z.2
      plaque := fun c z => D.plaque c z.2
      strand_contDiffOn := fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
      framing_contDiffOn := fun r => ((D.framing_contDiff r).comp contDiff_snd).contDiffOn
      plaque_contDiffOn := fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn
      exists_diagram := fun _ _ => ⟨D, rfl⟩ }
  exact ⟨F, fun t ht => (F.eq_diagram (D := D) ht rfl).symm⟩

end Diagrams

end LatticeConjectures.Skein
