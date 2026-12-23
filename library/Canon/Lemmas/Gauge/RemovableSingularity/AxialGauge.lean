/-
Transport along parallel lines and the derivatives of a form in an axial gauge.
-/
import Canon.Lemmas.Analysis.LineTransport
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Gauge.RadialGauge.Bounds

/-!
# The axial gauge

On a set which contains with every point its segment along a fixed vector `e` to a level set, the
transport along these segments gives a gauge in which the component along `e` vanishes.  The
derivatives along `e` of the other components are then components of the curvature, so bounds on
the covariant derivatives of the curvature bound all their derivatives.

## Main results

* `Gauge.RemovableSingularity.exists_verticalTransport`: transport along parallel lines.
* `Gauge.RemovableSingularity.exists_bound_of_vertical`: all derivatives of a form from its
  derivative along the lines.
-/

open Set Metric Filter Topology Module
open Gauge.RadialGauge
open scoped ContDiff

noncomputable section

universe u

namespace Gauge.RemovableSingularity

section Transport

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {D : Set E} {e : E} {ℓ : E →L[ℝ] ℝ} {c : ℝ}

/-- **Transport along parallel lines.**  If the set `D` contains with every point its segment
along `e` to the level `ℓ = c`, then `∂ₑu = -(A u)` has a smooth solution on `D` which is one on
that level. -/
theorem exists_verticalTransport (hD : IsOpen D) (hℓ : ℓ e = 1)
    (hseg : ∀ x ∈ D, ∀ τ ∈ uIcc c (ℓ x), x + (τ - ℓ x) • e ∈ D) {A : E → 𝔸}
    (hA : ContDiffOn ℝ ∞ A D) :
    ∃ u : E → 𝔸, ContDiffOn ℝ ∞ u D ∧ (∀ x ∈ D, fderiv ℝ u x e = -(A x * u x)) ∧
      ∀ x ∈ D, ℓ x = c → u x = 1 := by
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  set O : Set (E × 𝔸) := D ×ˢ univ with hO
  have hOo : IsOpen O := hD.prod isOpen_univ
  set L : E × 𝔸 → E →L[ℝ] E × 𝔸 := fun q =>
    (ContinuousLinearMap.id ℝ E).prod (ℓ.smulRight (-(A q.1 * q.2))) with hL
  have hLs : ContDiffOn ℝ ∞ L O := contDiffOn_clm_apply.2 fun v => by
    have h1 : ContDiffOn ℝ ∞ (fun q : E × 𝔸 => A q.1) O :=
      hA.comp contDiff_fst.contDiffOn fun q hq => hq.1
    exact contDiffOn_const.prodMk ((h1.mul contDiff_snd.contDiffOn).neg.const_smul (ℓ v))
  set w : E → E := fun x => (ℓ x - c) • e with hw
  set u : E → 𝔸 := fun x => (LineTransport.endPoint O L (x - w x, 1) (w x)).2 with hu
  have key : ∀ x ∈ D, ∃ H : ℝ → 𝔸, ∃ ε > 0, H 0 = 1 ∧
      HasDerivAt H (-(A x * H (ℓ x - c))) (ℓ x - c) ∧
      (∀ σ : ℝ, |σ| < ε → u (x + σ • e) = H (ℓ x - c + σ)) ∧ ContDiffAt ℝ ∞ u x := by
    intro x hx
    set h := ℓ x - c with hh
    set p := x - h • e with hp
    set S : Set ℝ := {τ | p + τ • e ∈ D} with hS
    have hSo : IsOpen S := hD.preimage (by fun_prop : Continuous fun τ : ℝ => p + τ • e)
    have hsub : uIcc (0 : ℝ) h ⊆ S := fun τ hτ => by
      have h1 : c + τ ∈ uIcc c (ℓ x) := by
        simpa [hh, add_comm] using mem_image_of_mem (fun z : ℝ => c + z) hτ
      have h2 : p + τ • e = x + (c + τ - ℓ x) • e := by
        rw [hp, hh]
        module
      simpa [hS, h2] using hseg x hx _ h1
    obtain ⟨ε, hε, hthick⟩ := isCompact_uIcc.exists_cthickening_subset_open hSo hsub
    set a' := min 0 h - ε with ha'
    set b' := max 0 h + ε with hb'
    have hab : a' ≤ b' := by rw [ha', hb']; linarith [min_le_max (a := (0 : ℝ)) (b := h)]
    have hJ : Icc a' b' ⊆ S := fun τ hτ => hthick <| by
      refine mem_cthickening_of_dist_le τ (max (min 0 h) (min τ (max 0 h))) ε _
        ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩ ?_
      rw [Real.dist_eq]
      rcases le_total τ (max 0 h) with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (min 0 h) τ with h2 | h2
        · rw [max_eq_right h2, sub_self, abs_zero]; exact hε.le
        · rw [max_eq_left h2, abs_sub_le_iff]; constructor <;> linarith [hτ.1]
      · rw [min_eq_right h1, max_eq_right min_le_max, abs_sub_le_iff]
        constructor <;> linarith [hτ.2]
    have hω : Continuous fun τ : ℝ => -A (p + (projIcc a' b' hab τ : ℝ) • e) :=
      (hA.continuousOn.comp_continuous
        (continuous_const.add ((continuous_subtype_val.comp continuous_projIcc).smul
          continuous_const)) fun τ => hJ (projIcc a' b' hab τ).2).neg
    obtain ⟨H, hH0, hH⟩ := LinearEquationLine.exists_solution hω
    have hd : ∀ τ ∈ Icc a' b', HasDerivAt H (-(A (p + τ • e) * H τ)) τ := fun τ hτ => by
      simpa [projIcc_of_mem hab hτ] using hH τ
    have hcurve : ∀ σ : ℝ, |σ| < ε → LineTransport.IsCurve O L ((h + σ) • e)
        fun t => (p + (t * (h + σ)) • e, H (t * (h + σ))) := by
      intro σ hσ t ht
      obtain ⟨hσ1, hσ2⟩ := abs_lt.1 hσ
      have hmem : t * (h + σ) ∈ Icc a' b' := by
        rw [ha', hb']
        rcases le_total 0 (h + σ) with h1 | h1
        · constructor
          · nlinarith [ht.1, mul_nonneg ht.1 h1, min_le_left (0 : ℝ) h]
          · nlinarith [mul_le_mul_of_nonneg_right ht.2 h1, le_max_right (0 : ℝ) h]
        · constructor
          · nlinarith [mul_le_mul_of_nonpos_right ht.2 h1, min_le_right (0 : ℝ) h]
          · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 h1, le_max_left (0 : ℝ) h]
      refine ⟨⟨hJ hmem, mem_univ _⟩, ?_⟩
      refine (((((hasDerivAt_id t).mul_const (h + σ)).smul_const e).const_add p).prodMk
        ((hd _ hmem).scomp t ((hasDerivAt_id t).mul_const (h + σ)))).congr_deriv ?_
      simp [hL, hℓ]
    have hval : ∀ σ : ℝ, |σ| < ε → u (x + σ • e) = H (h + σ) := by
      intro σ hσ
      have hw' : w (x + σ • e) = (h + σ) • e := by
        simp only [hw, hh, map_add, map_smul, hℓ, smul_eq_mul, mul_one]
        congr 1
        ring
      have hp' : x + σ • e - w (x + σ • e) = p := by rw [hw', hp]; module
      show (LineTransport.endPoint O L (x + σ • e - w (x + σ • e), 1) (w (x + σ • e))).2 = _
      rw [hp', hw', LineTransport.endPoint_eq hOo hLs (hcurve σ hσ) (x := (p, 1)) (by simp [hH0])]
      simp
    refine ⟨H, ε, hε, hH0, ?_, hval, ?_⟩
    · have hin : h ∈ Icc a' b' := ⟨by rw [ha']; linarith [min_le_right (0 : ℝ) h],
        by rw [hb']; linarith [le_max_right (0 : ℝ) h]⟩
      have := hd h hin
      rwa [hp, sub_add_cancel] at this
    · have hc0 := hcurve 0 (by simpa using hε)
      have h2 := LineTransport.contDiffAt_endPoint hOo hLs hc0
      simp only [zero_mul, zero_smul, add_zero, hH0] at h2
      have hws : ContDiff ℝ ∞ w := (ℓ.contDiff.sub contDiff_const).smul contDiff_const
      have hin : ContDiff ℝ ∞ fun y => ((y - w y, (1 : 𝔸)), w y) :=
        ((contDiff_id.sub hws).prodMk contDiff_const).prodMk hws
      have he : ((p, (1 : 𝔸)), h • e) = ((x - w x, (1 : 𝔸)), w x) := rfl
      rw [he] at h2
      exact (ContDiffAt.comp x h2 hin.contDiffAt).snd
  refine ⟨u, fun x hx => ?_, fun x hx => ?_, fun x hx hxc => ?_⟩
  · obtain ⟨-, -, -, -, -, -, hsm⟩ := key x hx
    exact hsm.contDiffWithinAt
  · obtain ⟨H, ε, hε, -, hd, hval, hsm⟩ := key x hx
    have hev : (fun σ : ℝ => H (ℓ x - c + σ)) =ᶠ[𝓝 0] fun σ => u (x + σ • e) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hε] with σ hσ
      exact (hval σ (by simpa [Real.dist_eq] using hσ)).symm
    have h1 : HasDerivAt (fun σ : ℝ => u (x + σ • e)) (fderiv ℝ u x e) 0 := by
      have hux : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
        simpa using (hsm.differentiableAt (by simp)).hasFDerivAt
      simpa [Function.comp_def] using
        hux.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
    have h2 : HasDerivAt (fun σ : ℝ => H (ℓ x - c + σ)) (-(A x * H (ℓ x - c))) 0 :=
      HasDerivAt.comp_const_add (ℓ x - c) 0 (by simpa using hd)
    have h0 : u x = H (ℓ x - c) := by simpa using hval 0 (by simpa using hε)
    rw [h0, h1.unique (h2.congr_of_eventuallyEq hev.symm)]
  · obtain ⟨H, ε, hε, h0, -, hval, -⟩ := key x hx
    simpa [hxc, h0] using hval 0 (by simpa using hε)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸] in
/-- A function killed by the right action of the coefficient is constant on the values of a
solution of the transport. -/
theorem apply_eq_of_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hℓ : ℓ e = 1)
    (hseg : ∀ x ∈ D, ∀ τ ∈ uIcc c (ℓ x), x + (τ - ℓ x) • e ∈ D) {A u : E → 𝔸}
    (hu : ∀ x ∈ D, DifferentiableAt ℝ u x) (hd : ∀ x ∈ D, fderiv ℝ u x e = -(A x * u x))
    (h1 : ∀ x ∈ D, ℓ x = c → u x = 1) {φ : 𝔸 → F} (hφ : Differentiable ℝ φ)
    (hinv : ∀ x ∈ D, fderiv ℝ φ (u x) (A x * u x) = 0) {x : E} (hx : x ∈ D) :
    φ (u x) = φ 1 := by
  have hder : ∀ τ ∈ uIcc c (ℓ x),
      HasDerivWithinAt (fun τ : ℝ => φ (u (x + (τ - ℓ x) • e))) 0 (uIcc c (ℓ x)) τ := by
    intro τ hτ
    have hy := hseg x hx τ hτ
    have hγ : HasDerivAt (fun t : ℝ => x + (t - ℓ x) • e) e τ := by
      simpa using (((hasDerivAt_id τ).sub_const (ℓ x)).smul_const e).const_add x
    have := ((hφ _).hasFDerivAt.comp_hasDerivAt τ
      ((hu _ hy).hasFDerivAt.comp_hasDerivAt τ hγ))
    simpa [Function.comp_def, hd _ hy, hinv _ hy] using this.hasDerivWithinAt
      (s := uIcc c (ℓ x))
  have h := (convex_uIcc c (ℓ x)).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun τ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, sub_self, zero_smul, add_zero] at h
  rw [h, h1 _ (hseg x hx c left_mem_uIcc) (by simp [hℓ])]

end Transport

section Bounds

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
/-- A derivative along a fixed vector commutes with the iterated derivatives. -/
theorem fderiv_iteratedFDeriv_apply {O : Set E} (hO : IsOpen O) {f : E → V}
    (hf : ContDiffOn ℝ ∞ f O) (v : E) :
    ∀ k : ℕ, ∀ x ∈ O, fderiv ℝ (iteratedFDeriv ℝ k f) x v =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
    rfl
  | succ k ih =>
    intro x hx
    set g := iteratedFDeriv ℝ k f with hg
    have hcg : ContDiffAt ℝ 2 g x :=
      ((hf.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := ∞) le_rfl).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hcg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fderiv ℝ g) x v =
        fderiv ℝ (iteratedFDeriv ℝ k fun y => fderiv ℝ f y v) x := by
      rw [← (eventuallyEq_of_mem (hO.mem_nhds hx) ih).fderiv_eq]
      ext z : 1
      rw [fderiv_clm_apply hdg (differentiableAt_const _)]
      simp [(hcg.isSymmSndFDerivAt (by simp)).eq v z]
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ← hg]
    rw [show fderiv ℝ (_ ∘ fderiv ℝ g) x = _ from
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm.comp_fderiv]
    exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm h1

variable {κ : Type*} [Fintype κ] (b : Basis κ ℝ E) {O D K : Set E} {e : E} {ℓ : E →L[ℝ] ℝ}
  {c L : ℝ}

/-- **All derivatives from the derivative along the lines.**  The members of level zero of `T`
are the derivatives along `e` of the components `a`, and the derivatives of every member along
the basis are the next members plus `β (a, ·)`.  Bounded members, level by level, and a compact
level set give bounds on all derivatives of `a` on `D`. -/
theorem exists_bound_of_vertical (β : V →L[ℝ] V →L[ℝ] V) (hO : IsOpen O) (hD : IsOpen D)
    (hDO : D ⊆ O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hseg : ∀ x ∈ D, ∀ τ ∈ uIcc c (ℓ x), x + (τ - ℓ x) • e ∈ D)
    (hstart : ∀ x ∈ D, x + (c - ℓ x) • e ∈ K) (hlen : ∀ x ∈ D, |ℓ x - c| ≤ L)
    {a : κ → E → V} (ha : ∀ p, ContDiffOn ℝ ∞ (a p) O) {ι : Type*} {T : ι → E → V}
    (hT : ∀ i, ContDiffOn ℝ ∞ (T i) O) {lev : ι → ℕ} {succ : ι → κ → ι}
    (hlev : ∀ i p, lev (succ i p) = lev i + 1) {root : κ → ι} (hroot : ∀ p, lev (root p) = 0)
    (heq : ∀ i p, ∀ y ∈ D, fderiv ℝ (T i) y (b p) = T (succ i p) y + β (a p y) (T i y))
    (hvert : ∀ p, ∀ y ∈ D, fderiv ℝ (a p) y e = T (root p) y)
    {M : ℕ → ℝ} (hM : ∀ i, ∀ y ∈ D, ‖T i y‖ ≤ M (lev i)) (k : ℕ) :
    ∃ C, ∀ p, ∀ m < k, ∀ x ∈ D, ‖iteratedFDeriv ℝ m (a p) x‖ ≤ C := by
  induction k with
  | zero => exact ⟨0, fun p m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨C, hC⟩ := exists_bound_of_fderiv_eq b β M A ι k 0
    have hTk : ∀ p, ∀ x ∈ D, ‖iteratedFDeriv ℝ k (T (root p)) x‖ ≤ C := by
      intro p x hx
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hx)
      let χ : ContDiffBump x := ⟨ε / 2, ε, by linarith, by linarith⟩
      have hsub : ball x (ε / 2) ⊆ D := fun y hy => hball (mem_closedBall.2 (by
        rw [mem_ball] at hy; linarith))
      have hcut : ∀ (f : E → V), ∀ y ∈ ball x (ε / 2), (fun z => χ z • f z) =ᶠ[𝓝 y] f :=
        fun f y hy => bump_smul_eventuallyEq χ f hy
      have hxb : x ∈ ball x (ε / 2) := mem_ball_self (by linarith)
      rw [← ((hcut (T (root p)) x hxb).iteratedFDeriv ℝ k).eq_of_nhds]
      refine hC (ball x (ε / 2)) (fun i y => χ y • T i y) (fun e y => χ y • a e y) lev succ
        isOpen_ball (fun i => contDiff_bump_smul χ hD hball ((hT i).mono hDO))
        (fun e => contDiff_bump_smul χ hD hball ((ha e).mono hDO)) hlev (fun i q y hy => ?_)
        (fun i y hy => ?_) (fun q m hm y hy => ?_) _ (hroot p) k le_rfl x hxb
      · simp only [(hcut _ y hy).fderiv_eq, (hcut _ y hy).eq_of_nhds, heq i q y (hsub hy)]
      · rw [(hcut _ y hy).eq_of_nhds]
        exact hM i y (hsub hy)
      · rw [((hcut (a q) y hy).iteratedFDeriv ℝ m).eq_of_nhds]
        exact hA q m hm y (hsub hy)
    have hdk : ∀ p, ∀ y ∈ O, DifferentiableAt ℝ (iteratedFDeriv ℝ k (a p)) y := fun p y hy =>
      ((ha p).contDiffAt (hO.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    have hB : ∀ p, ∃ B, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (a p) y‖ ≤ B := fun p =>
      hK.exists_bound_of_continuousOn fun y hy =>
        (hdk p y (hKO hy)).continuousAt.continuousWithinAt
    choose B hB using hB
    refine ⟨max A ((∑ p, |B p|) + |C| * |L|), fun p m hm x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact (hA p m hm x hx).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    set γ : ℝ → E := fun τ => x + (τ - ℓ x) • e
    have hder : ∀ τ ∈ uIcc c (ℓ x), HasDerivWithinAt (fun τ => iteratedFDeriv ℝ m (a p) (γ τ))
        (fderiv ℝ (iteratedFDeriv ℝ m (a p)) (γ τ) e) (uIcc c (ℓ x)) τ := by
      intro τ hτ
      have hy : γ τ ∈ O := hDO (hseg x hx τ hτ)
      have hγ : HasDerivAt γ e τ := by
        show HasDerivAt (fun t : ℝ => x + (t - ℓ x) • e) e τ
        simpa using (((hasDerivAt_id τ).sub_const (ℓ x)).smul_const e).const_add x
      exact ((hdk p _ hy).hasFDerivAt.comp_hasDerivAt τ hγ).hasDerivWithinAt
    have hbound : ∀ τ ∈ uIcc c (ℓ x),
        ‖fderiv ℝ (iteratedFDeriv ℝ m (a p)) (γ τ) e‖ ≤ |C| := by
      intro τ hτ
      have hy : γ τ ∈ D := hseg x hx τ hτ
      rw [fderiv_iteratedFDeriv_apply hD ((ha p).mono hDO) e m _ hy,
        ((eventuallyEq_of_mem (hD.mem_nhds hy) (hvert p)).iteratedFDeriv ℝ m).eq_of_nhds]
      exact (hTk p _ hy).trans (le_abs_self _)
    have h := (convex_uIcc c (ℓ x)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      left_mem_uIcc right_mem_uIcc
    have h0 : γ (ℓ x) = x := by simp [γ]
    rw [h0] at h
    refine (norm_le_insert' _ (iteratedFDeriv ℝ m (a p) (γ c))).trans (add_le_add ?_ ?_)
    · exact (hB p _ (hstart x hx)).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun p => |B p|) (fun q _ => abs_nonneg _)
          (Finset.mem_univ p)))
    · exact h.trans (mul_le_mul_of_nonneg_left
        ((hlen x hx).trans (le_abs_self L)) (abs_nonneg C))

end Bounds

end Gauge.RemovableSingularity
