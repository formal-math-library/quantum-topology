/-
A kernel with a given expansion solves the system up to a smooth remainder.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Flat
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Recursion
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# The kernel of the parametrix

Let the symbols `E k` solve the recursion of the system `∑ aᵢ ∂ᵢ + b` in a normed algebra, acting
by multiplication from the left, and let `Φ (y, t, u)` have `E k y u` as its Taylor coefficients
at `t = 0`.  Then `K y z = ‖z‖ ^ (-2) • Φ (y, ‖z‖, z / ‖z‖)` has in polar coordinates the
expansion `E`, and the system applied to it in `z` at `y + z` extends smoothly to `z = 0`: in the
polar coordinates it is flat at depth zero by the recursion.

## Main results

* `Gauge.AxelrodSinger.Parametrix.jet_clm_comp`: jets commute with linear maps.
* `Gauge.AxelrodSinger.Parametrix.recursion_sum_eq_zero`: the recursion collected by orders.
* `Gauge.AxelrodSinger.Parametrix.exists_kernel_of_taylor`: the kernel and its remainder.
-/

open Set Filter Gauge.Symbol
open scoped ContDiff Topology Nat

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {W : Type*} [NormedRing W] [NormedAlgebra ℝ W]
  {U : Set (EuclideanSpace ℝ (Fin 3))} {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}

/-- Jets commute with linear maps. -/
theorem jet_clm_comp {n : ℕ} {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) {f : EuclideanSpace ℝ (Fin n) → W₁} (hf : ContDiffOn ℝ ∞ f V)
    (L : W₁ →L[ℝ] W₂) :
    ∀ j, ∀ y ∈ V, ∀ z, jet (fun x => L (f x)) j y z = L (jet f j y z) := by
  intro j
  induction j with
  | zero => intro y _ z; rfl
  | succ j ih =>
    intro y hy z
    show fderiv ℝ (fun x => jet (fun x => L (f x)) j x z) y z = _
    rw [Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (hV.mem_nhds hy) fun x hx => ih x hx z)]
    exact congrArg (fun M => M z) ((L.hasFDerivAt.comp y
      ((isPolySymbol_jet hV hf j).differentiableAt_fst hV hy z).hasFDerivAt).fderiv)

variable {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → W} {b : EuclideanSpace ℝ (Fin 3) → W}
  {E : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W}

/-- **The recursion collected by orders.** -/
theorem recursion_sum_eq_zero (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U)
    (h0 : ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) (E 0) y z = 0)
    (hrec : ∀ k : ℕ, ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) (E (k + 1)) y z =
        -∑ j ∈ Finset.range (k + 1), expansionTerm (fun i y => ContinuousLinearMap.mul ℝ W (a i y))
          (fun y => ContinuousLinearMap.mul ℝ W (b y)) (j + 1) (E (k - j)) y z)
    (N : ℕ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin 3)}
        (hz : z ≠ 0) :
    (∑ i, ∑ j ∈ Finset.range (N + 1), (j ! : ℝ)⁻¹ •
        (jet (a i) j y z * fderiv ℝ (E (N - j) y) z (EuclideanSpace.single i 1))) +
      ∑ j ∈ Finset.range N, (j ! : ℝ)⁻¹ • (jet b j y z * E (N - 1 - j) y z) = 0 := by
  cases N with
  | zero => simpa [dirac, jet] using h0 y hy z hz
  | succ k =>
    have h := hrec k y hy z hz
    simp only [expansionTerm, dirac, Nat.add_sub_cancel, smul_apply,
      jet_clm_comp hU (ha _) (ContinuousLinearMap.mul ℝ W) _ y hy,
      jet_clm_comp hU hb (ContinuousLinearMap.mul ℝ W) _ y hy,
      ContinuousLinearMap.mul_apply', Finset.sum_add_distrib] at h
    rw [Finset.sum_comm, Finset.sum_range_succ' _ (k + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.add_sub_cancel,
      show ∀ i, jet (a i) 0 y z = a i y from fun i => rfl, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul]
    rw [h]
    abel

/-- **The kernel with a prescribed expansion solves the system up to a smooth remainder.** -/
theorem exists_kernel_of_taylor (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U)
    (h0 : ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) (E 0) y z = 0)
    (hrec : ∀ k : ℕ, ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) (E (k + 1)) y z =
        -∑ j ∈ Finset.range (k + 1), expansionTerm (fun i y => ContinuousLinearMap.mul ℝ W (a i y))
          (fun y => ContinuousLinearMap.mul ℝ W (b y)) (j + 1) (E (k - j)) y z)
    (hhom : ∀ k : ℕ, ∀ y ∈ U, ∀ t : ℝ, 0 < t → ∀ z, z ≠ 0 →
      E k y (t • z) = t ^ ((k : ℤ) - 2) • E k y z)
    {Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → W}
    (hΦ : ContDiffOn ℝ ∞ (fun q : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ =>
      Φ q.1 q.2) ((U ×ˢ {0}ᶜ) ×ˢ univ))
    (hT : ∀ p ∈ U ×ˢ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), ∀ k, iteratedDeriv k (Φ p) 0 =
        (k ! : ℝ) • E k p.1 p.2) :
    ∃ (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W)
      (P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → W),
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
        (U ×ˢ {0}ᶜ) ∧
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => R p.1 p.2)
        {p | p.1 ∈ U ∧ p.1 + p.2 ∈ U} ∧
      ContDiffOn ℝ ∞ P {q | q.1 ∈ U ∧ q.2.2 ≠ 0} ∧
      (∀ y ∈ U, ∀ t : ℝ, 0 < t → ∀ u, u ≠ 0 → t ^ 2 • K y (t • u) = P (y, t, u)) ∧
      (∀ y ∈ U, ∀ u, u ≠ 0 → ∀ k, iteratedDeriv k (fun t => P (y, t, u)) 0 = (k ! : ℝ) • E k y u) ∧
      ∀ y ∈ U, ∀ z, z ≠ 0 → y + z ∈ U →
        (∑ i, a i (y + z) * fderiv ℝ (K y) z (EuclideanSpace.single i 1)) + b (y + z) * K y z =
          R y z := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → W := fun q =>
    (‖q.2.2‖ ^ 2)⁻¹ • Φ (q.1, ‖q.2.2‖⁻¹ • q.2.2) (q.2.1 * ‖q.2.2‖) with hP
  set D₀ : Set (EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) := {q | q.1 ∈ U ∧
      q.2.2 ≠ 0} with hD₀
  have hD₀o : IsOpen D₀ :=
    (hU.preimage continuous_fst).inter (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
  have hPs : ContDiffOn ℝ ∞ P D₀ := by
    intro q hq
    have hu : ContDiffAt ℝ ∞
        (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) => ‖q.2.2‖) q :=
      (contDiffAt_snd.snd).norm ℝ hq.2
    have hn : ‖q.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hq.2
    have hdir : ‖q.2.2‖⁻¹ • q.2.2 ≠ 0 := smul_ne_zero (inv_ne_zero hn) hq.2
    have hc : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) =>
        (((q.1, ‖q.2.2‖⁻¹ • q.2.2), q.2.1 * ‖q.2.2‖) :
          (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ)) q :=
      (contDiffAt_fst.prodMk ((hu.inv hn).smul contDiffAt_snd.snd)).prodMk
        (contDiffAt_snd.fst.mul hu)
    have h1 := (hΦ.contDiffAt (((hU.prod isOpen_compl_singleton).prod isOpen_univ).mem_nhds
      (mk_mem_prod (mk_mem_prod hq.1 hdir) (mem_univ (q.2.1 * ‖q.2.2‖))))).comp q hc
    exact (((hu.pow 2).inv (pow_ne_zero 2 hn)).smul h1).contDiffWithinAt
  have hPhom : ∀ y (t : ℝ), 0 < t → ∀ u, u ≠ 0 → P (y, t, u) = t ^ 2 • P (y, 1, t • u) := by
    intro y t ht u hu
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    simp only [hP, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, one_mul]
    congr 1
    · field_simp
    · congr 2
      congr 1
      field_simp
  have hPT : ∀ y ∈ U, ∀ u, u ≠ 0 → ∀ k,
      iteratedDeriv k (fun t => P (y, t, u)) 0 = (k ! : ℝ) • E k y u := by
    intro y hy u hu k
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hw : ‖u‖⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero hn.ne') hu
    have hs : ContDiff ℝ k (Φ (y, ‖u‖⁻¹ • u)) := by
      refine ContDiff.of_le (n := ∞) (contDiffOn_univ.1 ?_)
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      exact hΦ.comp (contDiff_prodMk_right (y, ‖u‖⁻¹ • u)).contDiffOn
        fun s _ => ⟨⟨hy, hw⟩, mem_univ s⟩
    have h1 : (fun t => P (y, t, u)) =
        fun t => (‖u‖ ^ 2)⁻¹ • Φ (y, ‖u‖⁻¹ • u) (‖u‖ * t) := by
      funext t
      simp only [hP]
      rw [mul_comm t]
    rw [h1, iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_comp_const_smul hs ‖u‖]
    have h2 : E k y u = ‖u‖ ^ ((k : ℤ) - 2) • E k y (‖u‖⁻¹ • u) := by
      rw [← hhom k y hy _ hn _ hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    simp only [mul_zero, hT (y, ‖u‖⁻¹ • u) ⟨hy, hw⟩ k, h2, smul_smul]
    congr 1
    rw [zpow_sub₀ hn.ne', zpow_natCast, zpow_ofNat]
    ring
  set D : Set (EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) := {q | q ∈ D₀ ∧
      q.1 + q.2.1 • q.2.2 ∈ U} with hD
  have hDo : IsOpen D := hD₀o.inter (hU.preimage
    (continuous_fst.add ((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd))))
  set Ψ : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → W := fun q =>
    (∑ i, a i (q.1 + q.2.1 • q.2.2) * fderiv ℝ P q (0, 0, e i)) +
      q.2.1 • (b (q.1 + q.2.1 • q.2.2) * P q) with hΨ
  have hx : ∀ f : EuclideanSpace ℝ (Fin 3) → W, ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) =>
        f (q.1 + q.2.1 • q.2.2)) D := fun f hf =>
    hf.comp (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).smul
      (contDiff_snd.comp contDiff_snd))).contDiffOn fun q hq => hq.2
  have hΨs : ContDiffOn ℝ ∞ Ψ D :=
    (ContDiffOn.sum fun i _ => (hx _ (ha i)).mul
      (((hPs.fderiv_of_isOpen hD₀o (by simp)).clm_apply contDiffOn_const).mono
        fun q hq => hq.1)).add
      (((contDiff_fst.comp contDiff_snd).contDiffOn).smul
        ((hx _ hb).mul (hPs.mono fun q hq => hq.1)))
  have hflat : IsFlat D Ψ := by
    refine isFlat_of_iteratedDeriv_eq_zero hDo hΨs fun y u hq N => ?_
    obtain ⟨hy, hu⟩ : y ∈ U ∧ u ≠ 0 := hq.1
    have hline : ∀ (f : EuclideanSpace ℝ (Fin 3) → W), ContDiffOn ℝ ∞ f U →
        ContDiffAt ℝ N (fun t : ℝ => f (y + t • u)) 0 := fun f hf => by
      have h := (hf.contDiffAt (hU.mem_nhds (x := y + (0 : ℝ) • u) (by simpa using hy))).comp
        (0 : ℝ) (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
      exact h.of_le (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
    have hq0 : ((y, 0, u) : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)) ∈ D₀ :=
        ⟨hy, hu⟩
    have hcurve : ContDiffAt ℝ ∞ (fun t : ℝ => ((y, t, u) : EuclideanSpace ℝ (Fin 3) × ℝ
        × EuclideanSpace ℝ (Fin 3))) 0 :=
      contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
    have hPline : ContDiffAt ℝ N (fun t : ℝ => P (y, t, u)) 0 :=
      ((hPs.contDiffAt (hD₀o.mem_nhds hq0)).comp (0 : ℝ) hcurve).of_le
        (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
    have hdP : ∀ i, ContDiffAt ℝ N (fun t : ℝ => fderiv ℝ P (y, t, u) (0, 0, e i)) 0 := fun i =>
      ((((hPs.fderiv_of_isOpen hD₀o (by simp)).clm_apply contDiffOn_const).contDiffAt
        (hD₀o.mem_nhds hq0)).comp (0 : ℝ) hcurve).of_le
          (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))
    have hjet : ∀ (f : EuclideanSpace ℝ (Fin 3) → W), ContDiffOn ℝ ∞ f U → ∀ j,
        iteratedDeriv j (fun t : ℝ => f (y + t • u)) 0 = jet f j y u := fun f hf j => by
      simpa using iteratedDeriv_line hU hf j (y := y) (z := u) (s := 0) (by simpa using hy)
    have hdT : ∀ i k, iteratedDeriv k (fun t : ℝ => fderiv ℝ P (y, t, u) (0, 0, e i)) 0 =
        (k ! : ℝ) • fderiv ℝ (E k y) u (e i) := by
      intro i k
      rw [iteratedDeriv_time hD₀o ((hPs.fderiv_of_isOpen hD₀o (by simp)).clm_apply
        contDiffOn_const) k hq0, timeDeriv_iterate_fderiv hD₀o hPs _ k _ hq0]
      have hH : DifferentiableAt ℝ (timeDeriv^[k] P) (y, 0, u) :=
        ((contDiffOn_timeDeriv_iterate hD₀o hPs k).contDiffAt
          (hD₀o.mem_nhds hq0)).differentiableAt (by simp)
      have hcomp : HasFDerivAt (fun w => timeDeriv^[k] P (y, 0, w))
          ((fderiv ℝ (timeDeriv^[k] P) (y, 0, u)).comp
            ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
              ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
                (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))))) u :=
        hH.hasFDerivAt.comp u
          ((hasFDerivAt_const y u).prodMk ((hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u)))
      have hev : (fun w => timeDeriv^[k] P (y, 0, w)) =ᶠ[𝓝 u]
          fun w => (k ! : ℝ) • E k y w :=
        eventually_of_mem (isOpen_ne.mem_nhds hu) fun w hw => by
          beta_reduce
          rw [← iteratedDeriv_time hD₀o hPs k (show ((y, 0, w) : EuclideanSpace ℝ (Fin 3) × ℝ
              × EuclideanSpace ℝ (Fin 3)) ∈ D₀ from ⟨hy, hw⟩)]
          exact hPT y hy w hw k
      have h := congrArg (fun M => M (e i)) (hcomp.fderiv.symm.trans hev.fderiv_eq)
      rw [show (fun w => (k ! : ℝ) • E k y w) = (k ! : ℝ) • E k y from rfl,
        fderiv_const_smul_field] at h
      simpa using h
    have hterm : ∀ (f : EuclideanSpace ℝ (Fin 3) → W), ContDiffOn ℝ ∞ f U → ∀ (h : ℝ → W),
        ContDiffAt ℝ N h 0 →
        ∀ (c : ℕ → W), (∀ k, iteratedDeriv k h 0 = (k ! : ℝ) • c k) → ∀ M ≤ N,
        iteratedDeriv M (fun t => f (y + t • u) * h t) 0 =
          (M ! : ℝ) • ∑ j ∈ Finset.range (M + 1), (j ! : ℝ)⁻¹ • (jet f j y u * c (M - j)) := by
      intro f hf h hh c hc M hM
      rw [iteratedDeriv_fun_mul ((hline f hf).of_le (by exact_mod_cast hM))
        (hh.of_le (by exact_mod_cast hM)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hjet f hf j, hc, ← nsmul_eq_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      push_cast
      field_simp
    have h2 : iteratedDeriv N (fun t : ℝ => t • (b (y + t • u) * P (y, t, u))) 0 =
        (N ! : ℝ) • ∑ j ∈ Finset.range N, (j ! : ℝ)⁻¹ • (jet b j y u * E (N - 1 - j) y u) := by
      cases N with
      | zero => simp
      | succ M =>
        have := iteratedDerivWithin_smul (mem_univ (0 : ℝ)) uniqueDiffOn_univ
          (n := M + 1) (f := fun t : ℝ => t) (g := fun t => b (y + t • u) * P (y, t, u))
          contDiff_id.contDiffWithinAt ((hline b hb).mul hPline).contDiffWithinAt
        simp only [iteratedDerivWithin_univ, Pi.smul_def', iteratedDeriv_fun_id_zero] at this
        rw [this, Finset.sum_eq_single 1 (fun j _ hj => by simp [hj]) (by simp),
          if_pos rfl, one_smul, Nat.choose_one_right, Nat.add_sub_cancel,
          hterm b hb _ hPline _ (hPT y hy u hu) M (Nat.le_succ M), ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, Nat.factorial_succ, Nat.cast_mul]
    simp only [hΨ]
    rw [iteratedDeriv_fun_add (ContDiffAt.sum fun i _ => (hline _ (ha i)).mul (hdP i))
        (show ContDiffAt ℝ N (fun t : ℝ => t • (b (y + t • u) * P (y, t, u))) 0 from
          contDiffAt_id.smul ((hline b hb).mul hPline)),
      iteratedDeriv_fun_sum fun i _ => (hline _ (ha i)).mul (hdP i), h2,
      Finset.sum_congr rfl fun i _ => hterm _ (ha i) _ (hdP i) _ (hdT i) N le_rfl,
      ← Finset.smul_sum, ← smul_add, recursion_sum_eq_zero hU ha hb h0 hrec N hy hu, smul_zero]
  refine ⟨fun y z => P (y, 1, z), fun y z => polarDescent 3 Ψ (y, z), P, ?_, ?_, hPs, ?_,
    hPT, ?_⟩
  · exact hPs.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun p hp => hp
  · refine hflat.contDiffOn_polarDescent
      ((hU.preimage continuous_fst).inter (hU.preimage (continuous_fst.add continuous_snd)))
      (fun p hp hz => ?_) (fun p hp hz u hu => ?_) 3
    · have hn : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hz
      exact ⟨⟨hp.1, smul_ne_zero (inv_ne_zero hn) hz⟩, by
        simpa [smul_smul, hn] using hp.2⟩
    · exact ⟨⟨hp.1, fun h => by simp [show u = 0 from h] at hu⟩, by simpa using hp.1⟩
  · intro y _ t ht u hu
    rw [hPhom y t ht u hu]
  · intro y hy z hz hyz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    set w := ‖z‖⁻¹ • z with hw
    have hw0 : w ≠ 0 := smul_ne_zero (inv_ne_zero hn.ne') hz
    have hzw : ‖z‖ • w = z := by rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hK : DifferentiableAt ℝ (fun x => P (y, 1, x)) z :=
      ((hPs.comp (s := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (f := fun x =>
          ((y, 1, x) : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3)))
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun x hx => ⟨hy, hx⟩).contDiffAt
            (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
    have hd : ∀ i, fderiv ℝ P (y, ‖z‖, w) (0, 0, e i) =
        ‖z‖ ^ 3 • fderiv ℝ (fun x => P (y, 1, x)) z (e i) := by
      intro i
      have h1 : HasFDerivAt (fun x => P (y, ‖z‖, x)) ((fderiv ℝ P (y, ‖z‖, w)).comp
          ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
            ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))))) w :=
        ((hPs.contDiffAt (hD₀o.mem_nhds (show ((y, ‖z‖, w) : EuclideanSpace ℝ (Fin 3) × ℝ
            × EuclideanSpace ℝ (Fin 3)) ∈ D₀ from
          ⟨hy, hw0⟩))).differentiableAt (by simp)).hasFDerivAt.comp
            (f := fun x =>
              ((y, ‖z‖, x) : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3))) w
            ((hasFDerivAt_const y w).prodMk
              ((hasFDerivAt_const ‖z‖ w).prodMk (hasFDerivAt_id w)))
      have h2 : HasFDerivAt (fun x => ‖z‖ ^ 2 • P (y, 1, ‖z‖ • x))
          (‖z‖ ^ 2 • (fderiv ℝ (fun x => P (y, 1, x)) z).comp
            (‖z‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) w :=
        ((show HasFDerivAt (fun x => P (y, 1, x)) _ (‖z‖ • w) by
          rw [hzw]; exact hK.hasFDerivAt).comp w ((hasFDerivAt_id w).const_smul ‖z‖)).const_smul
          (‖z‖ ^ 2)
      have h := congrArg (fun M => M (e i)) (h1.unique (h2.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ne.mem_nhds hw0) fun x hx => hPhom y _ hn x hx)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        smul_apply, ContinuousLinearMap.id_apply, map_smul, zero_apply] at h
      rw [h, smul_smul]
      ring_nf
    have hΨz : Ψ (y, ‖z‖, w) = ‖z‖ ^ 3 • ((∑ i, a i (y + z) *
        fderiv ℝ (fun x => P (y, 1, x)) z (e i)) + b (y + z) * P (y, 1, z)) := by
      simp only [hΨ, hzw, hd, hPhom y _ hn w hw0, mul_smul_comm, ← Finset.smul_sum, smul_smul,
        smul_add]
      ring_nf
    simp only [polarDescent, if_neg hz, ← hw, hΨz, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 3 hn.ne'), one_smul]
    rfl

end Gauge.AxelrodSinger.Parametrix

end
