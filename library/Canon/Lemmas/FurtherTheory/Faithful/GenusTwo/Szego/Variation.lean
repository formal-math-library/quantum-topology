/-
The variation of the Szegő kernel with the representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Diagonal
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Pole
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# The variation of the Szegő kernel

The Szegő kernel recovers a form of weight one from its `∂̄` and its poles.  Applied to the change
of the kernel itself, when the representation changes by a cocycle, this expresses the derivative
of the kernel by an integral over the surface.

## Main results

* `FurtherTheory.Faithful.IsSzegoKernel.eq_sum_add_integral`: the formula of Cauchy.
* `FurtherTheory.Faithful.IsSzegoFamily.fderiv_kernel`: the variation of the kernel.
* `FurtherTheory.Faithful.IsSzegoFamily.fderiv_szegoDiagonal`: the variation of its constant term on
  the diagonal.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {χ : ℂ → ℝ} {z w : ℂ}

/-- A matrix is holomorphic when its entries are. -/
theorem analyticAt_matrix {M : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) z) : AnalyticAt ℂ M z := by
  have h : M = fun z => ∑ i, ∑ j, M z i j • Matrix.single i j (1 : ℂ) := funext fun z => by
    refine (Matrix.matrix_eq_sum_single (M z)).trans ?_
    simp [Matrix.smul_single]
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hM i j).smul analyticAt_const

/-- Holomorphic functions are smooth over the reals. -/
theorem contDiffAt_real_of_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {f : ℂ → V} (hf : AnalyticAt ℂ f z) {n : WithTop ℕ∞} : ContDiffAt ℝ n f z :=
  hf.contDiffAt.restrict_scalars ℝ

/-- **The formula of Cauchy**: the Szegő kernel recovers a form of weight one from its `∂̄` and its
simple poles. -/
theorem IsSzegoKernel.eq_sum_add_integral (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hz : z ∈ upperHalfPlaneSet) {F : Finset ℂ}
    (hFU : ∀ p ∈ F, p ∈ upperHalfPlaneSet) (hzF : z ∉ F)
    (hF : ∀ p ∈ insert z F, ∀ γ, moebius (ι γ) p ∈ insert z F → γ = 1)
    {f g D : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ x ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) x ∉ insert z F) →
      ContDiffAt ℝ 1 f x ∧ D x = dzbar f x)
    (hinv : ∀ x ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) x ∉ insert z F) → ∀ γ,
      f (moebius (ι γ) x) = automorphyFactor (ι γ) x • ((ρ γ).1 * f x))
    (hg : ContDiffAt ℝ 1 g z) (hfg : f =ᶠ[𝓝[≠] z] g) (hc : ∀ p ∈ F, ContDiffAt ℝ 1 (c p) p)
    (hfc : ∀ p ∈ F, ∀ᶠ x in 𝓝[≠] p, f x = (x - p)⁻¹ • c p x) :
    Integrable (fun x => χ x • (S z x * D x)) ∧
      g z = ∑ p ∈ F, S z p * c p p + (π : ℂ)⁻¹ • ∫ x, χ x • (S z x * D x) := by
  have hSa : ∀ {x : ℂ}, x ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) x ≠ z) →
      AnalyticAt ℂ (S z) x := fun {x} hx hn => analyticAt_matrix fun i j =>
    hS.analyticAt_right h hz hx hn i j
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_right hz
  have hB' : ContDiffAt ℝ 1 B z := contDiffAt_real_of_analyticAt (analyticAt_matrix hB)
  have hFz : ∀ p ∈ F, ∀ γ, moebius (ι γ) p ≠ z := fun p hp γ he => hzF (by
    have h1 := hF p (Finset.mem_insert_of_mem hp) γ (he ▸ Finset.mem_insert_self z F)
    rw [h1, map_one, moebius_one (hFU p hp)] at he
    exact he ▸ hp)
  let c' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p x =>
    if p = z then -g x + (x - z) • (B x * g x) else S z x * c p x
  have hne : ∀ p ∈ F, p ≠ z := fun p hp he => hzF (he ▸ hp)
  have key := hχ.integral_eq_residue h (F := insert z F) (a := fun x => S z x * f x)
    (D := fun x => S z x * D x) (c := c')
    (fun p hp => (Finset.mem_insert.1 hp).elim (fun he => he ▸ hz) (hFU p)) hF
    (fun x hx hn => ?_) (fun x hx hn γ => ?_) (fun p hp => ?_) fun p hp => ?_
  · refine ⟨key.1, ?_⟩
    rw [key.2, Finset.sum_insert hzF, smul_smul, mul_neg, inv_mul_cancel₀ (by simp), neg_one_smul]
    have h1 : ∑ p ∈ F, c' p p = ∑ p ∈ F, S z p * c p p :=
      Finset.sum_congr rfl fun p hp => if_neg (hne p hp)
    have h2 : c' z z = -g z := by simp [c']
    rw [h1, h2]
    abel
  · have h1 := hSa hx fun γ he => hn γ (he ▸ Finset.mem_insert_self z F)
    obtain ⟨h2, h3⟩ := hf x hx hn
    exact ⟨(contDiffAt_real_of_analyticAt h1).mul h2, by
      rw [h3, dzbar_mul h1.differentiableAt (h2.differentiableAt one_ne_zero)]⟩
  · have h1 := automorphyFactor_ne_zero (ι γ) hx
    have h2 : star (ρ γ).1 * (ρ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
    rw [hinv x hx hn γ, hS.right γ z hz x hx, deriv_moebius_eq _ hx, smul_mul_smul_comm, mul_assoc,
      ← mul_assoc (star _), h2, one_mul, smul_smul, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 h1),
      one_smul]
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simp only [c', if_pos]
      exact hg.neg.add ((contDiffAt_id.sub contDiffAt_const).smul (hB'.mul hg))
    · simp only [c', if_neg (hne p hp)]
      exact (contDiffAt_real_of_analyticAt (hSa (hFU p hp) (hFz p hp))).mul (hc p hp)
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · filter_upwards [hBS, hfg, self_mem_nhdsWithin] with x h1 h2 h3
      simp only [c', if_pos]
      rw [h1, h2, add_mul, smul_mul_assoc, one_mul, smul_add, smul_neg, smul_smul,
        inv_mul_cancel₀ (sub_ne_zero.2 h3), one_smul, ← neg_sub x p, inv_neg, neg_smul]
    · filter_upwards [hfc p hp] with x h1
      simp only [c', if_neg (hne p hp)]
      rw [h1, mul_smul_comm]

namespace IsSzegoFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q₀ v : P}
  {F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- The derivative of the Szegő kernel in the parameter, corrected by an infinitesimal change of
gauge `p`. -/
def defect (S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (q₀ v : P) (p : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (w x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fderiv ℝ (fun q => S q x w) q₀ v - p x * S q₀ x w + S q₀ x w * p w

/-- Off the pole the defect is smooth, and its `∂̄` comes from that of `p`. -/
theorem dzbar_defect (hS : IsSzegoFamily (fun _ => ι) F S q₀) (h : IsProperCocompact ι)
    (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z) :
    ContDiffAt ℝ 1 (defect S q₀ v p w) z ∧
      -(dzbar p z * S q₀ z w) = dzbar (defect S q₀ v p w) z := by
  have hu : ContDiffAt ℝ ∞ (fun y : P × ℂ => S y.1 y.2 w) (q₀, z) :=
    ContDiffAt.comp (g := fun y : P × ℂ × ℂ => S y.1 y.2.1 y.2.2)
      (f := fun y : P × ℂ => (y.1, y.2, w)) (q₀, z) (hS.contDiffAt z hz w hw hn) (by fun_prop)
  have hT := contDiffAt_fderiv_param hu v
  have hhol : ∀ {q}, IsSzegoKernel ι (F q) (S q) → AnalyticAt ℂ (fun x => S q x w) z := fun hq =>
    analyticAt_matrix (hq.analyticAt_left h hz hw hn)
  have hT0 : dzbar (fun x => fderiv ℝ (fun q => S q x w) q₀ v) z = 0 := by
    rw [← (fderiv_dz_comm hu v).2]
    have h0 : (fun q => dzbar (fun x => S q x w) z) =ᶠ[𝓝 q₀] fun _ => 0 :=
      hS.isSzegoKernel.mono fun q hq => dzbar_eq_zero_of_differentiableAt (hhol hq).differentiableAt
    rw [h0.fderiv_eq]
    simp
  have hpz := hp.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hS0 := hhol hS.isSzegoKernel.self_of_nhds
  have hS1 : ContDiffAt ℝ ∞ (fun x => S q₀ x w) z := contDiffAt_real_of_analyticAt hS0
  have dT : DifferentiableAt ℝ (fun x => fderiv ℝ (fun q => S q x w) q₀ v) z :=
    hT.differentiableAt (by simp)
  have dp := hpz.differentiableAt (by simp)
  have dS := hS1.differentiableAt (by simp)
  have dM : DifferentiableAt ℝ (fun x => p x * S q₀ x w) z := dp.mul dS
  have dM' : DifferentiableAt ℝ (fun x => (-1 : ℂ) • (p x * S q₀ x w)) z := dM.fun_const_smul _
  have dN : DifferentiableAt ℝ (fun x => S q₀ x w * p w) z := dS.mul_const _
  refine ⟨((hT.sub (hpz.mul hS1)).add (hS1.mul contDiffAt_const)).of_le (by norm_cast), ?_⟩
  have h1 : defect S q₀ v p w = (fun x => fderiv ℝ (fun q => S q x w) q₀ v) +
      ((fun x => (-1 : ℂ) • (p x * S q₀ x w)) + fun x => S q₀ x w * p w) := by
    funext x
    simp [defect, sub_eq_add_neg, add_assoc]
  rw [h1, (dz_add dT (dM'.add dN)).2, hT0, (dz_add dM' dN).2, (dz_const_smul _ dM).2,
    (dz_mul dp dS).2, dzbar_eq_zero_of_differentiableAt hS0.differentiableAt,
    dzbar_eq_zero_of_differentiableAt (hS0.differentiableAt.mul_const _)]
  simp

/-- The defect is a form of weight one. -/
theorem defect_moebius (hS : IsSzegoFamily (fun _ => ι) F S q₀) {γ : Γ}
    (hF : DifferentiableAt ℝ (fun q => (F q γ).1) q₀)
    (hp : p (moebius (ι γ) z) * (F q₀ γ).1 =
      fderiv ℝ (fun q => (F q γ).1) q₀ v + (F q₀ γ).1 * p z)
    (hw : w ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z) :
    defect S q₀ v p w (moebius (ι γ) z) =
      automorphyFactor (ι γ) z • ((F q₀ γ).1 * defect S q₀ v p w z) := by
  have hu : DifferentiableAt ℝ (fun q => S q z w) q₀ :=
    (ContDiffAt.comp (g := fun y : P × ℂ × ℂ => S y.1 y.2.1 y.2.2) (f := fun q : P => (q, z, w)) q₀
      (hS.contDiffAt z hz w hw hn) (by fun_prop)).differentiableAt (by simp)
  have h1 : (fun q => S q (moebius (ι γ) z) w) =ᶠ[𝓝 q₀]
      fun q => automorphyFactor (ι γ) z • ((F q γ).1 * S q z w) :=
    hS.isSzegoKernel.mono fun q hq => hq.left γ z hz w hw
  have h2 := (hF.hasFDerivAt.mul' hu.hasFDerivAt).const_smul (automorphyFactor (ι γ) z)
  have h3 : fderiv ℝ (fun q => S q (moebius (ι γ) z) w) q₀ v = automorphyFactor (ι γ) z •
      (fderiv ℝ (fun q => (F q γ).1) q₀ v * S q₀ z w +
        (F q₀ γ).1 * fderiv ℝ (fun q => S q z w) q₀ v) := by
    rw [h1.fderiv_eq]
    refine (congrArg (fun L : P →L[ℝ] _ => L v) h2.fderiv).trans ?_
    simp [add_comm]
  rw [defect, h3, hS.isSzegoKernel.self_of_nhds.left γ z hz w hw, mul_smul_comm, ← mul_assoc, hp,
    defect, smul_mul_assoc, ← smul_sub, ← smul_add]
  congr 1
  noncomm_ring

/-- The defect near the pole. -/
theorem exists_defect_eq (hS : IsSzegoFamily (fun _ => ι) F S q₀)
    (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∃ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ 1 g w ∧
      (∀ᶠ x in 𝓝[≠] w, defect S q₀ v p w x = (x - w)⁻¹ • (p w - p x) + g x) ∧
        g w = fderiv ℝ (fun q => szegoDiagonal (S q) w) q₀ v - p w * szegoDiagonal (S q₀) w +
          szegoDiagonal (S q₀) w * p w := by
  obtain ⟨B, hB, hBS⟩ := hS.pole w hw
  have hu : ContDiffAt ℝ ∞ (fun y : P × ℂ => B y.1 y.2 w) (q₀, w) :=
    ContDiffAt.comp (g := fun y : P × ℂ × ℂ => B y.1 y.2.1 y.2.2)
      (f := fun y : P × ℂ => (y.1, y.2, w)) (q₀, w) hB (by fun_prop)
  have hB0 : ContDiffAt ℝ ∞ (fun x => B q₀ x w) w :=
    ContDiffAt.comp (g := fun y : P × ℂ => B y.1 y.2 w) (f := fun x : ℂ => (q₀, x)) w hu
      (by fun_prop)
  have hpw := hp.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  refine ⟨fun x => fderiv ℝ (fun q => B q x w) q₀ v - p x * B q₀ x w + B q₀ x w * p w,
    (((contDiffAt_fderiv_param hu v).sub (hpw.mul hB0)).add (hB0.mul contDiffAt_const)).of_le
      (by norm_cast), ?_, ?_⟩
  · have c1 : ContinuousAt (fun x : ℂ => (q₀, x, w)) w := by fun_prop
    filter_upwards [self_mem_nhdsWithin,
      (c1.eventually hBS.eventually_nhds).filter_mono nhdsWithin_le_nhds] with x hx h1
    have c2 : ContinuousAt (fun q : P => (q, x, w)) q₀ := by fun_prop
    have h2 : (fun q => S q x w) =ᶠ[𝓝 q₀] fun q => (x - w)⁻¹ • 1 + B q x w :=
      (c2.eventually h1).mono fun q hq => hq hx
    have h3 : S q₀ x w = (x - w)⁻¹ • 1 + B q₀ x w := h2.self_of_nhds
    rw [defect, h2.fderiv_eq, fderiv_const_add, h3]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_sub]
    abel
  · have h1 := eventually_szegoDiagonal_eq (((hB.of_le (by norm_cast) :
      ContDiffAt ℝ 1 _ _).eventually (by simp)).mono fun p hp => hp.continuousAt) hBS
    have h2 : (fun q => szegoDiagonal (S q) w) =ᶠ[𝓝 q₀] fun q => B q w w :=
      (Continuous.prodMk_left w).continuousAt.eventually h1
    have h3 : szegoDiagonal (S q₀) w = B q₀ w w := h2.self_of_nhds
    rw [h2.fderiv_eq, h3]

variable (hS : IsSzegoFamily (fun _ => ι) F S q₀) (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
  (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
  (hF : ∀ γ, DifferentiableAt ℝ (fun q => (F q γ).1) q₀)
  (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet)
  (hpF : ∀ γ, ∀ x ∈ upperHalfPlaneSet, p (moebius (ι γ) x) * (F q₀ γ).1 =
    fderiv ℝ (fun q => (F q γ).1) q₀ v + (F q₀ γ).1 * p x)

include hS h hχ hfree hF hp hpF

/-- **The variation of the Szegő kernel** with the representation. -/
theorem fderiv_kernel (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (ι γ) w ≠ z) :
    Integrable (fun x => χ x • (S q₀ z x * dzbar p x * S q₀ x w)) ∧
      fderiv ℝ (fun q => S q z w) q₀ v = p z * S q₀ z w - S q₀ z w * p w -
        (π : ℂ)⁻¹ • ∫ x, χ x • (S q₀ z x * dzbar p x * S q₀ x w) := by
  obtain ⟨g, hg, hgd, -⟩ := hS.exists_defect_eq (v := v) hp hw
  have hzw : z ≠ w := fun he => hn 1 (by rw [map_one, moebius_one hw, he])
  have hn' := forall_moebius_ne_comm hz hn
  have hoff : ∀ {x : ℂ}, (∀ γ, moebius (ι γ) x ∉ ({z, w} : Finset ℂ)) →
      ∀ γ, moebius (ι γ) w ≠ x := fun {x} hx =>
    forall_moebius_ne_comm hw fun γ he => hx γ (by simp [he])
  have hpw := hp.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)
  have key := hS.isSzegoKernel.self_of_nhds.eq_sum_add_integral h hχ hz (F := {w})
    (by simpa using hw) (by simpa using hzw) (fun x hx γ he => ?_) (f := defect S q₀ v p w)
    (g := defect S q₀ v p w) (D := fun x => -(dzbar p x * S q₀ x w))
    (c := fun _ x => (p w - p x) + (x - w) • g x)
    (fun x hx hx' => hS.dzbar_defect h hp hw hx (hoff hx'))
    (fun x hx hx' γ => hS.defect_moebius (hF γ) (hpF γ x hx) hw hx (hoff hx'))
    (hS.dzbar_defect h hp hw hz hn).1 EventuallyEq.rfl
    (fun x hx => ?_) fun x hx => ?_
  · have e : (fun x => χ x • (S q₀ z x * -(dzbar p x * S q₀ x w))) =
        fun x => -(χ x • (S q₀ z x * dzbar p x * S q₀ x w)) := funext fun x => by
      rw [mul_neg, smul_neg, mul_assoc]
    rw [e, integral_neg, smul_neg, Finset.sum_singleton] at key
    refine ⟨by simpa using key.1.neg, ?_⟩
    have h1 := key.2
    simp only [sub_self, zero_smul, add_zero, mul_zero, zero_add] at h1
    rw [defect] at h1
    rw [sub_eq_add_neg, ← h1]
    abel
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx he
    rcases hx with rfl | rfl <;> rcases he with he | he
    exacts [hfree γ _ hz he, absurd he (hn' γ), absurd he (hn γ), hfree γ _ hw he]
  · obtain rfl := Finset.mem_singleton.1 hx
    exact (contDiffAt_const.sub (hpw.of_le (by norm_cast))).add
      ((contDiffAt_id.sub contDiffAt_const).smul hg)
  · obtain rfl := Finset.mem_singleton.1 hx
    filter_upwards [hgd, self_mem_nhdsWithin] with y hy hy'
    rw [hy, smul_add, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hy'), one_smul]

/-- **The variation of the constant term** of the Szegő kernel at a point near which the
infinitesimal change of gauge is holomorphic. -/
theorem fderiv_szegoDiagonal (hz : z ∈ upperHalfPlaneSet) (hp0 : dzbar p =ᶠ[𝓝 z] 0) :
    Integrable (fun x => χ x • (S q₀ z x * dzbar p x * S q₀ x z)) ∧
      fderiv ℝ (fun q => szegoDiagonal (S q) z) q₀ v = dz p z + p z * szegoDiagonal (S q₀) z -
        szegoDiagonal (S q₀) z * p z -
          (π : ℂ)⁻¹ • ∫ x, χ x • (S q₀ z x * dzbar p x * S q₀ x z) := by
  obtain ⟨g, hg, hgd, hgz⟩ := hS.exists_defect_eq (v := v) hp hz
  have hoff : ∀ {x : ℂ}, (∀ γ, moebius (ι γ) x ∉ insert z (∅ : Finset ℂ)) →
      ∀ γ, moebius (ι γ) z ≠ x := fun {x} hx =>
    forall_moebius_ne_comm hz fun γ he => hx γ (by simp [he])
  have hpa : AnalyticAt ℂ p z := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hp0, isOpen_upperHalfPlaneSet.mem_nhds hz] with x hx hxU
    exact differentiableAt_of_dzbar_eq_zero ((hp.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds hxU)).differentiableAt (by simp)) hx
  have hd : AnalyticAt ℂ (dslope p z) z :=
    hpa.elim fun _ hs => ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have key := hS.isSzegoKernel.self_of_nhds.eq_sum_add_integral h hχ hz (F := ∅)
    (by simp) (by simp) (fun x hx γ he => ?_) (f := defect S q₀ v p z)
    (g := fun x => g x - dslope p z x) (D := fun x => -(dzbar p x * S q₀ x z))
    (c := fun _ _ => 0)
    (fun x hx hx' => hS.dzbar_defect h hp hz hx (hoff hx'))
    (fun x hx hx' γ => hS.defect_moebius (hF γ) (hpF γ x hx) hz hx (hoff hx'))
    (hg.sub (contDiffAt_real_of_analyticAt hd)) ?_ (by simp) (by simp)
  · have e : (fun x => χ x • (S q₀ z x * -(dzbar p x * S q₀ x z))) =
        fun x => -(χ x • (S q₀ z x * dzbar p x * S q₀ x z)) := funext fun x => by
      rw [mul_neg, smul_neg, mul_assoc]
    rw [e, integral_neg, smul_neg, Finset.sum_empty, zero_add] at key
    refine ⟨by simpa using key.1.neg, ?_⟩
    have h1 := key.2
    beta_reduce at h1
    have h2 : dz p z = deriv p z :=
      (dz_eq_of_hasFDerivAt (hpa.differentiableAt.hasFDerivAt.restrictScalars ℝ) (b := 0)
        fun v => by rw [ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_zero,
          add_zero]).1
    rw [dslope_same, hgz, ← h2] at h1
    rw [sub_eq_add_neg _ ((π : ℂ)⁻¹ • _), ← h1]
    abel
  · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx he
    exact hfree γ z hz (hx ▸ he)
  · filter_upwards [hgd, self_mem_nhdsWithin] with y hy hy'
    rw [hy, dslope_of_ne _ hy', slope_def_module, ← neg_sub (p y), smul_neg]
    abel

end IsSzegoFamily

end FurtherTheory.Faithful
