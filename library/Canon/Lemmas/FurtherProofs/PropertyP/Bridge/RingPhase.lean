/-
Maps of the ring which turn the second coordinate.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareRing

/-!
# Turning the second coordinate of the ring

The second coordinate of the ring is multiplied by a function with values of modulus one.  If it
only depends on the modulus of the first coordinate, then the frame is turned about the first
coordinate, and the vectors along the ring are sheared.

## Main definitions

* `FurtherProofs.PropertyP.ringShear`: the shear.
* `FurtherProofs.PropertyP.IsPhase b v D`: on the set `D` the function `b` turns with half of the
  speed `v`.
* `FurtherProofs.PropertyP.phaseTurn b`: the second coordinate is divided by the square of `b`.

## Main results

* `FurtherProofs.PropertyP.IsPhase.exists_isPartOn`: the map of the coverings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A shear: the vectors along the ring also turn the second coordinate with the speed `v`. -/
def ringShear (v : ℝ) (q : ℂ × ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, -(v * (q.1⁻¹.re * q.2.im)), v * (q.1⁻¹.re * q.2.re);
    0, 1, v * (q.1⁻¹.im * q.2.im), -(v * (q.1⁻¹.im * q.2.re)); 0, 0, 1, 0; 0, 0, 0, 1]

@[simp] theorem ringShear_zero (q : ℂ × ℂ) : ringShear 0 q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringShear]

@[simp] theorem det_ringShear (v : ℝ) (q : ℂ × ℂ) : (ringShear v q).det = 1 := by
  simp [ringShear, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

theorem contDiffAt_ringShear {p : ℝ × (ℂ × ℂ)} (hp : p.2.1 ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => ringShear p.1 p.2 i j) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => p.2.1⁻¹) p :=
    ContDiffAt.inv (contDiff_fst.comp contDiff_snd).contDiffAt hp
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => p.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have key {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiffAt ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => p.1 * (f p.2.1⁻¹ * g p.2.2)) p :=
    contDiffAt_fst.mul ((hf.contDiffAt.comp p h1).mul (hg.contDiffAt.comp p h2))
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fin_cases i <;> fin_cases j <;> first
    | exact contDiffAt_const
    | exact (key hre him).neg
    | exact key hre hre
    | exact key him him
    | exact (key him hre).neg

/-- On the open set `D` the function `b` has values of modulus one and turns, along the ring, with
half of the speed `v` in the negative direction. -/
structure IsPhase (b : ℂ × ℂ → ℂ) (v : ℂ × ℂ → ℝ) (D : Set (ℂ × ℂ)) : Prop where
  isOpen : IsOpen D
  congr {p q : ℂ × ℂ} : p.1 = q.1 → ‖p.2‖ = ‖q.2‖ → b p = b q
  exists_eq {q : ℂ × ℂ} : q ∈ D → ∃ (d : ℂ) (ψ : ℝ → ℝ), ‖d‖ = 1 ∧ ContDiff ℝ ∞ ψ ∧
    deriv ψ (ringLog q) = v q ∧
      b =ᶠ[𝓝 q] fun p => d * Complex.exp ((-(ψ (ringLog p) / 2) : ℝ) * Complex.I)

/-- The second coordinate is divided by the square of `b`. -/
def phaseTurn (b : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ × ℂ := (q.1, (b q ^ 2)⁻¹ * q.2)

theorem hasFDerivAt_ringLog {q : ℂ × ℂ} (hq : q.1 ≠ 0) : HasFDerivAt ringLog
    (Complex.reCLM ∘L .mul ℝ ℂ q.1⁻¹ ∘L .fst ℝ ℂ ℂ) q := by
  have h := (((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.log (by positivity)).const_smul
    (1 / 2 : ℝ)).comp q hasFDerivAt_fst
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p => ?_)
  · ext η
    · have hn := Complex.normSq_eq_norm_sq q.1
      simp [Complex.inner, Complex.inv_re, Complex.inv_im, hn]
      ring
    · simp
  · simp [Real.log_pow, ringLog]

namespace IsPhase

variable {b : ℂ × ℂ → ℂ} {v : ℂ × ℂ → ℝ} {D : Set (ℂ × ℂ)} (hb : IsPhase b v D)
include hb

theorem norm_eq {q : ℂ × ℂ} (hq : q ∈ D) : ‖b q‖ = 1 := by
  obtain ⟨d, ψ, hd, -, -, h⟩ := hb.exists_eq hq
  rw [h.self_of_nhds, norm_mul, hd, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem contDiffAt {q : ℂ × ℂ} (hq : q ∈ D) (hq0 : q.1 ≠ 0) : ContDiffAt ℝ ∞ b q := by
  obtain ⟨d, ψ, -, hψ, -, h⟩ := hb.exists_eq hq
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  have h1 : ContDiffAt ℝ ∞ ringLog q :=
    contDiffOn_log_norm.contDiffAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds hq0)
  exact contDiffAt_const.mul (((Complex.ofRealCLM.contDiff.contDiffAt.comp q
    ((hψ.contDiffAt.comp q h1).div_const 2).neg).mul contDiffAt_const).cexp)

theorem norm_snd {q : ℂ × ℂ} (hq : q ∈ D) : ‖(phaseTurn b q).2‖ = ‖q.2‖ := by
  simp [phaseTurn, hb.norm_eq hq]

theorem injOn : InjOn (phaseTurn b) D := fun p hp q hq h => by
  have h1 : p.1 = q.1 := (Prod.ext_iff.1 h).1
  have h2 : ‖p.2‖ = ‖q.2‖ := by rw [← hb.norm_snd hp, ← hb.norm_snd hq, h]
  have h3 : (b p ^ 2)⁻¹ * p.2 = (b q ^ 2)⁻¹ * q.2 := (Prod.ext_iff.1 h).2
  have h4 : b q ≠ 0 := norm_ne_zero_iff.1 ((hb.norm_eq hq).trans_ne one_ne_zero)
  rw [hb.congr h1 h2] at h3
  exact Prod.ext h1 (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 h4)) h3)

theorem contDiffAt_phaseTurn {q : ℂ × ℂ} (hq : q ∈ D) (hq0 : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (phaseTurn b) q := contDiffAt_fst.prodMk ((((hb.contDiffAt hq hq0).pow 2).inv
  (pow_ne_zero 2 (norm_ne_zero_iff.1 ((hb.norm_eq hq).trans_ne one_ne_zero)))).mul contDiffAt_snd)

/-- The derivative of the map. -/
theorem fderiv_phaseTurn {q : ℂ × ℂ} (hq : q ∈ D) (hq0 : q.1 ≠ 0) (w : ℂ × ℂ) :
    fderiv ℝ (phaseTurn b) q w = (w.1, (b q ^ 2)⁻¹ * w.2 +
      (v q * (q.1⁻¹ * w.1).re : ℝ) * (Complex.I * (phaseTurn b q).2)) := by
  obtain ⟨d, ψ, -, hψ, hv, h⟩ := hb.exists_eq hq
  have h1 (x : ℝ) : ((d * Complex.exp ((-(x / 2) : ℝ) * Complex.I)) ^ 2)⁻¹ =
      (d ^ 2)⁻¹ * Complex.exp (x * Complex.I) := by
    rw [mul_pow, mul_inv, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2
    push_cast
    ring
  have h2 : phaseTurn b =ᶠ[𝓝 q] fun p =>
      (p.1, (d ^ 2)⁻¹ * Complex.exp (ψ (ringLog p) * Complex.I) * p.2) := h.mono fun p hp => by
    rw [phaseTurn, hp, h1]
  have h3 := (hψ.differentiable (by simp) (ringLog q)).hasDerivAt.comp_hasFDerivAt q
    (hasFDerivAt_ringLog hq0)
  have h4 := (((Complex.ofRealCLM.hasFDerivAt.comp q h3).mul_const Complex.I).cexp.const_mul
    (d ^ 2)⁻¹).mul hasFDerivAt_snd
  have h5 : HasFDerivAt (fun p : ℂ × ℂ =>
      (p.1, (d ^ 2)⁻¹ * Complex.exp (ψ (ringLog p) * Complex.I) * p.2)) _ q :=
    hasFDerivAt_fst.prodMk h4
  rw [h2.fderiv_eq, h5.fderiv, h2.self_of_nhds, h.self_of_nhds, h1]
  refine Prod.ext rfl ?_
  simp [hv]
  ring

theorem fderiv_phaseTurn_ringFrame {q : ℂ × ℂ} (hq : q ∈ D) (hq0 : q.1 ≠ 0) (i : Fin 4) :
    fderiv ℝ (phaseTurn b) q (ringFrame i q) = ∑ j, (pairTurn (unitQuaternion unitI (b q))
      (unitQuaternion unitI (b q)) * ringShear (v q) (phaseTurn b q)) i j •
        ringFrame j (phaseTurn b q) := by
  have h1 := hb.norm_eq hq
  have h2 : (b q ^ 2)⁻¹ = ⟨(b q * b q).re, -(b q * b q).im⟩ := by
    have h3 : b q * b q * ⟨(b q * b q).re, -(b q * b q).im⟩ = 1 := by
      refine (Complex.mul_conj' _).trans ?_
      simp [h1]
    rw [sq]
    exact (eq_inv_of_mul_eq_one_right h3).symm
  refine (hb.fderiv_phaseTurn hq hq0 _).trans ?_
  rw [sum_smul_ringFrame, ← normalMatrix_eq unitI_mul_self h1,
    normalMatrix_eq_of unitI_mul_self (by rw [norm_mul, h1, one_mul]), h2]
  have h3 : (phaseTurn b q).1 = q.1 := rfl
  fin_cases i <;> simp [ringFrame, ringShear, unitI, Matrix.mul_apply, Fin.sum_univ_four,
    Complex.ext_iff, h3, mul_assoc]

/-- **The map of the coverings.** -/
theorem exists_isPartOn (m : ℕ) {F F' : RingHole} [Nonempty (F'.piece m)] {κ : ℂ × ℂ → ℂ}
    (hκ : ContinuousOn κ (D ∩ F.part))
    (h : ∀ q ∈ D ∩ F.part, κ q ≠ 0 ∧ F' (phaseTurn b q) = κ q ^ 2 * F q) :
    ∃ f : F.piece m → F'.piece m, Piece.IsPartOn f (F.base m ⁻¹' D) ∧
      (∀ x, F.base m x ∈ D → F'.base m (f x) = phaseTurn b (F.base m x) ∧
        F'.root m 0 (f x) = κ (F.base m x) * F.root m 0 x ∧ F'.root m 1 (f x) = F.root m 1 x) ∧
      ∀ i x, F.base m x ∈ D → mfderiv (𝓡 4) (𝓡 4) f x ((F.piece m).frame i x) =
        ∑ j, (pairTurn (unitQuaternion unitI (b (F.base m x))) (unitQuaternion unitI
          (b (F.base m x))) * ringShear (v (F.base m x)) (F'.base m (f x))) i j •
            (F'.piece m).frame j (f x) := by
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ (F.base m) := RingHole.contMDiff_base
  have hF (x : F.piece m) : F.base m x ∈ F.part := RingHole.base_mem x
  have hS : IsOpen (F.base m ⁻¹' D) := hb.isOpen.preimage hc.continuous
  have hG (g : Fin 2 → ℤˣ) (x : F.piece m) : F.base m (g • x) = F.base m x := RingHole.base_smul g x
  have hD {x : F.piece m} (hx : F.base m x ∈ D) := h _ ⟨hx, hF x⟩
  have : Nonempty ((F'.isLabelling m).piece RingHole.finrank_ring isLocalFrameOn_ringFrame) :=
    inferInstanceAs (Nonempty (F'.piece m))
  obtain ⟨f, hfs, hf1⟩ : ∃ f : F.piece m → F'.piece m,
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f (F.base m ⁻¹' D) ∧
      ∀ x, F.base m x ∈ D → F'.base m (f x) = phaseTurn b (F.base m x) ∧
        F'.root m 0 (f x) = κ (F.base m x) * F.root m 0 x ∧ F'.root m 1 (f x) = F.root m 1 x := by
    obtain ⟨f, hfs, hf⟩ := IsLabelling.exists_lift (hA := F'.isLabelling m)
      (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) hS
      (g := fun x => phaseTurn b (F.base m x))
      (ρ := ![fun x => κ (F.base m x) * F.root m 0 x, F.root m 1]) (fun x hx =>
        ((hb.contDiffAt_phaseTurn hx (hF x).1.1).comp_contMDiffAt (hc x)).contMDiffWithinAt)
      (fun x hx => by
        refine ⟨mem_ring.2 ⟨(hF x).1.1, ?_⟩, ?_⟩
        · have h1 := (mem_ring.1 (hF x).1).2
          rw [ringHeight, hb.norm_snd hx]
          exact h1
        · rw [(hD hx).2]
          exact mul_ne_zero (pow_ne_zero 2 (hD hx).1) (hF x).2)
      (Fin.forall_fin_two.2 ⟨(hκ.comp hc.continuous.continuousOn fun x hx => ⟨hx, hF x⟩).mul
        (F.continuous_root m 0).continuousOn, (F.continuous_root m 1).continuousOn⟩)
      (Fin.forall_fin_two.2 ⟨fun x hx => by
        have h1 : F.root m 0 x ^ 2 = (F.base m x).1 ^ m * F (F.base m x) := IsLabelling.root_sq 0 x
        refine (mul_pow _ _ _).trans ?_
        rw [h1]
        refine Eq.trans ?_ (congrArg ((F.base m x).1 ^ m * ·) (hD hx).2.symm)
        ring, fun x hx => IsLabelling.root_sq 1 x⟩)
    exact ⟨f, hfs, fun x hx => ⟨(hf x hx).1, (hf x hx).2 0, (hf x hx).2 1⟩⟩
  have hfd (i : Fin 4) (x : F.piece m) (hx : F.base m x ∈ D) :
      mfderiv (𝓡 4) (𝓡 4) f x ((F.piece m).frame i x) =
        ∑ j, (pairTurn (unitQuaternion unitI (b (F.base m x))) (unitQuaternion unitI
          (b (F.base m x))) * ringShear (v (F.base m x)) (F'.base m (f x))) i j •
            (F'.piece m).frame j (f x) := by
    refine mfderiv_eq_sum_of_comp (IsLabelling.isLocalDiffeomorph_base (f x)) (fun k =>
      IsLabelling.mfderiv_base_frame k _) ((hfs.contMDiffAt (hS.mem_nhds hx)).mdifferentiableAt
        (by simp)) (EqOn.eventuallyEq_of_mem (fun x hx => (hf1 x hx).1) (hS.mem_nhds hx)) ?_
    refine (mfderiv_comp_apply x ((hb.contDiffAt_phaseTurn hx (hF x).1.1).contMDiffAt
      |>.mdifferentiableAt (by simp)) ((hc x).mdifferentiableAt (by simp)) _).trans ?_
    refine (congrArg₂ (fun (A : ℂ × ℂ →L[ℝ] ℂ × ℂ) (w : ℂ × ℂ) => A w) mfderiv_eq_fderiv
      (RingHole.mfderiv_base_frame i x)).trans ?_
    refine (hb.fderiv_phaseTurn_ringFrame hx (hF x).1.1 i).trans ?_
    rw [← (hf1 x hx).1]
    rfl
  refine ⟨f, ⟨hS, fun g x hx => ?_, fun x hx y hy hxy => ?_, hfs, fun g x hx => ?_, fun {x} hx =>
    ⟨_, ?_, fun i => hfd i x hx⟩⟩, hf1, hfd⟩
  · rwa [mem_preimage, hG]
  · obtain ⟨h1, h2, h3⟩ := hf1 x hx
    obtain ⟨h4, h5, h6⟩ := hf1 y hy
    have h7 : F.base m x = F.base m y := hb.injOn hx hy (by rw [← h1, ← h4, hxy])
    refine IsLabelling.ext h7 (Fin.forall_fin_two.2 ⟨mul_left_cancel₀ (hD hx).1 ?_, ?_⟩)
    · exact h2.symm.trans (((congrArg (F'.root m 0) hxy).trans h5).trans (by rw [h7]; rfl))
    · exact h3.symm.trans ((congrArg (F'.root m 1) hxy).trans h6)
  · have hgx : F.base m (g • x) ∈ D := by rwa [hG]
    obtain ⟨h1, h2, h3⟩ := hf1 x hx
    obtain ⟨h4, h5, h6⟩ := hf1 (g • x) hgx
    refine IsLabelling.ext (h4.trans ?_) (Fin.forall_fin_two.2 ⟨h5.trans ?_, h6.trans ?_⟩)
    · rw [hG, ← h1]
      exact (RingHole.base_smul g (f x)).symm
    · rw [hG]
      refine (congrArg _ (IsLabelling.root_smul g 0 x)).trans (Eq.trans ?_
        (IsLabelling.root_smul g 0 (f x)).symm)
      refine (mul_left_comm _ _ _).trans (congrArg _ h2.symm)
    · exact (IsLabelling.root_smul g 1 x).trans ((congrArg _ h3.symm).trans
        (IsLabelling.root_smul g 1 (f x)).symm)
  · rw [Matrix.det_mul, det_pairTurn, det_ringShear,
      norm_unitQuaternion unitI_mul_self (hb.norm_eq hx)]
    norm_num

end IsPhase

end FurtherProofs.PropertyP
