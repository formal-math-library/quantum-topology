/-
The meridian region of a tube bent into a collar of the core.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Profile

/-!
# Bends in a tube

With the angle of a point of a punctured plane as the angle of a tube and the bend of its modulus
and of a further coordinate as normal coordinate, a thickened punctured square is embedded in the
tube.  Far out it is a meridian region, a thickened sector times the circle; near the unit circle
it is a collar of the core.

## Main definitions

* `HandleCalculus.Cerf.bendMap T a ε c η μ`.

## Main results

* `HandleCalculus.Cerf.contMDiffOn_bendMap`, `injOn_bendMap`, `injective_mfderiv_bendMap`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- The punctured plane times the interval. -/
def bendRegion : Set (ℂ × ℝ) := {p | p.1 ≠ 0 ∧ |p.2| < 1}

theorem isOpen_bendRegion : IsOpen bendRegion :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem slideDomain_subset_bendRegion : slideDomain ⊆ bendRegion := fun _ hp =>
  ⟨norm_pos_iff.1 (lt_trans (by norm_num) hp.1), hp.2.2.2⟩

/-- The angle of a nonzero number is a lift of its direction. -/
theorem circleExp_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [Circle.coe_exp, eq_div_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- The angle near `z₀`. -/
def angleNear (z₀ z : ℂ) : ℝ := z₀.arg + (Complex.log (z / z₀)).im

theorem circleExp_angleNear {z₀ z : ℂ} (h₀ : z₀ ≠ 0) (hz : z ≠ 0) :
    Circle.exp (angleNear z₀ z) = Circle.exp z.arg := by
  refine Circle.ext ?_
  rw [angleNear, Complex.log_im, Circle.exp_add, Circle.coe_mul, circleExp_arg h₀,
    circleExp_arg hz, circleExp_arg (div_ne_zero hz h₀), norm_div, Complex.ofReal_div]
  have h1 : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₀)
  have h2 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  field_simp

theorem contDiffAt_angleNear {z₀ : ℂ} (h₀ : z₀ ≠ 0) : ContDiffAt ℝ ∞ (angleNear z₀) z₀ := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z / z₀) z₀ := contDiffAt_id.div_const z₀
  have h2 : z₀ / z₀ ∈ Complex.slitPlane := by rw [div_self h₀]; exact Complex.one_mem_slitPlane
  have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (z / z₀)) z₀ :=
    ContDiffAt.comp (g := Complex.log) z₀ ((Complex.contDiffAt_log h2).restrict_scalars ℝ) h1
  exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z₀ h3)

/-- The meridian region of a tube bent into a collar of its core. -/
def bendMap {α : Type*} (T : ℝ × ℂ → α) (a ε : ℝ) (c : ℂ) (η μ : ℝ) (p : ℂ × ℝ) : α :=
  T (a + ε * p.1.arg, c * bend η μ (‖p.1‖, p.2))

/-- The bend in the coordinates of the tube, near a point over `z₀`. -/
def bendLift (z₀ : ℂ) (a ε : ℝ) (c : ℂ) (η μ : ℝ) (p : ℂ × ℝ) : ℝ × ℂ :=
  (a + ε * angleNear z₀ p.1, c * bend η μ (‖p.1‖, p.2))

/-- A periodic map sees only the direction of an angle. -/
theorem apply_add_sign_mul {α : Type*} {T : ℝ × ℂ → α}
    (hT : ∀ t w, T (t + 2 * Real.pi, w) = T (t, w)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a s t : ℝ}
    {w : ℂ} (h : Circle.exp s = Circle.exp t) : T (a + ε * s, w) = T (a + ε * t, w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  rw [hk]
  rcases hε with rfl | rfl
  · rw [← apply_add_int hT k (a + 1 * t) w]; congr 2; ring
  · rw [← apply_add_int hT (-k) (a + -1 * t) w]; congr 2; push_cast; ring

variable {a ε η μ : ℝ} {c : ℂ}

theorem contDiffAt_bendLift {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    ContDiffAt ℝ ∞ (bendLift p.1 a ε c η μ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (‖q.1‖, q.2)) p :=
    (contDiffAt_fst.norm ℝ hp.1).prodMk contDiffAt_snd
  exact (contDiffAt_const.add (contDiffAt_const.mul
    ((contDiffAt_angleNear hp.1).comp p contDiffAt_fst))).prodMk
    (contDiffAt_const.mul ((contDiff_bend η μ).contDiffAt.comp p h1))

/-- The bend in the coordinates of the tube is immersed. -/
theorem injective_fderiv_bendLift (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) (hc : c ≠ 0) {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    Injective (fderiv ℝ (bendLift p.1 a ε c η μ) p) := by
  set P : ℂ × ℝ → ℝ × ℝ × ℝ := fun q => (angleNear p.1 q.1, ‖q.1‖, q.2)
  set Q : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (a + ε * q.1, c * bend η μ q.2)
  have hP : DifferentiableAt ℝ P p :=
    (((contDiffAt_angleNear hp.1).comp p contDiffAt_fst).prodMk
      ((contDiffAt_fst.norm ℝ hp.1).prodMk contDiffAt_snd)).differentiableAt (by simp)
  have hPi : Injective (fderiv ℝ P p) := by
    refine injective_fderiv_of_leftInverse
      (K := fun q : ℝ × ℝ × ℝ => ((q.2.1 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I), q.2.2))
      ?_ hP ?_
    · refine ContDiffAt.differentiableAt (n := (∞ : WithTop ℕ∞)) ?_ (by simp)
      exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).prodMk
        contDiff_snd.snd |>.contDiffAt
    · filter_upwards [(isOpen_bendRegion).mem_nhds hp] with q hq
      refine Prod.ext ?_ rfl
      show (‖q.1‖ : ℂ) * Complex.exp ((angleNear p.1 q.1 : ℂ) * Complex.I) = q.1
      rw [← Circle.coe_exp, circleExp_angleNear hp.1 hq.1, Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
  have hQd : HasFDerivAt Q ((ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (c • (fderiv ℝ (bend η μ) (P p).2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (P p) :=
    ((hasFDerivAt_fst.const_mul ε).const_add a).prodMk
      ((((contDiff_bend η μ).differentiable (by simp) (P p).2).hasFDerivAt.comp (P p)
        hasFDerivAt_snd).const_mul c)
  have hQi : Injective (fderiv ℝ Q (P p)) := by
    rw [hQd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    simp only [ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_eq_zero] at h1 h2
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    exact Prod.ext (h1.resolve_left hε0) ((injective_iff_map_eq_zero _).1
      (injective_fderiv_bend hη hη1 hμ hμ0 (p := (P p).2) ⟨norm_pos_iff.2 hp.1, hp.2⟩) _
      (h2.resolve_left hc))
  rw [show bendLift p.1 a ε c η μ = Q ∘ P from rfl,
    fderiv_comp p hQd.differentiableAt hP, ContinuousLinearMap.coe_comp]
  exact hQi.comp hPi

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {T : ℝ × ℂ → M}
  (hT : IsTubeSystem S fun _ : Fin 1 => T) (hε : ε = 1 ∨ ε = -1)
include hT hε

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near a point the bend is the tube after the bend in its coordinates. -/
theorem bendMap_eventuallyEq {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    bendMap T a ε c η μ =ᶠ[𝓝 p] T ∘ bendLift p.1 a ε c η μ := by
  filter_upwards [isOpen_bendRegion.mem_nhds hp] with q hq
  exact (apply_add_sign_mul (hT.periodic 0) hε (circleExp_angleNear hp.1 hq.1)).symm

omit [IsManifold (𝓡 4) ∞ M] in
/-- The bend is smooth. -/
theorem contMDiffOn_bendMap :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (bendMap T a ε c η μ) bendRegion := fun p hp => by
  have h := contDiffAt_bendLift (a := a) (ε := ε) (c := c) (η := η) (μ := μ) hp
  exact (((hT.contMDiff 0).contMDiffAt.comp p (h.fst.contMDiffAt.prodMk h.snd.contMDiffAt))
    |>.congr_of_eventuallyEq (bendMap_eventuallyEq hT hε hp)).contMDiffWithinAt

omit [IsManifold (𝓡 4) ∞ M] in
/-- The bend is immersed. -/
theorem injective_mfderiv_bendMap (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0)
    (hc : c ≠ 0) {p : ℂ × ℝ} (hp : p ∈ bendRegion) :
    Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (bendMap T a ε c η μ) p) := by
  have h := contDiffAt_bendLift (a := a) (ε := ε) (c := c) (η := η) (μ := μ) hp
  have hm : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (bendLift p.1 a ε c η μ) p :=
    h.fst.contMDiffAt.prodMk h.snd.contMDiffAt
  have he : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (bendLift p.1 a ε c η μ) p =
      fderiv ℝ (bendLift p.1 a ε c η μ) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  have hinj := injective_fderiv_bendLift (a := a) hη hη1 hμ hμ0 hε hc hp
  intro u v huv
  rw [(bendMap_eventuallyEq hT hε hp).mfderiv_eq, mfderiv_comp p
    ((hT.contMDiff 0).mdifferentiable (by simp) _) (hm.mdifferentiableAt (by simp))] at huv
  have h2 := hT.mfderiv_injective 0 (bendLift p.1 a ε c η μ p) huv
  rw [he] at h2
  exact hinj h2

omit [IsManifold (𝓡 4) ∞ M] in
/-- The bend is injective. -/
theorem injOn_bendMap (hη : 0 < η) (hη1 : η ≤ 1) (hμ : |μ| ≤ 1) (hμ0 : μ ≠ 0) (hc : c ≠ 0) :
    InjOn (bendMap T a ε c η μ) bendRegion := by
  rintro p hp q hq e
  obtain ⟨-, hw, k, hk⟩ := hT.injective 0 0 _ _ _ _ e
  have hb := injOn_bend hη hη1 hμ hμ0 (⟨norm_pos_iff.2 hp.1, hp.2⟩ : _ ∈ bendDomain)
    (⟨norm_pos_iff.2 hq.1, hq.2⟩ : _ ∈ bendDomain) (mul_left_cancel₀ hc hw)
  obtain ⟨hn, hτ⟩ := Prod.mk.injEq .. ▸ hb
  have hexp : Circle.exp p.1.arg = Circle.exp q.1.arg := by
    refine Circle.exp_eq_exp.2 ?_
    rcases hε with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  refine Prod.ext ?_ hτ
  rw [← Complex.norm_mul_exp_arg_mul_I p.1, ← Complex.norm_mul_exp_arg_mul_I q.1, hn,
    ← Circle.coe_exp, ← Circle.coe_exp, hexp]

end HandleCalculus.Cerf

end
