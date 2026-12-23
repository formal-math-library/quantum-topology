/-
Diffeomorphisms of a surface which turn the circles of an embedded plane.
-/
import Canon.Published2.PlaneTwist.Basic
import Canon.Surface.MarkedMappingClassGroup
import Canon.Lemmas.Surface.AnnulusExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turning the circles of an embedded plane

Let `A` be an injective smooth map of the complex plane into a Hausdorff surface `S` with
invertible differential, and let `α` be a smooth function of the radius, constant near `0` and
equal to a whole number of turns from some radius on.  The map `A z ↦ A (exp (i α(|z|)) z)`,
extended by the identity, is a diffeomorphism of `S`.  If marked points go to marked points, its
mapping class depends on the angles at the marked points only.

## Main results

All names are in the namespace `Published2.MarkedMod`.

* `angle`: the angle function of the half twist `Published2.MarkedMod.IsHalfTwist`, which is half a
  turn at the radius `1 / 2` (`angle_half`).
* `exists_turn_family`: smooth families of angle functions give smooth families of
  diffeomorphisms.
* `exists_turn`: a single angle function whose turn preserves the marked points.
* `mk_eq_mk_of_turn`: the mapping class depends only on the angles at the marked points and far
  from the centre.
-/

open scoped Manifold ContDiff
open Set Topology Function Surface

noncomputable section

namespace Published2.MarkedMod

attribute [local instance] Complex.finrank_real_complex_fact

/-- The angle function of the half twist. -/
noncomputable def angle : C(ℝ, ℝ) where
  toFun r := 2 * Real.pi * Real.smoothTransition (3 * r - 1)
  continuous_toFun := continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))

/-- The angle is a smooth function of the radius. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Near the centre the angle is zero. -/
theorem angle_of_le {r : ℝ} (hr : r ≤ 1 / 3) : angle r = 0 := by
  change 2 * Real.pi * Real.smoothTransition (3 * r - 1) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Near the boundary of the unit disc and outside it the angle is one turn. -/
theorem angle_of_ge {r : ℝ} (hr : 2 / 3 ≤ r) : angle r = 2 * Real.pi := by
  change 2 * Real.pi * Real.smoothTransition (3 * r - 1) = _
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The marked points make half a turn. -/
theorem angle_half : angle (1 / 2) = Real.pi := by
  have h1 : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have h2 : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  change 2 * Real.pi * Real.smoothTransition (3 * (1 / 2) - 1) = _
  rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, h1]
  ring

/-- Half a turn is multiplication by `-1`. -/
theorem exp_pi : Circle.exp Real.pi = -1 :=
  Subtype.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])

/-- The twist of the complex plane about the origin, as a formula. -/
theorem twist_zero_apply (α : C(ℝ, ℝ)) (z : ℂ) :
    PlaneTwist.twist Complex.orientation 0 α z = Circle.exp (α ‖z‖) * z := by
  change 0 + Complex.orientation.rotation (α ‖z - 0‖ : ℝ) (z - 0) = _
  rw [sub_zero, zero_add, Complex.rotation, Real.Angle.toCircle_coe]

/-- The inverse of the twist of the complex plane about the origin, as a formula. -/
theorem twist_zero_symm_apply (α : C(ℝ, ℝ)) (z : ℂ) :
    (PlaneTwist.twist Complex.orientation 0 α).symm z = Circle.exp (-α ‖z‖) * z := by
  change 0 + Complex.orientation.rotation (-α ‖z - 0‖ : ℝ) (z - 0) = _
  rw [sub_zero, zero_add, Complex.rotation, Real.Angle.toCircle_coe]

/-- If the angle function depends smoothly on a parameter and the radius and is constant near the
centre, then the turn depends smoothly on the parameter and the point. -/
theorem contDiff_turn {Θ : ℝ → C(ℝ, ℝ)} (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (h0 : ∀ τ, ∀ r ≤ r₀, Θ τ r = Θ τ 0) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => (Circle.exp (Θ q.1 ‖q.2‖) : ℂ) * q.2 := by
  have hexp {f : ℝ × ℂ → ℝ} {q : ℝ × ℂ} (hf : ContDiffAt ℝ ∞ f q) :
      ContDiffAt ℝ ∞ (fun q => (Circle.exp (f q) : ℂ) * q.2) q := by
    simp only [Circle.coe_exp]
    exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp q hf).mul contDiffAt_const).cexp).mul
      contDiffAt_snd
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => Θ q.1 0) q :=
      (hΘ.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt
    refine (hexp h1).congr_of_eventuallyEq ?_
    have hopen : {p : ℝ × ℂ | ‖p.2‖ < r₀} ∈ 𝓝 q :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (by simpa [hq] using hr₀)
    filter_upwards [hopen] with p hp
    rw [h0 p.1 ‖p.2‖ (le_of_lt hp)]
  · exact hexp (hΘ.contDiffAt.comp q (contDiffAt_fst.prodMk (contDiffAt_snd.norm ℝ hq)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) {P : Set S} {A : ℂ → S}

/-- A smooth family of angle functions gives a smooth family of diffeomorphisms of `S`, which are
the identity outside the image of `A`. -/
theorem exists_turn_family (hA : Injective A) (hsm : ContMDiff 𝓘(ℝ, ℂ) I ∞ A)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) I A z)) {Θ : ℝ → C(ℝ, ℝ)}
    (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2) {r₀ R : ℝ} (hr₀ : 0 < r₀)
    (h0 : ∀ τ, ∀ r ≤ r₀, Θ τ r = Θ τ 0) (hR : ∀ τ r, R ≤ r → Circle.exp (Θ τ r) = 1) :
    ∃ F : ℝ → S ≃ₜ S, (∀ τ, F τ ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S => F q.1 q.2) ∧
      (∀ τ z, F τ (A z) = A (Circle.exp (Θ τ ‖z‖) * z)) ∧ ∀ τ x, x ∉ range A → F τ x = x := by
  have hfin : FiniteDimensional ℝ E := by
    let B : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →ₗ[ℝ] TangentSpace I (A 0) :=
      (mfderiv 𝓘(ℝ, ℂ) I A 0).toLinearMap
    have hB : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ)) :=
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    exact (LinearEquiv.ofBijective B (hbij 0)).finiteDimensional
  have hneg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (-Θ q.1) q.2 := hΘ.neg
  have hK : Metric.closedBall (0 : ℂ) R ≠ univ := fun h => by
    have h1 : ((|R| + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := h ▸ mem_univ _
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R]
  have hturn : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × ℂ => PlaneTwist.twist Complex.orientation 0 (Θ q.1) q.2 := by
    simp only [twist_zero_apply]
    exact (contDiff_turn hΘ hr₀ h0).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hsymm (τ : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (PlaneTwist.twist Complex.orientation 0 (Θ τ)).symm := by
    rw [show ⇑(PlaneTwist.twist Complex.orientation 0 (Θ τ)).symm =
      fun z : ℂ => (Circle.exp ((-Θ τ) ‖z‖) : ℂ) * z from funext (twist_zero_symm_apply (Θ τ))]
    exact ((contDiff_turn (Θ := fun τ => -Θ τ) hneg hr₀
      fun τ r hr => congrArg Neg.neg (h0 τ r hr)).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun z : ℂ => (τ, z))).contMDiff
  have hid (τ : ℝ) (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) R) :
      PlaneTwist.twist Complex.orientation 0 (Θ τ) z = z := by
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [twist_zero_apply, hR τ ‖z‖ hz.le, Circle.coe_one, one_mul]
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := AnnulusExtension.exists_extend_family o hA hsm
    (isCompact_closedBall 0 R) hK (fun p _ => BoundarylessManifold.isInteriorPoint)
    (fun p _ => hbij p) (disjoint_empty _) hturn hsymm hid
  refine ⟨F, hF, hFs, fun τ z => ?_, hFo⟩
  rw [hFe, twist_zero_apply]

/-- If the turn by the angles `α` maps marked points to marked points, it gives a diffeomorphism of
`S` with its marked points. -/
theorem exists_turn (hA : Injective A) (hsm : ContMDiff 𝓘(ℝ, ℂ) I ∞ A)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) I A z)) {α : C(ℝ, ℝ)} (hα : ContDiff ℝ ∞ α) {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (h0 : ∀ r ≤ r₀, α r = α 0) (hR : ∀ r, R ≤ r → Circle.exp (α r) = 1)
    (hP : ∀ z, A (Circle.exp (α ‖z‖) * z) ∈ P ↔ A z ∈ P) :
    ∃ T : markedDiffeoGroup o P, (∀ z, (T : S ≃ₜ S) (A z) = A (Circle.exp (α ‖z‖) * z)) ∧
      ∀ x, x ∉ range A → (T : S ≃ₜ S) x = x := by
  obtain ⟨F, hF, -, hFe, hFo⟩ := exists_turn_family o hA hsm hbij (Θ := fun _ => α)
    (hα.comp contDiff_snd) hr₀ (fun _ => h0) fun _ => hR
  have hP' (x : S) : F 0 x ∈ P ↔ x ∈ P := by
    by_cases hx : x ∈ range A
    · obtain ⟨z, rfl⟩ := hx
      rw [hFe, hP]
    · rw [hFo 0 x hx]
  refine ⟨⟨F 0, (hF 0).1.1, ?_⟩, hFe 0, hFo 0⟩
  change F 0 '' P = P
  rw [← (F 0).preimage_symm]
  ext x
  rw [mem_preimage, ← hP', Homeomorph.apply_symm_apply]

/-- The mapping class of a diffeomorphism which turns the circles of an embedded plane depends only
on the angles at the marked points and far from the centre. -/
theorem mk_eq_mk_of_turn (hA : Injective A) (hsm : ContMDiff 𝓘(ℝ, ℂ) I ∞ A)
    (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) I A z)) {α β : C(ℝ, ℝ)} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {r₀ R : ℝ} (hr₀ : 0 < r₀) (hα0 : ∀ r ≤ r₀, α r = α 0)
    (hβ0 : ∀ r ≤ r₀, β r = β 0) (hαβ : ∀ r, R ≤ r → α r = β r)
    (hR : ∀ r, R ≤ r → Circle.exp (α r) = 1) (hP : ∀ z, A z ∈ P → α ‖z‖ = β ‖z‖)
    {T T' : markedDiffeoGroup o P} (hT : ∀ z, (T : S ≃ₜ S) (A z) = A (Circle.exp (α ‖z‖) * z))
    (hTo : ∀ x, x ∉ range A → (T : S ≃ₜ S) x = x)
    (hT' : ∀ z, (T' : S ≃ₜ S) (A z) = A (Circle.exp (β ‖z‖) * z))
    (hTo' : ∀ x, x ∉ range A → (T' : S ≃ₜ S) x = x) :
    (QuotientGroup.mk T : MarkedMod o P) = QuotientGroup.mk T' := by
  let Θ (τ : ℝ) : C(ℝ, ℝ) := (1 - τ) • α + τ • β
  have hΘ (τ r : ℝ) : Θ τ r = (1 - τ) * α r + τ * β r := rfl
  have hΘe {τ r : ℝ} (h : α r = β r) : Θ τ r = α r := by
    rw [hΘ, ← h]
    ring
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := exists_turn_family o hA hsm hbij (Θ := Θ)
    (((contDiff_const.sub contDiff_fst).mul (hα.comp contDiff_snd)).add
      (contDiff_fst.mul (hβ.comp contDiff_snd))) hr₀
    (fun τ r hr => by rw [hΘ, hΘ, hα0 r hr, hβ0 r hr])
    fun τ r hr => by rw [hΘe (hαβ r hr), hR r hr]
  have hext {T₀ : S ≃ₜ S} {τ : ℝ} (h : ∀ z, T₀ (A z) = A (Circle.exp (Θ τ ‖z‖) * z))
      (ho : ∀ x, x ∉ range A → T₀ x = x) : F τ = T₀ := by
    refine Homeomorph.ext fun x => ?_
    by_cases hx : x ∈ range A
    · obtain ⟨z, rfl⟩ := hx
      rw [hFe, h]
    · rw [hFo τ x hx, ho x hx]
  refine MarkedMod.mk_eq_mk_iff.2 ⟨F, fun τ => ⟨(hF τ).1.1, ?_⟩, hFs,
    hext (fun z => ?_) hTo, hext (fun z => ?_) hTo'⟩
  · have h1 : (T : S ≃ₜ S) '' P = P := T.2.2
    change F τ '' P = P
    refine (image_congr fun x hx => ?_).trans h1
    by_cases hxA : x ∈ range A
    · obtain ⟨z, rfl⟩ := hxA
      rw [hFe, hT, hΘe (hP z hx)]
    · rw [hFo τ x hxA, hTo x hxA]
  · rw [hT, hΘ]
    simp
  · rw [hT', hΘ]
    simp

end Published2.MarkedMod
