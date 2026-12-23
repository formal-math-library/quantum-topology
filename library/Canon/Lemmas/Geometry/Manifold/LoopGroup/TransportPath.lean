/-
The transport of a Sobolev connection as a smoothly varying path.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Holonomy

/-!
# The path of transports

For a compact group of unitary elements with Lie algebra `𝔤`, the path `t ↦ transport T hs a t` on
`[0, T]` depends smoothly, as a continuous function, on the connection `a`.  For connections of
class `H^s` it solves `h' = h a`.

## Main results

* `LoopGauge.continuous_transport`: the path is continuous.
* `LoopGauge.hasDerivAt_transport_incl`: the equation.
* `LoopGauge.exists_contDiff_transport`: smooth dependence.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ}

/-- The path of transports is continuous. -/
theorem continuous_transport (hs : 1 / 2 < s) (a : Vec A (s - 1)) :
    Continuous (transport T hs a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  unfold transport
  split_ifs with ha
  · exact (exp_continuous.comp (continuous_id.smul continuous_const)).mul
      ((ContinuousMap.continuous _).comp (AddCircle.continuous_mk' T)).star
  · exact continuous_const

/-- For connections of class `H^s` the transport solves the equation. -/
theorem hasDerivAt_transport_incl (hs : 1 / 2 < s) (b : Vec A s)
    (hb : Vec.map (starMap A) b = -b) (t : ℝ) :
    HasDerivAt (transport T hs (Vec.incl (sub_le_self s zero_le_one) b))
      (transport T hs (Vec.incl (sub_le_self s zero_le_one) b) t *
        Vec.vals hs b (t : AddCircle T)) t := by
  set a := Vec.incl (sub_le_self s zero_le_one) b with ha_def
  have ha : Vec.map (starMap A) a = -a := by rw [ha_def, ← Vec.incl_map, hb, map_neg]
  obtain ⟨g, ξ, hξ, -, hg, hg0, heq⟩ := exists_isConstantGauge (T := T) hs a ha
  have hfun : ∀ y, transport T hs a y = exp (y • ξ) * star (Vec.vals hs g (y : AddCircle T)) :=
    fun y => by rw [transport_eq_of_isConstantGauge ha hξ hg heq, hg0, one_mul]
  have hderiv : Vec.deriv T g = Vec.incl (sub_le_self s zero_le_one)
      (Vec.bilin (mulMap A) hs (abs_self_le hs) g (Vec.const T ξ) -
        Vec.bilin (mulMap A).flip hs (abs_self_le hs) g b) := by
    rw [map_sub, ha_def] at *
    rw [heq, Vec.incl_bilin (mulMap A).flip hs (abs_sub_one_le hs) (abs_self_le hs)]
  have hbv : star (Vec.vals hs b (t : AddCircle T)) = -Vec.vals hs b (t : AddCircle T) := by
    have h := congrArg (fun c => Vec.vals (T := T) hs c (t : AddCircle T)) hb
    simpa using h
  refine ((hasDerivAt_exp_smul_const ξ t).mul
    (Vec.hasDerivAt_vals_of_deriv_eq_incl hs hderiv t).star).congr_of_eventuallyEq
      (Eventually.of_forall hfun) |>.congr_deriv ?_
  rw [hfun]
  simp [hξ, hbv, mul_add, mul_assoc]

variable {𝔤 : Submodule ℝ A} {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {ι : G →* A}

/-- **Smooth dependence** of the path of transports on the connection. -/
theorem exists_contDiff_transport (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ g, ι g ∈ unitary A) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
    (hs : 1 / 2 < s) :
    ∃ F : Vec 𝔤 (s - 1) → C(Icc (0 : ℝ) T, A), ContDiff ℝ ∞ F ∧
      ∀ a (t : Icc (0 : ℝ) T), F a t = transport T hs (Vec.map 𝔤.subtypeL a) t := by
  refine ⟨fun a => ⟨fun t => transport T hs (Vec.map 𝔤.subtypeL a) t,
    (continuous_transport hs _).comp continuous_subtype_val⟩,
    contDiff_iff_contDiffAt.2 fun a₀ => ?_, fun _ _ => rfl⟩
  obtain ⟨Ψ, W, V, X, hW, ha₀, hV, hX, -, -, hall, -⟩ :=
    exists_slice (T := T) hι hinj hu h𝔤 hs a₀
  let L₁ : 𝔤 →L[ℝ] C(Icc (0 : ℝ) T, A) := LinearMap.toContinuousLinearMap
    { toFun := fun Y => ⟨fun t => step T t • (Y : A),
        ((contDiff_step.continuous.comp continuous_subtype_val).smul continuous_const)⟩
      map_add' := fun Y Z => ContinuousMap.ext fun t => smul_add _ _ _
      map_smul' := fun c Y => ContinuousMap.ext fun t => smul_comm _ _ _ }
  let q : C(Icc (0 : ℝ) T, AddCircle T) :=
    ⟨fun t => ((t : ℝ) : AddCircle T), (AddCircle.continuous_mk' T).comp continuous_subtype_val⟩
  let L₂ : Vec 𝔤 s →L[ℝ] C(Icc (0 : ℝ) T, A) :=
    -((ContinuousLinearMap.compLeftContinuous ℝ _ 𝔤.subtypeL).comp
      ((ContinuousMap.compCLM ℝ 𝔤 q).comp (Vec.vals hs)))
  let H : C(Icc (0 : ℝ) T, A) := ⟨fun t => transport T hs (Vec.map 𝔤.subtypeL a₀) t,
    (continuous_transport hs _).comp continuous_subtype_val⟩
  let +nondep : NormedAlgebra ℚ C(Icc (0 : ℝ) T, A) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hexp : ContDiff ℝ ∞ (exp : C(Icc (0 : ℝ) T, A) → C(Icc (0 : ℝ) T, A)) :=
    contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have heval : ∀ (f : C(Icc (0 : ℝ) T, A)) t, exp f t = exp (f t) := fun f t =>
    map_exp ((Pi.evalRingHom (fun _ => A) t).comp ContinuousMap.coeFnRingHom)
      (continuous_eval_const t) f
  have hsm : ContDiffOn ℝ ∞ (fun a => exp (L₁ (X a)) * H * exp (L₂ (V a))) W :=
    ((hexp.comp_contDiffOn (L₁.contDiff.comp_contDiffOn hX)).mul contDiffOn_const).mul
      (hexp.comp_contDiffOn (L₂.contDiff.comp_contDiffOn hV))
  refine (hsm.congr fun a ha => ContinuousMap.ext fun t => ?_).contDiffAt (hW.mem_nhds ha₀)
  simp only [ContinuousMap.mul_apply, heval]
  exact (hall a ha).2.2 t t.2

end LoopGauge
