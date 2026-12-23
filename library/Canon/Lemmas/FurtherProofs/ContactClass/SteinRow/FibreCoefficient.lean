/-
Maps to the circle whose fibre in a surface is one cut.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.WindingBound
import Mathlib.Topology.ExtendFrom

/-!
# The coefficient of a map to the circle along its fibre

The argument of a map to the circle is continuous off the points where the map is `-1`.  If these
points form a cut of a surface, the argument jumps along the cut as a multiple of the cut function
does, and the multiple is the same at all points of the cut, because the cut is connected.  So the
map has this multiple of the cut as its coefficient.

## Main results

* `FurtherProofs.ContactClass.exists_coe_eq_add_mul`: functions with integer jumps along a cut.
* `FurtherProofs.ContactClass.exists_hasCoefficient_single`: the coefficient of a map whose fibre
  is one cut.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible

namespace FurtherProofs.ContactClass

/-- **Integer jumps along a cut.**  A real function which is continuous off a connected cut, and
whose class modulo integers is continuous, is up to integers the sum of a continuous function and a
multiple of the cut function. -/
theorem exists_coe_eq_add_mul {X : Type*} [TopologicalSpace X] {C : Set X} {a c : X → ℝ}
    (h : IsCutFunction C c) (hC : IsConnected C) (ha : ContinuousOn a Cᶜ)
    (ha' : Continuous fun x => (a x : AddCircle (1 : ℝ))) :
    ∃ (k : ℤ) (g : C(X, ℝ)), ∀ x,
      (a x : AddCircle (1 : ℝ)) = ((g x + k * c x : ℝ) : AddCircle (1 : ℝ)) := by
  let F : CutFamily X Unit :=
    ⟨fun _ => C, fun _ => c, fun _ => h, fun _ _ hne => (hne rfl).elim, fun _ => hC⟩
  have hF : F.union = C := iUnion_const C
  have hFc : ∀ n x, F.combo n x = n () * c x := fun n x => by simp [CutFamily.combo, F]
  -- near every point the function is continuous up to a multiple of the cut function
  have hloc : ∀ p, ∃ (W : Set X) (n : ℤ) (E : X → ℝ), IsOpen W ∧ p ∈ W ∧ ContinuousOn E W ∧
      ∀ x ∈ W, x ∉ C → a x + n * c x = E x := fun p => by
    obtain ⟨e, hp, he⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph (a p)
    have hpU : (a p : AddCircle (1 : ℝ)) ∈ e.target :=
      (congrFun he (a p)).symm ▸ e.map_source hp
    have hU := e.open_target.preimage ha'
    have hb := e.continuousOn_symm.comp ha'.continuousOn fun _ hx => hx
    have hf : ∀ x ∈ (fun x => (a x : AddCircle (1 : ℝ))) ⁻¹' e.target,
        ((round (a x - e.symm (a x)) : ℤ) : ℝ) = a x - e.symm (a x) := fun x hx => by
      have h1 : ((a x - e.symm (a x) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact (e.right_inv hx).symm.trans (congrFun he _).symm
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
      rw [← hn, zsmul_one, round_intCast]
    obtain ⟨W, n, E, hW, hpW, hWU, hE, H⟩ := F.exists_localLift hU
      (f := fun x => round (a x - e.symm (a x))) (p := p)
      (Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 (ContinuousOn.congr
        ((ha.mono fun x hx => hF ▸ hx.2).sub (hb.mono sdiff_subset)) fun x hx => hf x hx.1)) hpU
    refine ⟨W, n (), fun x => e.symm (a x) + E x, hW, hpW, (hb.mono hWU).add hE,
      fun x hx hxC => ?_⟩
    have h1 := H x hx (hF.symm ▸ hxC)
    rw [hf x (hWU hx), hFc] at h1
    linarith
  choose W n E hW hmem hE H using hloc
  have hn : ∀ p ∈ C, ∀ q, p ∈ W q → n p = n q := fun p hp q hpq => by
    refine sub_eq_zero.1 (F.eq_zero_of_tendsto_combo (fun _ => n p - n q) (i := ()) hp
      isClosed_empty (notMem_empty p) (((((hE p).continuousAt ((hW p).mem_nhds (hmem p))).sub
        ((hE q).continuousAt ((hW q).mem_nhds hpq))).tendsto.mono_left nhdsWithin_le_nhds).congr'
          ?_))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((hW p).inter (hW q)).mem_nhds ⟨hmem p, hpq⟩)] with x hx hxW
    rw [union_empty, hF] at hx
    rw [hFc, Pi.sub_apply, ← H p x hxW.1 hx, ← H q x hxW.2 hx]
    push_cast
    ring
  obtain ⟨p₀, hp₀⟩ := hC.nonempty
  have hN : ∀ p ∈ C, n p = n p₀ := fun p hp => hC.isPreconnected.constant (f := n)
    (fun q hq => (continuousWithinAt_const (b := n q)).congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hW q).mem_nhds (hmem q))]
        with y hy hyq using hn y hy q hyq) rfl) hp hp₀
  -- the continuous part
  have hlim : ∀ p, ∃ y, Tendsto (fun x => a x + n p₀ * c x) (𝓝[Cᶜ] p) (𝓝 y) := fun p => by
    by_cases hp : p ∈ C
    · refine ⟨E p p, (((hE p).continuousAt ((hW p).mem_nhds (hmem p))).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hW p).mem_nhds (hmem p))]
        with x hx hxW
      rw [← H p x hxW hx, hN p hp]
    · exact ⟨_, (ha p hp).add (continuousWithinAt_const.mul (h.continuousOn p hp))⟩
  have hg := continuous_extendFrom h.dense_compl fun p => hlim p
  refine ⟨-n p₀, ⟨_, hg⟩, congrFun (ha'.ext_on h.dense_compl ?_ fun x hx => ?_)⟩
  · simp only [AddCircle.coe_add]
    refine ((AddCircle.continuous_mk' 1).comp hg).add ?_
    simpa only [hFc] using F.continuous_coe_combo fun _ => -n p₀
  · have h1 : extendFrom Cᶜ (fun x => a x + n p₀ * c x) x = a x + n p₀ * c x :=
      extendFrom_eq (h.dense_compl x)
        ((ha x hx).add (continuousWithinAt_const.mul (h.continuousOn x hx)))
    simp [h1]

/-- **The coefficient along the fibre.**  A map to the circle which on the surface is `-1` exactly
at the points of one cut has a multiple of this cut as its coefficient. -/
theorem exists_hasCoefficient_single {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    {J : Type*} [Fintype J] [DecidableEq J] {F : CutFamily X J} {i₀ : J} {ι : X → M}
    (hι : Continuous ι) {ρ : M → ℂ} (hρ : Continuous ρ) (hρ1 : ∀ x, ‖ρ x‖ = 1)
    (hα : ∀ x, ρ (ι x) = -1 ↔ x ∈ F.curve i₀) :
    ∃ k : ℤ, HasCoefficient ι F ρ (Pi.single i₀ k) := by
  let θ : C(X, Circle) := ⟨fun x => ⟨ρ (ι x), mem_sphere_zero_iff_norm.2 (hρ1 _)⟩,
    (hρ.comp hι).subtype_mk _⟩
  let a : X → ℝ := fun x => Complex.arg (ρ (ι x)) / (2 * Real.pi)
  have ha : ∀ x, Circle.exp (2 * Real.pi * a x) = θ x := fun x => by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact Circle.exp_arg (θ x)
  have h1 : ContinuousOn a (F.curve i₀)ᶜ := fun x hx => by
    refine (((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hx ((hα x).1 ?_),
      norm_ne_zero_iff.1 (by simp [hρ1])⟩)).comp
        (hρ.comp hι).continuousAt).div_const _).continuousWithinAt
    have h2 : Complex.arg (ρ (ι x)) = Real.pi := h
    rw [← Complex.norm_mul_exp_arg_mul_I (ρ (ι x)), hρ1, h2, Complex.exp_pi_mul_I,
      Complex.ofReal_one, one_mul]
  have h2 : Continuous fun x => (a x : AddCircle (1 : ℝ)) := by
    refine (AddCircle.homeomorphCircle one_ne_zero).isInducing.continuous_iff.2
      (θ.continuous.congr fun x => ?_)
    rw [Function.comp_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one,
      ha]
  obtain ⟨k, g, hk⟩ := exists_coe_eq_add_mul (F.isCut i₀) (F.isConnected i₀) h1 h2
  refine ⟨k, g, fun x => ?_⟩
  rw [F.combo_single, ← exp_eq_of_coe_eq (hk x), ha]
  rfl

end FurtherProofs.ContactClass
