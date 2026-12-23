/-
The bundle of a zero surgery on a fibred knot.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.TopologicalTheories.CG.BoundaryCover.SurgeryPhase
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Topology.FiberBundle.Classical

/-!
# The bundle of a zero surgery

A smooth map of modulus one with regular angle off a knot of the three-sphere which, near the knot,
is the direction of the disc coordinate of a tube extends to the surgery along the framing of the
tube, as the coordinate of the core of the new solid torus.  The flow that turns its angle extends
as well, so the map is a bundle.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isFiberBundle_zeroSurgerySpace`
-/

open Set Metric Topology Function Knot Filter
open FarTopology.CG
open Knot.CappedTube (Sphere₃)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {L : Link (𝓡 3) Sphere₃ 1} (T : Tube L)

/-- The new solid torus is a neighbourhood of its core. -/
theorem range_newTorus_mem_nhds (v : Circle) : range T.newTorus ∈ 𝓝 (newCore T v) := by
  refine mem_of_superset (T.isClosedEmbedding_toSurgery.isClosed_range.isOpen_compl.mem_nhds
    (fun ⟨x, hx⟩ => toSurgery_notMem_range_newCore T x ⟨v, hx.symm⟩)) fun z hz => ?_
  exact (T.surgery_cases z).resolve_left hz

/-- A map of the surgery with parameters is continuous if it is so off the new core and near it. -/
theorem continuous_of_complement {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    (Θ : ↥(L.carrier)ᶜ ≃ₜ ↥(range (newCore T))ᶜ) {f : A × T.ZeroSurgerySpace → E}
    (h1 : Continuous fun p : A × ↥(L.carrier)ᶜ => f (p.1, Θ p.2)) {ε : ℝ} (hε : 0 < ε)
    (h2 : ContinuousOn (fun p : A × (closedBall (0 : ℂ) 1 × Circle) => f (p.1, T.newTorus p.2))
      {p | ‖(p.2.1 : ℂ)‖ < ε}) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun ⟨a, z⟩ => ?_
  by_cases hz : z ∈ range (newCore T)
  · obtain ⟨v, rfl⟩ := hz
    let q : closedBall (0 : ℂ) 1 × Circle := (⟨0, mem_closedBall_self zero_le_one⟩, v)
    have hind : IsInducing (Prod.map id T.newTorus : A × _ → A × _) :=
      IsInducing.id.prodMap T.isClosedEmbedding_newTorus.isInducing
    refine (hind.continuousAt_iff' (x := (a, q)) ?_).1 (h2.continuousAt ?_)
    · rw [range_prodMap]
      exact prod_mem_nhds (by simp) (range_newTorus_mem_nhds T v)
    · exact (isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).norm
        continuous_const).mem_nhds (by simpa [q] using hε)
  · have hind : IsInducing (Prod.map id (Subtype.val ∘ Θ) : A × _ → A × T.ZeroSurgerySpace) :=
      IsInducing.id.prodMap (IsInducing.subtypeVal.comp Θ.isInducing)
    obtain ⟨y, hy⟩ := Θ.surjective ⟨z, hz⟩
    obtain rfl : (Θ y : T.ZeroSurgerySpace) = z := congrArg Subtype.val hy
    refine (hind.continuousAt_iff' (x := (a, y)) ?_).1 h1.continuousAt
    rw [range_prodMap, range_comp, Θ.surjective.range_eq, image_univ, Subtype.range_coe]
    exact prod_mem_nhds (by simp)
      ((isCompact_range (newCore T).continuous).isClosed.isOpen_compl.mem_nhds hz)

/-- A map of the surgery given by its values off the new core and on it. -/
theorem exists_map_of_complement {E : Type*} (Θ : ↥(L.carrier)ᶜ ≃ₜ ↥(range (newCore T))ᶜ)
    (f₁ : ↥(L.carrier)ᶜ → E) (f₂ : Circle → E) :
    ∃ f : T.ZeroSurgerySpace → E, (∀ y, f (Θ y) = f₁ y) ∧ ∀ v, f (newCore T v) = f₂ v := by
  classical
  have hinj : Injective (newCore T) := fun v w h =>
    (Prod.ext_iff.1 (T.isClosedEmbedding_newTorus.injective h)).2
  refine ⟨fun z => if h : ∃ v, newCore T v = z then f₂ h.choose else f₁ (Θ.symm ⟨z, h⟩),
    fun y => ?_, fun v => ?_⟩
  · refine (dif_neg (Θ y).2).trans (congrArg f₁ ?_)
    exact Θ.symm_apply_apply y
  · have h : ∃ w, newCore T w = newCore T v := ⟨v, rfl⟩
    exact (dif_pos h).trans (congrArg f₂ (hinj h.choose_spec))

/-- The radial shrinking map is onto the disc of radius `1 / √(1 + s)` from the unit disc. -/
theorem exists_radialShrink_eq {s : ℝ} {v : ℂ} (hv : (1 + s) * Complex.normSq v < 1) :
    ∃ k : ℝ, ‖k • v‖ ≤ 1 ∧ ∀ u : Circle, radialShrink s (u * (k • v)) = u * v := by
  have h0 := Complex.normSq_nonneg v
  have h1 : 0 < 1 - s * Complex.normSq v := by linarith
  have h2 := Real.sqrt_pos.2 h1
  have hk : ((√(1 - s * Complex.normSq v))⁻¹) ^ 2 = (1 - s * Complex.normSq v)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h1.le]
  refine ⟨(√(1 - s * Complex.normSq v))⁻¹, ?_, fun u => ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hk,
      ← Complex.normSq_eq_norm_sq, inv_mul_le_one₀ h1]
    linarith
  · have hn : 1 + s * Complex.normSq (u * ((√(1 - s * Complex.normSq v))⁻¹ • v)) =
        (1 - s * Complex.normSq v)⁻¹ := by
      rw [Complex.normSq_mul, Circle.normSq_coe, one_mul, Complex.real_smul, Complex.normSq_mul,
        Complex.normSq_ofReal, ← sq, hk]
      field_simp
      ring
    rw [radialShrink, hn, Real.sqrt_inv, inv_inv, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ h2.ne', one_smul]

/-- **The bundle of a zero surgery.**  A smooth map of modulus one with regular angle off a knot
that near the knot is the direction of the disc coordinate of a tube extends to a bundle of the
surgery along the framing of the tube over the circle. -/
theorem exists_isFiberBundle_zeroSurgerySpace {P : Sphere₃ → ℂ} {c : ℝ} (hc : 0 < c)
    (hP : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P x ∧ ‖P x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x ≠ 0)
    (htube : ∀ t (w : ℂ), w ≠ 0 → ‖w‖ < c → P (T 0 (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ U : C(T.ZeroSurgerySpace, Circle), Bundle.IsFiberBundle (U ⁻¹' {1}) U ∧
      (∀ x : T.exterior, (U (T.toSurgery x) : ℂ) = P x) ∧
      (∀ q : closedBall (0 : ℂ) 1 × Circle, (q.1 : ℂ) ≠ 0 →
        (U (T.newTorus q) : ℂ) = P (tubePoint T q)) ∧ ∀ v, U (newCore T v) = v := by
  -- the flow that turns the angle
  set s : ℝ := (c ^ 2)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hπ : ∀ i t (w : ℂ), w ≠ 0 →
      P (T.squeeze (fun _ => s) (fun _ => hs0.le) i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    have h1 : 0 < 1 + s * Complex.normSq w := by
      have := mul_nonneg hs0.le (Complex.normSq_nonneg w)
      linarith
    have h2 : (0 : ℝ) < (√(1 + s * Complex.normSq w))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h1)
    have h3 : ‖radialShrink s w‖ < c := by
      have h := mul_normSq_radialShrink_lt hs0.le w
      rw [hs, Complex.normSq_eq_norm_sq, inv_mul_lt_one₀ (by positivity)] at h
      exact lt_of_pow_lt_pow_left₀ 2 hc.le h
    rw [Subsingleton.elim i 0, Tube.squeeze_apply, htube t (radialShrink s w)
      (smul_ne_zero h2.ne' hw) h3,
      radialShrink, norm_smul, Real.norm_of_nonneg h2.le, Complex.real_smul, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h2.ne')]
  obtain ⟨H, -, hHadd, ⟨hHc, hH0, hHfix, hHang⟩, hHtube⟩ :=
    FarFloer.Contact.exists_pageTurn (T := T.squeeze (fun _ => s) fun _ => hs0.le) (π := P) hP hπ
  have hrot : ∀ t (w : ℂ), (1 + s) * Complex.normSq w < 1 → ∀ u : ℝ,
      H u (T 0 (t, w)) = T 0 (t, (Circle.exp u : ℂ) * w) := fun t w hw u => by
    obtain ⟨k, hk, hkw⟩ := exists_radialShrink_eq hw
    have h1 := hHtube 0 (t, k • w) hk u
    rw [Tube.squeeze_apply, Tube.squeeze_apply, hkw] at h1
    have h2 := hkw 1
    rw [Circle.coe_one, one_mul, one_mul] at h2
    rwa [h2] at h1
  have hoff : ∀ (u : ℝ) (y : ↥L.carrierᶜ), H u y ∈ L.carrierᶜ := fun u y hy =>
    y.2 ((H u).injective (hHfix u _ hy) ▸ hy)
  -- the map and the flow of the surgery
  obtain ⟨Θ, hΘS, hΘN⟩ := exists_complementHomeomorph T
  have hcases : ∀ z, (∃ y, (Θ y : T.ZeroSurgerySpace) = z) ∨ ∃ v, newCore T v = z := fun z => by
    by_cases hz : z ∈ range (newCore T)
    · exact .inr hz
    · exact .inl ⟨Θ.symm ⟨z, hz⟩, by rw [Θ.apply_symm_apply]⟩
  have hpt : ∀ q : closedBall (0 : ℂ) 1 × Circle, ∃ t, Circle.exp t = Complex.circleArg q.1 ∧
      ∀ v : Circle, tubePoint T (q.1, v) = T 0 (t, ‖(q.1 : ℂ)‖ • (v : ℂ)) := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (Complex.circleArg q.1)
    exact ⟨t, ht, fun v => by rw [tubePoint, ← ht, T.circleTubeMap_exp]⟩
  obtain ⟨U, hU1, hU2⟩ := exists_map_of_complement (E := Circle) T Θ
    (fun y => (⟨P y, mem_sphere_zero_iff_norm.2 (hP _ y.2).2.1⟩ : Circle)) id
  choose Ψ hΨ1 hΨ2 using fun u : ℝ => exists_map_of_complement T Θ
    (fun y => (Θ ⟨H u y, hoff u y⟩ : T.ZeroSurgerySpace)) fun v => newCore T (Circle.exp u * v)
  have hUN : ∀ q : closedBall (0 : ℂ) 1 × Circle, (q.1 : ℂ) ≠ 0 →
      (U (T.newTorus q) : ℂ) = P (tubePoint T q) := fun q hq => by
    rw [← hΘN q (tubePoint_notMem_carrier T hq), hU1]
  have hUq : ∀ q : closedBall (0 : ℂ) 1 × Circle, ‖(q.1 : ℂ)‖ < c → U (T.newTorus q) = q.2 :=
    fun q hqc => by
      by_cases hq : (q.1 : ℂ) = 0
      · rw [show q = (⟨0, mem_closedBall_self zero_le_one⟩, q.2) from Prod.ext (Subtype.ext hq) rfl]
        exact hU2 q.2
      · obtain ⟨t, -, ht⟩ := hpt q
        have hq' : 0 < ‖(q.1 : ℂ)‖ := norm_pos_iff.2 hq
        refine Circle.ext ?_
        rw [hUN q hq, ht q.2, htube t _ (smul_ne_zero hq'.ne' (Circle.coe_ne_zero _)) (by
          rwa [norm_smul, Circle.norm_coe, mul_one, norm_norm]), norm_smul, Circle.norm_coe,
          mul_one, norm_norm, Complex.real_smul, mul_div_cancel_left₀ _ (by simpa using hq)]
  set ε : ℝ := (√(1 + s))⁻¹ with hε
  have hε0 : 0 < ε := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hΨq : ∀ (u : ℝ) (q : closedBall (0 : ℂ) 1 × Circle), ‖(q.1 : ℂ)‖ < ε →
      Ψ u (T.newTorus q) = T.newTorus (q.1, Circle.exp u * q.2) := fun u q hqε => by
    by_cases hq : (q.1 : ℂ) = 0
    · rw [show q = (⟨0, mem_closedBall_self zero_le_one⟩, q.2) from Prod.ext (Subtype.ext hq) rfl]
      exact hΨ2 u q.2
    · obtain ⟨t, -, ht⟩ := hpt q
      have h1 : (1 + s) * Complex.normSq (‖(q.1 : ℂ)‖ • (q.2 : ℂ)) < 1 := by
        have h2 : ‖(q.1 : ℂ)‖ ^ 2 < ε ^ 2 := pow_lt_pow_left₀ hqε (norm_nonneg _) two_ne_zero
        rw [hε, inv_pow, Real.sq_sqrt (by linarith)] at h2
        rw [Complex.normSq_eq_norm_sq, norm_smul, Circle.norm_coe, mul_one, norm_norm]
        calc _ < (1 + s) * (1 + s)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ (by linarith)
      have h2 : H u (tubePoint T q) = tubePoint T (q.1, Circle.exp u * q.2) := by
        rw [show tubePoint T q = _ from ht q.2, ht, hrot t _ h1, Circle.coe_mul, mul_smul_comm]
      have h3 := tubePoint_notMem_carrier T hq
      rw [← hΘN q h3, hΨ1, ← hΘN (q.1, Circle.exp u * q.2) (tubePoint_notMem_carrier T hq)]
      exact congrArg (fun y => (Θ y : T.ZeroSurgerySpace)) (Subtype.ext h2)
  have hUc : Continuous U := by
    have h1 : Continuous fun p : Unit × T.ZeroSurgerySpace => U p.2 := by
      refine continuous_of_complement T Θ ?_ hc ?_
      · simp only [hU1]
        have hPc : ContinuousOn P L.carrierᶜ := fun x hx =>
          (hP x hx).1.continuousAt.continuousWithinAt
        exact (hPc.comp_continuous (continuous_subtype_val.comp continuous_snd)
          fun p => p.2.2).subtype_mk _
      · exact (continuous_snd.comp continuous_snd).continuousOn.congr fun p hp => hUq p.2 hp
    exact h1.comp ((continuous_const (y := ())).prodMk continuous_id)
  have hΨc : Continuous fun p : ℝ × T.ZeroSurgerySpace => Ψ p.1 p.2 := by
    refine continuous_of_complement T Θ ?_ hε0 ?_
    · simp only [hΨ1]
      exact continuous_subtype_val.comp (Θ.continuous.comp ((hHc.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _))
    · refine ContinuousOn.congr ?_ fun p hp => hΨq p.1 p.2 hp
      exact (T.newTorus.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((Circle.exp.continuous.comp continuous_fst).mul
          (continuous_snd.comp continuous_snd)))).continuousOn
  have hΨ0 : ∀ z, Ψ 0 z = z := fun z => by
    rcases hcases z with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · rw [hΨ1]
      exact congrArg (fun y => (Θ y : T.ZeroSurgerySpace)) (Subtype.ext (hH0 y))
    · rw [hΨ2, Circle.exp_zero, one_mul]
  have hΨadd : ∀ a b z, Ψ (a + b) z = Ψ a (Ψ b z) := fun a b z => by
    rcases hcases z with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · rw [hΨ1, hΨ1, hΨ1]
      exact congrArg (fun y => (Θ y : T.ZeroSurgerySpace)) (Subtype.ext (hHadd a b y))
    · rw [hΨ2, hΨ2, hΨ2, Circle.exp_add, mul_assoc]
  have hUΨ : ∀ a z, U (Ψ a z) = Circle.exp a * U z := fun a z => by
    rcases hcases z with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · rw [hΨ1, hU1, hU1]
      exact Circle.ext (hHang a y y.2)
    · rw [hΨ2, hU2, hU2, id, id]
  refine ⟨⟨U, hUc⟩, fun b => ?_, fun x => ?_, hUN, hU2⟩
  · obtain ⟨e, he⟩ := Knot.Milnor.exists_trivialization_of_equivariant Ψ hΨc hΨ0 hΨadd hUc
      (k := 1) one_ne_zero (fun a z => by rw [one_mul, hUΨ]) b
    obtain ⟨a, ha⟩ := Circle.exp_surjective b
    have hΨt : ∀ a, Continuous (Ψ a) := fun a => hΨc.comp (continuous_const.prodMk continuous_id)
    have hto : ∀ z : U ⁻¹' {b}, Ψ (-a) z ∈ U ⁻¹' {1} := fun z => by
      rw [mem_preimage, hUΨ, show U z = b from z.2, Circle.exp_neg, ha, inv_mul_cancel]
      rfl
    have hfrom : ∀ z : U ⁻¹' {1}, Ψ a z ∈ U ⁻¹' {b} := fun z => by
      rw [mem_preimage, hUΨ, show U z = 1 from z.2, ha, mul_one]
      rfl
    let f : U ⁻¹' {b} ≃ₜ U ⁻¹' {1} :=
      { toFun := fun z => ⟨Ψ (-a) z, hto z⟩
        invFun := fun z => ⟨Ψ a z, hfrom z⟩
        left_inv := fun z => Subtype.ext (by
          show Ψ a (Ψ (-a) z) = z
          rw [← hΨadd, add_neg_cancel, hΨ0])
        right_inv := fun z => Subtype.ext (by
          show Ψ (-a) (Ψ a z) = z
          rw [← hΨadd, neg_add_cancel, hΨ0])
        continuous_toFun := ((hΨt _).comp continuous_subtype_val).subtype_mk hto
        continuous_invFun := ((hΨt _).comp continuous_subtype_val).subtype_mk hfrom }
    exact ⟨e.transFiberHomeomorph f, he⟩
  · have hx := notMem_carrier_of_mem_exterior T x.2
    show (U (T.toSurgery x) : ℂ) = P x
    rw [← hΘS x hx, hU1]

end FurtherTheorems.ZeroSurgery
