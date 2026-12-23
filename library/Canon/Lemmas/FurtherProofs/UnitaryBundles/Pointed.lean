/-
Functions on the half-plane over a curve with one marked point.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Canon.Lemmas.FurtherProofs.LaszloSection.Mirror
import Canon.Lemmas.FurtherProofs.LaszloTheta.Basic
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Orbits
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# Functions with a pole at the marked point

If the first chart of a curve covered by the upper half-plane is the complement of the orbit of `i`,
the functions with poles on this orbit are the sections of flat bundles with a pole at the marked
point, and the order of a pole is read off the second chart.

## Main results

* `UnitaryBundles.Cover.IsPointed.hasPoles_iff`: the order of a pole on the second chart.
* `UnitaryBundles.extend_mem_polarSections_iff`: functions with poles as sections.
* `UnitaryBundles.Cover.IsPointed.finrank_ker`: the twists of the structure sheaf.
-/

noncomputable section

open Filter Topology UpperHalfPlane FlatConnection LaszloTheta QuantumRep.SUn
open FurtherProofs.LaszloSection LowDimensionalTopology.TwistedHodge
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D : Set ℍ}

/-- The points off the orbit of `i`. -/
theorem mem_offMarked_iff (hD : ∀ z, z ∈ D ↔ ∃ γ, j γ • I = z) (z : ℍ) :
    (z : ℂ) ∈ offMarked j ↔ z ∉ D := by
  rw [hD]
  refine (and_iff_right z.im_pos).trans ⟨fun h1 ⟨γ, hγ⟩ => h1 γ⁻¹ ?_, fun h1 γ hγ => h1 ⟨γ⁻¹, ?_⟩⟩
  · rw [moebius_coe, ← hγ, map_inv, inv_smul_smul]
    rfl
  · rw [moebius_coe] at hγ
    rw [map_inv, inv_smul_eq_iff]
    exact UpperHalfPlane.ext hγ.symm

variable {C : TwoChartCurve ℂ} {U : Cover j C} {d : ℕ}

/-- The group keeps the points that do not lie over the first chart. -/
theorem Cover.IsPointed.smul_mem_iff (hU : U.IsPointed d) (γ : Γ) (z : ℍ) :
    j γ • z ∈ U.D₀ ↔ z ∈ U.D₀ := by
  simp only [hU.mem_iff]
  exact ⟨fun ⟨δ, hδ⟩ => ⟨γ⁻¹ * δ, by rw [map_mul, mul_smul, hδ, map_inv, inv_smul_smul]⟩,
    fun ⟨δ, hδ⟩ => ⟨γ * δ, by rw [map_mul, mul_smul, hδ]⟩⟩

/-- The orders of the coordinate at the points that do not lie over the first chart. -/
theorem Cover.IsPointed.exists_order_eq (hj : IsProperCocompact j) (hU : U.IsPointed d) :
    ∃ f : ℂ → ℂ, (∀ z, U.v₀ z C.t = f z.1) ∧ (∀ z : ℍ, z ∉ U.D₀ → AnalyticAt ℂ f z) ∧
      ∀ z ∈ U.D₀, MeromorphicAt f z ∧ meromorphicOrderAt f z = (-d : ℤ) := by
  obtain ⟨n, f, hf, ha, hm⟩ := U.isChart₀.exists_hasPoles C.t
  obtain ⟨f', hf', ho⟩ := hU.exists_order
  obtain ⟨S, hS, -, hD⟩ := U.isChart₀.exists_finite
  refine ⟨f, hf, ha, fun z hz => ⟨(hm z hz).1, ?_⟩⟩
  obtain ⟨γ, rfl⟩ := (hU.mem_iff z).1 hz
  set z := j γ • I
  have hz : moebius (j γ)⁻¹ z = Complex.I := by
    rw [moebius_coe, inv_smul_smul]
    rfl
  have hd : deriv (moebius (j γ)⁻¹) z ≠ 0 := by
    rw [(hasDerivAt_moebius (j γ)⁻¹ z.im_pos).deriv]
    exact inv_ne_zero (pow_ne_zero _ (denom_moebius_ne_zero (j γ)⁻¹ z.im_pos))
  rw [← ho, ← hz, ← meromorphicOrderAt_comp_of_deriv_ne_zero
    ((differentiableOn_halfPlane_moebius (j γ)⁻¹).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)) hd]
  refine meromorphicOrderAt_congr ?_
  filter_upwards [eventually_notMem hj hS hD z] with w hw
  obtain ⟨w, hw, rfl⟩ := hw
  have h1 : (j γ)⁻¹ • w ∉ U.D₀ := fun h => hw (by
    obtain ⟨δ, hδ⟩ := (hU.mem_iff _).1 h
    exact (hU.mem_iff w).2 ⟨γ * δ, by rw [map_mul, mul_smul, hδ, smul_inv_smul]⟩)
  rw [Function.comp_apply, moebius_coe, ← hf' ⟨_, h1⟩,
    ← U.isChart₀.apply_smul γ ⟨_, h1⟩ ⟨w, hw⟩ (smul_inv_smul _ _)]
  exact (hf ⟨w, hw⟩).symm

/-- **The order of a pole on the second chart.** -/
theorem Cover.IsPointed.hasPoles_iff (hj : IsProperCocompact j) (hU : U.IsPointed d)
    {u : {z // z ∉ U.D₀} → ℂ} (hu : ∃ n, HasPoles n u) (m : ℕ) :
    HasPoles (m * d) u ↔ ∃ n, ∃ w : {z // z ∉ U.D₁} → ℂ, HasPoles n w ∧
      ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, u ⟨z, fun h => z.2 (.inl h)⟩ =
        U.v z (C.i₀ C.t) ^ m * w ⟨z, fun h => z.2 (.inr h)⟩ := by
  obtain ⟨t, ht, hta, htm⟩ := hU.exists_order_eq hj
  obtain ⟨S, hS, -, hD⟩ := U.isChart.exists_finite
  have hdis : ∀ z ∈ U.D₀, z ∉ U.D₁ := fun z h h' => Set.disjoint_left.1 U.disjoint h h'
  have hpow : ∀ z ∈ U.D₀, MeromorphicAt (t ^ m) z ∧
      meromorphicOrderAt (t ^ m) z = (-(m * d : ℕ) : ℤ) := fun z hz =>
    ⟨(htm z hz).1.pow m, by
      rw [meromorphicOrderAt_pow (htm z hz).1, (htm z hz).2, Nat.cast_mul, ← mul_neg,
        WithTop.coe_mul]
      rfl⟩
  constructor
  · rintro ⟨f, hf, ha, hm⟩
    obtain ⟨n, s, hs, hsa, hsm⟩ := U.isChart₁.exists_hasPoles (C.s ^ m)
    have hst : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, t z.1 ^ m * s z.1 = 1 := fun z => by
      have h1 := congrArg (U.v z) (congrArg (· ^ m) C.mul_eq_one)
      rw [one_pow, map_one, mul_pow, ← map_pow C.i₁, map_mul, map_pow, U.apply_i₀, U.apply_i₁,
        ht] at h1
      rw [← h1]
      exact congrArg _ (hs ⟨z, _⟩).symm
    have hP : MeromorphicOn (f * s) upperHalfPlaneSet := fun z hz => by
      lift z to ℍ using hz
      refine MeromorphicAt.mul ?_ ?_
      · by_cases hz : z ∈ U.D₀
        exacts [(hm z hz).1, (ha z hz).meromorphicAt]
      · by_cases hz : z ∈ U.D₁
        exacts [(hsm z hz).1, (hsa z hz).meromorphicAt]
    let w := toMeromorphicNFOn (f * s) upperHalfPlaneSet
    have hwn : ∀ z : ℍ, MeromorphicNFAt w z := fun z =>
      meromorphicNFOn_toMeromorphicNFOn _ _ z.im_pos
    have hwo : ∀ z : ℍ, meromorphicOrderAt w z = meromorphicOrderAt (f * s) z := fun z =>
      meromorphicOrderAt_toMeromorphicNFOn hP z.im_pos
    refine ⟨n, fun z => w z.1, ⟨w, fun _ => rfl, fun z hz => ?_, fun z hz => ?_⟩, fun z => ?_⟩
    · refine (hwn z).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
      rw [hwo]
      by_cases h0 : z ∈ U.D₀
      · have h1 : f =ᶠ[𝓝[≠] (z : ℂ)] f * s * t ^ m := by
          filter_upwards [eventually_notMem hj hS hD z] with w hw'
          obtain ⟨w, hw', rfl⟩ := hw'
          rw [mul_assoc, mul_comm s, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, hst ⟨w, hw'⟩,
            mul_one]
        have h2 := (hm z h0).2
        rw [meromorphicOrderAt_congr h1, meromorphicOrderAt_mul (hP z z.im_pos) (hpow z h0).1,
          (hpow z h0).2] at h2
        exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).1 ((zero_add _).trans_le h2)
      · exact ((ha z h0).mul (hsa z hz)).meromorphicOrderAt_nonneg
    · refine ⟨(hwn z).meromorphicAt, ?_⟩
      have h0 := ha z fun h => hdis z h hz
      rw [hwo, meromorphicOrderAt_mul h0.meromorphicAt (hsm z hz).1]
      exact (hsm z hz).2.trans (le_add_of_nonneg_left h0.meromorphicOrderAt_nonneg)
    · have h0 := (ha z.1 fun h => z.2 (.inl h)).mul (hsa z.1 fun h => z.2 (.inr h))
      have h1 : w z.1 = f z.1 * s z.1 := by
        rw [show w z.1 = _ from toMeromorphicNFOn_eq_toMeromorphicNFAt hP z.1.im_pos,
          toMeromorphicNFAt_eq_self.2 h0.meromorphicNFAt, Pi.mul_apply]
      refine Eq.trans ?_ (congrArg (U.v z (C.i₀ C.t) ^ m * ·) h1.symm)
      rw [hf, U.apply_i₀, ht, mul_left_comm, hst z, mul_one]
  · rintro ⟨n, w, ⟨f', hf', ha', -⟩, hw⟩
    obtain ⟨k, f, hf, ha, hm⟩ := hu
    refine ⟨f, hf, ha, fun z hz => ⟨(hm z hz).1, ?_⟩⟩
    have h1 : f =ᶠ[𝓝[≠] (z : ℂ)] t ^ m * f' := by
      filter_upwards [eventually_notMem hj hS hD z] with w hw'
      obtain ⟨w, hw', rfl⟩ := hw'
      have h2 := hw ⟨w, hw'⟩
      rw [hf, hf', U.apply_i₀, ht] at h2
      exact h2
    have h3 := ha' z (hdis z hz)
    rw [meromorphicOrderAt_congr h1, meromorphicOrderAt_mul (hpow z hz).1 h3.meromorphicAt,
      (hpow z hz).2]
    exact le_add_of_nonneg_right h3.meromorphicOrderAt_nonneg

section Mirror

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The orbit of the marked point. -/
theorem mem_markedOrbit_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hD : ∀ z, z ∈ D ↔ ∃ γ, mirrorHom h γ • I = z) (z : ℍ) :
    (z : ℂ) ∈ markedOrbit (mirrorMarking h) ↔ z ∈ D := by
  rw [← not_iff_not, ← mem_offMarked_iff hD, offMarked_mirrorHom hg hh]
  exact (and_iff_right z.im_pos).symm

/-- **Sections as functions with poles.**  Functions off the orbit of `i` which change by the
multipliers `R`, extended by zero. -/
theorem extend_mem_polarSections_iff (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hD : ∀ z, z ∈ D ↔ ∃ γ, mirrorHom h γ • I = z) {M N : ℕ}
    {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ x, IsUnit (R x))
    {u : {z // z ∉ D} → Fin M → ℂ} :
    Function.extend (fun z : {z // z ∉ D} => (z.1 : ℂ)) u 0 ∈ polarSections (mirrorMarking h) R N ↔
      (∀ i, HasPoles N fun z => u z i) ∧ ∀ x (z z' : {z // z ∉ D}),
        mirrorHom h (PresentedGroup.of x) • z.1 = z' → u z' = (R x).mulVec (u z) := by
  have hE : Function.Injective fun z : {z // z ∉ D} => (z.1 : ℂ) := fun z z' h =>
    Subtype.ext (UpperHalfPlane.ext h)
  set F := Function.extend (fun z : {z // z ∉ D} => (z.1 : ℂ)) u 0
  have hF : ∀ z : {z // z ∉ D}, F z.1 = u z := fun z => hE.extend_apply u 0 z
  have hoff := mem_markedOrbit_iff hg hh hD
  have hj := isProperCocompact_mirrorHom hg hh
  have hopen := isOpen_offMarked hj
  have hnear := eventually_notMem hj (Set.finite_singleton I) (D := D) fun z => (hD z).trans
    ⟨fun ⟨γ, hγ⟩ => ⟨γ⁻¹, by simp [← hγ]⟩, fun ⟨γ, hγ⟩ => ⟨γ⁻¹, by
      rw [← Set.mem_singleton_iff.1 hγ, map_inv, inv_smul_smul]⟩⟩
  have hinv : ∀ γ z, mirrorHom h γ • z ∈ D ↔ z ∈ D := fun γ z => by
    simp only [hD]
    exact ⟨fun ⟨δ, hδ⟩ => ⟨γ⁻¹ * δ, by rw [map_mul, mul_smul, hδ, map_inv, inv_smul_smul]⟩,
      fun ⟨δ, hδ⟩ => ⟨γ * δ, by rw [map_mul, mul_smul, hδ]⟩⟩
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    have h5 : ∀ x (z z' : {z // z ∉ D}), mirrorHom h (PresentedGroup.of x) • z.1 = z' →
        u z' = (R x).mulVec (u z) := fun x z z' hz => by
      rw [← hF, ← hF, ← hz, mirrorHom_of hg hh]
      exact h2 x z.1 fun hd => z.2 ((hoff z.1).1 hd)
    refine ⟨fun i => ⟨fun w => F w i, fun z => congrFun (hF z).symm i, fun z hz => ?_,
      fun z hz => ?_⟩, h5⟩
    · have h6 := h1 i
      rw [IsHolomorphicOffOrbit, ← offMarked_mirrorHom hg hh] at h6
      exact h6.analyticAt (hopen.mem_nhds ((mem_offMarked_iff hD z).2 hz))
    · obtain ⟨γ, rfl⟩ := (hD z).1 hz
      obtain ⟨S, -, hS⟩ := exists_mem_mulVec (T := ⊤) (PresentedGroup.closure_range_of _) hinv
        (fun x => ⟨(hR x).unit, trivial, h5 x⟩) γ
      obtain ⟨h6, h7⟩ := le_meromorphicOrderAt_iff_exists.2 h4
      have h8 := le_meromorphicOrderAt_smul (z := I) (a := mirrorHom h γ)
        (L := S.1.mulVecLin.toContinuousLinearMap) h6 h7 (by
          filter_upwards [hnear (mirrorHom h γ • I)] with w hw
          obtain ⟨w, h9, rfl⟩ := hw
          have h10 : (mirrorHom h γ)⁻¹ • w ∉ D := fun hd => h9 (by
            rwa [← map_inv, hinv] at hd)
          rw [moebius_coe, hF ⟨w, h9⟩, hF ⟨_, h10⟩]
          exact hS ⟨_, h10⟩ _ (smul_inv_smul _ _))
      exact ⟨meromorphicAt_clm (ContinuousLinearMap.proj i) h8.1,
        le_meromorphicOrderAt_clm (ContinuousLinearMap.proj i) h8.1 h8.2⟩
  · rintro ⟨h1, h2⟩
    choose f hf ha hm using h1
    have hFf : ∀ i, ∀ w ∈ offMarked (mirrorHom h), F w i = f i w := fun i w hw => by
      lift w to ℍ using hw.1
      have h3 := (mem_offMarked_iff hD w).1 hw
      rw [hF ⟨w, h3⟩]
      exact hf i ⟨w, h3⟩
    refine ⟨fun i => ?_, fun x z hz => ?_, fun w hw => ?_, ?_⟩
    · rw [IsHolomorphicOffOrbit, ← offMarked_mirrorHom hg hh]
      intro w hw
      have h3 : (fun w => F w i) =ᶠ[𝓝 w] f i :=
        eventually_of_mem (hopen.mem_nhds hw) (hFf i)
      have h5 := hw.1
      lift w to ℍ using h5
      exact ((ha i w ((mem_offMarked_iff hD w).1 hw)).differentiableAt.congr_of_eventuallyEq
        h3).differentiableWithinAt
    · rw [← mirrorHom_of hg hh]
      have h3 := fun hd => hz ((hoff z).2 hd)
      rw [hF ⟨z, h3⟩, hF ⟨_, fun hd => h3 ((hinv _ z).1 hd)⟩]
      exact h2 x ⟨z, h3⟩ _ rfl
    · refine Function.extend_apply' _ _ _ ?_
      rintro ⟨z, rfl⟩
      exact hw.elim (fun h => h.not_gt z.1.im_pos) fun h => z.2 ((hoff z).1 h)
    · have hI : I ∈ D := (hD I).2 ⟨1, by simp⟩
      choose b hb hfb using fun i => le_meromorphicOrderAt_iff_exists.1 (hm i I hI)
      refine ⟨fun s i => b i s, analyticAt_pi_iff.2 hb, ?_⟩
      have h3 := hnear I
      rw [← add_zero ((I : ℍ) : ℂ), ← map_add_left_nhdsNE, eventually_map] at h3
      filter_upwards [h3, eventually_all.2 hfb] with s hs hb
      obtain ⟨w, hw, hs⟩ := hs
      exact funext fun i => by
        rw [← hb i, ← hFf i _ (hs ▸ (mem_offMarked_iff hD w).2 hw)]
        rfl

variable {C : TwoChartCurve ℂ} {U : Cover (mirrorHom h) C} {d : ℕ}

/-- **The twists of the structure sheaf** are the functions with a pole at the marked point. -/
theorem Cover.IsPointed.finrank_ker (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (m : ℕ) : Module.finrank ℂ (LinearMap.ker (C.twistedDifference m)) =
      functionCount (mirrorMarking h) (m * d) := by
  have hE : Function.Injective fun z : {z // z ∉ U.D₀} => (z.1 : ℂ) := fun z z' h =>
    Subtype.ext (UpperHalfPlane.ext h)
  let e : ({z // z ∉ U.D₀} → Fin 1 → ℂ) → ℂ → Fin 1 → ℂ := fun u =>
    Function.extend (fun z : {z // z ∉ U.D₀} => (z.1 : ℂ)) u 0
  have he : ∀ u (z : {z // z ∉ U.D₀}), e u z.1 = u z := fun u z => hE.extend_apply _ _ z
  have he0 : ∀ u w, (¬∃ z : {z // z ∉ U.D₀}, (z.1 : ℂ) = w) → e u w = 0 := fun u w hw =>
    Function.extend_apply' _ _ _ hw
  have hext : ∀ {f f' : ℂ → Fin 1 → ℂ}, (∀ z : {z // z ∉ U.D₀}, f z.1 = f' z.1) →
      (∀ w, (¬∃ z : {z // z ∉ U.D₀}, (z.1 : ℂ) = w) → f w = f' w) → f = f' := fun h h' =>
    funext fun w => by
      by_cases hw : ∃ z : {z // z ∉ U.D₀}, (z.1 : ℂ) = w
      · obtain ⟨z, rfl⟩ := hw
        exact h z
      · exact h' w hw
  let Φ : LinearMap.ker (C.twistedDifference m) →ₗ[ℂ] ℂ → Fin 1 → ℂ :=
    { toFun := fun p => e fun z _ => U.v₀ z p.1.1
      map_add' := fun p p' => hext (fun z => by
        rw [Pi.add_apply, he, he, he]
        exact funext fun _ => map_add _ _ _) fun w hw => by
          rw [Pi.add_apply, he0 _ _ hw, he0 _ _ hw, he0 _ _ hw, add_zero]
      map_smul' := fun c p => hext (fun z => by
        rw [Pi.smul_apply, he, he]
        exact funext fun _ => map_smul _ _ _) fun w hw => by
          rw [Pi.smul_apply, he0 _ _ hw, he0 _ _ hw, smul_zero] }
  have hj := isProperCocompact_mirrorHom hg hh
  have hunit : ∀ _ : Fin g × Fin 2, IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun _ => isUnit_one
  have hΦ : ∀ p (z : {z // z ∉ U.D₀}) i, Φ p z.1 i = U.v₀ z p.1.1 := fun p z i =>
    congrFun (he (fun z _ => U.v₀ z p.1.1) z) i
  have hmem : ∀ p, p ∈ LinearMap.ker (C.twistedDifference m) ↔ C.i₀ p.1 = C.i₀ C.t ^ m * C.i₁ p.2 :=
    fun p => LinearMap.mem_ker.trans (sub_eq_zero.trans (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rfl))
  have hinj : Function.Injective Φ := fun p p' hp => by
    have h1 : p.1.1 = p'.1.1 := U.isChart₀.eq_of_forall fun z => by rw [← hΦ p z 0, hp, hΦ]
    have h2 : C.i₀ C.t ^ m * C.i₁ p.1.2 = C.i₀ C.t ^ m * C.i₁ p'.1.2 :=
      ((hmem _).1 p.2).symm.trans ((congrArg C.i₀ h1).trans ((hmem _).1 p'.2))
    exact Subtype.ext (Prod.ext h1 (C.injective₁ ((C.overlapUnit.isUnit.pow m).mul_left_cancel h2)))
  have hrange : LinearMap.range Φ = polarSections (mirrorMarking h)
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) (m * d) := by
    ext f
    constructor
    · rintro ⟨p, rfl⟩
      refine (extend_mem_polarSections_iff hg hh hU.mem_iff hunit
        (u := fun z _ => U.v₀ z p.1.1)).2 ⟨fun _ => ?_, fun x z z' hz => ?_⟩
      · refine (hU.hasPoles_iff hj (U.isChart₀.exists_hasPoles _) m).2 ?_
        obtain ⟨n, hn⟩ := U.isChart₁.exists_hasPoles p.1.2
        refine ⟨n, _, hn, fun z => ?_⟩
        rw [← U.apply_i₀, (hmem _).1 p.2, map_mul, map_pow, U.apply_i₁]
      · rw [Matrix.one_mulVec, U.isChart₀.apply_smul _ _ _ hz]
    · intro hf
      obtain ⟨u, rfl⟩ : ∃ u, e u = f := ⟨fun z => f z.1, hext (fun z => he _ z) fun w hw => by
        rw [he0 _ _ hw]
        refine (hf.2.2.1 w ?_).symm
        by_contra! hn
        lift w to ℍ using hn.1
        exact hw ⟨⟨w, fun h => hn.2 ((mem_markedOrbit_iff hg hh hU.mem_iff w).2 h)⟩, rfl⟩⟩
      obtain ⟨h1, h2⟩ := (extend_mem_polarSections_iff hg hh hU.mem_iff hunit).1 hf
      have h3 : ∀ γ (z z' : {z // z ∉ U.D₀}), mirrorHom h γ • z.1 = z' → u z' 0 = u z 0 :=
        fun γ z z' hz => by
          obtain ⟨R, hR, h3⟩ := exists_mem_mulVec (T := Subgroup.prod ⊤ ⊥)
            (PresentedGroup.closure_range_of _) hU.smul_mem_iff
            (fun x => ⟨1, ⟨trivial, rfl⟩, h2 x⟩) γ
          obtain rfl : R = 1 := hR.2
          simpa using congrFun (h3 z z' hz) 0
      obtain ⟨a, ha, -⟩ := U.isChart₀.existsUnique _ _ (h1 0) h3
      obtain ⟨n, w, hw, hwe⟩ := (hU.hasPoles_iff hj ⟨_, h1 0⟩ m).1 (h1 0)
      obtain ⟨S, hS, -, hD⟩ := U.isChart.exists_finite
      obtain ⟨b, hb, -⟩ := U.isChart₁.existsUnique n w hw fun γ z z' hz => by
        have h4 := mulVec_of_forall_notMem hj hS hD Set.subset_union_right (u := fun z _ => w z)
          (R := (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ => hw) (γ := γ) (fun z z' hn hz => ?_) hz
        · simpa using congrFun h4 0
        have hn' : z'.1 ∉ U.D₀ ∪ U.D₁ := fun h => hn (by
          obtain ⟨δ, hδ⟩ := (hD _).1 h
          exact (hD _).2 ⟨δ * γ, by rwa [map_mul, mul_smul, hz]⟩)
        have h5 := hwe ⟨z', hn'⟩
        rw [h3 γ ⟨z, fun h => hn (.inl h)⟩ _ hz, hwe ⟨z, hn⟩,
          U.isChart.apply_smul γ ⟨z, hn⟩ ⟨z', hn'⟩ hz] at h5
        rw [Matrix.one_mulVec]
        exact funext fun _ => (mul_left_cancel₀ (pow_ne_zero m
          (C.overlapUnit.isUnit.map (U.v ⟨z, hn⟩)).ne_zero) h5).symm
      refine ⟨⟨(a, b), (hmem _).2 (U.isChart.eq_of_forall fun z => ?_)⟩, ?_⟩
      · rw [U.apply_i₀, ha, hwe z, map_mul, map_pow, U.apply_i₁, hb]
      · have h4 : (fun (z : {z // z ∉ U.D₀}) (_ : Fin 1) => U.v₀ z a) = u :=
          funext fun z => funext fun i => by rw [ha, Subsingleton.elim i 0]
        exact congrArg e h4
  rw [functionCount, ← hrange, LinearMap.finrank_range_of_inj hinj]

end Mirror

end UnitaryBundles
