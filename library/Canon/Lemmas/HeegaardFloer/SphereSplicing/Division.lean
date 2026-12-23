/-
Division by the zeros of the field of a sphere sum.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.LowerSum
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Negative

/-!
# Division by the zeros of a sphere sum

The field of a sphere sum is invertible off finitely many points.  A section that it carries to a
decaying section decays, as soon as it is smooth at these points.  Where the field multiplies the
first coordinate by a polynomial with simple roots, as it does for a small sphere spliced in,
smoothness follows from the equation: a solution whose right-hand side comes through the field, and
that vanishes on the cokernels, comes through the field itself.

## Main results

* `HeegaardFloer.SphereSplicing.mem_stripSections_of_fieldMul`: what a sphere sum carries to a
  decaying section.
* `HeegaardFloer.SphereSplicing.exists_eqOn_firstScale`: division by simple zeros in a disc.
* `HeegaardFloer.SphereSplicing.IsSplice.exists_fieldMul_eq`,
  `HeegaardFloer.SphereSplicing.IsSplice.exists_fieldMul_eq_lower`: division by the field of a small
  sphere, of first Chern number at least and at most zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- An isomorphism that keeps the real vectors carries no other vector to them. -/
theorem mem_realVectors_of_isUnit {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (h : ∀ w ∈ realVectors d, A w ∈ realVectors d) {w : Fin d → ℂ} (hw : A w ∈ realVectors d) :
    w ∈ realVectors d := by
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).1
  let B : CR.realSubspace d →ₗ[ℝ] CR.realSubspace d := A.toLinearMap.restrict h
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := B)).1
    (fun u u' huu => Subtype.ext (hi (congrArg Subtype.val huu))) ⟨A w, hw⟩
  have h1 : A u = A w := congrArg Subtype.val hu
  exact hi h1 ▸ u.2

/-- A section that a sphere sum carries to a decaying one, and that is smooth at the points, is
decaying. -/
theorem mem_stripTargets_of_fieldMul (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (h : r.IsSphereSum J r' M p v) {ξ : ℝ × ℝ → Fin d → ℂ} (h0 : ∀ q ∉ strip, ξ q = 0)
    (hξ : ∀ k, ContDiffAt ℝ ∞ ξ (p k)) (hM : fieldMul M ξ ∈ stripTargets d) :
    ξ ∈ stripTargets d := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff h
  have hZ := isZeroMap_of_isSphereSum hr hr' h
  have hinv : ∀ q ∈ strip, q ∉ range p → Ring.inverse (M q) (fieldMul M ξ q) = ξ q := fun q hq hp =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hZ.isUnit hq hp)) (ξ q)
  have hK : ∀ q ∈ strip, q ∉ range p → ContDiffWithinAt ℝ ∞ (fun x => Ring.inverse (M x)) strip q :=
    fun q hq hp => by
      obtain ⟨u, hu⟩ := hZ.isUnit hq hp
      exact (hu ▸ u.contDiffAt_ringInverse).comp_contDiffWithinAt q (h.contDiffOn q hq)
  have hoff : ∀ q ∉ range p, ∀ᶠ x in 𝓝[strip] q, x ∉ range p := fun q hq =>
    mem_nhdsWithin_of_mem_nhds ((finite_range p).isClosed.isOpen_compl.mem_nhds hq)
  have hsm : ContDiffOn ℝ ∞ ξ strip := fun q hq => by
    by_cases hp : q ∈ range p
    · obtain ⟨k, rfl⟩ := hp
      exact (hξ k).contDiffWithinAt
    · refine ((hK q hq hp).clm_apply (hM.2.1 q hq)).congr_of_eventuallyEq ?_ (hinv q hq hp).symm
      filter_upwards [hoff q hp, self_mem_nhdsWithin] with x hx hxs using (hinv x hxs hx).symm
  -- the inverse of the field away from the points
  let K (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - χ q) • Ring.inverse (M q)
  have hKs : ContDiffOn ℝ ∞ K strip := fun q hq => by
    by_cases hp : q ∈ range p
    · obtain ⟨k, rfl⟩ := hp
      refine (contDiffWithinAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
        ).congr_of_eventuallyEq_of_mem ?_ hq
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hχ.eventually_one k)] with x hx
      simp only [K, show χ x = 1 from hx, sub_self]
      exact zero_smul ℝ (Ring.inverse (M x))
    · exact (contDiff_const.sub hχ.cutoff.contDiff).contDiffWithinAt.smul (hK q hq hp)
  obtain ⟨R, hR⟩ := hχ.cutoff.late
  have hlim : ∀ σ : ℤˣ, (∃ L, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (L s)) ∧ EndLimit M L σ) →
      ∃ L, EndLimit K L σ := fun σ ⟨L, hL, hML⟩ => by
    refine ⟨_, (hML.inverse hL).congr (T₀ := R) fun q hq hqR => ?_⟩
    simp only [K, hR q (hqR.trans (by rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [le_abs_self, neg_le_abs])), sub_zero, one_smul]
  obtain ⟨L, hL⟩ := hlim 1 (hχ.exists_endLimit hr hr' hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2)
  obtain ⟨L', hL'⟩ := hlim (-1) (hχ.exists_endLimit hr hr' hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1)
  have h1 := clm_apply_mem_stripTargets (hasBoundedDeriv_of_endLimits hKs hL hL') hM
  have h2 : (fun q => χ q • ξ q) ∈ stripTargets d := mem_stripTargets_of_ends
    (fun q hq => by rw [h0 q hq, smul_zero]) (hχ.cutoff.contDiff.contDiffOn.smul hsm) fun σ =>
      ((EndLimit.const (0 : Fin d → ℂ) σ).congr (T₀ := R) fun q _ hqR => by
        rw [hR q (hqR.trans (by rcases Int.units_eq_one_or σ with rfl | rfl <;>
          simp [le_abs_self, neg_le_abs])), zero_smul]).convergesAtEnd
  have h3 : ξ = (fun q => K q (fieldMul M ξ q)) + fun q => χ q • ξ q := funext fun q => by
    by_cases hq : q ∈ strip
    · by_cases hp : q ∈ range p
      · obtain ⟨k, rfl⟩ := hp
        simp [K, (hχ.eventually_one k).self_of_nhds]
      · simp only [Pi.add_apply, K, smul_apply]
        rw [hinv q hq hp, ← add_smul, sub_add_cancel, one_smul]
    · simp [h0 q hq]
  exact h3 ▸ (targetSubmodule d).add_mem h1 h2

/-- An unknown that a sphere sum carries to an admitted one, and that is smooth at the points, is
admitted. -/
theorem mem_stripSections_of_fieldMul (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (h : r.IsSphereSum J r' M p v) {ξ : ℝ × ℝ → Fin d → ℂ} (h0 : ∀ q ∉ strip, ξ q = 0)
    (hξ : ∀ k, ContDiffAt ℝ ∞ ξ (p k)) (hM : fieldMul M ξ ∈ stripSections d) :
    ξ ∈ stripSections d := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff h
  have hZ := isZeroMap_of_isSphereSum hr hr' h
  have h4 : ∀ t c : ℝ, c = 0 ∨ c = 1 → fieldMul M ξ (c, t) ∈ realVectors d →
      ξ (c, t) ∈ realVectors d := fun t c hc => by
    refine mem_realVectors_of_isUnit (hZ.isUnit ?_ ?_) fun w hw => hχ.map_real hr hr' hc t hw
    · rcases hc with rfl | rfl <;> simp [strip]
    · rintro ⟨k, hk⟩
      have h := (hχ.interior k).1
      rw [hk] at h
      rcases hc with rfl | rfl <;> simp at h
  exact ⟨mem_stripTargets_of_fieldMul hr hr' h h0 hξ hM.1, fun t =>
    ⟨h4 t 0 (Or.inl rfl) (hM.2 t).1, h4 t 1 (Or.inr rfl) (hM.2 t).2⟩⟩

/-- Division by simple zeros in a disc. -/
theorem exists_eqOn_firstScale [NeZero d] {a : Fin n → ℂ} (ha : Function.Injective a) {R ρ : ℝ}
    (haR : ∀ k, ‖a k‖ < R) (hR : R < ρ) (hρ : 0 < ρ) {η g : ℂ → Fin d → ℂ}
    (hη : ContDiffOn ℝ ∞ η (Metric.ball 0 ρ)) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 ρ))
    (h : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      sphereOperator η z = firstScale d (∏ k, (z - a k)) (g z)) (h0 : ∀ k, η (a k) 0 = 0) :
    ∃ ξ : ℂ → Fin d → ℂ, ContDiff ℝ ∞ ξ ∧
      ∀ z, ‖z‖ < R → η z = firstScale d (∏ k, (z - a k)) (ξ z) := by
  obtain ⟨R₁, hR₁, hR₁ρ⟩ := exists_between (max_lt hR hρ)
  obtain ⟨R₂, hR₂, hR₂ρ⟩ := exists_between hR₁ρ
  let χ : ContDiffBump (0 : ℂ) := ⟨R₁, R₂, (le_max_right _ _).trans_lt hR₁, hR₂⟩
  have hRR₁ : R < R₁ := (le_max_left _ _).trans_lt hR₁
  let ζ (z : ℂ) : Fin d → ℂ := χ z • η z
  have hout {z : ℂ} (hz : R₂ < ‖z‖) : ζ =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    simp only [ζ, χ.zero_of_le_dist (show R₂ ≤ dist w 0 by simpa using le_of_lt hw), zero_smul,
      Pi.zero_apply]
  have hin {z : ℂ} (hz : ‖z‖ < R₁) : ζ =ᶠ[𝓝 z] η := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp only [ζ, χ.one_of_mem_closedBall (by simpa using le_of_lt hw), one_smul]
  have hζ : ContDiff ℝ ∞ ζ := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ ρ with hz | hz
    · exact χ.contDiff.contDiffAt.smul
        (hη.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout (hR₂ρ.trans_le hz))
  have hζη {z : ℂ} (hz : ‖z‖ < R₁) : sphereOperator ζ z = firstScale d (∏ k, (z - a k)) (g z) := by
    rw [sphereOperator_congr (hin hz), h z (mem_ball_zero_iff.2 (hz.trans hR₁ρ))]
  have hP {z : ℂ} (hz : R < ‖z‖) : ∏ k, (z - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ e =>
    ((haR k).trans hz).ne (congrArg norm (sub_eq_zero.1 e)).symm
  -- the quotient of the right-hand side
  let f (z : ℂ) : Fin d → ℂ :=
    if ‖z‖ < R₁ then g z else firstScale d (∏ k, (z - a k))⁻¹ (sphereOperator ζ z)
  have hf {z : ℂ} (hz : R < ‖z‖) :
      f z = firstScale d (∏ k, (z - a k))⁻¹ (sphereOperator ζ z) := by
    simp only [f]
    split_ifs with h1
    · rw [hζη h1, firstScale_inv_apply (hP hz)]
    · rfl
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ R₁ with hz | hz
    · refine (hg.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (hz.trans hR₁ρ)))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
        using if_pos hw
    · have h1 : ContDiffAt ℝ ∞ (fun z => (∏ k, (z - a k))⁻¹) z :=
        ((differentiable_prod a).contDiff.restrict_scalars ℝ).contDiffAt.inv (hP (hRR₁.trans_le hz))
      refine (((contDiff_firstScale contDiff_id).contDiffAt.comp z h1).clm_apply
        (contDiff_sphereOperator hζ).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hRR₁.trans_le hz)]
        with w hw using hf hw
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R₂) fun z hz => ?_
    rw [mem_closedBall_zero_iff, not_le] at hz
    rw [hf ((hRR₁.trans hR₂).trans hz), sphereOperator_congr (hout hz)]
    simp [sphereOperator]
  obtain ⟨ξ, hξ, -, h1⟩ := exists_eq_firstScale ha hζ ⟨hfs, hfc⟩ (fun z => by
    rcases lt_or_ge ‖z‖ R₁ with hz | hz
    · rw [hζη hz, show f z = g z from if_pos hz]
    · have h2 := firstScale_inv_apply (inv_ne_zero (hP (hRR₁.trans_le hz))) (sphereOperator ζ z)
      rw [inv_inv] at h2
      rw [hf (hRR₁.trans_le hz), h2]) fun k => by
    rw [(hin ((haR k).trans hRR₁)).eq_of_nhds, h0]
  exact ⟨ξ, hξ, fun z hz => by rw [← h1, (hin (hz.trans hRR₁)).eq_of_nhds]⟩

/-- The coordinates of the points of a disc. -/
theorem mem_ball_iff (c : ℝ × ℝ) {ρ ε : ℝ} (hε : 0 < ε) {z : ℂ} :
    z ∈ Metric.ball (0 : ℂ) (ρ / ε) ↔ StripRep.distFrom c (unzoom c ε z) < ρ := by
  rw [mem_ball_zero_iff, distFrom_unzoom c hε, lt_div_iff₀' hε]

variable [NeZero d] {a : Fin n → ℂ} {c : ℝ × ℝ} {ρ R ε : ℝ}

/-- **Division by the zeros of a sphere sum**, when near the points the field multiplies the first
coordinate by the polynomial with the roots `a k`, between the frames `A` and `B`. -/
theorem exists_fieldMul_eq_of_division (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (h : r.IsSphereSum J r' M (fun k => unzoom c ε (a k)) v) (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε)
    (hR : R * ε < ρ) (hρ : 0 < ρ) (hdisc : ∀ q, StripRep.distFrom c q < ρ → q ∈ strip)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A {q | StripRep.distFrom c q < ρ})
    (hA' : ∀ q, StripRep.distFrom c q < ρ → IsUnit (A q))
    (hB : ContDiffOn ℝ ∞ B {q | StripRep.distFrom c q < ρ})
    (hB' : ∀ q, StripRep.distFrom c q < ρ → IsUnit (B q))
    (hM : ∀ q, StripRep.distFrom c q < ρ →
      M q = A q * firstScale d (∏ k, (zoom c ε q - a k)) * B q)
    {η : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d) {g : ℂ → Fin d → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 (ρ / ε)))
    (he : ∀ z ∈ Metric.ball (0 : ℂ) (ρ / ε),
      sphereOperator (fun z => Ring.inverse (A (unzoom c ε z)) (η (unzoom c ε z))) z =
        firstScale d (∏ k, (z - a k)) (g z))
    (h0 : ∀ k, Ring.inverse (A (unzoom c ε (a k))) (η (unzoom c ε (a k))) 0 = 0) :
    ∃ ξ ∈ stripSections d, fieldMul M ξ = η := by
  have hopen : IsOpen {q | StripRep.distFrom c q < ρ} :=
    isOpen_lt (continuous_distFrom c) continuous_const
  have hinv {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      (hC : ContDiffOn ℝ ∞ C {q | StripRep.distFrom c q < ρ})
      (hC' : ∀ q, StripRep.distFrom c q < ρ → IsUnit (C q)) :
      ContDiffOn ℝ ∞ (fun q => Ring.inverse (C q)) {q | StripRep.distFrom c q < ρ} := fun q hq => by
    obtain ⟨u, hu⟩ := hC' q hq
    exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
      (C q)).comp_contDiffWithinAt q (hC q hq)
  have hη' : ContDiffOn ℝ ∞ (fun z => Ring.inverse (A (unzoom c ε z)) (η (unzoom c ε z)))
      (Metric.ball 0 (ρ / ε)) :=
    ((hinv hA hA').clm_apply (hη.1.2.1.mono hdisc)).comp (contDiff_unzoom c ε).contDiffOn
      fun z hz => (mem_ball_iff c hε).1 hz
  obtain ⟨θ, hθ, hθη⟩ := exists_eqOn_firstScale (fun k l hkl => h.injective
    (congrArg (unzoom c ε) hkl)) haR ((lt_div_iff₀ hε).2 hR) (div_pos hρ hε) hη' hg he h0
  classical
  let ξ (q : ℝ × ℝ) : Fin d → ℂ := if StripRep.distFrom c q < R * ε then
    Ring.inverse (B q) (θ (zoom c ε q)) else Ring.inverse (M q) (η q)
  have hlt {q : ℝ × ℝ} (hq : StripRep.distFrom c q < R * ε) : StripRep.distFrom c q < ρ :=
    hq.trans hR
  have hp (k : Fin n) : StripRep.distFrom c (unzoom c ε (a k)) < R * ε := by
    rw [distFrom_unzoom c hε, mul_comm]
    exact mul_lt_mul_of_pos_right (haR k) hε
  have hMξ : fieldMul M ξ = η := funext fun q => by
    rw [fieldMul_apply]
    simp only [ξ]
    split_ifs with hq
    · have hz := hθη (zoom c ε q) (by rwa [norm_zoom c q hε, div_lt_iff₀ hε])
      simp only [unzoom_zoom c hε.ne'] at hz
      rw [hM q (hlt hq)]
      have h1 : B q (Ring.inverse (B q) (θ (zoom c ε q))) = θ (zoom c ε q) :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hB' q (hlt hq))) _
      show A q (firstScale d _ (B q (Ring.inverse (B q) _))) = _
      rw [h1, ← hz]
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hA' q (hlt hq))) (η q)
    · by_cases hs : q ∈ strip
      · refine DFunLike.congr_fun (Ring.mul_inverse_cancel _
          (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hs ?_))) (η q)
        rintro ⟨k, rfl⟩
        exact hq (hp k)
      · rw [hη.1.1 q hs, map_zero, map_zero]
  refine ⟨ξ, mem_stripSections_of_fieldMul hr hr' h (fun q hq => ?_) (fun k => ?_) (hMξ ▸ hη), hMξ⟩
  · simp only [ξ, if_neg fun hq' => hq (hdisc q (hlt hq')), hη.1.1 q hq, map_zero]
  · have hk := (isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds (hp k)
    refine (((hinv hB hB').contDiffAt (hopen.mem_nhds (hlt (hp k)))).clm_apply
      (hθ.comp (contDiff_zoom c ε)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hk] with q hq using if_pos hq

variable {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In the frame of the sphere a section is smooth. -/
theorem IsSplice.contDiffOn_inverse {P : ℂ → ℂ} (h : IsSplice J r r' S P c ρ R ε N)
    (hc : IsNode J r c ρ) {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η strip) :
    ContDiffOn ℝ ∞ (fun z => Ring.inverse (N (unzoom c ε z)) (η (unzoom c ε z)))
      (unzoom c ε ⁻¹' {q | StripRep.distFrom c q < ρ}) := by
  refine ContDiffOn.comp (t := {q | StripRep.distFrom c q < ρ}) (g := fun q => Ring.inverse (N q)
    (η q)) (fun q hq => ?_) (contDiff_unzoom c ε).contDiffOn fun _ h => h
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq)
  exact ((hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
    (N q)).comp_contDiffWithinAt q (h.contDiffOn q hq)).clm_apply (hη.mono (fun q hq =>
      ⟨Ioo_subset_Icc_self (hc.interior q (le_of_lt hq)).1, mem_univ _⟩) q hq)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator of the spliced disk in the frame of the sphere. -/
theorem IsSplice.operator_eq_inverse {P : ℂ → ℂ} (h : IsSplice J r r' S P c ρ R ε N)
    (hc : IsNode J r c ρ) (hε : 0 < ε) {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η strip)
    {q : ℝ × ℝ} (hq : StripRep.distFrom c q < ρ) :
    r'.operator J η q = ε⁻¹ • N q (sphereOperator
      (fun z => Ring.inverse (N (unzoom c ε z)) (η (unzoom c ε z))) (zoom c ε q)) := by
  have hopen : IsOpen {q | StripRep.distFrom c q < ρ} :=
    isOpen_lt (continuous_distFrom c) continuous_const
  rw [← h.operator_eq hc (hopen.preimage (contDiff_unzoom c ε).continuous)
    (h.contDiffOn_inverse hc hη) hq (by rwa [mem_preimage, unzoom_zoom c hε.ne'])]
  refine operator_congr ⟨Ioo_subset_Icc_self (hc.interior q hq.le).1, mem_univ _⟩
    (mem_nhdsWithin_of_mem_nhds ?_)
  filter_upwards [hopen.mem_nhds hq] with x hx
  simp only [unzoom_zoom c hε.ne']
  exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _
    (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective x hx))) (η x)).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator of the spliced disk has continuous values near the sphere. -/
theorem IsSplice.continuousAt_operator {P : ℂ → ℂ} (h : IsSplice J r r' S P c ρ R ε N)
    (hc : IsNode J r c ρ) (hε : 0 < ε) {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η strip)
    {q : ℝ × ℝ} (hq : StripRep.distFrom c q < ρ) : ContinuousAt (r'.operator J η) q := by
  have hopen : IsOpen {q | StripRep.distFrom c q < ρ} :=
    isOpen_lt (continuous_distFrom c) continuous_const
  have hU := hopen.preimage (contDiff_unzoom c ε).continuous
  have h1 := ((h.contDiffOn_inverse hc hη).continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
    (x := zoom c ε q) (hU.mem_nhds (by rwa [mem_preimage, unzoom_zoom c hε.ne']))
  have h2 : ContinuousAt (sphereOperator fun z =>
      Ring.inverse (N (unzoom c ε z)) (η (unzoom c ε z))) (zoom c ε q) :=
    (h1.clm_apply continuousAt_const).add ((h1.clm_apply continuousAt_const).const_smul Complex.I)
  refine ((((h.contDiffOn.contDiffAt (hopen.mem_nhds hq)).continuousAt).clm_apply
    (h2.comp (contDiff_zoom c ε).continuous.continuousAt)).const_smul ε⁻¹).congr ?_
  filter_upwards [hopen.mem_nhds hq] with x hx using (h.operator_eq_inverse hc hε hη hx).symm

/-- What a sphere sum made of a small sphere carries to decaying sections. -/
theorem IsSplice.exists_fieldMul_eq (h : IsSplice J r r' S (fun z => ∏ k, (z - a k)) c ρ R ε N)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hc : IsNode J r c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε)
    (hR : R * ε < ρ) {η g : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d) (hg : g ∈ stripTargets d)
    (he : r'.operator J η = fieldMul (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) g)
    (h0 : ∀ k, firstCoordinate N (unzoom c ε (a k)) (η (unzoom c ε (a k))) = 0) :
    ∃ ξ ∈ stripSections d, fieldMul (sumField r r' (fun z => ∏ k, (z - a k)) c ρ ε N) ξ = η := by
  have hdisc : ∀ q, StripRep.distFrom c q < ρ → q ∈ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hc.interior q hq.le).1, mem_univ _⟩
  refine exists_fieldMul_eq_of_division hr hr' (h.isSphereSum hJ hr hr' hc ha haR hε hR) haR hε hR
    hc.pos hdisc h.contDiffOn (fun q hq => ContinuousLinearMap.isUnit_iff_bijective.2
      (h.bijective q hq)) (B := 1) contDiffOn_const (fun _ _ => isUnit_one)
    (fun q hq => sumField_of_lt hq) hη (g := fun z => ε • g (unzoom c ε z))
    (((hg.2.1.mono hdisc).comp (contDiff_unzoom c ε).contDiffOn fun z hz =>
      (mem_ball_iff c hε).1 hz).const_smul ε) (fun z hz => ?_) h0
  have hq := (mem_ball_iff c hε).1 hz
  have h1 := h.operator_eq_inverse hc hε hη.1.2.1 hq
  rw [he, fieldMul_apply, sumField_of_lt hq, zoom_unzoom c hε.ne'] at h1
  have h2 : firstScale d (∏ k, (z - a k)) (g (unzoom c ε z)) = ε⁻¹ • sphereOperator
      (fun z => Ring.inverse (N (unzoom c ε z)) (η (unzoom c ε z))) z :=
    (h.bijective _ hq).1 (h1.trans (map_smul _ _ _).symm)
  rw [map_smul, h2, smul_inv_smul₀ hε.ne']

/-- What the sphere sum made of a small sphere of negative Chern number carries to decaying
sections. -/
theorem IsSplice.exists_fieldMul_eq_lower
    (h : IsSplice J r r' S (fun z => (∏ k, (z - a k))⁻¹) c ρ R ε N)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hc : IsNode J r c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε)
    (hR : R * ε < ρ) {η g : ℝ × ℝ → Fin d → ℂ} (hη : η ∈ stripSections d) (hg : g ∈ stripTargets d)
    (he : r.operator J η = fieldMul (lowerField r r' a c ρ ε N) g)
    (h0 : ∀ k, η (unzoom c ε (a k)) 0 = 0) :
    ∃ ξ ∈ stripSections d, fieldMul (lowerField r r' a c ρ ε N) ξ = η := by
  have hint : ∀ q, StripRep.distFrom c q < ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ := fun q hq =>
    hc.interior q hq.le
  have hdisc : ∀ q, StripRep.distFrom c q < ρ → q ∈ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hint q hq).1, mem_univ _⟩
  have hN : ContDiffOn ℝ ∞ (fun q => Ring.inverse (N q)) {q | StripRep.distFrom c q < ρ} :=
    fun q hq => by
      obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq)
      exact (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
        (N q)).comp_contDiffWithinAt q (h.contDiffOn q hq)
  have h1 (w : Fin d → ℂ) : Ring.inverse (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) w = w :=
    DFunLike.congr_fun (Ring.inverse_one _) w
  refine exists_fieldMul_eq_of_division hr' hr (h.isSphereSum_lower hJ hr hr' hc ha haR hε hR) haR
    hε hR hc.pos hdisc (A := 1) contDiffOn_const (fun _ _ => isUnit_one) hN (fun q hq =>
      (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq)).ringInverse)
    (fun q hq => (lowerField_of_lt hq).trans (congrArg (· * _) (one_mul _).symm)) hη
    (g := fun z => ε • Ring.inverse (N (unzoom c ε z)) (g (unzoom c ε z)))
    (((hN.clm_apply (hg.2.1.mono hdisc)).comp (contDiff_unzoom c ε).contDiffOn fun z hz =>
      (mem_ball_iff c hε).1 hz).const_smul ε) (fun z hz => ?_) fun k => ?_
  · have hq := (mem_ball_iff c hε).1 hz
    have hs : strip ∈ 𝓝 (unzoom c ε z) := mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hint _ hq)) fun x hx =>
        ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩
    simp only [Pi.one_apply, h1]
    rw [sphereOperator_comp_unzoom ((hη.1.2.1.contDiffAt hs).differentiableAt (by simp)),
      ← hc.operator_eq η hq, he, fieldMul_apply, lowerField_of_lt hq, zoom_unzoom c hε.ne',
      map_smul]
    rfl
  · rw [Pi.one_apply, h1, h0]

end HeegaardFloer.SphereSplicing
