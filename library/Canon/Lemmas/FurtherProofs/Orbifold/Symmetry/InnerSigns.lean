/-
Gauge transformations over an orbifold which give the same automorphism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Gauge transformations with the same conjugation

If conjugations with two sections of length one are the same, then the sections differ by signs.
These are locally constant.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isLocallyConstant_smul_eq`
* `FurtherProofs.Orbifold.QuaternionBundle.exists_units_smul_eq`: connected sets.
-/

open scoped Manifold Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- Unit quaternions with the same conjugation are equal up to the sign. -/
private theorem eq_or_eq_neg {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h : ∀ q, p * q * p⁻¹ = r * q * r⁻¹) : p = r ∨ p = -r := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have hr0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  have h1 (q : ℍ[ℝ]) : r⁻¹ * p * q = q * (r⁻¹ * p) := by
    have h2 := congrArg (r⁻¹ * · * p) (h q)
    simpa [mul_assoc, hp0, hr0] using h2
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h2 := h1 i
  have h3 := h1 j
  set s := r⁻¹ * p with hs
  simp only [Quaternion.ext_iff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hi, hj] at h2 h3
  have h4 : s = (s.re : ℍ[ℝ]) := by
    ext <;> simp <;> linarith
  have h5 : |s.re| = 1 := by
    rw [← Real.norm_eq_abs, ← Quaternion.norm_coe, ← h4, hs, norm_mul, norm_inv, hp, hr]
    norm_num
  have h6 : p = r * s := by rw [hs, mul_inv_cancel_left₀ hr0]
  refine (eq_or_eq_neg_of_abs_eq h5).imp (fun h7 => ?_) fun h7 => ?_ <;> rw [h6, h4, h7] <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T} {u v : X → ℍ[ℝ]}
  {S : Set X}

/-- The sections `u` and `v` are smooth at `x` and of length one, and they give the same
conjugation. -/
private structure AreLifts (F : QuaternionBundle T) (u v : X → ℍ[ℝ]) (x : X) : Prop where
  isSmoothAt : F.IsSmoothAt u x
  isSmoothAt' : F.IsSmoothAt v x
  norm_eq_one : ‖u x‖ = 1
  norm_eq_one' : ‖v x‖ = 1
  conj_eq (q : ℍ[ℝ]) : u x * q * (u x)⁻¹ = v x * q * (v x)⁻¹

open Classical in
/-- The sign. -/
private def sign (u v : X → ℍ[ℝ]) (x : X) : ℤˣ := if u x = v x then 1 else -1

private theorem AreLifts.eq_smul {x : X} (h : AreLifts F u v x) : u x = sign u v x • v x := by
  by_cases h1 : u x = v x
  · rw [sign, if_pos h1, one_smul, h1]
  · rw [sign, if_neg h1, (eq_or_eq_neg h.norm_eq_one h.norm_eq_one' h.conj_eq).resolve_left h1]
    simp

/-- The signs are locally constant. -/
private theorem AreLifts.eventually {x : X} (h : AreLifts F u v x) :
    ∀ᶠ y in 𝓝 x, AreLifts F u v y → sign u v y = sign u v x := by
  have h1 (c : ℝ) : ContinuousAt (fun y => ‖u y + c • v y‖) x :=
    (h.isSmoothAt.add (h.isSmoothAt'.smul (φ := fun _ => c) contMDiffAt_const)).continuousAt_norm
  have h2 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ‖q + q‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, hq]
    norm_num
  by_cases h3 : u x = v x
  · filter_upwards [(h1 (-1)).eventually_lt_const (u := 1) (by simp [h3])] with y hy hy'
    rw [sign, sign, if_pos h3, if_pos]
    refine (eq_or_eq_neg hy'.norm_eq_one hy'.norm_eq_one' hy'.conj_eq).resolve_right fun h4 => ?_
    rw [neg_one_smul, h4, ← neg_add, norm_neg, h2 hy'.norm_eq_one'] at hy
    norm_num at hy
  · have h4 := (eq_or_eq_neg h.norm_eq_one h.norm_eq_one' h.conj_eq).resolve_left h3
    filter_upwards [(h1 1).eventually_lt_const (u := 1) (by simp [h4])] with y hy hy'
    rw [sign, sign, if_neg h3, if_neg]
    intro h5
    rw [one_smul, h5, h2 hy'.norm_eq_one'] at hy
    norm_num at hy

/-- **Sections with the same conjugation** differ by a locally constant sign. -/
theorem exists_isLocallyConstant_smul_eq (hu : ∀ x, F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (hv : ∀ x, F.IsSmoothAt v x ∧ ‖v x‖ = 1)
    (h : ∀ x q, u x * q * (u x)⁻¹ = v x * q * (v x)⁻¹) :
    ∃ σ : X → ℤˣ, IsLocallyConstant σ ∧ ∀ x, u x = σ x • v x :=
  have h1 (x : X) : AreLifts F u v x := ⟨(hu x).1, (hv x).1, (hu x).2, (hv x).2, h x⟩
  ⟨sign u v, (IsLocallyConstant.iff_eventually_eq _).2 fun x => (h1 x).eventually.mono fun y hy =>
    hy (h1 y), fun x => (h1 x).eq_smul⟩

/-- **Sections with the same conjugation** over a connected set differ by a sign. -/
theorem exists_units_smul_eq (hS : IsPreconnected S) (hu : ∀ x ∈ S, F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (hv : ∀ x ∈ S, F.IsSmoothAt v x ∧ ‖v x‖ = 1)
    (h : ∀ x ∈ S, ∀ q, u x * q * (u x)⁻¹ = v x * q * (v x)⁻¹) :
    ∃ ζ : ℤˣ, ∀ x ∈ S, u x = ζ • v x := by
  have h1 (x) (hx : x ∈ S) : AreLifts F u v x :=
    ⟨(hu x hx).1, (hv x hx).1, (hu x hx).2, (hv x hx).2, h x hx⟩
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, fun x hx => hx.elim⟩
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have h2 : IsLocallyConstant fun y : S => sign u v y := (IsLocallyConstant.iff_eventually_eq _).2
    fun y => (continuous_subtype_val.continuousAt.eventually (h1 y y.2).eventually).mono
      fun z hz => hz (h1 z z.2)
  refine ⟨sign u v x, fun y hy => ?_⟩
  rw [(h1 y hy).eq_smul]
  exact congrArg (· • v y) (h2.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩)

end FurtherProofs.Orbifold.QuaternionBundle
