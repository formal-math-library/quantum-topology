/-
Transforms of connections by functions which are defined up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SignedField

/-!
# Transforms by signed fields

A function to the unit quaternions which is smooth and twisted up to sign acts on connections, since
the sign of a gauge transformation does not matter.

## Main definition

* `FurtherProofs.PropertyP.signedTransform e w A`: the transform.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Branch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {w u : M → ℍ[ℝ]} {x : M}
  {A : ι → M → ℍ[ℝ]}

/-- The function `w` with the signs for which its values are near `w x`. -/
def branchAt (w : M → ℍ[ℝ]) (x y : M) : ℍ[ℝ] :=
  if 0 ≤ inner ℝ (w y) (w x) then w y else -w y

variable (e) in
/-- The transform of the form `A` by the function `w`, whose signs do not matter. -/
def signedTransform (w : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] :=
  gaugeTransform e (branchAt w x) A i x

/-- The sign of a gauge transformation does not matter. -/
theorem gaugeTransform_neg (u : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (i : ι) (x : M) :
    gaugeTransform e (fun y => -u y) A i x = gaugeTransform e u A i x := by
  have h1 : frameDeriv e i (fun y => -u y) x = -frameDeriv e i u x :=
    congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L (e i x)) (mfderiv_neg (f := u) (x := x))
  simp [gaugeTransform, h1, inv_neg]

/-- The transform by a function which is `w` up to signs. -/
theorem signedTransform_eq (hu : ContinuousAt u x) (h0 : u x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) (A : ι → M → ℍ[ℝ]) (i : ι) :
    signedTransform e w A i x = gaugeTransform e u A i x := by
  have h1 : ∀ᶠ y in 𝓝 x, 0 < inner ℝ (u y) (u x) :=
    (hu.inner continuousAt_const).eventually (lt_mem_nhds (real_inner_self_pos.2 h0))
  rcases h.self_of_nhds with h2 | h2
  · refine gaugeTransform_congr ?_ i
    filter_upwards [h, h1] with y h3 h4
    rcases h3 with h3 | h3
    · rw [branchAt, h3, h2, if_pos h4.le]
    · rw [branchAt, h3, h2, inner_neg_left, if_neg (by linarith), neg_neg]
  · rw [← gaugeTransform_neg u]
    refine gaugeTransform_congr ?_ i
    filter_upwards [h, h1] with y h3 h4
    rcases h3 with h3 | h3
    · rw [branchAt, h3, h2, inner_neg_right, if_neg (by linarith)]
    · rw [branchAt, h3, h2, inner_neg_neg, if_pos h4.le]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] {G : Type*} [Group G]
  [MulAction G M] {q : G → ℍ[ℝ]} {U : Set M}

/-- **Near each point** a signed field is a smooth function to the unit quaternions up to signs. -/
theorem IsSignedField.exists_contMDiff (hw : IsSignedField I q U w) (hx : U ∈ 𝓝 x) :
    ∃ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ y, ‖u y‖ = 1) ∧
      ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y := by
  let s (y : M) : ℍ[ℝ] := inner ℝ (w y) (w x) • w y
  have hs : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ s (interior U) := fun y hy => by
    obtain ⟨u, hu, hwu⟩ := hw.exists_contMDiffAt y (interior_subset hy)
    have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => inner ℝ (u z) (w x) • u z) y :=
      (contDiff_id.inner ℝ contDiff_const).contDiffAt.comp_contMDiffAt hu |>.smul hu
    refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hwu] with z hz
    rcases hz with hz | hz <;> simp [s, hz]
  have hO := hs.continuousOn.isOpen_inter_preimage isOpen_interior (isOpen_ne (x := (0 : ℍ[ℝ])))
  have h1 (y) (hy : s y ≠ 0) : w y = ‖s y‖⁻¹ • s y ∨ w y = -(‖s y‖⁻¹ • s y) := by
    have h2 : ‖s y‖ = |inner ℝ (w y) (w x)| := by
      rw [norm_smul, hw.norm_eq_one, mul_one, Real.norm_eq_abs]
    have h3 : inner ℝ (w y) (w x) ≠ 0 := fun h => hy (by simp [s, h])
    rw [h2, smul_smul]
    rcases abs_choice (inner ℝ (w y) (w x)) with h4 | h4 <;> rw [h4]
    · exact .inl (by rw [inv_mul_cancel₀ h3, one_smul])
    · exact .inr (by rw [inv_neg, neg_mul, inv_mul_cancel₀ h3, neg_smul, one_smul, neg_neg])
  have hx' : x ∈ interior U ∩ s ⁻¹' {y | y ≠ 0} := by
    refine ⟨mem_interior_iff_mem_nhds.2 hx, fun h => ?_⟩
    have h2 : ‖s x‖ = 1 := by
      rw [norm_smul, real_inner_self_eq_norm_sq, hw.norm_eq_one]
      simp
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  have h3 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => ‖s y‖⁻¹ • s y)
      (interior U ∩ s ⁻¹' {y | y ≠ 0}) := fun y hy => by
    have h4 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (s y) :=
      ((contDiffAt_norm ℝ hy.2).inv (norm_ne_zero_iff.2 hy.2)).smul contDiffAt_id
    exact h4.comp_contMDiffWithinAt ((hs y hy.1).mono inter_subset_left)
  obtain ⟨u, hu, hu1, hus⟩ := exists_contMDiff_eventuallyEq hO h3 (fun y hy => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy.2)]) hx'
  refine ⟨u, hu, hu1, ?_⟩
  filter_upwards [hus, hO.mem_nhds hx'] with y h4 h5
  rw [h4]
  exact h1 y h5.2

/-- **Near each point** the transform is one by a smooth function to the unit quaternions. -/
theorem IsSignedField.exists_eventuallyEq (hw : IsSignedField I q univ w) (x : M) :
    ∃ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ y, ‖u y‖ = 1) ∧
      (∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) ∧ ∀ (A : ι → M → ℍ[ℝ]) (i : ι),
        signedTransform e w A i =ᶠ[𝓝 x] gaugeTransform e u A i := by
  obtain ⟨u, hu, hu1, hwu⟩ := hw.exists_contMDiff (x := x) univ_mem
  refine ⟨u, hu, hu1, hwu, fun A i => ?_⟩
  filter_upwards [hwu.eventually_nhds] with y hy
  exact signedTransform_eq hu.continuous.continuousAt (norm_ne_zero_iff.1 (hu1 y ▸ one_ne_zero)) hy
    A i

end Branch

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {w w' u : M → ℍ[ℝ]} {x : M}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {U : Set M}

omit [TopologicalSpace M] in
theorem branchAt_self (w : M → ℍ[ℝ]) (x : M) : branchAt w x x = w x :=
  if_pos real_inner_self_nonneg

/-- **Differences** of transforms. -/
theorem signedTransform_sub (w : M → ℍ[ℝ]) (A B : ι → M → ℍ[ℝ]) (i : ι) (x : M) :
    signedTransform e w A i x - signedTransform e w B i x =
      (w x)⁻¹ * (A i x - B i x) * w x := by
  simp only [signedTransform, gaugeTransform, branchAt_self, add_sub_add_right_eq_sub, mul_sub,
    sub_mul]

/-- The transform by signs. -/
theorem signedTransform_eq_self (h : ∀ᶠ y in 𝓝 x, w y = 1 ∨ w y = -1) (A : ι → M → ℍ[ℝ])
    (i : ι) : signedTransform e w A i x = A i x := by
  rw [signedTransform_eq (u := 1) continuousAt_const one_ne_zero h, gaugeTransform_one]

/-- Double-valued gauge transformations are signed fields. -/
theorem IsDoubleGauge.isSignedField {e : Fin 4 → (x : M) → TangentSpace I x}
    {A B : Fin 4 → M → ℍ[ℝ]} (h : IsDoubleGauge e q w A B) : IsSignedField I q univ w where
  norm_eq_one := h.norm_eq_one
  smul := h.smul
  exists_contMDiffAt x _ := (h.exists_contMDiffAt x).imp fun _ hu => ⟨hu.1, hu.2.1⟩

/-- Double-valued gauge transformations act by the transforms. -/
theorem IsDoubleGauge.signedTransform_eq {e : Fin 4 → (x : M) → TangentSpace I x}
    {A B : Fin 4 → M → ℍ[ℝ]} (h : IsDoubleGauge e q w A B) : signedTransform e w A = B :=
  funext₂ fun i x => by
    obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
    rw [hB, PropertyP.signedTransform_eq hu.continuousAt (fun h0 => h.ne_zero x (by
      simpa [h0] using hwu.self_of_nhds)) hwu]

theorem IsSignedField.ne_zero (hw : IsSignedField I q U w) (x : M) : w x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hw.norm_eq_one])

/-- Gauge transformations are signed fields. -/
theorem isSignedField_of_mem_gaugeGroup (hq : ∀ g, q g ≠ 0) (hu : u ∈ gaugeGroup I q) (U : Set M) :
    IsSignedField I q U u where
  norm_eq_one := hu.2.1
  smul g x := .inl ((eq_mul_inv_iff_mul_eq₀ (hq g)).2 (hu.2.2 g x))
  exists_contMDiffAt x _ := ⟨u, hu.1 x, .of_forall fun _ => .inl rfl⟩

/-- The transform by a gauge transformation. -/
theorem signedTransform_of_mem_gaugeGroup (hu : u ∈ gaugeGroup I q) (A : ι → M → ℍ[ℝ]) :
    signedTransform e u A = gaugeTransform e u A :=
  funext₂ fun i x => signedTransform_eq hu.1.continuous.continuousAt
    (ne_zero_of_mem_gaugeGroup hu x) (.of_forall fun _ => .inl rfl) A i

/-- Products of signed fields. -/
theorem IsSignedField.mul (hq : ∀ g, q g ≠ 0) (hw : IsSignedField I q U w)
    (hw' : IsSignedField I q U w') : IsSignedField I q U (w * w') where
  norm_eq_one x := by rw [Pi.mul_apply, norm_mul, hw.norm_eq_one, hw'.norm_eq_one, one_mul]
  smul g x := by
    have h1 : q g * (w x * w' x) * (q g)⁻¹ = q g * w x * (q g)⁻¹ * (q g * w' x * (q g)⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left₀ (hq g)]
    simp only [Pi.mul_apply, h1]
    rcases hw.smul g x with h | h <;> rcases hw'.smul g x with h' | h' <;> simp [h, h']
  exists_contMDiffAt x hx := by
    obtain ⟨u, hu, hwu⟩ := hw.exists_contMDiffAt x hx
    obtain ⟨u', hu', hwu'⟩ := hw'.exists_contMDiffAt x hx
    refine ⟨u * u', contDiff_mul.comp_contMDiffAt (hu.prodMk_space hu'), ?_⟩
    filter_upwards [hwu, hwu'] with y h h'
    rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']

/-- The inverse of a signed field. -/
theorem IsSignedField.inv (hw : IsSignedField I q U w) :
    IsSignedField I q U fun x => (w x)⁻¹ where
  norm_eq_one x := by rw [norm_inv, hw.norm_eq_one, inv_one]
  smul g x := (hw.smul g x).imp (fun h => by rw [h, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc])
    fun h => by rw [h, inv_neg, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  exists_contMDiffAt x hx := by
    obtain ⟨u, hu, hwu⟩ := hw.exists_contMDiffAt x hx
    have h0 : u x ≠ 0 := fun h0 => hw.ne_zero x (by simpa [h0] using hwu.self_of_nhds)
    exact ⟨fun y => (u y)⁻¹, contMDiffAt_inv hu h0, hwu.mono fun y hy => hy.imp (by rw [·])
      fun hy => by rw [hy, inv_neg]⟩

/-- **Conjugates of gauge transformations** are gauge transformations. -/
theorem IsSignedField.conj_mem_gaugeGroup (hw : IsSignedField I q univ w) (hq : ∀ g, q g ≠ 0)
    (hu : u ∈ gaugeGroup I q) : (fun x => (w x)⁻¹ * u x * w x) ∈ gaugeGroup I q := by
  refine ⟨fun x => ?_, fun x => by simp [hw.norm_eq_one, hu.2.1], fun g x => ?_⟩
  · obtain ⟨v, hv, hwv⟩ := hw.exists_contMDiffAt x trivial
    have h0 : v x ≠ 0 := fun h0 => hw.ne_zero x (by simpa [h0] using hwv.self_of_nhds)
    refine (contMDiffAt_mul (contMDiffAt_mul (contMDiffAt_inv hv h0)
      (hu.1 x)) hv).congr_of_eventuallyEq ?_
    filter_upwards [hwv] with y hy
    rcases hy with hy | hy <;> simp [hy, inv_neg]
  · have h1 := (eq_mul_inv_iff_mul_eq₀ (hq g)).2 (hu.2.2 g x)
    rcases hw.smul g x with h | h <;>
      simp [h, h1, inv_neg, mul_assoc, inv_mul_cancel_left₀ (hq g), inv_mul_cancel₀ (hq g)]

end Algebra

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {w w' : M → ℍ[ℝ]} {x : M}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]}
  (hw : IsSignedField I q univ w)
include hw

/-- **Transforms by products.** -/
theorem IsSignedField.signedTransform_mul (hw' : IsSignedField I q univ w') (A : ι → M → ℍ[ℝ]) :
    signedTransform e (w * w') A = signedTransform e w' (signedTransform e w A) := by
  funext i x
  obtain ⟨u, hu, hu1, hwu, hA⟩ := hw.exists_eventuallyEq (e := e) x
  obtain ⟨u', hu', hu1', hwu', hA'⟩ := hw'.exists_eventuallyEq (e := e) x
  have h0 := fun y => norm_ne_zero_iff.1 (hu1 y ▸ one_ne_zero : ‖u y‖ ≠ 0)
  have h0' := fun y => norm_ne_zero_iff.1 (hu1' y ▸ one_ne_zero : ‖u' y‖ ≠ 0)
  rw [(hA' _ i).eq_of_nhds, signedTransform_eq (u := u * u') (hu.continuous.mul
    hu'.continuous).continuousAt (mul_ne_zero (h0 x) (h0' x)), gaugeTransform_mul
      (hu.mdifferentiable (by simp)) (hu'.mdifferentiable (by simp)) h0]
  · simp only [gaugeTransform, (hA A i).eq_of_nhds]
  · filter_upwards [hwu, hwu'] with y h h'
    rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']

/-- The transform by the inverse. -/
theorem IsSignedField.signedTransform_inv (A : ι → M → ℍ[ℝ]) :
    signedTransform e (fun x => (w x)⁻¹) (signedTransform e w A) = A := by
  rw [← hw.signedTransform_mul hw.inv]
  exact funext₂ fun i x => signedTransform_eq_self (.of_forall fun y =>
    .inl (mul_inv_cancel₀ (hw.ne_zero y))) A i

/-- **The transform of a connection is a connection.** -/
theorem IsSignedField.isConnection [SigmaCompactSpace M] (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) : IsConnection I q (signedTransform e w A) := fun i => by
  refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩ <;>
    obtain ⟨u, hu, hu1, hwu, h⟩ := hw.exists_eventuallyEq (e := e) x
  · exact (contMDiffAt_gaugeTransform he (hA i).1.contMDiffAt
      (.of_forall fun y => ⟨hu y, hu1 y⟩)).congr_of_eventuallyEq (h A i)
  · rw [(h A i).eq_of_nhds]
    exact re_gaugeTransform_of_contMDiffOn isOpen_univ hu.contMDiffOn (fun y _ => hu1 y)
      (mem_univ x) i ((hA i).2.1 x)
  · have h1 : Continuous fun y : M => g⁻¹ • y := (ht.contMDiff_smul g⁻¹).continuous
    rw [(h A i).eq_of_nhds, ← ht.gaugeTransform_conj (hu.mdifferentiable (by simp) x) (hA i).2.2 g]
    refine signedTransform_eq ((continuous_const.mul (hu.continuous.comp h1)).mul
      continuous_const).continuousAt (mul_ne_zero (mul_ne_zero (ht.ne_zero g)
        (norm_ne_zero_iff.1 (by simp [hu1]))) (inv_ne_zero (ht.ne_zero g))) ?_ A i
    have h2 : Tendsto (fun y => g⁻¹ • y) (𝓝 (g • x)) (𝓝 x) := by
      simpa using h1.tendsto (g • x)
    filter_upwards [h2.eventually hwu] with y hy
    have h3 := hw.smul g (g⁻¹ • y)
    rw [smul_inv_smul] at h3
    rcases hy with hy | hy <;> rcases h3 with h3 | h3 <;> simp [h3, hy]

variable [Fintype ι] [BoundarylessManifold I M]

/-- **The curvature of the transform.** -/
theorem IsSignedField.curvature_signedTransform (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : ι) (x : M) :
    curvature he (signedTransform e w A) i j x = (w x)⁻¹ * curvature he A i j x * w x := by
  obtain ⟨u, hu, hu1, hwu, h⟩ := hw.exists_eventuallyEq (e := e) x
  rw [curvature_congr he fun k => h A k, curvature_gaugeTransform he hu
    (fun y => norm_ne_zero_iff.1 (hu1 y ▸ one_ne_zero)) hA]
  rcases hwu.self_of_nhds with h | h <;> simp [h, inv_neg]

end Connection

section Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {w w' : M → ℍ[ℝ]} {x : M}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}
  (hw : IsSignedField I q univ w) (he : IsLocalFrameOn I E ∞ e univ)
include hw

omit [BoundarylessManifold I M] in
theorem IsSignedField.isDoubleGauge (A : Fin 4 → M → ℍ[ℝ]) :
    IsDoubleGauge e q w A (signedTransform e w A) where
  norm_eq_one := hw.norm_eq_one
  smul := hw.smul
  exists_contMDiffAt x := by
    obtain ⟨u, hu, -, hwu, h⟩ := hw.exists_eventuallyEq (e := e) x
    exact ⟨u, hu x, hwu, fun i => (h A i).eq_of_nhds⟩

theorem IsSignedField.selfDualCurvature_signedTransform
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i : Fin 3) (x : M) :
    selfDualCurvature he (signedTransform e w A) i x =
      (w x)⁻¹ * selfDualCurvature he A i x * w x := by
  simp only [selfDualCurvature, selfDual, hw.curvature_signedTransform he hA, mul_add, add_mul]

/-- The densities of the transform. -/
theorem IsSignedField.energyDensity_signedTransform (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    energyDensity he (signedTransform e w A) = energyDensity he A := by
  funext x
  simp [energyDensity, hw.curvature_signedTransform he hA, hw.norm_eq_one x]

theorem IsSignedField.chargeDensity_signedTransform (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    chargeDensity he (signedTransform e w A) = chargeDensity he A := by
  funext x
  simp only [chargeDensity, hw.curvature_signedTransform he hA, inner_conj (hw.norm_eq_one x)]

end Solution

end FurtherProofs.PropertyP
