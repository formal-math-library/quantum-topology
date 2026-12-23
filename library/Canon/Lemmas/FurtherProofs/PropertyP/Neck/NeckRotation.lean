/-
Trivialisations of the flat connections on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SheetForm

/-!
# Trivialisations from frames

The conjugations with the parallel frames of the two sheets are rotations of the quaternions on the
whole manifold which trivialise the connection.

## Main results

* `FurtherProofs.PropertyP.IsNeckFrame.exists_isTrivialisation`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A : ι → N → ℍ[ℝ]} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- The action of the group of a twist on the linear maps of the quaternions. -/
def rotationAction (ht : IsTwist e q) : G →* ((ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ≃L[ℝ] (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) :=
  MonoidHom.mk' (fun g => (conjAction ht g).arrowCongr (conjAction ht g)) fun g h =>
    ContinuousLinearEquiv.ext (funext fun R => ContinuousLinearMap.ext fun v => by
      rw [map_mul]
      rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι] in
theorem rotationAction_apply (ht : IsTwist e q) (g : G) (R : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (v : ℍ[ℝ]) :
    rotationAction ht g R v = q g * R ((q g)⁻¹ * v * q g) * (q g)⁻¹ := by
  have h : (conjAction ht g).symm v = (q g)⁻¹ * v * q g :=
    (conjAction ht g).injective (by
      have := ht.ne_zero g
      rw [ContinuousLinearEquiv.apply_symm_apply, conjAction_apply]
      simp [mul_assoc, this])
  rw [← h]
  rfl

/-- The conjugation with the inverse of a unit quaternion. -/
def unitRotation (p : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star p) p

theorem unitRotation_apply (p v : ℍ[ℝ]) : unitRotation p v = star p * v * p := rfl

theorem contDiff_unitRotation : ContDiff ℝ ∞ unitRotation := by
  have h : ContDiff ℝ ∞ fun p : ℍ[ℝ] => star p := conjugation.contDiff
  exact ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp h).clm_apply contDiff_id

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι] in
/-- The rotation does not see the sign of the frame. -/
theorem unitRotation_mul (ht : IsTwist e q) (γ : G) (σ : ℤˣ) (k : ℍ[ℝ]) :
    unitRotation (q γ * k * ((σ : ℤ) • (q γ)⁻¹)) = rotationAction ht γ (unitRotation k) := by
  have h1 := star_eq_inv_of_norm (ht.norm_eq_one γ)
  have h2 : star (q γ)⁻¹ = q γ := by rw [← h1, star_star]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [rotationAction_apply, unitRotation_apply, unitRotation_apply]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [h1, h2, mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι] in
/-- The rotations of a frame are a section. -/
theorem IsGlobalFrame.isSheetSection_rotation (ht : IsTwist e q)
    {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {h : Fin 3 → ℍ[ℝ]} (hg : IsGlobalFrame (q ∘ d) α h g)
    {σ : Fin 3 → ℤˣ} (hσ : ∀ i, h i = (σ i : ℤ) • (q (d i))⁻¹) :
    IsSheetSection (rotationAction ht) d fun x => unitRotation (g x) :=
  ⟨fun x hx => by rw [hg.add_time x hx, hσ, ← unitRotation_mul ht]; rfl,
    fun x hx => by rw [hg.add_one x hx, hσ, ← unitRotation_mul ht]; rfl,
    fun x hx => by rw [hg.add_I x hx, hσ, ← unitRotation_mul ht]; rfl⟩

/-- The derivatives of the rotations in the coordinates of a sheet. -/
theorem IsSheet.frameDeriv_rotation {p : ℝ × ℂ → N} (hp : IsSheet I d p) {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hT : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T) (hA : ∀ i x, (A i x).re = 0)
    (hg : IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he p A) sheet g)
    (hTg : ∀ x ∈ sheet, T (p x) = unitRotation (g x)) {x : ℝ × ℂ} (hx : x ∈ sheet) (i : ι)
    (v : ℍ[ℝ]) : frameDeriv e i (fun y => T y v) (p x) = T (p x) ⁅A i (p x), v⁆ := by
  have hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => T y v) (p x) :=
    ((hT (p x)).clm_apply contMDiffAt_const).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hf ((hp.contMDiffOn.contMDiffAt
    (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp))
  have h2 : (fun y => T y v) ∘ p =ᶠ[𝓝 x] fun y => star (g y) * v * g y :=
    (isOpen_sheet.eventually_mem hx).mono fun y hy => by
      rw [Function.comp_apply, hTg y hy, unitRotation_apply]
  have hd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((conjugation.hasFDerivAt.comp x hd).mul_const' v).mul' hd
  have h4 : frameDeriv e i (fun y => T y v) (p x) =
      fderiv ℝ (fun y => star (g y) * v * g y) x (sheetField I p e i x) := by
    rw [← h2.fderiv_eq, ← mfderiv_eq_fderiv]
    refine Eq.trans ?_ (DFunLike.congr_fun h1 _).symm
    exact congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun y => T y v) (p x)) (hp.mfderiv_sheetField hx i).symm
  have h6 := hg.fderiv_eq x (sheetField I p e i x) hx
  rw [ContinuousLinearMap.id_apply, hp.formPullback_sheetField hx] at h6
  have h7 : star (A i (p x)) = -A i (p x) := Quaternion.star_eq_neg.2 (hA i _)
  rw [h4, hTg x hx, unitRotation_apply]
  refine (DFunLike.congr_fun h3.fderiv _).trans ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, h6, conjugation_apply,
    Function.comp_apply, star_neg, star_mul, h7, Ring.lie_def, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  noncomm_ring

/-- **Trivialisations from frames.** -/
theorem IsNeckFrame.exists_isTrivialisation (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g') :
    ∃ T, IsTrivialisation I e q A univ T ∧ (∀ x ∈ sheet, T (up x) = unitRotation (g x)) ∧
      ∀ x ∈ sheet, T (low x) = unitRotation (g' x) := by
  obtain ⟨T, hT, hup, hlow⟩ := hN.exists_section (fun g x => ht.eq_one_of_smul_eq g x)
    (h.up.isSheetSection_rotation ht (σ := ![1, s 0, s 1]) fun i => by fin_cases i <;> simp)
    (h.low.isSheetSection_rotation ht (σ := ![1, s 2, 1]) fun i => by fin_cases i <;> simp)
    fun t z hz => by rw [h.ring t z hz]
  have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T := hN.contMDiff_of_sheets ht.contMDiff_smul hT
    ((contDiff_unitRotation.comp_contDiffOn h.up.isFrameAlong.contDiffOn).congr hup)
    ((contDiff_unitRotation.comp_contDiffOn h.low.isFrameAlong.contDiffOn).congr hlow)
  have hT' : ∀ (γ : G) (x : N) (v : ℍ[ℝ]), T (γ • x) v = q γ * T x ((q γ)⁻¹ * v * q γ) * (q γ)⁻¹ :=
    fun γ x v => by rw [hT, rotationAction_apply]
  -- the translates
  have hrot : ∀ (γ : G) (y : N), (∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ T y = unitRotation p) →
      ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ v, T (γ • y) v = p * v * p⁻¹ := fun γ y ⟨p, hp, hTp⟩ => by
    refine ⟨q γ * star p * (q γ)⁻¹, by simp [hp, ht.norm_eq_one], fun v => ?_⟩
    rw [hT', hTp, unitRotation_apply, star_eq_inv_of_norm hp]
    simp [mul_assoc]
  have hder : ∀ (γ : G) (y : N) (i : ι),
      (∀ v, frameDeriv e i (fun z => T z v) y = T y ⁅A i y, v⁆) → ∀ v,
      frameDeriv e i (fun z => T z v) (γ • y) = T (γ • y) ⁅A i (γ • y), v⁆ := fun γ y i hy v => by
    have hd : ∀ v y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => T z v) y := fun v y =>
      ((hs y).clm_apply contMDiffAt_const).mdifferentiableAt (by simp)
    have h1 := (ht.isFrameIdentification γ).frameDeriv_comp (x := y) (mem_univ y) i (hd v _)
    refine h1.symm.trans ?_
    have h2 : (fun z => T z v) ∘ (ht.homeomorph γ).toOpenPartialHomeomorph = fun z =>
        (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q γ) (q γ)⁻¹) (T z ((q γ)⁻¹ * v * q γ)) :=
      funext fun z => hT' γ z v
    have h3 := ht.ne_zero γ
    rw [h2, frameDeriv_clm_apply e i _ (hd _ y), hy, ContinuousLinearMap.mulLeftRight_apply, hT',
      (hA i).2.2]
    simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc, h3]
  have hre := fun i => (hA i).2.1
  refine ⟨T, ⟨hs.contMDiffOn, fun x _ => ?_, fun γ x _ v => ?_, fun i x _ => ?_⟩, hup, hlow⟩
  · obtain ⟨γ, y, hy, rfl | rfl⟩ := hN.exists_eq x
    exacts [hrot γ _ ⟨_, h.up.isFrameAlong.norm_eq_one y hy, hup y hy⟩,
      hrot γ _ ⟨_, h.low.isFrameAlong.norm_eq_one y hy, hlow y hy⟩]
  · have h3 := ht.ne_zero γ
    rw [hT']
    simp [mul_assoc, h3]
  · obtain ⟨γ, y, hy, rfl | rfl⟩ := hN.exists_eq x
    exacts [hder γ _ i (hN.isSheet_up.frameDeriv_rotation hs hre h.up.isFrameAlong hup hy i),
      hder γ _ i (hN.isSheet_low.frameDeriv_rotation hs hre h.low.isFrameAlong hlow hy i)]

end FurtherProofs.PropertyP
