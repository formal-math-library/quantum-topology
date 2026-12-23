/-
Connections on the product of a circle and a surface of genus two from forms on the two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Classes

/-!
# Connections from the two sheets

Two forms on the sheets on which the translations act as on twisted forms and which agree on the
ring are a connection on the whole manifold.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_isConnection`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold VectorField

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {ι : Type*} {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {α α' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {x : ℝ × ℂ}

variable (I) in
/-- The field of the frame in the coordinates of a sheet. -/
def sheetField (p : ℝ × ℂ → N) (e : ι → (x : N) → TangentSpace I x) (i : ι) (x : ℝ × ℂ) : ℝ × ℂ :=
  mpullback 𝓘(ℝ, ℝ × ℂ) I p (e i) x

namespace IsSheet

variable (hp : IsSheet I d p)
include hp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
theorem isInvertible_mfderiv (hx : x ∈ sheet) : (mfderiv 𝓘(ℝ, ℝ × ℂ) I p x).IsInvertible :=
  ⟨(hp.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv (by simp), rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
theorem mfderiv_sheetField (hx : x ∈ sheet) (i : ι) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) I p x (sheetField I p e i x) = e i (p x) := by
  rw [sheetField, mpullback_apply]
  exact (hp.isInvertible_mfderiv hx).self_apply_inverse _

theorem contDiffOn_sheetField (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :
    ContDiffOn ℝ ∞ (sheetField I p e i) sheet := fun x hx => by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ContDiffAt.contDiffWithinAt (contMDiffAt_vectorSpace_iff_contDiffAt.1 ?_)
  exact ContMDiffAt.mpullback_vectorField_preimage
    ((contMDiffOn_univ.1 (he.contMDiffOn i)).contMDiffAt)
    (hp.isLocalDiffeomorphAt x hx).contMDiffAt (hp.isInvertible_mfderiv hx) le_rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- The translations preserve the fields. -/
theorem sheetField_add (ht : IsTwist e q) {τ : ℝ × ℂ} {g : G} (hτ : ∀ y ∈ sheet, y + τ ∈ sheet)
    (hpτ : ∀ y ∈ sheet, p (y + τ) = g • p y) (hx : x ∈ sheet) (i : ι) :
    sheetField I p e i (x + τ) = sheetField I p e i x := by
  have hd : ∀ y ∈ sheet, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I p y := fun y hy =>
    (hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y + τ) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) x :=
    (hasFDerivAt_id x).add_const τ
  have h2 : ((mfderiv 𝓘(ℝ, ℝ × ℂ) I p (x + τ)).comp (fderiv ℝ (fun y : ℝ × ℂ => y + τ) x) :
      ℝ × ℂ →L[ℝ] E) = (mfderiv I I (fun y => g • y) (p x)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) I p x) := by
    have h3 := mfderiv_comp x (hd _ (hτ x hx)) h1.differentiableAt.mdifferentiableAt
    have h4 := mfderiv_comp x ((ht.contMDiff_smul g).mdifferentiableAt (by simp)) (hd x hx)
    rw [mfderiv_eq_fderiv] at h3
    have h5 : p ∘ (fun y => y + τ) =ᶠ[𝓝 x] (fun y => g • y) ∘ p :=
      (isOpen_sheet.eventually_mem hx).mono hpτ
    exact h3.symm.trans ((h5.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := I)).trans h4)
  refine (hp.isInvertible_mfderiv (hτ x hx)).injective ?_
  rw [hp.mfderiv_sheetField (hτ x hx)]
  have h3 : fderiv ℝ (fun y : ℝ × ℂ => y + τ) x (sheetField I p e i x) = sheetField I p e i x := by
    rw [h1.fderiv]
    rfl
  have h4 := DFunLike.congr_fun h2 (sheetField I p e i x)
  refine Eq.trans ?_ (h4.symm.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I p (x + τ)) h3))
  refine Eq.trans ?_ (congrArg (mfderiv I I (fun y => g • y) (p x))
    (hp.mfderiv_sheetField hx i)).symm
  rw [hpτ x hx]
  exact (ht.mfderiv_smul g i (p x)).symm

theorem formPullback_sheetField [Fintype ι] {he : IsLocalFrameOn I E ∞ e univ} {A : ι → N → ℍ[ℝ]}
    (hx : x ∈ sheet) (i : ι) : formPullback he p A x (sheetField I p e i x) = A i (p x) :=
  (congrArg (Manifold.ofFrameMap he A (p x)) (hp.mfderiv_sheetField hx i)).trans
    (Manifold.ofFrame_apply_frame he A i (p x))

/-- A form with given values on the fields. -/
theorem formPullback_eq [Fintype ι] {he : IsLocalFrameOn I E ∞ e univ} {A : ι → N → ℍ[ℝ]}
    (hx : x ∈ sheet) (hA : ∀ i, A i (p x) = α x (sheetField I p e i x)) :
    formPullback he p A x = α x := by
  refine ContinuousLinearMap.ext fun v => ?_
  let L : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I p x
  have h1 : v = ∑ i, he.coeff i (p x) (L v) • sheetField I p e i x := by
    refine (hp.isInvertible_mfderiv hx).injective ((eq_sum_coeff he _).trans (Eq.symm ?_))
    refine (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (map_smul L _ _).trans (congrArg _ (hp.mfderiv_sheetField hx i))
  conv_rhs => rw [h1, map_sum]
  rw [formPullback_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hA]; rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- The components of a connection on a sheet are twisted functions. -/
theorem isSheetSection_sheetField (ht : IsTwist e q) (hα : IsSheetConnection (q ∘ d) α) (i : ι) :
    IsSheetSection (conjAction ht) d fun x => α x (sheetField I p e i x) where
  add_time x hx := by
    rw [hp.sheetField_add ht (fun _ => add_time_mem_sheet.2) hp.add_time hx, hα.add_time x _ hx]
    rfl
  add_one x hx := by
    rw [hp.sheetField_add ht (fun _ => add_one_mem_sheet.2) hp.add_one hx, hα.add_one x _ hx]
    rfl
  add_I x hx := by
    rw [hp.sheetField_add ht (fun _ => add_I_mem_sheet.2) hp.add_I hx, hα.add_I x _ hx]
    rfl

end IsSheet

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] in
/-- The gluing map carries the fields to each other. -/
theorem IsGenusTwoNeck.fderiv_ringMap_sheetField (hN : IsGenusTwoNeck I d d' up low) {t : ℝ} {z : ℂ}
    (hz : z ∈ gluingRing) (i : ι) : fderiv ℝ ringMap (t, z) (sheetField I up e i (t, z)) =
      sheetField I low e i (ringMap (t, z)) := by
  have hz' := mem_sheet_of_mem_gluingRing (ringInversion_mem hz) t
  have h1 : up =ᶠ[𝓝 (t, z)] low ∘ ringMap :=
    ((isOpen_gluingRing.preimage continuous_snd).eventually_mem hz).mono fun x hx =>
      hN.up_eq x.1 x.2 hx
  have h2 := mfderiv_comp (t, z) ((hN.isSheet_low.isLocalDiffeomorphAt _
    hz').contMDiffAt.mdifferentiableAt (by simp))
    ((contDiffAt_ringMap hz).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at h2
  have h3 := (h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := I)).trans h2
  refine (hN.isSheet_low.isInvertible_mfderiv hz').injective ?_
  refine (DFunLike.congr_fun h3 (sheetField I up e i (t, z))).symm.trans ?_
  refine (hN.isSheet_up.mfderiv_sheetField (mem_sheet_of_mem_gluingRing hz t) i).trans ?_
  rw [hN.up_eq t z hz]
  exact (hN.isSheet_low.mfderiv_sheetField hz' i).symm

variable [Fintype ι] {he : IsLocalFrameOn I E ∞ e univ}

/-- **Connections from the two sheets.** -/
theorem IsGenusTwoNeck.exists_isConnection (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hα : IsSheetConnection (q ∘ d) α) (hα' : IsSheetConnection (q ∘ d') α')
    (hring : ∀ t, ∀ z ∈ gluingRing,
      α (t, z) = (α' (ringMap (t, z))).comp (fderiv ℝ ringMap (t, z))) :
    ∃ A : ι → N → ℍ[ℝ], IsConnection I q A ∧ (∀ x ∈ sheet, formPullback he up A x = α x) ∧
      ∀ x ∈ sheet, formPullback he low A x = α' x := by
  choose A hA hup hlow using fun i => hN.exists_section (fun g x => ht.eq_one_of_smul_eq g x)
    (hN.isSheet_up.isSheetSection_sheetField ht hα i)
    (hN.isSheet_low.isSheetSection_sheetField ht hα' i) fun t z hz => by
      rw [hring t z hz, ContinuousLinearMap.comp_apply, hN.fderiv_ringMap_sheetField hz]
      rfl
  have hs : ∀ {p : ℝ × ℂ → N} {d : Fin 3 → G} {β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}, IsSheet I d p →
      IsSheetConnection (q ∘ d) β → ∀ i, (∀ x ∈ sheet, A i (p x) = β x (sheetField I p e i x)) →
      ContDiffOn ℝ ∞ (A i ∘ p) sheet := fun hp hβ i h =>
    (hβ.isConnectionOn.contDiffOn.clm_apply (hp.contDiffOn_sheetField he i)).congr h
  refine ⟨A, fun i => ⟨hN.contMDiff_of_sheets ht.contMDiff_smul (hA i)
    (hs hN.isSheet_up hα i (hup i)) (hs hN.isSheet_low hα' i (hlow i)), fun x => ?_, hA i⟩,
    fun x hx => hN.isSheet_up.formPullback_eq hx fun i => hup i x hx,
    fun x hx => hN.isSheet_low.formPullback_eq hx fun i => hlow i x hx⟩
  obtain ⟨g, y, hy, rfl | rfl⟩ := hN.exists_eq x
  · rw [hA, conjAction_apply, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul,
      hup i y hy]
    exact hα.isConnectionOn.re y _ hy
  · rw [hA, conjAction_apply, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul,
      hlow i y hy]
    exact hα'.isConnectionOn.re y _ hy

end FurtherProofs.PropertyP
