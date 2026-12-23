/-
The classes of critical points on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Intertwiner
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# The classes of critical points

Two critical points on the product of a circle and a surface of genus two whose frames have the same
three signs are gauge equivalent, so there are at most eight classes.

## Main definitions

* `FurtherProofs.PropertyP.conjAction`: the action of the group of a twist on the quaternions.

## Main results

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_mem_gaugeGroup_eq`: gauge transformations from
  frames on the two sheets.
* `FurtherProofs.PropertyP.IsNeckFrame.isGaugeEquivalent`.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {ι : Type*} {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {A B : ι → N → ℍ[ℝ]}

/-- The action of the group of a twist on the quaternions by conjugation. -/
def conjAction (ht : IsTwist e q) : G →* (ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) :=
  MonoidHom.mk' (fun g => mulEquiv (ht.ne_zero g) (inv_ne_zero (ht.ne_zero g))) fun g h =>
    ContinuousLinearEquiv.ext (funext fun v => ht.conj_mul g h v)

theorem conjAction_apply (ht : IsTwist e q) (g : G) (v : ℍ[ℝ]) :
    conjAction ht g v = q g * v * (q g)⁻¹ := rfl

section Sheet

variable {α β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {h : Fin 3 → ℍ[ℝ]} {g k : ℝ × ℂ → ℍ[ℝ]}

/-- The holonomies of a frame have norm one. -/
theorem IsGlobalFrame.norm_holonomy {q : Fin 3 → ℍ[ℝ]} (hg : IsGlobalFrame q α h g)
    (hq : ∀ i, ‖q i‖ = 1) (i : Fin 3) : ‖h i‖ = 1 := by
  have hx := mem_sheet_of_mem_gluingRing sheetCenter_mem_gluingRing 0
  have key : ∀ {τ : ℝ × ℂ} {i : Fin 3}, (0, sheetCenter) + τ ∈ sheet →
      g ((0, sheetCenter) + τ) = q i * g (0, sheetCenter) * h i → ‖h i‖ = 1 := fun {τ i} hτ h1 => by
    have h2 := congrArg norm h1
    rwa [norm_mul, norm_mul, hq, hg.isFrameAlong.norm_eq_one _ hx, hg.isFrameAlong.norm_eq_one _ hτ,
      one_mul, one_mul, eq_comm] at h2
  fin_cases i
  exacts [key (add_time_mem_sheet.2 hx) (hg.add_time _ hx),
    key (add_one_mem_sheet.2 hx) (hg.add_one _ hx), key (add_I_mem_sheet.2 hx) (hg.add_I _ hx)]

/-- The quotient of two frames with the same holonomies is a twisted function. -/
theorem IsGlobalFrame.isSheetSection (ht : IsTwist e q) (hg : IsGlobalFrame (q ∘ d) α h g)
    (hk : IsGlobalFrame (q ∘ d) β h k) :
    IsSheetSection (conjAction ht) d fun x => g x * star (k x) := by
  have key : ∀ (i : Fin 3) (a b : ℍ[ℝ]), (q ∘ d) i * a * h i * star ((q ∘ d) i * b * h i) =
      conjAction ht (d i) (a * star b) := fun i a b => by
    have h1 : h i * star (h i) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        hg.norm_holonomy fun i => ht.norm_eq_one (d i)]
      simp
    have h2 : star (q (d i)) = (q (d i))⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one]
      simp)
    rw [conjAction_apply, star_mul, star_mul, Function.comp_apply, h2, mul_assoc _ (h i),
      ← mul_assoc (h i), h1, one_mul]
    simp only [mul_assoc]
  exact ⟨fun x hx => by rw [hg.add_time x hx, hk.add_time x hx, key],
    fun x hx => by rw [hg.add_one x hx, hk.add_one x hx, key],
    fun x hx => by rw [hg.add_I x hx, hk.add_I x hx, key]⟩

end Sheet

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The vectors of the frame in the coordinates of a sheet. -/
theorem IsSheet.exists_mfderiv_eq {x : ℝ × ℂ} (hp : IsSheet I d p) (hx : x ∈ sheet) (i : ι) :
    ∃ v : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) I p x v = e i (p x) ∧
      ∀ A : ι → N → ℍ[ℝ], formPullback he p A x v = A i (p x) := by
  obtain ⟨v, hv⟩ := ((hp.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv
    (by simp)).surjective (e i (p x))
  exact ⟨v, hv, fun A => (congrArg (Manifold.ofFrameMap he A (p x)) hv).trans
    (Manifold.ofFrame_apply_frame he A i (p x))⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [Fintype ι] in
/-- **Gauge transformations from frames** on the two sheets with the same holonomies. -/
theorem IsGenusTwoNeck.exists_mem_gaugeGroup_eq (hN : IsGenusTwoNeck I d d' up low)
    (ht : IsTwist e q) {α α' β β' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {h h' : Fin 3 → ℍ[ℝ]}
    {g g' k k' : ℝ × ℂ → ℍ[ℝ]} (hg : IsGlobalFrame (q ∘ d) α h g)
    (hg' : IsGlobalFrame (q ∘ d') α' h' g')
    (hgg : ∀ t, ∀ z ∈ gluingRing, g (t, z) = g' (t, ringInversion z))
    (hk : IsGlobalFrame (q ∘ d) β h k) (hk' : IsGlobalFrame (q ∘ d') β' h' k')
    (hkk : ∀ t, ∀ z ∈ gluingRing, k (t, z) = k' (t, ringInversion z)) :
    ∃ u ∈ gaugeGroup I q, (∀ x ∈ sheet, u (up x) = g x * star (k x)) ∧
      ∀ x ∈ sheet, u (low x) = g' x * star (k' x) := by
  have hG := fun (g : G) (x : N) => ht.eq_one_of_smul_eq g x
  obtain ⟨u, hu, hu1, hu2⟩ := hN.exists_section hG (hg.isSheetSection ht hk)
    (hg'.isSheetSection ht hk') fun t z hz => by rw [hgg t z hz, hkk t z hz]
  have key : ∀ {p : ℝ × ℂ → N} {α β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {f f' : ℝ × ℂ → ℍ[ℝ]},
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) α sheet f →
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) β sheet f' →
      (∀ x ∈ sheet, u (p x) = f x * star (f' x)) →
      ContDiffOn ℝ ∞ (u ∘ p) sheet ∧ ∀ x ∈ sheet, ‖u (p x)‖ = 1 := fun {p α β f f'} hf hf' hup =>
    ⟨(hf.contDiffOn.mul (conjugation.contDiff.comp_contDiffOn hf'.contDiffOn)).congr hup,
      fun x hx => by
        rw [hup x hx, norm_mul, Quaternion.norm_star, hf.norm_eq_one x hx, hf'.norm_eq_one x hx,
          one_mul]⟩
  obtain ⟨hi1, hm1⟩ := key hg.isFrameAlong hk.isFrameAlong hu1
  obtain ⟨hi2, hm2⟩ := key hg'.isFrameAlong hk'.isFrameAlong hu2
  refine ⟨u, ⟨hN.contMDiff_of_sheets ht.contMDiff_smul hu hi1 hi2, fun x => ?_, fun g x => ?_⟩,
    hu1, hu2⟩
  · have hnu : ∀ (γ : G) (y : N), ‖u (γ • y)‖ = ‖u y‖ := fun γ y => by
      rw [hu, conjAction_apply, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, one_mul,
        mul_one]
    obtain ⟨γ, y, hy, rfl | rfl⟩ := hN.exists_eq x
    exacts [(hnu _ _).trans (hm1 y hy), (hnu _ _).trans (hm2 y hy)]
  · rw [hu, conjAction_apply, inv_mul_cancel_right₀ (ht.ne_zero g)]

/-- Gauge transformations from frames carry the one connection to the other. -/
theorem IsGenusTwoNeck.exists_mem_gaugeGroup (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hB : IsConnection I q B) {α α' : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {h h' : Fin 3 → ℍ[ℝ]}
    {g g' k k' : ℝ × ℂ → ℍ[ℝ]} (hg : IsGlobalFrame (q ∘ d) α h g)
    (hg' : IsGlobalFrame (q ∘ d') α' h' g')
    (hgg : ∀ t, ∀ z ∈ gluingRing, g (t, z) = g' (t, ringInversion z))
    (hk : IsGlobalFrame (q ∘ d) (formPullback he up B) h k)
    (hk' : IsGlobalFrame (q ∘ d') (formPullback he low B) h' k')
    (hkk : ∀ t, ∀ z ∈ gluingRing, k (t, z) = k' (t, ringInversion z)) :
    ∃ u ∈ gaugeGroup I q, IsIntertwiner α (formPullback he up B) sheet (u ∘ up) ∧
      IsIntertwiner α' (formPullback he low B) sheet (u ∘ low) := by
  obtain ⟨u, hu, hu1, hu2⟩ := hN.exists_mem_gaugeGroup_eq ht hg hg' hgg hk hk' hkk
  exact ⟨u, hu, (hg.isFrameAlong.isIntertwiner isOpen_sheet hk.isFrameAlong fun x _ w =>
      re_formPullback (fun i => (hB i).2.1) w).congr isOpen_sheet hu1,
    (hg'.isFrameAlong.isIntertwiner isOpen_sheet hk'.isFrameAlong fun x _ w =>
      re_formPullback (fun i => (hB i).2.1) w).congr isOpen_sheet hu2⟩

/-- **Critical points with the same signs are gauge equivalent.** -/
theorem IsNeckFrame.isGaugeEquivalent [BoundarylessManifold I N] {s : Fin 3 → ℤˣ}
    {g g' k k' : ℝ × ℂ → ℍ[ℝ]} (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hB : IsConnection I q B) (h : IsNeckFrame he q d d' up low A s g g')
    (h' : IsNeckFrame he q d d' up low B s k k') : IsGaugeEquivalent e q A B := by
  obtain ⟨u, hu, hi1, hi2⟩ := hN.exists_mem_gaugeGroup ht hB h.up h.low h.ring h'.up h'.low h'.ring
  have hT := hA.gaugeTransform ht he hu
  have key : ∀ {p : ℝ × ℂ → N} {d : Fin 3 → G}, IsSheet I d p →
      IsIntertwiner (formPullback he p A) (formPullback he p B) sheet (u ∘ p) → ∀ x ∈ sheet,
      ∀ i, gaugeTransform e u A i (p x) = B i (p x) := fun {p d} hp hi x hx i => by
    obtain ⟨v, -, hv⟩ := hp.exists_mfderiv_eq (he := he) hx i
    rw [← hv (gaugeTransform e u A), ← hv B, formPullback_gaugeTransform
      ((hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp))
      (hu.1.mdifferentiable (by simp) _), hi.gaugeForm_eq hx (ne_zero_of_mem_gaugeGroup hu _)]
  refine ⟨u, hu, funext fun i => funext fun x => ?_⟩
  obtain ⟨γ, y, hy, rfl | rfl⟩ := hN.exists_eq x
  · rw [(hT i).2.2, (hB i).2.2, key hN.isSheet_up hi1 y hy i]
  · rw [(hT i).2.2, (hB i).2.2, key hN.isSheet_low hi2 y hy i]

end FurtherProofs.PropertyP
