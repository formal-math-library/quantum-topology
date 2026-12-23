/-
Coefficients on the image of a half plane under a conformal map.
-/
import Canon.Lemmas.MeasurableRiemannMapping.ConformalPullback
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic
import Canon.Lemmas.Kleinian.Schwarzian.Rigidity
import Canon.Lemmas.Kleinian.Uniformisation.LineWeak

/-!
# Transfer to the image of the upper half plane

Let `Q` be a normalised quasiconformal map which is conformal on the upper half plane, with image
`U` there.  If two coefficients carried by `U` pull back to coefficients whose normalised solutions
on the half plane agree below, the normalised solutions of the two agree outside `U`: with `f` and
`f'` these solutions, `F ∘ Q ∘ f⁻¹` and `F' ∘ Q ∘ f'⁻¹` have the same coefficient.

## Main definitions

* `Kleinian.Teichmueller.pullbackCoefficient Q μ`: the pulled-back coefficient.

## Main results

* `Kleinian.Teichmueller.eqOn_compl_image_of_eqOn`: the transfer.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.Teichmueller

variable {Q F F' f f' : ℂ ≃ₜ ℂ} {k : ℝ} {μ μ' p p' : ℂ → ℂ}

/-- The coefficient pulled back by a map where it is conformal. -/
def pullbackCoefficient (Q : ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  μ (Q z) * (conj (deriv Q z) / deriv Q z)

/-- **The transfer.**  `Q` is conformal on the upper half plane, `μ` and `μ'` are carried by the
image of that half plane, `f` and `f'` are the solutions of the pulled-back coefficients, zero
below.  If `f` and `f'` agree on the closed lower half plane then so do `F ∘ Q` and `F' ∘ Q`. -/
theorem eqOn_compl_image_of_eqOn (hk0 : 0 ≤ k) (hk : k < 1) (hQqc : IsNormalisedQC k Q)
    (hQ : DifferentiableOn ℂ Q {z | 0 < z.im})
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hμU : ∀ᵐ z, z ∉ Q '' {z | 0 < z.im} → μ z = 0)
    (hμm' : AEStronglyMeasurable μ' volume) (hμb' : ∀ᵐ z, ‖μ' z‖ ≤ k)
    (hμU' : ∀ᵐ z, z ∉ Q '' {z | 0 < z.im} → μ' z = 0)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (hF0' : F' 0 = 0) (hF1' : F' 1 = 1) (hF' : HasWeakWirtinger F' p' fun z => μ' z * p' z)
    {ν ν' a a' : ℂ → ℂ}
    (hνm : AEStronglyMeasurable ν volume) (hνb : ∀ᵐ z, ‖ν z‖ ≤ k)
    (hν : ∀ᵐ z : ℂ, 0 < z.im → ν z = pullbackCoefficient Q μ z)
    (hνm' : AEStronglyMeasurable ν' volume) (hνb' : ∀ᵐ z, ‖ν' z‖ ≤ k)
    (hν' : ∀ᵐ z : ℂ, 0 < z.im → ν' z = pullbackCoefficient Q μ' z)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf : HasWeakWirtinger f a fun z => ν z * a z)
    (hf0' : f' 0 = 0) (hf1' : f' 1 = 1) (hf' : HasWeakWirtinger f' a' fun z => ν' z * a' z)
    (heq : EqOn f f' {z | z.im ≤ 0}) :
    EqOn F F' (Q '' {z | 0 < z.im})ᶜ := by
  set H : Set ℂ := {z | 0 < z.im}
  set L : Set ℂ := {z | z.im < 0}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_im
  have hL : IsOpen L := isOpen_lt continuous_im continuous_const
  have hFqc : IsNormalisedQC k F := ⟨hF0, hF1, μ, p, hμm, hμb, hF⟩
  have hFqc' : IsNormalisedQC k F' := ⟨hF0', hF1', μ', p', hμm', hμb', hF'⟩
  have hfqc : IsNormalisedQC k f := ⟨hf0, hf1, ν, a, hνm, hνb, hf⟩
  have hfqc' : IsNormalisedQC k f' := ⟨hf0', hf1', ν', a', hνm', hνb', hf'⟩
  obtain ⟨hK0, hK1⟩ := composedBound_nonneg_lt_one hk0 hk hk0 hk
  set K := (k + k) / (1 + k * k)
  have hP := hQqc.trans hFqc hk0 hk hk0 hk
  have hP' := hQqc.trans hFqc' hk0 hk hk0 hk
  -- on the upper half plane `F ∘ Q` and `f` have one coefficient
  have hup : DifferentiableOn ℂ (fun w => F (Q (f.symm w))) (f '' H) :=
    differentiableOn_comp_symm_of_pullback hk0 hk hμm hμb hνm hνb hF0 hF1 hF hf0 hf1 hf hH hQ
      Q.injective.injOn hν
  have hup' : DifferentiableOn ℂ (fun w => F' (Q (f'.symm w))) (f' '' H) :=
    differentiableOn_comp_symm_of_pullback hk0 hk hμm' hμb' hνm' hνb' hF0' hF1' hF' hf0' hf1' hf'
      hH hQ Q.injective.injOn hν'
  have himg : f '' H = f' '' H := by
    have hc : H = {z : ℂ | z.im ≤ 0}ᶜ := by ext z; simp [H]
    rw [hc, Set.image_compl_eq f.bijective, Set.image_compl_eq f'.bijective, heq.image_eq]
  -- outside the image of the half plane the two coefficients vanish
  have hlow : DifferentiableOn ℂ (fun w => F' (F.symm w)) (F '' (Q '' L)) :=
    differentiableOn_symm_trans hk0 hk hμm hμb hμm' hμb' hF0 hF1 hF hF0' hF1' hF'
      (Q.isOpenMap _ hL) <| by
      filter_upwards [hμU, hμU'] with z h1 h2 hz
      obtain ⟨u, hu, rfl⟩ := hz
      have : Q u ∉ Q '' H := fun ⟨v, hv, e⟩ => by
        rw [Q.injective e] at hv
        exact lt_asymm (show 0 < u.im from hv) hu
      rw [h1 this, h2 this]
  set A : ℂ ≃ₜ ℂ := f.symm.trans (Q.trans F)
  set A' : ℂ ≃ₜ ℂ := f'.symm.trans (Q.trans F')
  have hA := (hfqc.symm hk0 hk).trans hP hk0 hk hK0 hK1
  have hA' := (hfqc'.symm hk0 hk).trans hP' hk0 hk hK0 hK1
  obtain ⟨hM0, hM1⟩ := composedBound_nonneg_lt_one hk0 hk hK0 hK1
  obtain ⟨α, r, hαm, hαb, hAw⟩ := hA.exists_coefficient
  obtain ⟨α', r', hαm', hαb', hAw'⟩ := hA'.exists_coefficient
  have hopen : IsOpen (f '' H ∪ f '' L) := (f.isOpenMap _ hH).union (f.isOpenMap _ hL)
  have hα : ∀ᵐ w, w ∈ f '' H ∪ f '' L → α w = α' w := by
    refine coefficient_ae_eq_of_differentiableOn hM0 hM1 hαm hαb hαm' hαb' hA.map_zero hA.map_one
      hAw hA'.map_zero hA'.map_one hAw' hopen ?_
    rintro u ⟨w, hw, rfl⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases hw with hw | hw
    · have hd : DifferentiableOn ℂ A (f '' H) := hup
      have hd' : DifferentiableOn ℂ A' (f '' H) := himg ▸ hup'
      have ho := f.isOpenMap _ hH
      have hinv : HasDerivAt A.symm (deriv A w)⁻¹ (A w) := by
        refine HasDerivAt.of_local_left_inverse A.symm.continuous.continuousAt ?_
          (deriv_ne_zero_of_injOn ho hd A.injective.injOn hw)
          (Eventually.of_forall A.apply_symm_apply)
        rw [A.symm_apply_apply]
        exact (hd.differentiableAt (ho.mem_nhds hw)).hasDerivAt
      refine DifferentiableAt.comp (A w) (g := A') ?_ hinv.differentiableAt
      rw [A.symm_apply_apply]
      exact hd'.differentiableAt (ho.mem_nhds hw)
    · obtain ⟨z, hz, rfl⟩ := hw
      have hAf : A (f z) = F (Q z) := by simp [A]
      rw [hAf]
      have ho : IsOpen (F '' (Q '' L)) := F.isOpenMap _ (Q.isOpenMap _ hL)
      refine (hlow.differentiableAt (ho.mem_nhds ⟨Q z, ⟨z, hz, rfl⟩, rfl⟩)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨Q z, ⟨z, hz, rfl⟩, rfl⟩] with v hv
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
      have hx' : f'.symm (f x) = x := by
        rw [heq (show x ∈ {z : ℂ | z.im ≤ 0} from show x.im ≤ 0 from le_of_lt hx), f'.symm_apply_apply]
      simp [hx']
  have hnull : ∀ᵐ w, w ∈ f '' H ∪ f '' L := by
    have h0 : ∀ᵐ z : ℂ, z.im ≠ 0 := Uniformisation.ae_mem_offLine
    filter_upwards [(hfqc.quasiMeasurePreserving_symm hk0 hk).ae h0] with w hw
    rcases lt_or_gt_of_ne hw with h | h
    · exact Or.inr ⟨f.symm w, h, f.apply_symm_apply w⟩
    · exact Or.inl ⟨f.symm w, h, f.apply_symm_apply w⟩
  have hAA : A = A' := eq_of_coefficient hM0 hM1 hαm hαb hA.map_zero hA.map_one hAw
    (ae_of_all _ fun _ => rfl) hA'.map_zero hA'.map_one hAw'
    (by filter_upwards [hα, hnull] with w h1 h2; rw [h1 h2])
  intro x hx
  obtain ⟨z, rfl⟩ := Q.surjective x
  have hz : z ∈ {z : ℂ | z.im ≤ 0} := show z.im ≤ 0 from not_lt.1 fun h => hx ⟨z, h, rfl⟩
  have e := DFunLike.congr_fun hAA (f z)
  have hz' : f'.symm (f z) = z := by rw [heq hz, f'.symm_apply_apply]
  simpa [A, A', hz'] using e

end Kleinian.Teichmueller
