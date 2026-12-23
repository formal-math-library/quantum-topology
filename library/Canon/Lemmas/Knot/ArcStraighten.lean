/-
A smooth embedded arc of the plane is carried onto its chord by an ambient isotopy of the plane.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Straightening a plane arc

A smooth regular embedded arc `α : [0, 1] → ℂ` can be moved onto the straight segment between its
end points by a smooth isotopy of the plane.

The motion of the arc is explicit (Alexander's trick): for `0 < s ≤ 1` take the initial piece
`α [0, s]`, reparametrise it by `[0, 1]` and apply the similarity of the plane that carries its
end points `α 0` and `α s` to `α 0` and `α 1`.  At `s = 1` this is the arc, and as `s` tends to
`0` it tends to the chord, because a short piece of a regular curve is nearly straight.  Written
with the mean velocity `(α τ - α 0) / τ` (Hadamard's lemma), the family is jointly smooth up to
and including `s = 0`.  The isotopy extension theorem for moving families of embedded curves
(`IsotopyExtension.exists_isAmbientIsotopyRel_of_family`) turns the motion into an ambient
isotopy, and the inverse function theorem makes the inverses a jointly smooth family as well.

## Main definitions and statements

* `Knot.meanVelocity`, `Knot.chordFamily`: the mean velocity and the Alexander family.
* `Knot.injOn_chordFamily`, `Knot.deriv_chordFamily_ne_zero`, `Knot.contDiff_chordFamily_comp`:
  the family consists of embedded regular arcs and is jointly smooth.
* `Knot.exists_contDiff_inverse_family`: inverses of a smooth family of diffeomorphisms of the
  plane depend smoothly on the parameter.
* `Knot.exists_isotopy_arc_chord`: the ambient isotopy from the arc to its chord.
-/

open scoped ContDiff Topology Manifold
open Set Function

namespace Knot

/-- The mean velocity of the curve `α` over the parameter interval from `0` to `τ`: the mean
value of its derivative there, so that `α τ - α 0 = τ • meanVelocity α τ`.  At `τ = 0` it is the
velocity at `0`. -/
noncomputable def meanVelocity (α : ℝ → ℂ) (τ : ℝ) : ℂ := Hadamard.meanFDeriv α τ 1

/-- The mean velocity of a smooth curve is a smooth function of the end of the interval. -/
theorem contDiff_meanVelocity {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (meanVelocity α) :=
  (Hadamard.contDiff_meanFDeriv hα).clm_apply contDiff_const

/-- The increment of a smooth curve from `0` to `τ` is `τ` times its mean velocity. -/
theorem smul_meanVelocity {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (τ : ℝ) :
    τ • meanVelocity α τ = α τ - α 0 := by
  rw [meanVelocity, ← map_smul, smul_eq_mul, mul_one]
  exact Hadamard.meanFDeriv_apply hα τ

/-- The mean velocity over the interval from `0` to `0` is the velocity at `0`. -/
theorem meanVelocity_zero (α : ℝ → ℂ) : meanVelocity α 0 = deriv α 0 := by
  rw [meanVelocity, Hadamard.meanFDeriv_zero]
  rfl

/-- The mean velocity of an embedded regular arc over an initial piece does not vanish. -/
theorem meanVelocity_ne_zero {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    meanVelocity α s ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [meanVelocity_zero]
    exact hreg 0 ⟨le_rfl, zero_le_one⟩
  · intro h
    have h1 := smul_meanVelocity hα s
    rw [h, smul_zero] at h1
    exact hs0 (hinj hs ⟨le_rfl, zero_le_one⟩ (sub_eq_zero.1 h1.symm))

/-- **The Alexander family of an arc.**  For `0 < s ≤ 1` the curve `chordFamily α s` is the
initial piece `α [0, s]` of the arc, reparametrised by `[0, 1]` and carried by the similarity of
the plane that sends its end points to the end points `α 0` and `α 1` of the whole arc.  It is
written through the mean velocity, which makes sense for `s = 0` as well and gives the chord
there. -/
noncomputable def chordFamily (α : ℝ → ℂ) (s t : ℝ) : ℂ :=
  α 0 + (α 1 - α 0) * ((t : ℂ) * meanVelocity α (s * t) / meanVelocity α s)

/-- Every curve of the Alexander family of a smooth curve is continuous. -/
theorem continuous_chordFamily {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (s : ℝ) :
    Continuous (chordFamily α s) := by
  have hD := (contDiff_meanVelocity hα).continuous
  have h1 : Continuous fun t : ℝ => (t : ℂ) * meanVelocity α (s * t) / meanVelocity α s :=
    (Complex.continuous_ofReal.mul (hD.comp (continuous_const.mul continuous_id))).div_const _
  exact continuous_const.add (continuous_const.mul h1)

/-- The Alexander family at `s = 0` is the chord, run at constant speed. -/
theorem chordFamily_zero {α : ℝ → ℂ} (h0 : deriv α 0 ≠ 0) (t : ℝ) :
    chordFamily α 0 t = α 0 + t * (α 1 - α 0) := by
  have h : meanVelocity α 0 ≠ 0 := by rwa [meanVelocity_zero]
  rw [chordFamily, zero_mul, mul_div_assoc, div_self h]
  ring

/-- The Alexander family for `s ≠ 0`, as a similar copy of an initial piece of the arc. -/
theorem chordFamily_of_ne {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    chordFamily α s t = α 0 + (α 1 - α 0) * ((α (s * t) - α 0) / (α s - α 0)) := by
  have h1 := smul_meanVelocity hα (s * t)
  have h2 := smul_meanVelocity hα s
  rw [Complex.real_smul] at h1 h2
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  rw [chordFamily, ← h1, ← h2]
  congr 2
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ hs']

/-- The Alexander family at `s = 1` is the arc itself. -/
theorem chordFamily_one {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (h01 : α 1 ≠ α 0) (t : ℝ) :
    chordFamily α 1 t = α t := by
  rw [chordFamily_of_ne hα one_ne_zero, one_mul, mul_div_cancel₀ _ (sub_ne_zero.2 h01)]
  ring

/-- Every curve of the Alexander family of an embedded regular arc is injective on the unit
interval. -/
theorem injOn_chordFamily {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (chordFamily α s) (Icc 0 1) := by
  have h01 : α 1 - α 0 ≠ 0 := sub_ne_zero.2 fun h =>
    one_ne_zero (hinj ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)
  intro t ht t' ht' h
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [chordFamily_zero (hreg 0 ⟨le_rfl, zero_le_one⟩),
      chordFamily_zero (hreg 0 ⟨le_rfl, zero_le_one⟩)] at h
    have h1 := mul_right_cancel₀ h01 (add_left_cancel h)
    exact_mod_cast h1
  · have hs1 : α s - α 0 ≠ 0 := sub_ne_zero.2 fun h =>
      hs0 (hinj hs ⟨le_rfl, zero_le_one⟩ h)
    rw [chordFamily_of_ne hα hs0, chordFamily_of_ne hα hs0] at h
    have h1 := mul_left_cancel₀ h01 (add_left_cancel h)
    have h2 := (div_left_inj' hs1).1 h1
    have h3 : α (s * t) = α (s * t') := sub_left_injective h2
    have hst : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
    have hst' : s * t' ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht'.1, mul_le_one₀ hs.2 ht'.1 ht'.2⟩
    exact mul_left_cancel₀ hs0 (hinj hst hst' h3)

/-- Every curve of the Alexander family of an embedded regular arc is regular on the unit
interval. -/
theorem deriv_chordFamily_ne_zero {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : deriv (chordFamily α s) t ≠ 0 := by
  have h01 : α 1 - α 0 ≠ 0 := sub_ne_zero.2 fun h =>
    one_ne_zero (hinj ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)
  rcases eq_or_ne s 0 with rfl | hs0
  · have hfun : chordFamily α 0 = fun t : ℝ => α 0 + t * (α 1 - α 0) :=
      funext fun t => chordFamily_zero (hreg 0 ⟨le_rfl, zero_le_one⟩) t
    have hd : HasDerivAt (fun t : ℝ => α 0 + (t : ℂ) * (α 1 - α 0)) (α 1 - α 0) t := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      simpa using (h1.mul_const (α 1 - α 0)).const_add (α 0)
    rw [hfun, hd.deriv]
    exact h01
  · have hs1 : α s - α 0 ≠ 0 := sub_ne_zero.2 fun h =>
      hs0 (hinj hs ⟨le_rfl, zero_le_one⟩ h)
    have hst : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
    have hfun : chordFamily α s =
        fun t : ℝ => α 0 + (α 1 - α 0) * ((α (s * t) - α 0) / (α s - α 0)) :=
      funext fun t => chordFamily_of_ne hα hs0 t
    have hαd : HasDerivAt α (deriv α (s * t)) (s * t) :=
      (hα.differentiable (by simp) (s * t)).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => α (s * t)) (s • deriv α (s * t)) t := by
      have h2 : HasDerivAt (fun t : ℝ => s * t) s t := by
        simpa using (hasDerivAt_id t).const_mul s
      exact hαd.scomp t h2
    have hd : HasDerivAt (fun t : ℝ => α 0 + (α 1 - α 0) * ((α (s * t) - α 0) / (α s - α 0)))
        ((α 1 - α 0) * (s • deriv α (s * t) / (α s - α 0))) t :=
      (((h1.sub_const (α 0)).div_const (α s - α 0)).const_mul (α 1 - α 0)).const_add (α 0)
    rw [hfun, hd.deriv]
    refine mul_ne_zero h01 (div_ne_zero ?_ hs1)
    rw [Complex.real_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs0) (hreg _ hst)

/-- The Alexander family of an embedded regular arc is jointly smooth in the parameter of the
family, taken through a smooth function with values in the unit interval, and the parameter of
the curve. -/
theorem contDiff_chordFamily_comp {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ01 : ∀ u, σ u ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => chordFamily α (σ p.1) p.2 := by
  have hD := contDiff_meanVelocity hα
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => meanVelocity α (σ p.1 * p.2) :=
    hD.comp ((hσ.comp contDiff_fst).mul contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => meanVelocity α (σ p.1) :=
    hD.comp (hσ.comp contDiff_fst)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((p.2 : ℝ) : ℂ) * meanVelocity α (σ p.1 * p.2) * (meanVelocity α (σ p.1))⁻¹ :=
    (h3.mul h1).mul (h2.inv fun p => meanVelocity_ne_zero hα hinj hreg (hσ01 p.1))
  exact contDiff_const.add (contDiff_const.mul h4)

/-- A continuous injective curve on the unit interval is an embedding: parameters whose images
are close to the image of `t₁` are close to `t₁`. -/
theorem exists_nhds_forall_abs_sub_lt {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hinj : InjOn f (Icc 0 1)) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (f t₁), ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ U → |t - t₁| < ε := by
  set K : Set ℝ := Icc 0 1 ∩ {t | ε ≤ |t - t₁|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hfK : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.mono inter_subset_left)
  refine ⟨(f '' K)ᶜ, hfK.isClosed.isOpen_compl.mem_nhds ?_, fun t ht htU => ?_⟩
  · rintro ⟨t, ⟨ht, hte⟩, heq⟩
    have h1 : t = t₁ := hinj ht ht₁ heq
    have hte' : ε ≤ |t - t₁| := hte
    rw [h1, sub_self, abs_zero] at hte'
    linarith
  · by_contra hcon
    exact htU ⟨t, ⟨ht, not_lt.1 hcon⟩, rfl⟩

/-- A jointly smooth family of maps of the plane, each of which has a smooth inverse, has a
jointly smooth family of inverses. -/
theorem exists_contDiff_inverse_family {H : ℝ → ℂ → ℂ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × ℂ => H p.1 p.2)
    (hinv : ∀ u, ∃ K : ℂ → ℂ, ContDiff ℝ ∞ K ∧ LeftInverse K (H u) ∧ RightInverse K (H u)) :
    ∃ χ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => χ p.1 p.2) ∧ (∀ u z, χ u (H u z) = z) ∧
      ∀ u z, H u (χ u z) = z := by
  set G : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, H p.1 p.2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk hH
  have hGbij : Bijective G := by
    constructor
    · rintro ⟨u, z⟩ ⟨u', z'⟩ h
      have h1 : u = u' := congrArg Prod.fst h
      subst h1
      have h2 : H u z = H u z' := congrArg Prod.snd h
      obtain ⟨K, -, hl, -⟩ := hinv u
      rw [← hl z, h2, hl z']
    · rintro ⟨u, w⟩
      obtain ⟨K, -, -, hr⟩ := hinv u
      exact ⟨(u, K w), by simp only [hG]; rw [hr w]⟩
  have hd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G p) := by
    rintro ⟨u, z⟩
    rw [mfderiv_eq_fderiv]
    have hdiff : Differentiable ℝ fun p : ℝ × ℂ => H p.1 p.2 := hH.differentiable (by simp)
    have hfd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (fderiv ℝ (fun p : ℝ × ℂ => H p.1 p.2) (u, z))) (u, z) :=
      hasFDerivAt_fst.prodMk (hdiff (u, z)).hasFDerivAt
    rw [hfd.fderiv]
    have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (fderiv ℝ (fun p : ℝ × ℂ => H p.1 p.2) (u, z))) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, w⟩ h
      have ha : a = 0 := congrArg Prod.fst h
      subst ha
      have hw : fderiv ℝ (fun p : ℝ × ℂ => H p.1 p.2) (u, z) (0, w) = 0 := congrArg Prod.snd h
      have hpart := IsotopyExtension.fderiv_snd_eq_comp_inr hdiff u z
      have hw' : fderiv ℝ (fun y => H u y) z w = 0 := by
        rw [hpart]
        exact hw
      obtain ⟨K, hK, hl, -⟩ := hinv u
      have hKd : HasFDerivAt K (fderiv ℝ K (H u z)) (H u z) :=
        (hK.differentiable (by simp) _).hasFDerivAt
      have hHd : HasFDerivAt (fun y => H u y) (fderiv ℝ (fun y => H u y) z) z :=
        ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasFDerivAt
      have hcomp := hKd.comp z hHd
      have hid : (K ∘ fun y => H u y) = id := funext hl
      rw [hid] at hcomp
      have h3 := hcomp.unique (hasFDerivAt_id z)
      have h4 := congrArg (fun A : ℂ →L[ℝ] ℂ => A w) h3
      simp only [ContinuousLinearMap.comp_apply, hw', map_zero] at h4
      have hw0 : w = 0 := by simpa using h4.symm
      rw [hw0]
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (fderiv ℝ (fun p : ℝ × ℂ => H p.1 p.2) (u, z)) : ℝ × ℂ →L[ℝ] ℝ × ℂ) :
        ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).1 hinj⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.2 hGs) hGbij hd
  have hφG : ∀ p, φ p = G p := fun p => congrFun hφ p
  have hsymm1 : ∀ q : ℝ × ℂ, (φ.symm q).1 = q.1 := by
    intro q
    have h := hφG (φ.symm q)
    rw [φ.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm
  refine ⟨fun u z => (φ.symm (u, z)).2,
    contDiff_snd.comp (contMDiff_iff_contDiff.1 φ.symm.contMDiff), fun u z => ?_, fun u z => ?_⟩
  · have h : φ (u, z) = (u, H u z) := hφG (u, z)
    show (φ.symm (u, H u z)).2 = z
    rw [← h, φ.symm_apply_apply]
  · have h := hφG (φ.symm (u, z))
    rw [φ.apply_symm_apply] at h
    have h1 := hsymm1 (u, z)
    have h2 : z = H (φ.symm (u, z)).1 (φ.symm (u, z)).2 := congrArg Prod.snd h
    rw [h1] at h2
    exact h2.symm

/-- **Straightening a plane arc.**  Let `α` be a smooth curve in the plane that is injective and
regular on the unit interval.  Then there is a jointly smooth family `ψ u` of diffeomorphisms of
the plane, with jointly smooth inverses `χ u`, that starts at the identity and such that `ψ 1`
carries the arc `α [0, 1]` onto its chord, parameter by parameter: `ψ 1 (α t)` is the point that
divides the chord from `α 0` to `α 1` in the ratio `t`.  In particular `ψ 1` fixes the two end
points. -/
theorem exists_isotopy_arc_chord {α : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hinj : InjOn α (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) :
    ∃ ψ χ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => ψ p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => χ p.1 p.2) ∧ (∀ u z, χ u (ψ u z) = z) ∧
      (∀ u z, ψ u (χ u z) = z) ∧ (∀ z, ψ 0 z = z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ψ 1 (α t) = α 0 + t * (α 1 - α 0) := by
  have h01 : α 1 ≠ α 0 := fun h =>
    one_ne_zero (hinj ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h)
  obtain ⟨σ, hσs, hσ01, hσ0, hσ1⟩ : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧
      σ 0 = 1 ∧ σ 1 = 0 :=
    ⟨fun u => 1 - Real.smoothTransition u, contDiff_const.sub Real.smoothTransition.contDiff,
      fun u => ⟨by linarith [Real.smoothTransition.le_one u],
        by linarith [Real.smoothTransition.nonneg u]⟩,
      by simp [Real.smoothTransition.zero], by simp [Real.smoothTransition.one]⟩
  have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => chordFamily α (σ p.1) p.2 :=
    contDiff_chordFamily_comp hα hinj hreg hσs hσ01
  have hcu : ∀ u, Continuous (chordFamily α (σ u)) := fun u => continuous_chordFamily hα (σ u)
  have hcompact : ∀ s₀ : ℝ, IsCompact (⋃ _ : Unit, chordFamily α (σ s₀) '' Icc (0 : ℝ) 1) :=
    fun u => isCompact_iUnion fun _ => isCompact_Icc.image (hcu u)
  have hsep : ∀ (s₀ : ℝ) (_ : Unit), ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ ε > 0,
      ∃ U ∈ 𝓝 (chordFamily α (σ s₀) t₁), ∀ (_ : Unit), ∀ t' ∈ Icc (0 : ℝ) 1,
        chordFamily α (σ s₀) t' ∈ U →
        ∃ t, |t - t₁| < ε ∧ ∀ s, chordFamily α (σ s) t' = chordFamily α (σ s) t := by
    intro u _ t₁ ht₁ ε hε
    obtain ⟨U, hU, hUt⟩ := exists_nhds_forall_abs_sub_lt (hcu u).continuousOn
      (injOn_chordFamily hα hinj hreg (hσ01 u)) ht₁ hε
    exact ⟨U, hU, fun _ t' ht' htU => ⟨t', hUt t' ht' htU, fun _ => rfl⟩⟩
  have hregc : ∀ (s₀ : ℝ) (_ : Unit), ∀ t₁ ∈ Icc (0 : ℝ) 1,
      (deriv (chordFamily α (σ s₀)) t₁ ≠ 0 ∧
        chordFamily α (σ s₀) t₁ ∉ frontier (∅ : Set ℂ)) ∨
      ∃ ℓ : ℂ →L[ℝ] ℝ, ℓ (deriv (chordFamily α (σ s₀)) t₁) ≠ 0 ∧
        (∀ᶠ x in 𝓝 (chordFamily α (σ s₀) t₁),
          x ∈ frontier (∅ : Set ℂ) → ℓ x = ℓ (chordFamily α (σ s₀) t₁)) ∧
        ∀ s, chordFamily α (σ s) t₁ = chordFamily α (σ s₀) t₁ := by
    intro u _ t₁ ht₁
    refine Or.inl ⟨deriv_chordFamily_ne_zero hα hinj hreg (hσ01 u) ht₁, ?_⟩
    rw [frontier_empty]
    exact notMem_empty _
  obtain ⟨H, hH, hH1⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_family
    (B := (∅ : Set ℂ)) isClosed_empty (fun _ : Unit => Icc (0 : ℝ) 1)
    (fun (_ : Unit) (u t : ℝ) => chordFamily α (σ u) t) (fun _ => hcs) hcompact hsep hregc
  obtain ⟨hHs, hH0, hHu⟩ := hH
  obtain ⟨χ, hχs, hχl, hχr⟩ := exists_contDiff_inverse_family hHs fun u => (hHu u).1
  refine ⟨H, χ, hHs, hχs, hχl, hχr, hH0, fun t ht => ?_⟩
  have h := hH1 () t ht
  rw [hσ0, hσ1, chordFamily_one hα h01, chordFamily_zero (hreg 0 ⟨le_rfl, zero_le_one⟩)] at h
  exact h

end Knot
