/-
The crossing value moved by a diffeomorphism, against one section.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ShiftTurns

/-!
# The moved crossing value

A diffeomorphism that is the identity near the zeros of the section moves index data with the push
and the field to index data with the same section.  The moved crossing value exceeds the crossing
value by a quarter of the shift along the moved difference of the positions, and of the difference
of the turns along the moved tethers.

## Main results

* `FloerTheory.AbsoluteGrading.fieldLog_moved`: the logarithm of one moved system.
* `FloerTheory.AbsoluteGrading.crossingValue_moved`: **the moved crossing value**.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {I I' : IndexData S} {W W' : Set S} {z z' : S}
  {g g' : Fin d → Circle → S}

/-- Logarithms of a quotient in the upper half plane turned by less than a quarter. -/
theorem log_turned {a b c w : ℂ} (ha : 0 < a.im) (hw : 0 < w.im) (hb : 0 < b.re) (hc : 0 < c.re)
    (h : w * c = a * b) : Complex.log w = Complex.log a + Complex.log b - Complex.log c := by
  have hne : ∀ {v : ℂ}, 0 < v.im → v ≠ 0 := fun hv e => hv.ne' (by rw [e, Complex.zero_im])
  have hne' : ∀ {v : ℂ}, 0 < v.re → v ≠ 0 := fun hv e => hv.ne' (by rw [e, Complex.zero_re])
  have hup : ∀ {v : ℂ}, 0 < v.im → 0 ≤ (Complex.log v).im ∧ (Complex.log v).im ≤ π := fun hv =>
    ⟨by rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hv.le,
      by rw [Complex.log_im]; exact Complex.arg_le_pi _⟩
  have hright : ∀ {v : ℂ}, 0 < v.re → |(Complex.log v).im| < π / 2 := fun hv => by
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hv)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (show Complex.exp (Complex.log w -
      (Complex.log a + Complex.log b - Complex.log c)) = 1 by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log (hne hw),
      Complex.exp_log (hne ha), Complex.exp_log (hne' hb), Complex.exp_log (hne' hc)]
    have := hne ha
    have := hne' hb
    have := hne' hc
    field_simp
    linear_combination h)
  have him := congrArg Complex.im hm
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at him
  obtain ⟨a0, a1⟩ := hup ha
  obtain ⟨w0, w1⟩ := hup hw
  have hb' := abs_lt.1 (hright hb)
  have hc' := abs_lt.1 (hright hc)
  have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  rw [Int.cast_zero, zero_mul, sub_eq_zero] at hm
  exact hm

variable (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)

include hdet in
/-- **The logarithm of a moved system**: the old one, the shift along the moved arcs, the
correction at the base and the tilt at the angles. -/
theorem fieldLog_moved (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z')
    (hsect : I'.sect = I.sect) (hφ : IsFixedNearZeros φ I.sect)
    (hfield : ∀ p, I'.field (φ p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ) (I.field p))
    (hg : IsSystemData I W z g) (hG : IsSystemData I' W' z' fun k => φ ∘ g k)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (base θ : Fin d → ℝ) :
    fieldLog I'.field I'.sect (fun k => φ ∘ g k) base θ = fieldLog I.field I.sect g base θ +
      chainIncrement (shiftRatio φ I.sect) (arcs (fun k => φ ∘ g k) base θ) +
      baseShift φ I.sect g base +
      ∑ k, 4 * Complex.log (fieldTilt φ I.field I'.field (g k (Circle.exp (θ k)))) := by
  set f := φ.toHomeomorph.toOpenPartialHomeomorph
  have hfo : IsOrientationPreservingOn f f.source := fun p _ => hdet p
  have hS := continuous_shiftRatio hI.sect hφ
  have hS0 := shiftRatio_ne_zero hdet hφ
  rw [chainIncrement_arcs hS hS0 fun k => φ.continuous.comp (hg.family.continuous k)]
  simp only [fieldLog, baseShift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv := hg.family.velocity_ne_zero k
  have hV0 := hg.field_ne_zero k
  have hσ := hg.sect_ne_zero k
  have hT : ∀ t : ℝ, 0 < (fieldTilt φ I.field I'.field (g k (Circle.exp t))).re := fun t => by
    rw [fieldTilt, hfield]
    exact re_apply_div_clmHol_pos (hdet _) (hV0 _)
  have hT0 : ∀ t : ℝ, fieldTilt φ I.field I'.field (g k (Circle.exp t)) ≠ 0 := fun t e =>
    (hT t).ne' (by rw [e, Complex.zero_re])
  have hTc : Continuous fun t : ℝ => fieldTilt φ I.field I'.field (g k (Circle.exp t)) :=
    (continuousOn_fieldTilt f (φ.contMDiff.of_le (by simp)).contMDiffOn hfo hI.field
      hI'.field).comp_continuous ((hg.family.continuous k).comp Circle.exp.continuous)
      fun t => ⟨mem_univ _, hV0 _⟩
  have hR : Continuous (fieldRatio I.field I.sect (g k)) :=
    continuous_fieldRatio hI.field hI.sect (hg.family.continuous k) hσ
  have hR0 : ∀ t, fieldRatio I.field I.sect (g k) t ≠ 0 := fun t =>
    div_ne_zero (pow_ne_zero _ (hV0 _)) (hσ _)
  have hSc : Continuous fun t : ℝ => shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t)) :=
    hS.comp (φ.continuous.comp ((hg.family.continuous k).comp Circle.exp.continuous))
  have hratio : ∀ t, fieldRatio I'.field I'.sect (φ ∘ g k) t = fieldRatio I.field I.sect (g k) t *
      shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t)) *
        fieldTilt φ I.field I'.field (g k (Circle.exp t)) ^ 4 := by
    intro t
    have h1 := hV0 (Circle.exp t)
    have h2 := hσ (Circle.exp t)
    have h3 := hφ.apply_ne_zero h2
    have h4 := holFactor_ne_zero (hdet (g k (Circle.exp t)))
    simp only [fieldRatio, hsect, shiftRatio, Function.comp_apply, if_neg h3, moveSection_apply,
      fieldTilt]
    field_simp
  have e := increment_eq (a := base k) (b := θ k)
    (f := fun t => fieldTilt φ I.field I'.field (g k (Circle.exp t)) ^ 4)
    (L := fun t => 4 * Complex.log (fieldTilt φ I.field I'.field (g k (Circle.exp t))))
    ((continuousOn_const (c := (4 : ℂ))).mul (hTc.continuousOn.clog fun t _ => Or.inl (hT t)))
    fun t _ => by rw [show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log (hT0 t)]
  rw [increment_congr fun t _ => hratio t,
    increment_mul (f := fun t => fieldRatio I.field I.sect (g k) t *
        shiftRatio φ I.sect ((φ ∘ g k) (Circle.exp t)))
      (g := fun t => fieldTilt φ I.field I'.field (g k (Circle.exp t)) ^ 4)
      (hR.mul hSc).continuousOn (fun t _ => mul_ne_zero (hR0 t) (hS0 _))
      (hTc.pow 4).continuousOn (fun t _ => pow_ne_zero _ (hT0 t)),
    increment_mul hR.continuousOn (fun t _ => hR0 t) hSc.continuousOn (fun t _ => hS0 _), e]
  -- at the base
  set u := Circle.exp (base k)
  have hq := re_velocityQuotient_pos φ hdet (hsm k) hv u
  have hv' := hG.family.velocity_ne_zero k u
  have hlog : Complex.log (I'.field (φ (g k u)) / velocity (φ ∘ g k) u) =
      Complex.log (I.field (g k u) / velocity (g k) u) +
        Complex.log (fieldTilt φ I.field I'.field (g k u)) -
        Complex.log (velocityQuotient φ (g k) u) := by
    refine log_turned (im_div_pos (by simpa using hg.pointsTo k u))
      (im_div_pos (by simpa using hG.pointsTo k u)) (hT _) hq ?_
    have h1 := hV0 u
    have h2 := hv u
    have h3 := holFactor_ne_zero (hdet (g k u))
    simp only [velocityQuotient, fieldTilt]
    field_simp
  simp only [velocityRatio, hsect, Function.comp_apply] at hlog ⊢
  linear_combination (4 : ℂ) * hlog

variable [Nonempty S]

include hdet in
/-- **The moved crossing value.** -/
theorem crossingValue_moved (hI : IsIndexData I W z) (hI' : IsIndexData I' W' z')
    (hsect : I'.sect = I.sect) (hφ : IsFixedNearZeros φ I.sect) (htime : I'.time = I.time)
    (hpush : ∀ u, |u| = |I.time| → ∀ x, I'.push u (φ x) = φ (I.push u x))
    (hfield : ∀ p, I'.field (φ p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ) (I.field p))
    (hg : IsSystemData I W z g) (hg' : IsSystemData I W z g')
    (hG : IsSystemData I' W' z' fun k => φ ∘ g k)
    (hG' : IsSystemData I' W' z' fun k => φ ∘ g' k)
    (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (hsm' : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g' k))
    {τ τ' : Tether S d} (hτ : IsTether I.push I.time W g z τ)
    (hτ' : IsTether I.push I.time W g' z τ') {θ θ' : Fin d → ℝ}
    (hθ : ∀ k, g k (Circle.exp (θ k)) ∈ W) (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    (crossingValue I' (τ.map φ) (τ'.map φ) (fun k => φ ∘ g k) (fun k => φ ∘ g' k) θ θ' : ℂ) *
        (2 * π * Complex.I) =
      (crossingValue I τ τ' g g' θ θ' : ℂ) * (2 * π * Complex.I) +
        (chainIncrement (shiftRatio φ I.sect)
            (Finsupp.mapDomain (φ ∘ ·) (position τ' g' θ' - position τ g θ)) +
          shiftedTurns φ I.sect g τ - shiftedTurns φ I.sect g' τ') / 4 := by
  classical
  set f := φ.toHomeomorph.toOpenPartialHomeomorph
  have hfo : IsOrientationPreservingOn f f.source := fun p _ => hdet p
  have hcar : IsCarriedData f I { I' with sect := moveSection φ I.sect } univ :=
    ⟨fun p _ => mem_univ p, htime, fun u hu p _ => ⟨mem_univ _, hpush u hu p⟩,
      fun p _ => hfield p, fun p _ => moveSection_apply φ I.sect p⟩
  have key : ∀ {P Q : Chain S}, IsPushable I.push I.time W P → IsPushable I.push I.time W Q →
      pairing I'.push I.time (Finsupp.mapDomain (fun γ => φ ∘ γ) P)
        (Finsupp.mapDomain (fun γ => φ ∘ γ) Q) = pairing I.push I.time P Q :=
    fun hP hQ => pairing_mapDomain isOpen_univ (φ.contMDiff.of_le (by simp)).contMDiffOn
      (fun p _ => hdet p) φ.injective.injOn hI.push hI.ne_zero hP hQ (fun _ _ => subset_univ _)
      fun u hu δ _ t => ⟨mem_univ _, hpush u hu (δ t)⟩
  have hterm : ∀ k, Index.turnTerm (fun k => φ ∘ g k) (fun k => φ ∘ g' k) I'.field
      (φ (g k (Circle.exp (θ k)))) = Index.turnTerm g g' I.field (g k (Circle.exp (θ k))) :=
    fun k => turnTerm_carried (f := f) (φ.contMDiff.of_le (by simp)).contMDiffOn hfo hcar
      hg.family hg'.family (subset_univ _) (subset_univ _) (mem_univ _)
  have hm' : mk (fun k => φ (g k (Circle.exp (θ k)))) = mk fun k => φ (g' k (Circle.exp (θ' k))) := by
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 hm
    exact (mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => congrArg φ (congrFun hσ k)⟩
  have e₁ := fieldTurns_mul (base := τ.base) (base' := τ'.base) hg.family hg'.family hI.field
    hI.sect hg.field_ne_zero hg.sect_ne_zero hg'.field_ne_zero hg'.sect_ne_zero hm
  have e₂ := fieldTurns_mul (base := τ.base) (base' := τ'.base) hG.family hG'.family hI'.field
    hI'.sect hG.field_ne_zero hG.sect_ne_zero hG'.field_ne_zero hG'.sect_ne_zero hm'
  rw [fieldLog_moved hdet hI hI' hsect hφ hfield hg hG hsm,
    fieldLog_moved hdet hI hI' hsect hφ hfield hg' hG' hsm',
    ← sum_eq_of_mk_eq (fun p => 4 * Complex.log (fieldTilt φ I.field I'.field p)) hm] at e₂
  have k₁ := key (hτ.isPushable_position hg.family.continuous hg.points hθ)
    (hτ'.isPushable_position hg'.family.continuous hg'.points hθ')
  have k₂ := key hτ.pushable (isPushable_arcs hg.family.continuous hg.points hτ.base_mem hθ)
  have k₃ := key hτ'.pushable (isPushable_arcs hg'.family.continuous hg'.points hτ'.base_mem hθ')
  simp only [crossingValue, interiorValue, tetherShift, position_map, htime, shiftedTurns]
  simp only [Tether.map, ← mapDomain_arcs, Function.comp_apply, hterm] at e₂ k₁ k₂ k₃ ⊢
  rw [k₁, k₂, k₃]
  simp only [position, Finsupp.mapDomain_sub, Finsupp.mapDomain_add, mapDomain_arcs, map_sub,
    map_add] at e₂ ⊢
  push_cast
  linear_combination (1 / 4 : ℂ) * e₂ - (1 / 4 : ℂ) * e₁

end FloerTheory.AbsoluteGrading

end
