/-
Exchanging two ends in each of two regions of the plane.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Exchanging pairs of germs in two regions of the plane

In each of two disjoint connected regions of the plane two germs of diffeomorphisms, read in polar
coordinates, are exchanged by one diffeomorphism of the plane which is the identity outside a
compact subset of the regions.  If the germs of one pair have orientations opposite to those of
the other, the angle is changed by one sign in both.

## Main results

* `FloerTheory.AbsoluteGrading.exists_planeExchange`.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

open FloerAnalysis.MOV (exists_supportedFamily_translationGerms)

/-- Polar coordinates after the identity or the conjugation. -/
private theorem orient_polar (h : ℝ) (u x : ℝ) :
    (if 0 < h then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap)
        (u * Complex.exp ((2 * π * x : ℝ) * Complex.I)) =
      u * Complex.exp ((2 * π * (((if 0 < h then 1 else -1 : ℤˣ) : ℤ) * x) : ℝ) * Complex.I) := by
  split_ifs
  · simp
  · show conj _ = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 1
    push_cast
    ring_nf

/-- **Two pairs of germs exchanged.**  In two disjoint connected regions pairs of germs with
opposite orientations are exchanged by one diffeomorphism, with one sign of the angle. -/
theorem exists_planeExchange {O : Bool → Set ℂ} (hO : ∀ s, IsOpen (O s))
    (hOc : ∀ s, IsPreconnected (O s)) (hOd : Disjoint (O true) (O false))
    {ψ : Bool → Bool → ℂ → ℂ} (hψ : ∀ t s, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (ψ t s) v)
    (hdet : ∀ t s, (fderiv ℝ (ψ t s) 0).det ≠ 0)
    (hopp : ∀ t, (fderiv ℝ (ψ t true) 0).det * (fderiv ℝ (ψ t false) 0).det < 0)
    (hinj : ∀ s, Injective fun t => ψ t s 0) (hmem : ∀ t s, ψ t s 0 ∈ O s) :
    ∃ (R R' : ℂ → ℂ) (η : ℤˣ) (C : Set ℂ), ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ R' ∧
      LeftInverse R' R ∧ RightInverse R' R ∧
      IsCompact C ∧ C ⊆ O true ∪ O false ∧ (∀ z ∉ C, R z = z ∧ R' z = z) ∧
      (∀ s z, R z ∈ O s ↔ z ∈ O s) ∧
      ∀ t s, ∀ᶠ u : ℝ in 𝓝 0, ∀ x : ℝ,
        R (ψ t s (u * Complex.exp ((2 * π * x : ℝ) * Complex.I))) =
          ψ (!t) s (u * Complex.exp ((2 * π * ((η : ℤ) * x) : ℝ) * Complex.I)) := by
  set σ : Bool → Bool → ℤˣ := fun t s => if 0 < (fderiv ℝ (ψ t s) 0).det then 1 else -1 with hσ
  set L : Bool → Bool → ℂ →L[ℝ] ℂ := fun t s => if 0 < (fderiv ℝ (ψ t s) 0).det then
    ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap with hL
  have hpol : ∀ (t s : Bool) (u x : ℝ), L t s (u * Complex.exp ((2 * π * x : ℝ) * Complex.I)) =
      u * Complex.exp ((2 * π * ((σ t s : ℤ) * x) : ℝ) * Complex.I) := fun t s u x =>
    orient_polar _ u x
  set φ : Bool → Bool → ℂ → ℂ := fun t s v => ψ t s (L t s v) with hφ
  have hL0 : ∀ t s, Tendsto (L t s) (𝓝 0) (𝓝 0) := fun t s => by
    simpa using (L t s).continuous.tendsto 0
  have hφs : ∀ t s, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (φ t s) v := fun t s =>
    ((hL0 t s).eventually (hψ t s)).mono fun v hv => hv.comp v (L t s).contDiff.contDiffAt
  have hφd : ∀ t s, 0 < (fderiv ℝ (φ t s) 0).det := fun t s => by
    have h : fderiv ℝ (φ t s) 0 = (fderiv ℝ (ψ t s) 0).comp (L t s) := by
      have hd : DifferentiableAt ℝ (ψ t s) (L t s 0) := by
        rw [map_zero]; exact (hψ t s).self_of_nhds.differentiableAt (by simp)
      rw [show φ t s = ψ t s ∘ L t s from rfl, fderiv_comp 0 hd (L t s).differentiableAt,
        ContinuousLinearMap.fderiv, map_zero]
    rw [h, show ((fderiv ℝ (ψ t s) 0).comp (L t s)).det =
      (fderiv ℝ (ψ t s) 0).det * (L t s).det from LinearMap.det_comp _ _]
    simp only [hL]
    split_ifs with hp
    · rwa [show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one]
    · rw [show (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).det = -1 from
        Complex.det_conjAe, mul_neg_one, Left.neg_pos_iff]
      exact lt_of_le_of_ne (not_lt.1 hp) (hdet t s)
  have hφ0 : ∀ t s, φ t s 0 = ψ t s 0 := fun t s => by simp [hφ]
  -- the exchange in one region
  have hone : ∀ s, ∃ Θ, Manifold.IsSupportedFamily (O s) Θ ∧
      ∀ t, ∀ᶠ v in 𝓝 0, Θ 1 (φ t s v) = φ (!t) s v := fun s => by
    obtain ⟨T, hT, hTe⟩ := exists_supportedFamily_translationGerms (hO s) (hOc s)
      (ψ := fun t => φ t s) (a := fun t => ψ t s 0) (fun t => hφs t s) (fun t => hφd t s)
      (by simpa [hφ0] using hinj s) (hinj s) (fun t => by simpa [hφ0] using hmem t s)
      (fun t => hmem t s)
    obtain ⟨T', hT', hTe'⟩ := exists_supportedFamily_translationGerms (hO s) (hOc s)
      (ψ := fun t => φ (!t) s) (a := fun t => ψ t s 0) (fun t => hφs _ s) (fun t => hφd _ s)
      (by simpa [hφ0, Function.comp_def] using (hinj s).comp Bool.involutive_not.injective) (hinj s)
      (fun t => by simpa [hφ0] using hmem _ s) (fun t => hmem t s)
    obtain ⟨T'', hT'', hinv⟩ := hT'.exists_inverse
    refine ⟨_, hT''.comp hT, fun t => ?_⟩
    filter_upwards [hTe t, hTe' t] with v hv hv'
    rw [hv, ← hv', (hinv 1 _).1]
  choose Θ hΘ hΘe using hone
  have hall : Manifold.IsSupportedFamily (O true ∪ O false)
      fun t z => Θ true t (Θ false t z) :=
    ((hΘ true).mono subset_union_left).comp ((hΘ false).mono subset_union_right)
  set R : ℂ → ℂ := fun z => Θ true 1 (Θ false 1 z) with hR
  have hside : ∀ t s, ∀ᶠ v in 𝓝 0, R (φ t s v) = φ (!t) s v := fun t s => by
    have hin : ∀ᶠ v in 𝓝 0, φ t s v ∈ O s ∧ φ (!t) s v ∈ O s :=
      ((hφs t s).self_of_nhds.continuousAt.eventually_mem
          ((hO s).mem_nhds (by simpa [hφ0] using hmem t s))).and
        ((hφs (!t) s).self_of_nhds.continuousAt.eventually_mem
          ((hO s).mem_nhds (by simpa [hφ0] using hmem (!t) s)))
    filter_upwards [hΘe s t, hin] with v hv hv'
    cases s
    · rw [hR]; simp only
      rw [hv, (hΘ true).eq_of_notMem 1 (disjoint_right.1 hOd hv'.2)]
    · rw [hR]; simp only
      rw [(hΘ false).eq_of_notMem 1 (disjoint_left.1 hOd hv'.1), hv]
  obtain ⟨Θ', hΘ', hinv⟩ := hall.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hall
  have hfix : ∀ z ∉ C, Θ' 1 z = z := fun z hz => by
    conv_lhs => rw [← hid 1 z hz]
    exact (hinv 1 z).1
  have hσf : ∀ t, σ t false = -σ t true := fun t => by
    simp only [hσ]
    rcases mul_neg_iff.1 (hopp t) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg h2.not_gt]
    · rw [if_neg h1.not_gt, if_pos h2, neg_neg]
  have hkeep : ∀ s z, R z ∈ O s ↔ z ∈ O s := by
    have hoff : ∀ s z, Θ (!s) 1 z ∈ O s ↔ z ∈ O s := fun s z => by
      have hd : ∀ w, w ∈ O s → w ∉ O (!s) := fun w hw hw' => by
        cases s
        exacts [disjoint_left.1 hOd hw' hw, disjoint_left.1 hOd hw hw']
      refine ⟨fun h => ?_, fun h => by rwa [(hΘ (!s)).eq_of_notMem 1 (hd z h)]⟩
      by_contra hz
      by_cases hz' : z ∈ O (!s)
      · exact hd _ h (((hΘ (!s)).mem_iff 1 z).2 hz')
      · exact hz (by rwa [(hΘ (!s)).eq_of_notMem 1 hz'] at h)
    intro s z
    cases s
    · exact (hoff false _).trans ((hΘ false).mem_iff 1 z)
    · exact ((hΘ true).mem_iff 1 _).trans (hoff true z)
  refine ⟨R, Θ' 1, σ true true * σ false true, C, hall.contDiff 1, hΘ'.contDiff 1,
    fun z => (hinv 1 z).1, fun z => (hinv 1 z).2, hC, hCO, fun z hz => ⟨hid 1 z hz, hfix z hz⟩, hkeep,
    fun t s => ?_⟩
  have hη : σ (!t) s * σ t s = σ true true * σ false true := by
    cases t <;> cases s <;> simp [hσf, mul_comm]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hside t s)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu x
  have hsq : ((σ t s : ℤ) : ℝ) * ((σ t s : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hv := hball (y := (u : ℂ) * Complex.exp
    ((2 * π * ((σ t s : ℤ) * x) : ℝ) * Complex.I)) (by
      rw [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      simpa using hu)
  simp only [hφ, hpol] at hv
  rw [← mul_assoc ((σ t s : ℤ) : ℝ), hsq, one_mul] at hv
  rw [hv, ← hη, Units.val_mul, Int.cast_mul, mul_assoc ((σ (!t) s : ℤ) : ℝ)]

end FloerTheory.AbsoluteGrading
