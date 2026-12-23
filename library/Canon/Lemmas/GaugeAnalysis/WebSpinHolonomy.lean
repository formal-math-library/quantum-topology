/-
Transport in a lift lies over transport of rotations.
-/
import Canon.Lemmas.GaugeAnalysis.WebFrameHolonomy
import Canon.Lemmas.GaugeAnalysis.WebSpinFrames

/-!
# Transport in a lift over transport of rotations

Transport in a lift of a bifold bundle, from a frame over that of a transport of rotations, lies
over it at all times.  So holonomy in the lift lies over holonomy.

## Main results

* `GaugeAnalysis.hasDerivAt_spinPairing`: the infinitesimal step.
* `GaugeAnalysis.liftsRotation_transport`: the statement along a curve.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

/-- For `R' = -a R` and `g' = -(spinValue a) g` the vector `R v` read back through `g` is
constant. -/
theorem hasDerivAt_spinPairing {a : End3} (ha : star a = -a) {R : ℝ → End3} {g : ℝ → ℍ[ℝ]}
    {t : ℝ} (hR : HasDerivAt R (-a * R t) t) (hg : HasDerivAt g (-spinValue a * g t) t)
    (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r => star (g r) * imQuaternion (R r v) * g r) 0 t := by
  have hv : HasDerivAt (fun r => imQuaternion (R r v)) (-imQuaternion (a (R t v))) t := by
    have h := imQuaternionCLM.hasFDerivAt.comp_hasDerivAt t
      (hR.clm_apply (hasDerivAt_const t v))
    refine h.congr_deriv ?_
    change imQuaternion ((-a * R t) v + R t 0) = _
    rw [map_zero, add_zero, show (-a * R t) v = -(a (R t v)) from rfl]
    exact map_neg imQuaternionCLM _
  refine ((hg.star.mul hv).mul hg).congr_deriv ?_
  rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (spin_re a), neg_neg,
    ParallelFrame.spin_commutator ha]
  simp only [Pi.mul_apply]
  noncomm_ring

/-- A quaternion of unit norm over which `f v = star g * imQuaternion (R v) * g` is the identity
lies over `R`. -/
theorem liftsRotation_of_pairing {g : ℍ[ℝ]} {R : End3} (hg : star g * g = 1)
    (h : ∀ v, star g * imQuaternion (R v) * g = imQuaternion v) : LiftsRotation g R := by
  have hn : ‖g‖ = 1 := by
    have e := congrArg norm hg
    rw [norm_mul, norm_star, norm_one] at e
    nlinarith [norm_nonneg g]
  refine ⟨hn, fun v => ?_⟩
  have e := (ParallelFrame.unit_mul_star hn).1
  rw [← h v]
  calc imQuaternion (R v) = g * star g * imQuaternion (R v) * (g * star g) := by
        rw [e, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- A quaternion over a rotation carries the spin value to that of the conjugate. -/
theorem spinValue_conj {q : ℍ[ℝ]} {R : End3} (h : LiftsRotation q R) {a : End3}
    (ha : star a = -a) : spinValue (R * a * star R) = q * spinValue a * star q := by
  obtain ⟨hq, hq'⟩ := ParallelFrame.unit_mul_star h.1
  obtain ⟨hs, hRR⟩ := ParallelFrame.lifts_star h
  have hskew : star (R * a * star R) = -(R * a * star R) := by
    rw [star_mul, star_mul, star_star, ha]
    simp [mul_assoc]
  refine sub_eq_zero.1 (eq_zero_of_commute ?_ fun v => ?_)
  · have hr : star (q * spinValue a * star q) = -(q * spinValue a * star q) := by
      rw [star_mul, star_mul, star_star, Quaternion.star_eq_neg.2 (spin_re a)]
      simp [mul_assoc]
    simp [spin_re, Quaternion.star_eq_neg.1 hr]
  · have e := ParallelFrame.spin_commutator hskew v
    rw [show (R * a * star R) v = R (a (star R v)) from rfl, h.2,
      ParallelFrame.spin_commutator ha, hs.2, star_star] at e
    rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, ← e]
    simp only [mul_sub, sub_mul, mul_assoc, hq, mul_one]
    simp only [← mul_assoc, hq, one_mul]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S R : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- **Transport in a lift lies over transport of rotations.** -/
theorem liftsRotation_transport (L : SpinLift P R) {B : FrameOneForm A} (hB : P.IsConnection B)
    {c : ℝ → M} {a b : ℝ} (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hcov : ∀ t ∈ Icc a b, c t ∈ R)
    {u : ℝ → A.Index → Coord n → End3} {g : ℝ → L.pieces → Coord n → ℍ[ℝ]}
    (hu : (rotationFrames P).IsTransport (formPotential B) c a b u)
    (hg : (spinFrames L).IsTransport (spinPotential L B) c a b g) {p : L.pieces} {x : Coord n}
    (hx : x ∈ p.1.2) (hcx : A.chart p.1.1 x = c a) (hu1 : u a p.1.1 x = 1) (hg1 : g a p x = 1)
    {t : ℝ} (ht : t ∈ Icc a b) {q : L.pieces} {y : Coord n} (hy : y ∈ q.1.2)
    (hcy : A.chart q.1.1 y = c t) : LiftsRotation (g t q y) (u t q.1.1 y) := by
  classical
  have hreg : ∀ (q : L.pieces) y, y ∈ q.1.2 → A.IsRegularPoint q.1.1 y := fun q y hy =>
    ((L.isOpen_piece q.1 q.2).2 y hy).1
  have hcov' : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ (spinFrames L).dom i, (spinFrames L).chart i x = c t :=
    fun t ht => by
      obtain ⟨q, hq, y, hy, hqy⟩ := L.exists_piece _ (hcov t ht)
      exact ⟨⟨q, hq⟩, y, hy, hqy⟩
  have hab : a ≤ b := ht.1.trans ht.2
  have hα := isPotential_spinPotential L hB
  refine liftsRotation_of_pairing ?_ fun v => ?_
  · rw [hg.star_mul_eq hg hα hc hcov' ht ⟨le_rfl, hab⟩ (i₂ := p) hy hx hcy hcx, hg1, star_one,
      one_mul]
  set f : ℝ → ℍ[ℝ] := fun s =>
    if h : ∃ (q : L.pieces), ∃ y ∈ q.1.2, A.chart q.1.1 y = c s then
      star (g s h.choose h.choose_spec.choose) *
        imQuaternion (u s h.choose.1.1 h.choose_spec.choose v) *
          g s h.choose h.choose_spec.choose else 0
  have hf : ∀ s ∈ Icc a b, ∀ (q : L.pieces) y, y ∈ q.1.2 → A.chart q.1.1 y = c s →
      f s = star (g s q y) * imQuaternion (u s q.1.1 y v) * g s q y := fun s hs q y hy hqy => by
    have h : ∃ (q : L.pieces), ∃ y ∈ q.1.2, A.chart q.1.1 y = c s := ⟨q, y, hy, hqy⟩
    obtain ⟨hy', hjy'⟩ := h.choose_spec.choose_spec
    simp only [f, dif_pos h]
    generalize h.choose_spec.choose = z at hy' hjy'
    generalize h.choose = o at hy' hjy'
    rw [hg.1 s hs q o y hy z hy' hqy hjy',
      hu.1 s hs q.1.1 o.1.1 y (hreg q y hy) z (hreg o z hy') hqy hjy']
    obtain ⟨hn, hTv⟩ := L.liftsRotation q.1 q.2 o.1 o.2 y hy z hy' (hqy.trans hjy'.symm)
    obtain ⟨hl, hl'⟩ := ParallelFrame.unit_mul_star hn
    change star (L.lift q.1 o.1 y z * g s q y) *
        imQuaternion (P.transition q.1.1 o.1.1 y z (u s q.1.1 y v)) *
          (L.lift q.1 o.1 y z * g s q y) = _
    rw [hTv, star_mul]
    calc star (g s q y) * star (L.lift q.1 o.1 y z) *
          (L.lift q.1 o.1 y z * imQuaternion (u s q.1.1 y v) * star (L.lift q.1 o.1 y z)) *
            (L.lift q.1 o.1 y z * g s q y)
        = star (g s q y) * (star (L.lift q.1 o.1 y z) * L.lift q.1 o.1 y z) *
          imQuaternion (u s q.1.1 y v) *
            (star (L.lift q.1 o.1 y z) * L.lift q.1 o.1 y z) * g s q y := by
          simp only [mul_assoc]
      _ = _ := by rw [hl', mul_one, mul_one]
  rw [← hf t ht q y hy hcy]
  have hfa : f a = imQuaternion v := by
    rw [hf a ⟨le_rfl, hab⟩ p x hx hcx, hu1, hg1, star_one, one_mul, mul_one]
    rfl
  rw [← hfa]
  refine FrameSystem.eq_of_hasDerivAt_zero_on_lifts (F := spinFrames L) hc hcov'
    (fun o δ a' b' ha hb hδ hl => ?_) ht ⟨le_rfl, hab⟩
  obtain ⟨cg, dg⟩ := hg.2 a' b' o δ ha hb hδ hl
  obtain ⟨cu, du⟩ := hu.2 a' b' o.1.1 δ ha hb hδ fun r hr =>
    ⟨hreg o _ (hl r hr).1, (hl r hr).2⟩
  have he : EqOn f (fun r => star (g r o (δ r)) * imQuaternion (u r o.1.1 (δ r) v) * g r o (δ r))
      (Icc a' b') := fun r hr =>
    hf r (Icc_subset_Icc ha hb hr) o _ (hl r hr).1 (hl r hr).2
  refine ⟨((cg.star.mul (imQuaternionCLM.continuous.comp_continuousOn
    (cu.clm_apply continuousOn_const))).mul cg).congr he, fun r hr => ?_⟩
  exact (hasDerivAt_spinPairing ((isPotential_formPotential hB).2.1 _ _
    (hreg o _ (hl r (Ioo_subset_Icc_self hr)).1) _) (du r hr) (dg r hr) v).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hr.1 hr.2) he)

end GaugeAnalysis

end
