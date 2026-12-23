/-
The chart at the puncture of the capped surface and the crossing of the two loops there.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.RayCross
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Capped
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.TurnStep
import Canon.Lemmas.Surface.CrossOnce

/-!
# The chart at the puncture of the capped surface

A small disc of the chart at the puncture goes into the capped surface.  In it the arcs of every
system with the same circles are their rays.  Over a circle of genus one the pairs of rays
interleave, so the loops of the two arcs cross once.

## Main definitions

* `FloerTheory.BorderedUniqueness.Baer.capChart`: the chart.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.isBallChart_capChart`.
* `FloerTheory.BorderedUniqueness.Baer.capChart_mem_arc`.
* `FloerTheory.BorderedUniqueness.Baer.crossOnce_capped_arcs`: the loops cross once.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves Sutured.Slides

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} (A : AlphaSystem H)
  (C : Capping A.2.alpha)

/-- The disc of radius `c` of the chart at the puncture, in the capped surface. -/
def capChart (c : ℝ) (z : ℂ) : C.Surface :=
  C.incl (H.endChart.symm ((c : ℂ) * z))

variable {A C} {c : ℝ}

/-- The disc lies in the chart. -/
theorem mem_scaled_ball {r : ℝ} (hc : 0 < c) (hcr : c ≤ r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (c : ℂ) * z ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  nlinarith [norm_nonneg z]

/-- The disc misses the circles. -/
theorem endChart_symm_notMem_circles (hc : 0 < c) (hcr : c ≤ (A.1 : ℝ)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : H.endChart.symm ((c : ℂ) * z) ∉ ⋃ i, range (A.2.alpha i) := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (A.2.circle_spec.1 i).2 hi ⟨_, mem_scaled_ball hc hcr hz, rfl⟩

/-- **The chart of the capped surface at the puncture.** -/
theorem isBallChart_capChart (hc : 0 < c) (hcr : c ≤ (A.1 : ℝ)) :
    IsBallChart (capChart A C c) 1 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hsub : ∀ z ∈ ball (0 : ℂ) 1, c • (z + 0) ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [add_zero, Complex.real_smul]
    exact mem_scaled_ball hc (hcr.trans A.1.2.2) hz
  obtain ⟨h1, h2, h3⟩ := (isBallChart_endChart (H := H)).affine hc.ne' hsub
  have he : (fun z => H.endChart.symm (c • (z + 0))) = fun z : ℂ => H.endChart.symm ((c : ℂ) * z) :=
    funext fun z => by rw [add_zero, Complex.real_smul]
  rw [he] at h1 h2 h3
  have hoff := fun z hz => endChart_symm_notMem_circles (A := A) (z := z) hc hcr hz
  have hi : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.incl
      (H.endChart.symm ((c : ℂ) * z)) := fun z hz =>
    C.contMDiffOn_incl.contMDiffAt (C.isClosed_circles.isOpen_compl.mem_nhds (hoff z hz))
  refine ⟨C.contMDiffOn_incl.comp h1 hoff, fun z hz w hw e =>
    h2 hz hw (C.injOn_incl (hoff z hz) (hoff w hw) e), fun z hz => ?_⟩
  rw [show capChart A C c = C.incl ∘ fun z => H.endChart.symm ((c : ℂ) * z) from rfl,
    mfderiv_comp (g := C.incl) z ((hi z hz).mdifferentiableAt (by simp))
      ((h1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
  exact (C.injective_mfderiv_incl _ (hoff z hz)).comp (h3 z hz)

/-- The puncture is the centre of the chart. -/
theorem capChart_zero : capChart A C c 0 = C.incl H.puncture := by
  rw [capChart, mul_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

/-- In the chart the arcs of a system with the same circles are their rays. -/
theorem capChart_mem_arc (A' : AlphaSystem H)
    (hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i)) (hc : 0 < c)
    (hcr : c ≤ (A.1 : ℝ)) (hcr' : c ≤ (A'.1 : ℝ)) (i : Fin (2 * k)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    capChart A C c z ∈ C.incl '' range (A'.2.arc i) ↔
      z = 0 ∨ ∃ q, Z.matching q = i ∧ z ∈ ray (H.angle q) := by
  have h1 : capChart A C c z ∈ C.incl '' range (A'.2.arc i) ↔
      H.endChart.symm ((c : ℂ) * z) ∈ range ((A'.2.shrink hc hcr').arc i) := by
    refine ⟨fun ⟨x, ⟨s, hs⟩, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    have hx : x ∉ ⋃ i, range (A.2.alpha i) := hU ▸ hs ▸ A'.arc_notMem_circles i s
    rw [← C.injOn_incl hx (endChart_symm_notMem_circles hc hcr hz) e]
    exact ⟨s, hs⟩
  rw [h1]
  exact (A'.2.shrink hc hcr').arc_rays i z hz

/-- A positive multiple of a point is on a ray with it. -/
theorem mul_mem_ray_iff {t : ℝ} (ht : 0 < t) (z : ℂ) (θ : ℝ) :
    (t : ℂ) * z ∈ ray θ ↔ z ∈ ray θ :=
  (ray_iff_scaled ht z θ).symm

/-- Over a circle of genus one partners are opposite. -/
theorem partner_eq {Z : PointedMatchedCircle 1} (q : Fin 4) :
    Z.partner q = q + 2 := by
  have hadj : ∀ p : Fin 4, Z.partner (finRotate 4 p) ≠ p := fun p hp => by
    obtain ⟨j, hj⟩ := Z.connected p (p + 2)
    have hfix : ∀ n, (surgeryNext Z.matching)^[n] p = p := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; exact hp
    rw [hfix j] at hj
    exact (show ∀ p : Fin 4, p ≠ p + 2 by decide) p hj
  have h1 := hadj q
  have h2 : Z.partner q ≠ finRotate 4 q := fun e => hadj q (by rw [← e]; exact Z.partner_partner q)
  have h3 := Z.partner_ne q
  have h4 : Z.partner q ≠ (finRotate 4).symm q := fun e =>
    hadj ((finRotate 4).symm q) (by rw [Equiv.apply_symm_apply, e])
  have hall : ∀ q r : Fin 4, r ≠ q → r ≠ finRotate 4 q → r ≠ (finRotate 4).symm q → r = q + 2 := by
    decide
  exact hall q _ h3 h2 h4

/-- A point of an arc in genus one: the two pairs are `{0, 2}` and `{1, 3}`. -/
theorem matching_iff {Z : PointedMatchedCircle 1} (q p : Fin 4) :
    Z.matching p = Z.matching q ↔ p = q ∨ p = q + 2 := by
  rw [← partner_eq (Z := Z) q]
  exact ⟨Z.eq_or_eq_partner, by rintro (rfl | rfl); exacts [rfl, Z.matching_partner q]⟩

/-- **The loops of the two arcs cross once.** -/
theorem crossOnce_capped_arcs {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}
    {A : AlphaSystem H} {C : Capping A.2.alpha} (A' : AlphaSystem H)
    (hU : ⋃ i, range (A'.2.alpha i) = ⋃ i, range (A.2.alpha i)) :
    Surface.CrossOnce (C.incl '' range (A'.2.arc (Z.matching 1)))
      (C.incl '' range (A'.2.arc (Z.matching 0))) := by
  set c := min (A.1 : ℝ) (A'.1 : ℝ)
  have hc : 0 < c := lt_min A.1.2.1 A'.1.2.1
  have hcr : c ≤ (A.1 : ℝ) := min_le_left _ _
  have hcr' : c ≤ (A'.1 : ℝ) := min_le_right _ _
  have hχ := isBallChart_capChart (C := C) hc hcr
  have hne : Z.matching 1 ≠ Z.matching 0 := by
    rw [Ne, matching_iff]; decide
  obtain ⟨G, hG0, hG1, hG2⟩ := exists_axes (θ := H.angle) H.angle_spec.1
    (by linarith [(H.angle_spec.2 0).2, (H.angle_spec.2 3).1])
  set S : ℂ → ℂ := ⇑(OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ)
  have hS : Topology.IsOpenEmbedding S := OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hSmem : ∀ u, S u ∈ ball (0 : ℂ) 1 := fun u =>
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ u)
  have hSray : ∀ u θ, S u ∈ ray θ ↔ u ∈ ray θ := fun u θ => by
    have : S u = (((√(1 + ‖u‖ ^ 2))⁻¹ : ℝ) : ℂ) * u := by
      simp [S, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul]
    rw [this, mul_mem_ray_iff (by positivity)]
  have hray0 : ∀ θ, (0 : ℂ) ∈ ray θ := fun θ => by simp [ray]
  let φ : ℝ × ℝ → C.Surface := fun p => capChart A C c (S (G (Complex.equivRealProdCLM.symm p)))
  have hφ : Topology.IsOpenEmbedding φ := by
    have h1 : Topology.IsOpenEmbedding fun p : ℝ × ℝ => S (G (Complex.equivRealProdCLM.symm p)) :=
      hS.comp (G.isOpenEmbedding.comp
        Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding)
    refine .of_continuous_injective_isOpenMap
      (hχ.1.continuousOn.comp_continuous h1.continuous fun p => hSmem _)
      (fun p p' e => h1.injective (hχ.2.1 (hSmem _) (hSmem _) e)) fun W hW => ?_
    rw [show φ '' W = capChart A C c '' ((fun p => S (G (Complex.equivRealProdCLM.symm p))) '' W) by
      rw [image_image]]
    exact hχ.isOpen_image (h1.isOpenMap W hW) (image_subset_iff.2 fun p _ => hSmem _)
  have hpre : ∀ (q : Fin 4) p, φ p ∈ C.incl '' range (A'.2.arc (Z.matching q)) ↔
      G (Complex.equivRealProdCLM.symm p) ∈ ray (H.angle q) ∪ ray (H.angle (q + 2)) := fun q p => by
    show capChart A C c (S (G (Complex.equivRealProdCLM.symm p))) ∈ _ ↔ _
    rw [capChart_mem_arc A' hU hc hcr hcr' _ (hSmem _)]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact Or.inl ((hSray _ _).1 (h ▸ hray0 _))
      · rcases (matching_iff q r).1 hr with rfl | rfl
        exacts [Or.inl ((hSray _ _).1 h), Or.inr ((hSray _ _).1 h)]
    · rintro (h | h)
      exacts [Or.inr ⟨q, rfl, (hSray _ _).2 h⟩,
        Or.inr ⟨q + 2, (matching_iff q _).2 (Or.inr rfl), (hSray _ _).2 h⟩]
  have hoff : ∀ i, range (A'.2.arc i) ⊆ (⋃ i, range (A.2.alpha i))ᶜ := fun i => by
    rintro _ ⟨s, rfl⟩
    rw [← hU]
    exact A'.arc_notMem_circles i s
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · have hφ0 : φ (0, 0) = C.incl H.puncture := by
      have hS0 : S 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
      show capChart A C c (S (G (Complex.equivRealProdCLM.symm 0))) = _
      rw [map_zero, hG0, hS0, capChart_zero]
    rw [hφ0, ← C.injOn_incl.image_inter (hoff _) (hoff _), A'.2.arc_spec.2 _ _ hne,
      image_singleton]
  · ext p
    rw [mem_preimage, hpre 1 p]
    exact hG1 _
  · ext p
    rw [mem_preimage, hpre 0 p]
    exact hG2 _

end FloerTheory.BorderedUniqueness.Baer

end
