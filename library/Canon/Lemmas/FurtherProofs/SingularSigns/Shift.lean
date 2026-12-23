/-
Sections over the cylinder of the three-sphere are moved in time.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Adjoints
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderSpaces

/-!
# Sections which are moved in time

The weighted spaces of sections over the cylinder `ℝ × V` do not change when the sections are moved
in time, and neither do the linear forms that integrate against smooth sections with compact
support.

## Main results

* `SingularInstanton.coeFn_mapClass_shift`: the moved sections.
* `SingularInstanton.mapClass_shift_mem`: the weighted spaces.
* `SingularInstanton.comp_mapClass_shift_mem`: the linear forms.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]} {G : Gram} {ε : ℝ}

/-- The measure of the cylinder is invariant in time. -/
theorem measurePreserving_cylinderMeasure (c : ℝ) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1 - c, p.2)) cylinderMeasure
      cylinderMeasure :=
  (measurePreserving_sub_right volume c).prod (.id _)

/-- Points of the cylinder are moved in time by a measurable embedding. -/
private theorem measurableEmbedding_move (c : ℝ) :
    MeasurableEmbedding fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1 - c, p.2) :=
  (measurableEmbedding_subRight c).prodMap .id

/-- **The moved sections.** -/
theorem coeFn_mapClass_shift (c : ℝ) (u : SectionClass) :
    mapClass (shift c) u =ᵐ[cylinderMeasure] fun p => u (p.1 - c, p.2) := by
  have h1 : valueAt (shift c (ofClass u)) = fun p => u (p.1 - c, p.2) :=
    funext fun p => valueAt_ofClass u (p.1 - c, p.2)
  have h2 := coeFn_toClass (u := shift c (ofClass u))
    (h1 ▸ u.aestronglyMeasurable.comp_measurePreserving (measurePreserving_cylinderMeasure c))
  rwa [h1] at h2

/-- **The weighted spaces** do not change. -/
theorem mapClass_shift_mem (c : ℝ) {u : SectionClass} (hu : u ∈ (cylinderData V G).values ε) :
    mapClass (shift c) u ∈ (cylinderData V G).values ε := by
  have hc := measurePreserving_cylinderMeasure c
  have h1 := coeFn_mapClass_shift c u
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, hc.quasiMeasurePreserving.ae hu.1] with p h2 h3
    rw [h2]
    exact h3
  · let g (s : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ENNReal :=
      ENNReal.ofReal (Real.exp (2 * ε * s) * (Real.exp (2 * ε * p.1) *
        √(G (toQuaternion p.2)).det * pairNorm G (ofClass u p.1) (toQuaternion p.2) ^ 2))
    have h2 : (cylinderData V G).normSq (cylinderData V G).valueNorm ε (mapClass (shift c) u) =
        ∫⁻ p, g c (p.1 - c, p.2) ∂cylinderMeasure := by
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with p hp
      have h3 : pairNorm G (ofClass (mapClass (shift c) u) p.1) (toQuaternion p.2) =
          pairNorm G (ofClass u (p.1 - c)) (toQuaternion p.2) := by
        rw [pairNorm_eq, pairNorm_eq]
        refine congrArg (fun v => √(valueForm G (toQuaternion p.2) v)) ?_
        exact (valueAt_ofClass _ p).trans (hp.trans (valueAt_ofClass u (p.1 - c, p.2)).symm)
      refine congrArg ENNReal.ofReal ?_
      change Real.exp (2 * ε * p.1) * √(G (toQuaternion p.2)).det *
        pairNorm G (ofClass (mapClass (shift c) u) p.1) (toQuaternion p.2) ^ 2 = _
      rw [h3, ← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [h2, hc.lintegral_comp_emb (measurableEmbedding_move c) (g c)]
    simp only [g, ENNReal.ofReal_mul (Real.exp_pos (2 * ε * c)).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2

/-- Smooth sections with compact support are moved in time. -/
theorem shift_mem_testSections (c : ℝ) {φ : PairPath} (hφ : φ ∈ (cylinderData V G).testSections) :
    shift c φ ∈ (cylinderData V G).testSections := by
  obtain ⟨h1, h2, h3, K, hK, hKV, h0⟩ := hφ
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2) := by fun_prop
  refine ⟨h1.comp hc.contDiffOn fun _ hp => hp, fun a => (h2 a).comp hc.contDiffOn fun _ hp => hp,
    fun t => h3 (t - c), (fun p => (p.1 + c, p.2)) '' K, hK.image (by fun_prop), ?_,
    fun t x hx => h0 _ x fun h4 => hx ⟨_, h4, by simp⟩⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hKV p hp

/-- **The linear forms** do not change. -/
theorem comp_mapClass_shift_mem (c : ℝ) {q : SectionClass → ℝ} (hq : q ∈ (cylinderData V G).forms) :
    (fun u => q (mapClass (shift c) u)) ∈ (cylinderData V G).forms := by
  obtain ⟨_, ⟨η, hη, rfl⟩, rfl⟩ := hq
  refine ⟨_, ⟨shift (-c) η, shift_mem_testSections (-c) hη, rfl⟩, funext fun u => ?_⟩
  refine (integral_congr_ae ?_).trans
    ((measurePreserving_cylinderMeasure c).integral_comp (measurableEmbedding_move c) _)
  filter_upwards [coeFn_mapClass_shift c u] with p hp
  have h1 : valueAt (ofClass (mapClass (shift c) u)) p = valueAt (ofClass u) (p.1 - c, p.2) :=
    (valueAt_ofClass _ p).trans (hp.trans (valueAt_ofClass u _).symm)
  have h2 : valueAt (shift (-c) η) (p.1 - c, p.2) = valueAt η p :=
    congrArg (fun t => valueAt η (t, p.2)) (by ring : p.1 - c - -c = p.1)
  rw [h1, h2]

end SingularInstanton
