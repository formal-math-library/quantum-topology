/-
The ball with the Hopf link in a cut along tori.
-/
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum
import Canon.Lemmas.FurtherProofs.WebHomology.HopfSphere

/-!
# The ball of the Hopf link

The three-sphere without a small ball is a ball with a Hopf link.

## Main result

* `FurtherProofs.TightWeb.IsHopfCut.exists_isHopfBall`: the chart of the ball.
-/

open Set Metric
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.TightWeb

open Lasagna.SphereSquare (complexCoords)
open WebHomology (exists_isHopfBall_sphere hopfFunctions)

/-- The coordinates of the sphere are not in the small ball. -/
private theorem mem_hopfCap {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {v : Space} {r : ℝ}
    (hr : 0 < r) (h : complexCoords p =
      r • ((hopfFunctions v).1, (-1 : ℝ) • conj (hopfFunctions v).2)) (hv : ‖v‖ ≤ 1) :
    p ∈ hopfCap := by
  have h0 : p.1 0 = r * (1 / 16 - ((v 0 + 1 / 8) ^ 2 + v 1 ^ 2 + v 2 ^ 2)) :=
    (congrArg (fun z : ℂ × ℂ => z.1.re) h).trans (by simp [hopfFunctions])
  have h1 : p.1 1 = r * v 2 :=
    (congrArg (fun z : ℂ × ℂ => z.1.im) h).trans (by simp [hopfFunctions])
  have h2 : p.1 2 = -(r * ((v 0 - 1 / 8) ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 1 / 16)) :=
    (congrArg (fun z : ℂ × ℂ => z.2.re) h).trans (by simp [hopfFunctions])
  have h3 : p.1 3 = r * v 1 :=
    (congrArg (fun z : ℂ × ℂ => z.2.im) h).trans (by simp [hopfFunctions])
  have h4 : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
    have h5 := EuclideanSpace.norm_sq_eq p.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at h5
    simpa using h5.symm
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := ⟨_, rfl⟩
  have h5 : ρ ≤ 1 := by
    have h6 := pow_le_one₀ (n := 2) (norm_nonneg v) hv
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h6
    simpa [hρ] using h6
  have h6 : p.1 0 + p.1 2 = -(r * (2 * ρ - 3 / 32)) := by
    rw [h0, h2, hρ]
    ring
  show -(7 / 5) < p.1 0 + p.1 2
  rw [h6, neg_lt_neg_iff]
  rcases le_or_gt (2 * ρ - 3 / 32) 0 with h7 | h7
  · exact (mul_nonpos_of_nonneg_of_nonpos hr.le h7).trans_lt (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  have h8 : r ^ 2 * ((2 * ρ - 3 / 32) ^ 2 / 2 + (v 0 ^ 2 / 8 + v 1 ^ 2 + v 2 ^ 2)) = 1 := by
    rw [← h4, h0, h1, h2, h3, hρ]
    ring
  have h9 : (2 * ρ - 3 / 32) ^ 2 < 98 * (v 0 ^ 2 / 8 + v 1 ^ 2 + v 2 ^ 2) := by
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have h10 := mul_lt_mul_of_pos_left h9 (pow_pos hr 2)
  rw [mul_pow]
  linarith

/-- **The ball with the Hopf link.**  The two functions on the ball are the complex coordinates of
the three-sphere up to a positive factor and a reflection. -/
theorem IsHopfCut.exists_isHopfBall {N ι μ : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {L : Set N}
    {oN : Manifold.Orientation (𝓡 3) N} {V : ι ⊕ Bool → Circle × ℂ → N}
    {m : ι ⊕ Bool → μ × Bool} {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}
    (hh : IsHopfCut L oN V m h) :
    ∃ φ : OpenPartialHomeomorph N Space, WebHomology.IsHopfBall oN L φ ∧
      φ.symm '' InstantonWeb.hopfLink 1 = h '' hopfLink ∧
      ∀ x ∈ φ.target, ∃ p ∈ hopfCap, φ.symm x = h p ∧ ∃ r : ℝ, 0 < r ∧
        (WebHomology.hopfFunctions x).1 = r * (sphereMap p).1 ∧
        (WebHomology.hopfFunctions x).2 = -(r * conj (sphereMap p).2) := by
  obtain ⟨φ, hφ, ht, hn, hl⟩ := exists_isHopfBall_sphere (s := -1) (by norm_num)
  have hc : IsOpen hopfCap := isOpen_lt continuous_const (by fun_prop)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨φ.symm 0⟩
  obtain ⟨e, he, -, hef, hes, hes'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn hc hh.injOn
    hh.isLocalDiffeomorphAt
  have h1 {v : Space} : v ∈ (e.symm.trans φ).target ↔ φ.symm v ∈ hopfCap := by
    simp [he, ht]
  have h2 (v : Space) : (e.symm.trans φ).symm v = h (φ.symm v) := by
    simp [hef]
  refine ⟨e.symm.trans φ, ⟨?_, ?_, fun {v} hv => ?_, fun v hv => h1.2 ?_, ?_⟩, ?_, fun v hv => ?_⟩
  · exact hφ.contMDiffOn.comp (hes'.mono fun x hx => hx.1) fun x hx => hx.2
  · exact hes.comp (hφ.contMDiffOn_symm.mono fun x hx => hx.1) fun x hx => hx.2
  · have h3 : φ.symm v ∈ e.source := he ▸ h1.1 hv
    exact (hef ▸ hh.preservesAt _ (h1.1 hv) : _).comp (hφ.preservesAt hv.1)
      ((hes.contMDiffAt (e.open_source.mem_nhds h3)).mdifferentiableAt (by simp))
      ((hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hv.1)).mdifferentiableAt (by simp))
  · obtain ⟨r, hr, h3⟩ := hn v
    exact mem_hopfCap hr h3 (mem_closedBall_zero_iff.1 hv)
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, hr, h3⟩ := hn v
    rw [h2]
    exact (hh.disjoint _ (mem_hopfCap hr h3 (mem_closedBall_zero_iff.1 hv))).1
  · rw [funext h2]
    refine (image_comp h φ.symm _).trans (congrArg (h '' ·) (hl.trans (ext fun x => ?_)))
    exact or_congr Complex.ext_iff Complex.ext_iff
  · obtain ⟨r, hr, h3⟩ := hn v
    have h4 : sphereMap (φ.symm v) =
      r • ((hopfFunctions v).1, (-1 : ℝ) • conj (hopfFunctions v).2) := h3
    refine ⟨φ.symm v, h1.1 hv, h2 v, r⁻¹, inv_pos.2 hr, ?_⟩
    rw [h4]
    constructor <;> simp [hr.ne']

end FurtherProofs.TightWeb
