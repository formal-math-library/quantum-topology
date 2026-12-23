import Canon.Lemmas.Links2.HolomorphicPolygon.Deformations
import Canon.Lemmas.Links2.HolomorphicPolygon.FieldCoordinates
import Canon.Lemmas.Links2.HolomorphicPolygon.PuncturedDecay

/-!
# The coordinates of infinitesimal deformations

An infinitesimal deformation of a triangle has, in a frame on the strip without the origin,
coordinates that are smooth, real on the edges and decay exponentially with their first derivatives
at the three ends.

## Main definitions

* `Published2.Links.HolomorphicPolygon.fieldCoordinates r ξ`: the coordinates of a vector field.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_hasPuncturedDecay`: their decay.
-/

open scoped Manifold ContDiff Topology Real

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle cornerPoint)
open FarFloer.Signs
open FloerTheory.RectangleSigns (isFramedOn_endRegion)

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

/-- The edges of the strip are mapped to the open sides of the triangle. -/
theorem exists_angle_edge (t : ℝ) :
    (∃ θ ∈ Ioo (-(π / 2)) (π / 2), stripPoint (1, t) = Complex.exp (θ * Complex.I)) ∧
      (t < 0 → ∃ θ ∈ Ioo (-π) (-(π / 2)), stripPoint (0, t) = Complex.exp (θ * Complex.I)) ∧
      (0 < t → ∃ θ ∈ Ioo (-(3 * π / 2)) (-π), stripPoint (0, t) = Complex.exp (θ * Complex.I)) := by
  have hre : ∀ s : ℝ, (equivRealProdCLM.symm (s, t)).re = s ∧
      (equivRealProdCLM.symm (s, t)).im = t := fun s => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have harg : ∀ z : ℂ, ‖z‖ = 1 → z = Complex.exp (Complex.arg z * Complex.I) := fun z hz => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, Complex.ofReal_one, one_mul]
  have h0 : (equivRealProdCLM.symm ((0 : ℝ), t)).re ∈ Icc (0 : ℝ) 1 := by
    rw [(hre 0).1]
    exact ⟨le_rfl, zero_le_one⟩
  have h0r := re_stripMap_neg_of_re_eq_zero (hre 0).1
  have h0n : ‖stripPoint (0, t)‖ = 1 := by
    rw [stripPoint_eq]
    exact norm_stripMap_of_re_eq_zero (hre 0).1
  refine ⟨⟨_, ?_, harg _ ?_⟩, fun ht => ⟨_, ?_, harg _ h0n⟩, fun ht =>
    ⟨Complex.arg (stripPoint (0, t)) - 2 * π, ?_, ?_⟩⟩
  · rw [stripPoint_eq]
    exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (re_stripMap_pos_of_re_eq_one (hre 1).1)))
  · rw [stripPoint_eq]
    exact norm_stripMap_of_re_eq_one (hre 1).1
  · rw [stripPoint_eq]
    have him := (im_stripMap_neg_iff h0).2 (by rwa [(hre 0).2])
    refine ⟨Complex.neg_pi_lt_arg _, not_le.1 fun h => ?_⟩
    rcases Complex.neg_pi_div_two_le_arg_iff.1 h with h | h <;> linarith
  · rw [stripPoint_eq]
    have him := (im_stripMap_pos_iff h0).2 (by rwa [(hre 0).2])
    have h1 : π / 2 < Complex.arg (stripMap (equivRealProdCLM.symm ((0 : ℝ), t))) :=
      not_le.1 fun h => by
        rcases Complex.arg_le_pi_div_two_iff.1 h with h | h <;> linarith
    have h2 := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
    exact ⟨by linarith, by linarith⟩
  · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    rw [Complex.exp_two_pi_mul_I, div_one]
    exact harg _ h0n

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r : StripRep d X} {w : ℂ → X}

/-- The coordinates, in the frame, of a vector field along a triangle. -/
def fieldCoordinates (r : StripRep d X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) :
    ℝ × ℝ → Fin d → ℂ :=
  triangleStrip.indicator fun q => r.coframe q (ξ (stripPoint q))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The coordinates give back the vector field. -/
theorem frame_fieldCoordinates (hr : IsFramedOn r triangleStrip)
    (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)) {q : ℝ × ℝ} (hq : q ∈ triangleStrip) :
    (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (fieldCoordinates r ξ q) := by
  rw [fieldCoordinates, indicator_of_mem hq]
  exact (hr.frame_coframe hq _).symm

/-- The coordinates of a field that is smooth off the vertices are smooth. -/
theorem contDiffOn_fieldCoordinates (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = w (stripPoint q))
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)}
    (hξ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨w z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (closedBall 0 1 \ range fun j => Complex.exp (triangleVertices.angle j * Complex.I))) :
    ContDiffOn ℝ ∞ (fieldCoordinates r ξ) triangleStrip := by
  refine (contDiffOn_coframe_field hr hmap Subset.rfl ?_ hξ).congr fun q hq => indicator_of_mem hq _
  rw [WhitneyPolygon.range_triangleVertices]
  exact continuousOn_stripPoint_triangle.2

variable {Tα Tβ Tγ : Set X} {x y v : X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The coordinates of a field that is tangent to the submanifolds on the sides are real on the
edges. -/
theorem fieldCoordinates_mem_realVectors (hr : IsOverTriangle r K ψ)
    (hmap : ∀ q ∈ triangleStrip, r.map q = w (stripPoint q))
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (w z)}
    (hξ : ∀ j, ∀ t ∈ Ioo (triangleVertices.angle j.succ) (triangleVertices.angle j.castSucc),
      ξ (Complex.exp (t * Complex.I)) ∈
        tangentVectors (![Tα, Tβ, Tγ] j) (w (Complex.exp (t * Complex.I)))) (t : ℝ) :
    fieldCoordinates r ξ (0, t) ∈ realVectors d ∧ fieldCoordinates r ξ (1, t) ∈ realVectors d := by
  have hfr := isFramedOn_triangle hr
  have key : ∀ q ∈ triangleStrip, ∀ j : Fin 3,
      r.frame q '' realVectors d = tangentVectors (![Tα, Tβ, Tγ] j) (r.map q) →
      (∃ θ ∈ Ioo (triangleVertices.angle j.succ) (triangleVertices.angle j.castSucc),
        stripPoint q = Complex.exp (θ * Complex.I)) → fieldCoordinates r ξ q ∈ realVectors d := by
    rintro q hq j hT ⟨θ, hθ, hz⟩
    have hv := hξ j θ hθ
    rw [← hz] at hv
    have hv' : (show Fin d → ℂ from ξ (stripPoint q)) ∈
        tangentVectors (![Tα, Tβ, Tγ] j) (r.map q) := (hmap q hq).symm ▸ hv
    rw [← hT, frame_fieldCoordinates hfr ξ hq] at hv'
    obtain ⟨c, hc, hce⟩ := hv'
    have h := congrArg (r.coframe q) hce
    rw [hfr.coframe_frame hq, hfr.coframe_frame hq] at h
    rwa [← h]
  obtain ⟨e1, e2, e3⟩ := hr.2.2.2.2.1 t
  obtain ⟨a1, a2, a3⟩ := exists_angle_edge t
  refine ⟨?_, key _ ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, by simp⟩ 0 e1 a1⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact key _ ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by simp [ht.ne]⟩ 1 (e2 ht) (a2 ht)
  · rw [fieldCoordinates, indicator_of_notMem (by simp [triangleStrip])]
    exact fun _ => rfl
  · exact key _ ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by simp [ht.ne']⟩ 2 (e3 ht) (a3 ht)

/-- **The coordinates of an infinitesimal deformation decay.** -/
theorem exists_hasPuncturedDecay (hr : IsOverTriangle r K ψ)
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hξ : ξ ∈ deformations triangleVertices ![Tα, Tβ, Tγ] (diskExtension u)) :
    ∃ K' k, 0 ≤ K' ∧ 0 < k ∧
      Punctured.HasPuncturedDecay ({0} : Finset ℝ) K' k (fieldCoordinates r ξ) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hξ
  obtain ⟨hend, δ₂, hδ₂, C₂, h₂⟩ := forall_hasVertexDecay_iff.1 h3
  obtain ⟨δ₀, hδ₀, C₀, h₀⟩ := hend 1
  obtain ⟨δ₁, hδ₁, C₁, h₁⟩ := hend (-1)
  obtain ⟨ev, ex, ey⟩ := diskExtension_endPoint hu
  rw [ev] at h₀
  rw [ex] at h₁
  rw [ey] at h₂
  have hfr := isFramedOn_triangle hr
  have hball : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞ (fun z => (⟨diskExtension u z,
      ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) := by
    refine h1.mono fun z hz => ⟨ball_subset_closedBall hz, ?_⟩
    rintro ⟨j, rfl⟩
    simp [Complex.norm_exp_ofReal_mul_I] at hz
  have hval : ∀ q ∈ triangleStrip, diskExtension u (stripPoint q) = r.map q ∧
      (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (fieldCoordinates r ξ q) := fun q hq =>
    ⟨(hmap q hq).symm, frame_fieldCoordinates hfr ξ hq⟩
  obtain ⟨K₀, R₀, hb₀⟩ := exists_coordinates_le (ζ := fieldCoordinates r ξ) norm_one
    (isFramedOn_endRegion hfr 1) hr.2.2.2.2.2.2.1 hball (fun q hq _ => by
      rw [one_mul]
      exact hval q (FarFloer.Signs.openStrip_subset_triangleStrip hq)) hδ₀ h₀
  obtain ⟨K₁, R₁, hb₁⟩ := exists_coordinates_le (ζ := fieldCoordinates r ξ) norm_one
    (isFramedOn_endRegion hfr (-1)) hr.2.2.2.2.2.1 hball (fun q hq _ => by
      rw [one_mul]
      exact hval q (FarFloer.Signs.openStrip_subset_triangleStrip hq)) hδ₁ h₁
  obtain ⟨K₂, R₂, hb₂⟩ := exists_coordinates_le (ζ := fieldCoordinates r ξ ∘ cornerPoint)
    (ρ := -Complex.I) (by simp) (isFramedOn_cornerRep hr) hr.2.2.2.2.2.2.2 hball (fun q hq hN => by
      obtain ⟨hm, hq0⟩ := cornerPoint_mem_of_endRegion ⟨TR.openStrip_subset_strip hq, hN⟩
      rw [← stripPoint_cornerPoint hq0]
      exact hval _ hm) hδ₂ h₂
  set k := min (π * δ₀) (min (π * δ₁) (π * δ₂))
  set M := max |K₀| (max |K₁| |K₂|)
  have hle : ∀ {K' k' t b : ℝ}, b ≤ K' * Real.exp (-k' * |t|) → |K'| ≤ M → k ≤ k' →
      b ≤ M * Real.exp (-k * |t|) := fun {K' k' t b} hb hK' hk' =>
    (hb.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hK') (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        ((abs_nonneg _).trans hK'))
  have hk₀ : k ≤ π * δ₀ := min_le_left _ _
  have hk₁ : k ≤ π * δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hk₂ : k ≤ π * δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hM₀ : |K₀| ≤ M := le_max_left _ _
  have hM₁ : |K₁| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : |K₂| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine hasPuncturedDecay_of_ends (contDiffOn_fieldCoordinates hfr hmap h1)
    (fieldCoordinates_mem_realVectors hr hmap h2) (K := M) (k := k) (R := max R₀ (max R₁ R₂))
    (by positivity) (fun σ q hq hR => ?_) fun q hq hR => ?_
  · simp only [max_le_iff] at hR
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨hle (hb₀ q hq hR.1).1 hM₀ hk₀, hle (hb₀ q hq hR.1).2 hM₀ hk₀⟩
    · exact ⟨hle (hb₁ q hq hR.2.1).1 hM₁ hk₁, hle (hb₁ q hq hR.2.1).2 hM₁ hk₁⟩
  · simp only [max_le_iff] at hR
    have hR' : R₂ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 := by simpa using hR.2.2
    exact ⟨hle (hb₂ q hq hR').1 hM₂ hk₂, hle (hb₂ q hq hR').2 hM₂ hk₂⟩

end Published2.Links.HolomorphicPolygon
