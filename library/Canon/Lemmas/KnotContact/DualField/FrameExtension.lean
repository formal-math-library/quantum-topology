/-
Closed loops of frames along a knot extend to three-space.
-/
import Canon.Lemmas.KnotContact.CappingFilling
import Canon.Lemmas.Manifold.PositiveFramesSecondHomotopy
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Frames of three-space over a knot

A closed loop of unit quaternions along a knot extends to a continuous map of three-space to the
quaternions.  Near it there is a smooth one without zeros, as a smooth map to a space of higher
dimension misses almost every point.  It turns the first two unit vectors into two fields, which
extend the frames of the loop up to a small error.

## Main results

* `KnotContact.exists_continuousMap_extension`: periodic functions extend from the knot to space.
* `KnotContact.exists_contDiff_ne_zero`: smooth maps without zeros near a periodic function.
* `KnotContact.exists_fields`: the two fields.
-/

open Set Metric Quaternion Manifold.ClosedBall.PositiveFrames
open scoped RealInnerProductSpace ContDiff Quaternion

noncomputable section

namespace KnotContact

/-- A periodic function is the restriction to the knot of a continuous map of space. -/
theorem exists_continuousMap_extension (K : SpaceKnot) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : ℝ → V} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : ∃ F : C(Space, V), ∀ s, F (K 0 s) = f s := by
  have hK : Continuous (K 0) := (K.contDiff 0).continuous
  let κ : C(ℝ, range (K 0)) := ⟨rangeFactorization (K 0), hK.subtype_mk _⟩
  have hI : ∀ s, ∃ t ∈ Icc (0 : ℝ) (2 * Real.pi), K 0 t = K 0 s := fun s => by
    obtain ⟨t, ht, h⟩ := (K.periodic 0).exists_mem_Ico₀ (by positivity) s
    exact ⟨t, Ico_subset_Icc_self ht, h.symm⟩
  have hq : Topology.IsQuotientMap κ := by
    have hb : Continuous (κ ∘ ((↑) : Icc (0 : ℝ) (2 * Real.pi) → ℝ)) :=
      κ.continuous.comp continuous_subtype_val
    refine .of_comp continuous_subtype_val κ.continuous (hb.isClosedMap.isQuotientMap hb ?_)
    rintro ⟨_, s, rfl⟩
    obtain ⟨t, ht, h⟩ := hI s
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  have hr : IsClosed (range (K 0)) := by
    have e : range (K 0) = K 0 '' Icc 0 (2 * Real.pi) := by
      refine (image_subset_range _ _).antisymm' ?_
      rintro _ ⟨s, rfl⟩
      exact hI s
    rw [e]
    exact (isCompact_Icc.image hK).isClosed
  have hfib : Function.FactorsThrough (⟨f, hf⟩ : C(ℝ, V)) κ := fun s t h => by
    obtain ⟨-, k, hk⟩ := K.injective (congrArg Subtype.val h)
    rw [show s = t + k * (2 * Real.pi) by linarith]
    exact hp.int_mul k t
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hr (hq.lift ⟨f, hf⟩ hfib)
  exact ⟨F, fun s => (DFunLike.congr_fun hF (κ s)).trans
    (DFunLike.congr_fun (hq.lift_comp ⟨f, hf⟩ hfib) s)⟩

/-- Near a periodic function with values in a space of dimension at least four there is a smooth
map of space without zeros. -/
theorem exists_contDiff_ne_zero (K : SpaceKnot) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : 3 < Module.finrank ℝ V) {f : ℝ → V}
    (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Space → V, ContDiff ℝ ∞ Q ∧ (∀ q, Q q ≠ 0) ∧ ∀ s, ‖Q (K 0 s) - f s‖ < ε := by
  obtain ⟨F, hF⟩ := exists_continuousMap_extension K hf hp
  obtain ⟨g, hg, hgF, -⟩ := F.continuous.exists_contDiff_approx ⊤ (ε := fun _ => ε / 2)
    continuous_const fun _ => half_pos hε
  obtain ⟨c, hc, hcε⟩ := (hg.of_le (by simp)).dense_compl_range_of_finrank_lt_finrank
    (by simpa using hV) |>.exists_dist_lt 0 (half_pos hε)
  refine ⟨fun q => g q - c, hg.sub contDiff_const, fun q h => hc ⟨q, sub_eq_zero.1 h⟩,
    fun s => ?_⟩
  have h1 := hgF (K 0 s)
  rw [hF, dist_eq_norm] at h1
  rw [dist_zero_left] at hcε
  calc ‖g (K 0 s) - c - f s‖ = ‖(g (K 0 s) - f s) - c‖ := by rw [sub_right_comm]
    _ ≤ ‖g (K 0 s) - f s‖ + ‖c‖ := norm_sub_le _ _
    _ < ε := by linarith

/-- The imaginary part of quaternions as a linear map. -/
def imVectorLM : ℍ[ℝ] →ₗ[ℝ] Space where
  toFun := imVector
  map_add' a b := by ext i; fin_cases i <;> simp [imVector]
  map_smul' r a := by ext i; fin_cases i <;> simp [imVector]

/-- The conjugation of quaternions as a linear map. -/
def starLM : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul

theorem norm_imVector_le (a : ℍ[ℝ]) : ‖imVector a‖ ≤ ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq ‖a‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [imVector, Matrix.cons_val]
  nlinarith [sq_nonneg a.re]

/-- Near unit quaternions conjugate a square root of minus one to near ones. -/
theorem norm_conj_sub_le {p r i : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) (hi : i * i = -1) :
    ‖p * i * star p - r * i * star r‖ ≤ 2 * ‖p - r‖ := by
  have hi : ‖i‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).1 (by
    rw [← norm_pow, sq, hi, norm_neg, norm_one])
  have h : p * i * star p - r * i * star r = (p - r) * i * star p + r * i * star (p - r) := by
    rw [star_sub]
    noncomm_ring
  rw [h, two_mul]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul, norm_star, hp, hr, hi, mul_one, one_mul]

/-- **Closed loops of frames extend.**  Near the frames of a closed loop of unit quaternions there
are, on the knot, the values of two smooth fields of orthogonal unit vectors on space. -/
theorem exists_fields (K : SpaceKnot) {R : ℝ → sphere (0 : ℍ[ℝ]) 1} (hR : Continuous R)
    (hp : Function.Periodic R (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ v w : Space → Space, ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ w ∧
      (∀ q, ‖v q‖ = 1 ∧ ‖w q‖ = 1 ∧ ⟪v q, w q⟫ = 0) ∧
      ∀ s, ‖v (K 0 s) - imVector (adPair (R s)).1‖ < δ ∧
        ‖w (K 0 s) - imVector (adPair (R s)).2‖ < δ := by
  have hV : 3 < Module.finrank ℝ ℍ[ℝ] := by rw [Quaternion.finrank_eq_four]; norm_num
  obtain ⟨Q, hQ, hQ0, hQR⟩ := exists_contDiff_ne_zero K hV (f := fun s => (R s : ℍ[ℝ]))
    (by fun_prop) (fun s => congrArg Subtype.val (hp s)) (show 0 < δ / 4 by positivity)
  let u : Space → sphere (0 : ℍ[ℝ]) 1 := fun q =>
    ⟨‖Q q‖⁻¹ • Q q, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hQ0 q))⟩
  have hu : ContDiff ℝ ∞ fun q => (u q : ℍ[ℝ]) :=
    ((hQ.norm ℝ hQ0).inv fun q => norm_ne_zero_iff.2 (hQ0 q)).smul hQ
  have him : ContDiff ℝ ∞ imVector := (LinearMap.toContinuousLinearMap imVectorLM).contDiff
  have hst : ContDiff ℝ ∞ fun q => star (u q : ℍ[ℝ]) :=
    (LinearMap.toContinuousLinearMap starLM).contDiff.comp hu
  have hfield : ∀ i : ℍ[ℝ], ContDiff ℝ ∞ fun q => imVector ((u q : ℍ[ℝ]) * i * star (u q : ℍ[ℝ])) :=
    fun i => him.comp ((hu.mul contDiff_const).mul hst)
  have huR : ∀ s, ‖(u (K 0 s) : ℍ[ℝ]) - R s‖ < δ / 2 := fun s => by
    have h1 := norm_pos_iff.2 (hQ0 (K 0 s))
    have h2 : ‖(u (K 0 s) : ℍ[ℝ]) - Q (K 0 s)‖ = |‖(R s : ℍ[ℝ])‖ - ‖Q (K 0 s)‖| := by
      rw [norm_eq_of_mem_sphere]
      calc ‖(u (K 0 s) : ℍ[ℝ]) - Q (K 0 s)‖ = ‖(‖Q (K 0 s)‖⁻¹ - 1) • Q (K 0 s)‖ := by
            rw [sub_smul, one_smul]
        _ = |1 - ‖Q (K 0 s)‖| := by
            rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos h1, ← abs_mul, abs_of_pos h1, sub_mul,
              inv_mul_cancel₀ h1.ne', one_mul]
    have h3 := (abs_norm_sub_norm_le (R s : ℍ[ℝ]) (Q (K 0 s))).trans_lt
      ((norm_sub_rev _ _).trans_lt (hQR s))
    calc ‖(u (K 0 s) : ℍ[ℝ]) - R s‖ ≤ ‖(u (K 0 s) : ℍ[ℝ]) - Q (K 0 s)‖ + ‖Q (K 0 s) - R s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ / 2 := by linarith [hQR s]
  have hnear : ∀ i : ℍ[ℝ], i * i = -1 → ∀ s, ‖imVector ((u (K 0 s) : ℍ[ℝ]) * i *
      star (u (K 0 s) : ℍ[ℝ])) - imVector ((R s : ℍ[ℝ]) * i * star (R s : ℍ[ℝ]))‖ < δ :=
    fun i hi s => by
      have h1 := map_sub imVectorLM ((u (K 0 s) : ℍ[ℝ]) * i * star (u (K 0 s) : ℍ[ℝ]))
        ((R s : ℍ[ℝ]) * i * star (R s : ℍ[ℝ]))
      refine (congrArg norm h1.symm).trans_lt ((norm_imVector_le _).trans_lt ?_)
      refine (norm_conj_sub_le (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _) hi).trans_lt ?_
      linarith [huR s]
  have hort : ∀ q, Orthonormal ℝ (imPairFrame (adPair (u q))) := fun q =>
    orthonormal_imPairFrame (adPair_mem (u q))
  refine ⟨fun q => imVector (adPair (u q)).1, fun q => imVector (adPair (u q)).2, hfield _,
    hfield _, fun q => ⟨(hort q).1 0, (hort q).1 1, (hort q).2 (i := 0) (j := 1) (by decide)⟩,
    fun s => ⟨hnear ⟨0, 1, 0, 0⟩ ?_ s, hnear _ imJ_mul_imJ s⟩⟩
  ext
  · refine (Quaternion.re_mul _ _).trans ?_
    simp
  · refine (Quaternion.imI_mul _ _).trans ?_
    simp
  · refine (Quaternion.imJ_mul _ _).trans ?_
    simp
  · refine (Quaternion.imK_mul _ _).trans ?_
    simp

end KnotContact
