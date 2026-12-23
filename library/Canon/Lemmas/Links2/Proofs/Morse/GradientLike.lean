/-
Morse charts and gradient-like vector fields: the notions of the proofs and the official ones.
-/
import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Canon.Published2.Morse.GradientLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Morse charts and gradient-like vector fields

On manifolds modelled on `ℝⁿ` the Morse charts and the gradient-like vector fields of the proofs are
the official ones.  The proofs allow an index larger than the dimension in a Morse chart; it stands
for the dimension.  They ask for the smoothness of the function apart from the field.

## Main results

* `Published2.Links.Morse.isMorseChart_iff`: Morse charts.
* `Published2.Links.Morse.isGradientLike_iff`: gradient-like vector fields.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

/-- A smooth chart centred at a point is an element of the maximal atlas that sends the point to the
origin. -/
theorem isCentredChart_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} :
    Published2.Morse.IsCentredChart (𝓡 n) p φ ↔
      φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 :=
  ⟨fun h => ⟨φ.mem_maximalAtlas_of_contMDiffOn h.contMDiffOn h.contMDiffOn_symm, h.mem_source,
    h.apply_eq_zero⟩, fun ⟨h, hp, h0⟩ => ⟨contMDiffOn_of_mem_maximalAtlas h,
    contMDiffOn_symm_of_mem_maximalAtlas h, hp, h0⟩⟩

/-- The Morse charts of index `i` of the proofs are the official Morse charts of index `i`, or of
index `n` if `i` is larger than the dimension `n`. -/
theorem isMorseChart_iff {i : ℕ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} :
    Canon.IsMorseChart f p i φ ↔ Published2.Morse.IsMorseChart (𝓡 n) f p (min i n) φ := by
  have key : ∀ x, ∑ l, Canon.morseSign i l * φ x l ^ 2 =
      ∑ l : Fin n, if (l : ℕ) < min i n then -φ x l ^ 2 else φ x l ^ 2 := fun x =>
    Finset.sum_congr rfl fun l _ => by
      simp only [Canon.morseSign, lt_min_iff, l.2, and_true]
      split_ifs <;> ring
  refine ⟨fun ⟨h, hp, h0, hf⟩ => ⟨isCentredChart_iff.2 ⟨h, hp, h0⟩, min_le_right _ _,
    fun x hx => key x ▸ hf x hx⟩, fun h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := isCentredChart_iff.1 h.toIsCentredChart
  exact ⟨h1, h2, h3, fun x hx => (key x).symm ▸ h.apply_eq x hx⟩

/-- A manifold modelled on `ℝⁿ` has smooth charts in `ℝⁿ` only. -/
theorem eq_of_isCentredChart {m : ℕ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))}
    (h : Published2.Morse.IsCentredChart (𝓡 n) p φ) : m = n := by
  have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 m) ∞ φ p :=
    ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, h.contMDiffOn, h.contMDiffOn_symm⟩,
      h.mem_source, fun _ _ => rfl⟩
  have e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    hd.mfderivToContinuousLinearEquiv (by simp)
  simpa using e.toLinearEquiv.finrank_eq.symm

/-- The official gradient-like vector fields of a function on a manifold modelled on `ℝⁿ` are those
of the proofs, if the function is smooth, and a function that is not smooth has none. -/
theorem isGradientLike_iff {X : M → EuclideanSpace ℝ (Fin n)} :
    Published2.Morse.IsGradientLike (𝓡 n) f X ↔
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ Canon.IsGradientLike f X := by
  have key : ∀ (i : ℕ) (v w : EuclideanSpace ℝ (Fin n)),
      (∀ l, w l = Canon.morseSign i l * v l) ↔ w = Published2.Morse.standardField (min i n) v :=
    fun i v w => by
      rw [PiLp.ext_iff]
      refine forall_congr' fun l => ?_
      simp only [Canon.morseSign, Published2.Morse.standardField, lt_min_iff, l.2, and_true]
      split_ifs <;> simp
  refine ⟨fun h => ⟨h.contMDiff, h.contMDiff_field, h.pos, fun p hp => ?_⟩,
    fun ⟨hf, hX, hpos, hc⟩ => ⟨hf, hX, hpos, fun p hp => ?_⟩⟩
  · obtain ⟨m, k, φ, h1, h2⟩ := h.exists_chart p hp
    obtain rfl := eq_of_isCentredChart h1.toIsCentredChart
    have hk : min k m = k := min_eq_left h1.index_le
    exact ⟨k, φ, isMorseChart_iff.2 (hk.symm ▸ h1), fun x hx =>
      (key k _ _).2 (hk.symm ▸ h2.mfderiv_apply x hx)⟩
  · obtain ⟨i, φ, h1, h2⟩ := hc p hp
    have h1' := isMorseChart_iff.1 h1
    exact ⟨n, min i n, φ, h1', h1'.toIsCentredChart, h1'.index_le, fun x hx =>
      (key i _ _).1 (h2 x hx)⟩

end Published2.Links.Morse
