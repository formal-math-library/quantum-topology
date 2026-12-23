/-
Diffeomorphisms of closed three-manifolds with isomorphisms of the bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste

/-!
# Isomorphisms of slices

Diffeomorphisms of closed three-manifolds with data of instanton homology are taken together with
isomorphisms of the bundles.  They may keep or reverse the orientation.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceIso K N`: these isomorphisms.
* `FurtherProofs.InstantonKnot.SliceIso.refl`, `FurtherProofs.InstantonKnot.SliceIso.symm`,
  `FurtherProofs.InstantonKnot.SliceIso.trans`: the identity, inverses and composites.
* `FurtherProofs.InstantonKnot.SliceIso.HasSign e b`: whether the orientation is kept.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sign that belongs to a truth value. -/
def sideSign (b : Bool) : ℝ := bif b then 1 else -1

theorem sideSign_mul_self (b : Bool) : sideSign b * sideSign b = 1 := by
  cases b <;> simp [sideSign]

theorem sideSign_not (b : Bool) : sideSign (!b) = -sideSign b := by
  cases b <;> simp [sideSign]

/-- An isomorphism of the bundles of two slices over a diffeomorphism. -/
structure SliceIso (K N : FloerSlice) where
  /-- The diffeomorphism. -/
  map : K.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Space
  /-- The isomorphism on the fibres. -/
  turn : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  turn_mul (y : K.Space) (p q : ℍ[ℝ]) : turn y (p * q) = turn y p * turn y q
  isCovered : K.bundle.IsCovered N.bundle.toMetricBundle
    map.toHomeomorph.toOpenPartialHomeomorph turn

/-- The diffeomorphism keeps the orientation if `b` is true, and reverses it otherwise. -/
def SliceIso.HasSign {K N : FloerSlice} (e : SliceIso K N) (b : Bool) : Prop :=
  ∀ y, ∃ B : Matrix (Fin 3) (Fin 3) ℝ, 0 < sideSign b * B.det ∧
    ∀ i, mfderiv (𝓡 3) (𝓡 3) e.map y (K.frame.frame i y) = ∑ l, B i l • N.frame.frame l (e.map y)

namespace SliceIso

/-- The identity. -/
def refl (N : FloerSlice) : SliceIso N N where
  map := .refl (𝓡 3) N.Space ∞
  turn _ := .refl ℝ ℍ[ℝ]
  turn_mul _ _ _ := rfl
  isCovered := by
    have h := (N.bundle.isIdentification_ofSet isOpen_univ).isCovered
    rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h

theorem hasSign_refl (N : FloerSlice) : (refl N).HasSign true := fun y =>
  ⟨1, by simp [sideSign], fun i => by
    show mfderiv (𝓡 3) (𝓡 3) id y _ = _
    rw [mfderiv_id]
    refine Eq.trans ?_ (Fintype.sum_eq_single i fun l hl => ?_).symm
    · rw [Matrix.one_apply_eq, one_smul]
      rfl
    · exact (congrArg (· • _) (Matrix.one_apply_ne hl.symm)).trans (zero_smul ℝ _)⟩

variable {K N L : FloerSlice}

/-- The composite. -/
def trans (e : SliceIso K N) (e' : SliceIso N L) : SliceIso K L where
  map := e.map.trans e'.map
  turn y := (e.turn y).trans (e'.turn (e.map y))
  turn_mul y p q := by simp [e.turn_mul, e'.turn_mul]
  isCovered := by
    have h := e.isCovered.trans e'.isCovered e.map.contMDiff.contMDiffOn
    rwa [← Homeomorph.trans_toOpenPartialHomeomorph] at h

/-- The inverse. -/
def symm (e : SliceIso K N) : SliceIso N K where
  map := e.map.symm
  turn y := (e.turn (e.map.symm y)).symm
  turn_mul y p q := (e.turn (e.map.symm y)).injective (by simp [e.turn_mul])
  isCovered := e.isCovered.symm e.map.symm.contMDiff.contMDiffOn

theorem HasSign.trans {e : SliceIso K N} {e' : SliceIso N L} {b : Bool} (h : e.HasSign b)
    (h' : e'.HasSign true) : (e.trans e').HasSign b := fun y => by
  obtain ⟨A, hA, hA'⟩ := h y
  obtain ⟨B, hB, hB'⟩ := h' (e.map y)
  refine ⟨A * B, ?_, fun i => ?_⟩
  · rw [Matrix.det_mul, ← mul_assoc]
    exact mul_pos hA (by simpa [sideSign] using hB)
  · have h1 := mfderiv_comp y (e'.map.contMDiff.mdifferentiableAt (x := e.map y) (by simp))
      (e.map.contMDiff.mdifferentiableAt (x := y) (by simp))
    refine (congrArg (fun L' : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) (e'.map (e.map y)) =>
      L' (K.frame.frame i y)) h1).trans ?_
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) e'.map (e.map y)) (hA' i)).trans ?_
    rw [map_sum, sum_mul_smul]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (hB' m))

theorem HasSign.symm {e : SliceIso K N} {b : Bool} (h : e.HasSign b) : e.symm.HasSign b := by
  intro z
  obtain ⟨y, rfl⟩ := e.map.surjective z
  obtain ⟨B, hB, hB'⟩ := h y
  have hB0 : B.det ≠ 0 := fun h0 => by simp [h0] at hB
  refine ⟨B⁻¹, ?_, fun i => ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h1 := mul_pos hB (sq_pos_of_ne_zero (inv_ne_zero hB0))
    field_simp at h1 ⊢
    exact h1
  · have h2 := mfderiv_comp y (e.map.symm.contMDiff.mdifferentiableAt (x := e.map y) (by simp))
      (e.map.contMDiff.mdifferentiableAt (x := y) (by simp))
    rw [show e.map.symm ∘ e.map = id from funext e.map.symm_apply_apply, mfderiv_id] at h2
    have h3 (m : Fin 3) : mfderiv (𝓡 3) (𝓡 3) e.map.symm (e.map y)
        (mfderiv (𝓡 3) (𝓡 3) e.map y (K.frame.frame m y)) = K.frame.frame m y :=
      (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y =>
        L (K.frame.frame m y)) h2).symm
    have h4 : N.frame.frame i (e.map y) =
        ∑ m, B⁻¹ i m • mfderiv (𝓡 3) (𝓡 3) e.map y (K.frame.frame m y) := by
      simp only [hB']
      rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ hB0.isUnit]
      simp [Matrix.one_apply]
    show mfderiv (𝓡 3) (𝓡 3) e.map.symm (e.map y) (N.frame.frame i (e.map y)) =
      ∑ l, B⁻¹ i l • K.frame.frame l (e.map.symm (e.map y))
    rw [h4, map_sum, e.map.symm_apply_apply]
    exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h3 m))

end SliceIso

end FurtherProofs.InstantonKnot
