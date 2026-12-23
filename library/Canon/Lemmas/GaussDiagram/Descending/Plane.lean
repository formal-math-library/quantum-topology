/-
Plane curves under descending diagrams of singular long knots, and their deformations.
-/
import Canon.Lemmas.GaussDiagram.Descending.Times
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The plane curves of descending diagrams

The projection of a singular long knot with a descending diagram is a long plane curve with the
given double points, of given signs, in which nothing else meets the prohibited parameters.  On the
other parameters nothing is asked, neither immersion nor general position: descending heights
separate whatever happens there.  Two such curves are connected when smooth families of such
curves join them.

## Main definitions and results

* `Descending.det2`: the signed area of two vectors of the plane.
* `Descending.IsDescPlane`: the curves.
* `Descending.Connected`: being joined by families of them.
* `Descending.connected_of_isIsotopy`: a compactly supported isotopy of the plane
  gives a family.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Descending

/-- The signed area of the parallelogram on `u`, `v`. -/
def det2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- A linear map of the plane multiplies areas by its determinant. -/
theorem det2_map (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    det2 (A u) (A v) = A.det * det2 u v := by
  have hA : ∀ w : ℝ × ℝ, A w = w.1 • A (1, 0) + w.2 • A (0, 1) := fun w => by
    conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by
      ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hdet : A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [hA u, hA v, hdet]
  simp [det2]
  ring

/-- The area of a vector with itself vanishes. -/
theorem det2_self (u : ℝ × ℝ) : det2 u u = 0 := by
  simp [det2, mul_comm]

/-- If the area is non-zero so is the first vector. -/
theorem det2_ne_zero_left {u v : ℝ × ℝ} (h : det2 u v ≠ 0) : u ≠ 0 := by
  rintro rfl
  simp [det2] at h

variable {k : ℕ}

/-- `t` and `s` are the two ends of one chord. -/
def IsPair (τ : ChordTimes k) (t s : ℝ) : Prop :=
  ∃ i, t = τ.L i ∧ s = τ.R i ∨ t = τ.R i ∧ s = τ.L i

/-- The long plane curve `p`, standard for `|t| ≥ M`, has the double points of `τ` with the signs
`ε`, and at the prohibited parameters it is immersed and meets nothing else. -/
structure IsDescPlane (τ : ChordTimes k) (ε : Fin k → ℝ) (M η : ℝ) (p : ℝ → ℝ × ℝ) : Prop where
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ p
  /-- The margin is positive. -/
  pos : 0 < η
  /-- The chord ends are between `-M` and `M`. -/
  within : τ.Within M
  /-- The curve is the first axis far out. -/
  eq_axis : ∀ t, M ≤ |t| → p t = (t, 0)
  /-- The double points. -/
  eq_pair : ∀ i, p (τ.L i) = p (τ.R i)
  /-- The signs of the double points. -/
  sign_pos : ∀ i, 0 < ε i * det2 (deriv p (τ.L i)) (deriv p (τ.R i))
  /-- A prohibited parameter shares its point only with its partner. -/
  unique : ∀ t ∈ τ.prohibited M η, ∀ s, p s = p t → s = t ∨ IsPair τ t s
  /-- The curve is immersed at the prohibited parameters. -/
  deriv_ne_zero : ∀ t ∈ τ.prohibited M η, deriv p t ≠ 0

/-- A smooth family of such curves with common bounds. -/
structure IsDescFamily (τ : ChordTimes k) (ε : Fin k → ℝ) (M η : ℝ) (H : ℝ → ℝ → ℝ × ℝ) :
    Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2
  /-- Every member is such a curve. -/
  isDescPlane : ∀ s, IsDescPlane τ ε M η (H s)

/-- The two curves are the ends of a family of curves. -/
def Joined (τ : ChordTimes k) (ε : Fin k → ℝ) (p q : ℝ → ℝ × ℝ) : Prop :=
  ∃ M η H, IsDescFamily τ ε M η H ∧ (∀ t, H 0 t = p t) ∧ ∀ t, H 1 t = q t

/-- The curves are joined by a chain of families. -/
def Connected (τ : ChordTimes k) (ε : Fin k → ℝ) (p q : ℝ → ℝ × ℝ) : Prop :=
  Relation.EqvGen (Joined τ ε) p q

variable {τ : ChordTimes k} {ε : Fin k → ℝ} {M M' η η' : ℝ} {p : ℝ → ℝ × ℝ}

/-- The bounds may be weakened. -/
theorem IsDescPlane.mono (h : IsDescPlane τ ε M η p) (hM : M ≤ M') (hη : η' ≤ η)
    (hη' : 0 < η') : IsDescPlane τ ε M' η' p := by
  have hsub : τ.prohibited M' η' ⊆ τ.prohibited M η :=
    (τ.prohibited_anti hM hη'.le).trans (τ.prohibited_mono hη)
  exact ⟨h.contDiff, hη', h.within.mono hM, fun t ht => h.eq_axis t (hM.trans ht), h.eq_pair,
    h.sign_pos, fun t ht => h.unique t (hsub ht), fun t ht => h.deriv_ne_zero t (hsub ht)⟩

/-- A prohibited parameter that is no chord end shares its point with no other parameter. -/
theorem IsDescPlane.eq_of_apply_eq (h : IsDescPlane τ ε M η p) {t s : ℝ}
    (ht : t ∈ τ.prohibited M η) (hte : t ∉ τ.ends) (he : p s = p t) : s = t := by
  refine (h.unique t ht s he).resolve_right ?_
  rintro ⟨i, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact hte (τ.mem_ends.2 ⟨i, Or.inl h1⟩)
  · exact hte (τ.mem_ends.2 ⟨i, Or.inr h1⟩)

/-- The chord ends and the intervals before the left ends are prohibited. -/
theorem mem_prohibited_of_mem_ends (hη : 0 ≤ η) (hM : τ.Within M) {t : ℝ} (ht : t ∈ τ.ends) :
    t ∈ τ.prohibited M η := by
  obtain ⟨i, rfl | rfl⟩ := τ.mem_ends.1 ht
  · exact Or.inr (Or.inr ⟨i, Or.inl ⟨by linarith [τ.prev_lt hM i], by linarith⟩⟩)
  · exact Or.inr (Or.inr ⟨i, Or.inr ⟨by linarith, by linarith⟩⟩)

/-- The velocities of a family at a parameter are continuous. -/
theorem contDiff_family_slice {H : ℝ → ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2) (s : ℝ) : ContDiff ℝ ∞ (H s) :=
  hH.comp ((contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (s, t)))

/-- A compactly supported isotopy of the plane that does not move the axis far out moves such a
curve through a family of them. -/
theorem connected_of_isIsotopy (h : IsDescPlane τ ε M η p) {C : Set (ℝ × ℝ)}
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : CompactFamily.IsIsotopy C φ)
    (hC : ∀ t, M ≤ |t| → ((t, 0) : ℝ × ℝ) ∉ C) :
    IsDescPlane τ ε M η (fun t => φ 1 (p t)) ∧ Connected τ ε p (fun t => φ 1 (p t)) := by
  have hfam : IsDescFamily τ ε M η (fun s t => φ s (p t)) := by
    refine ⟨hφ.contDiff.comp (contDiff_fst.prodMk (h.contDiff.comp contDiff_snd)), fun s => ?_⟩
    have hd : ∀ t, deriv (fun t => φ s (p t)) t = fderiv ℝ (φ s) (p t) (deriv p t) := fun t =>
      (((hφ.contDiff_apply s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (h.contDiff.differentiable (by simp) t).hasDerivAt).deriv
    refine ⟨(hφ.contDiff_apply s).comp h.contDiff, h.pos, h.within, fun t ht => ?_,
      fun i => congrArg (φ s) (h.eq_pair i), fun i => ?_,
      fun t ht u hu => h.unique t ht u ((hφ.bijective s).1 hu), fun t ht h0 => ?_⟩
    · rw [h.eq_axis t ht]
      exact hφ.eq_self s _ (hC t ht)
    · rw [hd, hd, h.eq_pair i, det2_map]
      have h1 := hφ.det_pos s (p (τ.R i))
      have h2 := h.sign_pos i
      calc (0 : ℝ) < (fderiv ℝ (φ s) (p (τ.R i))).det *
            (ε i * det2 (deriv p (τ.L i)) (deriv p (τ.R i))) := mul_pos h1 h2
        _ = _ := by ring
    · rw [hd] at h0
      refine h.deriv_ne_zero t ht ?_
      have h1 := ((fderiv ℝ (φ s) (p t)).toContinuousLinearEquivOfDetNeZero
        (hφ.det_pos s (p t)).ne').injective (a₁ := deriv p t) (a₂ := 0)
      exact h1 (by simpa using h0)
  exact ⟨hfam.isDescPlane 1,
    Relation.EqvGen.rel _ _ ⟨M, η, _, hfam, fun t => hφ.zero (p t), fun _ => rfl⟩⟩

end Descending
