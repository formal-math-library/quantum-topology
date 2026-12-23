import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeShrink

/-!
# Regluing one solid torus with an integral coefficient

`Manifold3.dunk T j a` is the surgery map of the tube `T` which changes the angles of the `j`-th
punctured solid torus by the matrix of the coefficient `a / 1` and fixes all other points: the
point `T j (t, exp (u + θ i))` goes to `T j (θ, exp (u + (a θ - t) i))`.

## Main definitions

* `FurtherProofs.DInvariant.Manifold3.dunk`, `FurtherProofs.DInvariant.Manifold3.undunk`: the
  map and its inverse.

## Main results

* `FurtherProofs.DInvariant.Manifold3.contMDiffAt_dunk`,
  `FurtherProofs.DInvariant.Manifold3.preservesAt_dunk`: smoothness and orientation at the points
  of the punctured solid torus. -/

open Set Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Knot

/-- Shrinking moves a point along its ray. -/
theorem exists_radialShrink_exp {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    ∃ u' : ℝ, ∀ b : ℝ, radialShrink s (Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) =
      Complex.exp ((u' : ℂ) + (b : ℂ) * Complex.I) := by
  have h1 : 0 < 1 + s * Real.exp u ^ 2 := by positivity
  refine ⟨u - Real.log √(1 + s * Real.exp u ^ 2), fun b => ?_⟩
  have h2 : Complex.normSq (Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) = Real.exp u ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  have h3 : ((√(1 + s * Real.exp u ^ 2))⁻¹ : ℝ) =
      Real.exp (-Real.log √(1 + s * Real.exp u ^ 2)) := by
    rw [Real.exp_neg, Real.exp_log (Real.sqrt_pos.2 h1)]
  rw [radialShrink, h2, h3, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end FurtherProofs.DInvariant.Knot

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n}

/-- The change of angles of the coefficient `a / 1` in the `j`-th solid torus. -/
def dunk (T : Knot.Tube L) (j : Fin n) (a : ℤ) : Y → Y :=
  surgeryMap T (Function.update (1 : Fin n → ℤ) j 0) (Function.update (0 : Fin n → ℤ) j 1) (Function.update (0 : Fin n → ℤ) j (-1))
    (Function.update (1 : Fin n → ℤ) j a)

/-- The inverse change of angles. -/
def undunk (T : Knot.Tube L) (j : Fin n) (a : ℤ) : Y → Y :=
  surgeryMap T (Function.update (1 : Fin n → ℤ) j a) (-Function.update (0 : Fin n → ℤ) j 1) (-Function.update (0 : Fin n → ℤ) j (-1))
    (Function.update (1 : Fin n → ℤ) j 0)

variable (T : Knot.Tube L) (j : Fin n) (a : ℤ)

/-- The matrices of the dunk at each index have determinant `1`. -/
theorem dunk_det (i : Fin n) :
    Function.update (1 : Fin n → ℤ) j 0 i * Function.update (1 : Fin n → ℤ) j a i -
      Function.update (0 : Fin n → ℤ) j 1 i * Function.update (0 : Fin n → ℤ) j (-1) i = 1 := by
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- The matrices of the inverse dunk at each index have determinant `1`. -/
theorem undunk_det (i : Fin n) :
    Function.update (1 : Fin n → ℤ) j a i * Function.update (1 : Fin n → ℤ) j 0 i -
      (-Function.update (0 : Fin n → ℤ) j 1 i) * (-Function.update (0 : Fin n → ℤ) j (-1) i) = 1 := by
  rcases eq_or_ne i j with rfl | h <;> simp [*]

/-- The points of the `j`-th punctured solid torus. -/
theorem dunk_apply_exp (t u θ : ℝ) :
    dunk T j a (T j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      T j (θ, Complex.exp ((u : ℂ) + (((a : ℝ) * θ - t : ℝ) : ℂ) * Complex.I)) := by
  rw [show ((t : ℝ), Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      expCoord (t, (u : ℂ) + (θ : ℂ) * Complex.I) from rfl, dunk, surgeryMap_apply]
  simp only [Function.update_self, angleChange_apply, expCoord, Int.cast_zero, Int.cast_one,
    Int.cast_neg]
  simp [sub_eq_add_neg, add_comm]

/-- The inverse is a left inverse. -/
theorem undunk_dunk (y : Y) : undunk T j a (dunk T j a y) = y :=
  surgeryMap_surgeryMap T (dunk_det j a) y

/-- The inverse is a right inverse. -/
theorem dunk_undunk (y : Y) : dunk T j a (undunk T j a y) = y := by
  have h := surgeryMap_surgeryMap T (b := -Function.update (0 : Fin n → ℤ) j 1)
    (c := -Function.update (0 : Fin n → ℤ) j (-1)) (undunk_det j a) y
  rw [neg_neg, neg_neg] at h
  exact h

/-- A point of the `j`-th solid torus keeps its distance from the core. -/
theorem exists_dunk_apply_eq (t : ℝ) (w : ℂ) :
    ∃ t' w', dunk T j a (T j (t, w)) = T j (t', w') ∧ ‖w'‖ = ‖w‖ :=
  exists_surgeryMap_apply_eq T _ _ _ _ j t w

/-- The points outside the `j`-th punctured solid torus are fixed. -/
theorem dunk_of_forall_ne {y : Y} (h : ∀ t w, w ≠ 0 → T j (t, w) ≠ y) : dunk T j a y = y := by
  by_cases hy : ∃ i x, y = T i (expCoord x)
  · obtain ⟨i, x, rfl⟩ := hy
    have hij : i ≠ j := by
      rintro rfl
      exact h _ _ (Complex.exp_ne_zero _) rfl
    rw [dunk, surgeryMap_apply]
    simp only [Function.update_of_ne hij, Pi.zero_apply, Pi.one_apply, Int.cast_zero,
      Int.cast_one]
    congr 2
    rw [angleChange_apply]
    exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  · exact surgeryMap_of_forall_ne T _ _ _ _ fun i x hx => hy ⟨i, x, hx⟩

/-- The link is fixed. -/
theorem dunk_link (i : Fin n) (t : ℝ) : dunk T j a (L i t) = L i t :=
  dunk_of_forall_ne T j a fun s w hw h => by
    rw [← T.core i t] at h
    exact hw (T.injective h).2.1

section Complement

variable [T2Space Y]

/-- The complement of the link is kept. -/
theorem dunk_mem_complement {y : Y} (hy : y ∈ L.complement) : dunk T j a y ∈ L.complement := by
  rw [Knot.Link.mem_complement] at hy ⊢
  intro i t h
  apply hy i t
  have h' := congrArg (undunk T j a) h
  rw [undunk_dunk] at h'
  rw [← h']
  have h2 := undunk_dunk T j a (L i t)
  rw [dunk_link] at h2
  exact h2.symm

/-- The inverse keeps the complement of the link. -/
theorem undunk_mem_complement {y : Y} (hy : y ∈ L.complement) :
    undunk T j a y ∈ L.complement := by
  rw [Knot.Link.mem_complement] at hy ⊢
  intro i t h
  apply hy i t
  have h' := congrArg (dunk T j a) h
  rwa [dunk_undunk, dunk_link] at h'

end Complement

/-- A point moved into the complement of the discs of radius `R` of the torus was there. -/
theorem undunk_ne_of_forall_ne {R : ℝ} {y : Y} (h : ∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y) (t : ℝ)
    (z : ℂ) (hz : ‖z‖ ≤ R) : T j (t, z) ≠ undunk T j a y := by
  intro e
  obtain ⟨t', z', h1, h2⟩ := exists_dunk_apply_eq T j a t z
  refine h t' z' (h2.trans_le hz) ?_
  rw [← h1, e, dunk_undunk]

/-- The map is smooth at the points of the punctured solid torus. -/
theorem contMDiffAt_dunk {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (dunk T j a) (T j (t, w)) := by
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  exact contMDiffAt_surgeryMap T _ _ _ _ j (t, _)

/-- The inverse is smooth at the points of the punctured solid torus. -/
theorem contMDiffAt_undunk {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (undunk T j a) (T j (t, w)) := by
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  exact contMDiffAt_surgeryMap T _ _ _ _ j (t, _)

section Orientation

variable [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The map preserves orientation at the points of the punctured solid torus. -/
theorem preservesAt_dunk (hT : T.PreservesOrientation oY) {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    oY.PreservesAt oY (dunk T j a) (T j (t, w)) := by
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  exact preservesAt_surgeryMap T hT (fun i => by rw [dunk_det]; exact one_pos) j (t, _)

/-- The inverse preserves orientation at the points of the punctured solid torus. -/
theorem preservesAt_undunk (hT : T.PreservesOrientation oY) {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    oY.PreservesAt oY (undunk T j a) (T j (t, w)) := by
  obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
  exact preservesAt_surgeryMap T hT (fun i => by
    simp only [Pi.neg_apply]
    rw [undunk_det]
    exact one_pos) j (t, _)

end Orientation

end FurtherProofs.DInvariant.Manifold3

end
