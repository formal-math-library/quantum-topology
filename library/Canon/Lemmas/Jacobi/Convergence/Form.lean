/-
The product of the direction forms as an alternating form.
-/
import Canon.Jacobi.KnotIntegral
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# The product of the direction forms

The antisymmetrised product over the edges of two-forms applied to linear maps is an alternating
form.  So the value on the images of a basis is the determinant times the value on the basis, and
it vanishes when some combination of the vectors is sent to zero by all the maps.

## Main definitions

* `Jacobi.Convergence.pairForm`: the alternating form.

## Main results

* `Jacobi.Convergence.pairForm_comp`: the determinant rule.
* `Jacobi.Convergence.directionFormValue_eq_pairForm`: the value of the direction forms.
* `Jacobi.Convergence.solidAngleForm_rescale`: invariance of the solid angle form.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold

noncomputable section

namespace Jacobi.Convergence

/-- The Euclidean space of three dimensions. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

omit [Fintype H] in
/-- Each half-edge belongs to exactly one chosen half-edge. -/
theorem exists_tail (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (a : H) :
    ∃ h₀ ∈ T, (a = h₀ ∧ p h₀ ≠ a ∨ a = p h₀ ∧ h₀ ≠ a) ∧ ∀ h ∈ T, h ≠ h₀ → h ≠ a ∧ p h ≠ a := by
  by_cases haT : a ∈ T
  · refine ⟨a, haT, Or.inl ⟨rfl, fun e => (hT a).1 haT (by rwa [e])⟩, fun h hh hne =>
      ⟨hne, fun e => (hT h).1 hh (by rwa [e])⟩⟩
  · have hpa : p a ∈ T := (hT _).2 (by rwa [hp a])
    refine ⟨p a, hpa, Or.inr ⟨(hp a).symm, fun e => haT (by rwa [e] at hpa)⟩, fun h hh hne =>
      ⟨fun e => haT (by rwa [← e]), fun e => hne ?_⟩⟩
    rw [← e, hp h]

/-- The product over the chosen half-edges of the forms on the vectors of both halves, as a
multilinear map. -/
def pairProduct (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Space)
    (L : H → M →ₗ[ℝ] Space) : MultilinearMap ℝ (fun _ : H => M) ℝ :=
  MultilinearMap.mk' (fun w => ∏ h ∈ T, solidAngleForm (y h) ![L h (w h), L h (w (p h))])
    (fun w a x x' => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_tail hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, solidAngleForm (y h)
            ![L h (Function.update w a z h), L h (Function.update w a z (p h))] =
          solidAngleForm (y h₀)
              ![L h₀ (Function.update w a z h₀), L h₀ (Function.update w a z (p h₀))] *
            ∏ h ∈ T.erase h₀, solidAngleForm (y h) ![L h (w h), L h (w (p h))] := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, hsplit, ← add_mul]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · simp only [Function.update_self, Function.update_of_ne hne, map_add]
        exact (solidAngleForm (y a)).vecCons_add ![L a (w (p a))] _ _
      · simp only [Function.update_self, Function.update_of_ne hne, map_add]
        have e : ∀ v, Function.update ![L h₀ (w h₀), L h₀ x] 1 v = ![L h₀ (w h₀), v] := fun v => by
          ext i; fin_cases i <;> simp
        have h := (solidAngleForm (y h₀)).map_update_add ![L h₀ (w h₀), L h₀ x] 1 (L h₀ x) (L h₀ x')
        rwa [e, e, e] at h)
    (fun w a c x => by
      obtain ⟨h₀, hh₀, ha, hrest⟩ := exists_tail hp hT a
      have hsplit : ∀ z, ∏ h ∈ T, solidAngleForm (y h)
            ![L h (Function.update w a z h), L h (Function.update w a z (p h))] =
          solidAngleForm (y h₀)
              ![L h₀ (Function.update w a z h₀), L h₀ (Function.update w a z (p h₀))] *
            ∏ h ∈ T.erase h₀, solidAngleForm (y h) ![L h (w h), L h (w (p h))] := fun z => by
        rw [← Finset.mul_prod_erase _ _ hh₀]
        congr 1
        refine Finset.prod_congr rfl fun h hh => ?_
        obtain ⟨hne, hhT⟩ := Finset.mem_erase.1 hh
        rw [Function.update_of_ne (hrest h hhT hne).1, Function.update_of_ne (hrest h hhT hne).2]
      rw [hsplit, hsplit, smul_eq_mul, ← mul_assoc]
      congr 1
      rcases ha with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
      · simp only [Function.update_self, Function.update_of_ne hne, map_smul]
        exact (solidAngleForm (y a)).vecCons_smul ![L a (w (p a))] _ _
      · simp only [Function.update_self, Function.update_of_ne hne, map_smul]
        have e : ∀ v, Function.update ![L h₀ (w h₀), L h₀ x] 1 v = ![L h₀ (w h₀), v] := fun v => by
          ext i; fin_cases i <;> simp
        have h := (solidAngleForm (y h₀)).map_update_smul ![L h₀ (w h₀), L h₀ x] 1 c (L h₀ x)
        rwa [e, e, smul_eq_mul] at h)

/-- The antisymmetrised product, as an alternating form. -/
def pairForm (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Space)
    (L : H → M →ₗ[ℝ] Space) : M [⋀^H]→ₗ[ℝ] ℝ :=
  MultilinearMap.alternatization (pairProduct hp hT y L)

/-- The value of the antisymmetrised product. -/
theorem pairForm_apply (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Space)
    (L : H → M →ₗ[ℝ] Space) (w : H → M) :
    pairForm hp hT y L w = ∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ h ∈ T, solidAngleForm (y h) ![L h (w (σ h)), L h (w (σ (p h)))] := by
  rw [pairForm, MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [pairProduct, Units.smul_def]

/-- The value on the images of a basis is the determinant times the value on the basis. -/
theorem pairForm_comp (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (y : H → Space)
    (L : H → M →ₗ[ℝ] Space) (b : Module.Basis H ℝ M) (f : M →ₗ[ℝ] M) :
    pairForm hp hT y (fun h => (L h).comp f) b = LinearMap.det f * pairForm hp hT y L b := by
  have h : pairForm hp hT y (fun h => (L h).comp f) b = pairForm hp hT y L (f ∘ b) := by
    simp only [pairForm_apply, LinearMap.comp_apply, Function.comp_apply]
  rw [h]
  conv_lhs => rw [(pairForm hp hT y L).eq_smul_basis_det b]
  rw [AlternatingMap.smul_apply, b.det_comp, b.det_self, mul_one, smul_eq_mul, mul_comm]

/-- If all the maps vanish on the sum over `s` of the vectors, the antisymmetrised product
vanishes. -/
theorem pairForm_eq_zero_of_sum (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) {s : Finset H} {a : H} (ha : a ∈ s)
    (hs : ∀ h, L h (∑ b ∈ s, w b) = 0) : pairForm hp hT y L w = 0 := by
  have h0 : pairForm hp hT y L (Function.update w a (∑ b ∈ s, w b)) = 0 := by
    rw [pairForm_apply]
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    by_cases hmem : σ⁻¹ a ∈ T
    · refine Finset.prod_eq_zero hmem ((solidAngleForm _).map_coord_zero 0 ?_)
      simpa [map_sum] using hs (σ⁻¹ a)
    · have hmem' : p (σ⁻¹ a) ∈ T := (hT _).2 (by rwa [hp])
      refine Finset.prod_eq_zero hmem' ((solidAngleForm _).map_coord_zero 1 ?_)
      show L _ (Function.update w a _ (σ (p (p (σ⁻¹ a))))) = 0
      rw [hp, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Function.update_self]
      exact hs _
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single a] at h0
  · rwa [Function.update_eq_self] at h0
  · exact fun b _ hb => (pairForm hp hT y L).map_update_self _ (Ne.symm hb)
  · exact fun h => absurd ha h

variable {t s : ℕ}

/-- The velocity of the head of an edge less that of its tail. -/
def edgeVelocity (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s)) :
    (Fin t ⊕ Fin s → Space) →ₗ[ℝ] Space :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin t ⊕ Fin s => Space) (Diagram.vertexOf (D.pair h))) -
    LinearMap.proj (Diagram.vertexOf h)

/-- The pairing of the halves of the edges is an involution. -/
theorem pair_involutive (D : Diagram (Fin t) (Fin s)) : Function.Involutive D.pair :=
  D.pair_pair

/-- A choice of directions contains one half of each edge. -/
theorem mem_iff_pair_notMem {D : Diagram (Fin t) (Fin s)}
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    ∀ h, h ∈ T ↔ D.pair h ∉ T :=
  hT

/-- The value of the direction forms is a multiple of the antisymmetrised product. -/
theorem directionFormValue_eq_pairForm (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (q : Fin t ⊕ Fin s → Space) (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space) :
    D.directionFormValue T q w = ((2 : ℝ) ^ T.card)⁻¹ * pairForm (pair_involutive D)
      (mem_iff_pair_notMem hT)
      (fun h => q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h)) (edgeVelocity D) w := by
  rw [Diagram.directionFormValue]
  refine congrArg (((2 : ℝ) ^ T.card)⁻¹ * ·) ?_
  exact (pairForm_apply (pair_involutive D) (mem_iff_pair_notMem hT)
    (fun h => q (Diagram.vertexOf (D.pair h)) - q (Diagram.vertexOf h)) (edgeVelocity D) w).symm

/-- The solid angle form at `c G` on `c A + a G` and `c B + b G` is its value at `G` on `A`
and `B`, for positive `c`. -/
theorem solidAngleForm_rescale {c : ℝ} (hc : 0 < c) (a b : ℝ) (G A B : Space) :
    solidAngleForm (c • G) ![c • A + a • G, c • B + b • G] = solidAngleForm G ![A, B] := by
  have key : spaceVolume ![c • G, c • A + a • G, c • B + b • G] =
      c ^ 3 * spaceVolume ![G, A, B] := by
    have h0 : ∀ X : Space, spaceVolume ![G, G, X] = 0 :=
      fun X => spaceVolume.map_eq_zero_of_eq ![G, G, X] (i := 0) (j := 1) rfl (by decide)
    have h0' : ∀ X : Space, spaceVolume ![G, X, G] = 0 :=
      fun X => spaceVolume.map_eq_zero_of_eq ![G, X, G] (i := 0) (j := 2) rfl (by decide)
    have e0 : ∀ (r : ℝ) (X Y Z : Space), spaceVolume ![r • X, Y, Z] =
        r * spaceVolume ![X, Y, Z] := fun r X Y Z => spaceVolume.vecCons_smul ![Y, Z] r X
    have u1 : ∀ X Y Z v : Space, Function.update ![X, Y, Z] 1 v = ![X, v, Z] := fun X Y Z v => by
      ext i; fin_cases i <;> simp
    have u2 : ∀ X Y Z v : Space, Function.update ![X, Y, Z] 2 v = ![X, Y, v] := fun X Y Z v => by
      ext i; fin_cases i <;> simp
    have e1 : ∀ (r : ℝ) (X Y Z W : Space), spaceVolume ![X, r • Y + W, Z] =
        r * spaceVolume ![X, Y, Z] + spaceVolume ![X, W, Z] := fun r X Y Z W => by
      have h := (spaceVolume.map_update_add ![X, Y, Z] 1 (r • Y) W).trans
        (congrArg (· + _) (spaceVolume.map_update_smul ![X, Y, Z] 1 r Y))
      rwa [u1, u1, u1, smul_eq_mul] at h
    have e2 : ∀ (r : ℝ) (X Y Z W : Space), spaceVolume ![X, Y, r • Z + W] =
        r * spaceVolume ![X, Y, Z] + spaceVolume ![X, Y, W] := fun r X Y Z W => by
      have h := (spaceVolume.map_update_add ![X, Y, Z] 2 (r • Z) W).trans
        (congrArg (· + _) (spaceVolume.map_update_smul ![X, Y, Z] 2 r Z))
      rwa [u2, u2, u2, smul_eq_mul] at h
    have f1 : ∀ Z : Space, spaceVolume ![G, a • G, Z] = 0 := fun Z => by
      have := e1 a G G Z 0
      rwa [add_zero, h0, mul_zero, zero_add, show spaceVolume ![G, 0, Z] = 0 from
        spaceVolume.map_coord_zero 1 rfl] at this
    have f2 : spaceVolume ![G, A, b • G] = 0 := by
      have := e2 b G A G 0
      rwa [add_zero, h0', mul_zero, zero_add, show spaceVolume ![G, A, 0] = 0 from
        spaceVolume.map_coord_zero 2 rfl] at this
    rw [e0, e1, f1, e2, f2]
    ring
  simp only [solidAngleForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change (4 * Real.pi * ‖c • G‖ ^ 3)⁻¹ * spaceVolume ![c • G, c • A + a • G, c • B + b • G] =
    (4 * Real.pi * ‖G‖ ^ 3)⁻¹ * spaceVolume ![G, A, B]
  rw [key, norm_smul, Real.norm_of_nonneg hc.le]
  field_simp

/-- The solid angle form as a quotient. -/
theorem solidAngleForm_apply (G A B : Space) :
    solidAngleForm G ![A, B] = (4 * Real.pi * ‖G‖ ^ 3)⁻¹ * spaceVolume ![G, A, B] :=
  rfl

end Jacobi.Convergence
