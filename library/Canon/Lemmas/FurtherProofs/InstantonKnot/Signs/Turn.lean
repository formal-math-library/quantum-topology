/-
Isomorphisms between families of operators turn orientations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OrientationExists
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Symmetries turn orientations

Isomorphisms of the unknowns and of the values may carry an operator of one family to an operator of
another family, or of the same one.  They carry invertible operators with further unknowns and
equations along, and their signs change by a common sign.

## Main definitions

* `FurtherProofs.InstantonKnot.carried a b S`: the operator `S`, carried over by `a` and `b`.
* `FurtherProofs.InstantonKnot.Orientation.comap o hf`: the orientation of a part of a family.
* `FurtherProofs.InstantonKnot.Orientation.IsTurned o o' z z' a b s`: the isomorphisms turn `o`
  at `z` into `s` times `o'` at `z'`.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.exists_isTurned`: there is such a sign.
* `FurtherProofs.InstantonKnot.Orientation.sign_eq_of_continuous`: signs are constant along
  connected families of invertible operators.
* `FurtherProofs.InstantonKnot.Orientation.sign_onSecond`: changes of the further unknowns and
  equations.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

variable {E F E' F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A Fredholm operator is the corner of an invertible operator with finitely many further unknowns
and equations. -/
theorem exists_corner_eq [CompleteSpace E] [CompleteSpace F] {T : E →L[ℝ] F} (hT : IsFredholm T) :
    ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = T ∧ S.IsInvertible := by
  obtain ⟨p, q, b, c, -, -, h⟩ := exists_isInvertible_stabilised hT (D := ⊤) dense_univ (D' := ⊤)
    fun _ _ h => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => h φ trivial
  refine ⟨p, q, _, ?_, h⟩
  ext x
  simp [stabilised_apply]

/-- The operator `S`, carried over by isomorphisms of the unknowns and of the values. -/
def carried (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S : E × U →L[ℝ] F × W) : E' × U →L[ℝ] F' × W :=
  (b : F →L[ℝ] F').prodMap (.id ℝ W) ∘L S ∘L (a.symm : E' →L[ℝ] E).prodMap (.id ℝ U)

variable {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}

theorem corner_carried (S : E × U →L[ℝ] F × W) :
    corner (carried a b S) = b ∘L corner S ∘L a.symm := by
  ext x
  simp [carried]

theorem isInvertible_carried {S : E × U →L[ℝ] F × W} (hS : S.IsInvertible) :
    (carried a b S).IsInvertible :=
  ContinuousLinearMap.IsInvertible.comp ⟨b.prodCongr (.refl ℝ W), rfl⟩
    (hS.comp ⟨a.symm.prodCongr (.refl ℝ U), rfl⟩)

/-- A change of the further numbers. -/
def onSecond (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (γ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) : X × (Fin n → ℝ) →L[ℝ] X × (Fin n → ℝ) :=
  (ContinuousLinearMap.id ℝ X).prodMap (γ : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)

private theorem relSign_onSecond (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (γ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    (onSecond X γ).IsInvertible ∧ onSecond X γ - .id ℝ _ ∈ approximable _ _ ∧
      relSign (.id ℝ _) (onSecond X γ) = SignType.sign (LinearMap.det γ.toLinearMap) := by
  have h1 : (γ : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) - .id ℝ _ ∈ approximable _ _ :=
    mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  have h2 : (ContinuousLinearMap.id ℝ X) - .id ℝ X ∈ approximable X X := by
    rw [sub_self]
    exact zero_mem _
  have hid : (ContinuousLinearMap.id ℝ X).IsInvertible := ⟨.refl ℝ X, rfl⟩
  have hγ : (γ : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).IsInvertible := ⟨γ, rfl⟩
  refine ⟨hid.prodMap hγ, prodMap_mem_approximable h2 h1, ?_⟩
  have hid' : (ContinuousLinearMap.id ℝ (Fin n → ℝ)).IsInvertible := ⟨.refl ℝ _, rfl⟩
  exact (relSign_prodMap hid hid h2 hid' hγ h1).trans (by
    rw [relSign_self, one_mul, relSign_id_eq hγ]
    rfl)

namespace Orientation

variable {Z Z' Y : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace Y]
  {D : Z → E →L[ℝ] F} {D' : Z' → E' →L[ℝ] F'} {o : Orientation D} {o' : Orientation D'}
  {z : Z} {z' : Z'} {p q p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {s : ℤ}

/-- The orientation of a part of the family, or of a family which is mapped to it. -/
def comap (o : Orientation D) {f : Y → Z} (hf : Continuous f) : Orientation fun y => D (f y) where
  sign y := o.sign (f y)
  sign_eq_one_or := o.sign_eq_one_or
  sign_eq_mul_relSign := o.sign_eq_mul_relSign
  eventually_sign_eq h hS :=
    ((hf.comp continuous_fst).prodMk continuous_snd).continuousAt.eventually
      (o.eventually_sign_eq h hS)

theorem sign_mul_self (o : Orientation D) (h : corner S = D z) (hS : S.IsInvertible) :
    o.sign z S * o.sign z S = 1 := by
  rcases o.sign_eq_one_or h hS with h1 | h1 <;> simp [h1]

/-- The isomorphisms `a` and `b` carry the operator at `z` to that at `z'`, and turn the orientation
`o` into `s` times the orientation `o'`. -/
structure IsTurned (o : Orientation D) (o' : Orientation D') (z : Z) (z' : Z') (a : E ≃L[ℝ] E')
    (b : F ≃L[ℝ] F') (s : ℤ) : Prop where
  apply_eq (x : E) : D' z' (a x) = b (D z x)
  sign_carried {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S = D z →
    S.IsInvertible → o'.sign z' (carried a b S) = s * o.sign z S

omit [TopologicalSpace Z] [TopologicalSpace Z'] in
theorem corner_carried_eq (h : ∀ x, D' z' (a x) = b (D z x)) (hS : corner S = D z) :
    corner (carried a b S) = D' z' := by
  rw [corner_carried, hS]
  ext x
  simp [← h]

variable [CompleteSpace E] [CompleteSpace F]

/-- One invertible operator tells the sign. -/
theorem isTurned_of_sign_eq (h : ∀ x, D' z' (a x) = b (D z x)) (hS : corner S = D z)
    (hSi : S.IsInvertible) (hs : o'.sign z' (carried a b S) = s * o.sign z S) :
    o.IsTurned o' z z' a b s := by
  refine ⟨h, fun {m n T} hT hTi => ?_⟩
  have h1 : corner T - corner S ∈ approximable E F := by
    rw [hT, hS, sub_self]
    exact zero_mem _
  rw [o'.sign_eq_mul_relSign (corner_carried_eq h hS) (corner_carried_eq h hT)
    (isInvertible_carried hSi) (isInvertible_carried hTi), hs,
    o.sign_eq_mul_relSign hS hT hSi hTi, mul_assoc]
  congr 2
  exact sign_comp_prodMap hSi hTi h1 ⟨a.symm, rfl⟩ ⟨b, rfl⟩

/-- **Isomorphisms turn an orientation** by a sign. -/
theorem exists_isTurned (o : Orientation D) (o' : Orientation D') (h : ∀ x, D' z' (a x) = b (D z x))
    (hD : IsFredholm (D z)) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ o.IsTurned o' z z' a b s := by
  obtain ⟨p, q, S, hS, hSi⟩ := exists_corner_eq hD
  refine ⟨o'.sign z' (carried a b S) * o.sign z S, ?_, isTurned_of_sign_eq h hS hSi ?_⟩
  · rcases o'.sign_eq_one_or (corner_carried_eq h hS) (isInvertible_carried hSi) with h1 | h1 <;>
      rcases o.sign_eq_one_or hS hSi with h2 | h2 <;> simp [h1, h2]
  · rw [mul_assoc, o.sign_mul_self hS hSi, mul_one]

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Signs are constant along connected families** of invertible operators. -/
theorem sign_eq_of_continuous [PreconnectedSpace Y] (o : Orientation D) {f : Y → Z}
    (hf : Continuous f) {R : Y → E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hR : Continuous R)
    (hc : ∀ y, corner (R y) = D (f y)) (hi : ∀ y, (R y).IsInvertible) (y y' : Y) :
    o.sign (f y) (R y) = o.sign (f y') (R y') :=
  IsLocallyConstant.apply_eq_of_preconnectedSpace ((IsLocallyConstant.iff_eventually_eq _).2
    fun y => ((hf.prodMk hR).continuousAt.eventually (o.eventually_sign_eq (hc y) (hi y))).mono
      fun x hx => hx (hc x)) y y'

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Changes of the further unknowns and equations** multiply signs by those of determinants. -/
theorem sign_onSecond (o : Orientation D) (hS : corner S = D z) (hSi : S.IsInvertible)
    (α : (Fin p → ℝ) ≃L[ℝ] (Fin p → ℝ)) (β : (Fin q → ℝ) ≃L[ℝ] (Fin q → ℝ)) :
    o.sign z (onSecond F β ∘L S ∘L onSecond E α) =
      SignType.sign (LinearMap.det α.toLinearMap) * SignType.sign (LinearMap.det β.toLinearMap) *
        o.sign z S := by
  have h0 : corner (onSecond F β ∘L S ∘L onSecond E α) = corner S := by
    ext x
    simp [onSecond]
  obtain ⟨hA, hA1, hA2⟩ := relSign_onSecond E α
  obtain ⟨hB, hB1, hB2⟩ := relSign_onSecond F β
  rw [← hA2, ← hB2]
  generalize onSecond E α = A at *
  generalize onSecond F β = B at *
  have h1 : (S ∘L A).IsInvertible := hSi.comp hA
  have h2 : (B ∘L S ∘L A).IsInvertible := hB.comp h1
  have hSA : S ∘L A - S ∈ approximable _ _ := by
    have := comp_mem_approximable S hA1
    rwa [ContinuousLinearMap.comp_sub] at this
  have hBS : B ∘L S ∘L A - S ∘L A ∈ approximable _ _ := by
    have := mem_approximable_comp hB1 (S ∘L A)
    rwa [ContinuousLinearMap.sub_comp] at this
  have h3 : B ∘L S ∘L A - S ∈ approximable _ _ := by
    have := add_mem hBS hSA
    rwa [sub_add_sub_cancel] at this
  have h4 := relSign_comp_left hSi (.id ℝ _) A
  have h5 := relSign_comp_right (S := .id ℝ (F × (Fin q → ℝ))) ⟨.refl ℝ _, rfl⟩ hB hB1 h1
  rw [ContinuousLinearMap.comp_id] at h4
  rw [ContinuousLinearMap.id_comp] at h5
  have h6 : relSign (padded S) (padded (B ∘L S ∘L A)) = relSign S (B ∘L S ∘L A) :=
    sign_eq_relSign hSi h2 h3
  rw [o.sign_eq_mul_relSign hS (h0.trans hS) hSi h2, h6, ← relSign_mul_relSign hSi h1 h2 hSA hBS,
    h4, h5, mul_comm]

end Orientation

end FurtherProofs.InstantonKnot
