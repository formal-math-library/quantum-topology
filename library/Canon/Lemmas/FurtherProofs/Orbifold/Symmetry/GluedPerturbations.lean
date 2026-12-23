/-
Automorphisms which keep perturbations on long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PartAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Automorphisms which keep glued perturbations

On the halves of a long neck perturbations are given, and automorphisms keep them.  Then the glued
perturbation is kept by an automorphism which is the given one on both halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsGluedProblem.keeps`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {Λ Λ' Λ'' Φ Φ' Φ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {X : LongNeck T' s T'' s' T r} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
  (h : F.IsTurn F U b) {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b' : L → FormSpace} (h' : F'.IsTurn F' U' b')
  (hU' : ∀ x ∈ X.left.source, lift x ∈ (regular : Set (Cover I₁ L)) → U (X.left x) = U' x)

include h hU' in
/-- The half problem. -/
private theorem keeps_left {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ' Φ'}
    {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} (hX : X.IsHalfProblem P P' π ϖ) {l : Λ}
    (hk : h'.Keeps (P'.term (π l))) {A : M → FormSpace} (hA : F.IsConnection A) {x : L}
    (hx : x ∈ X.left.source) : P.term l (h.carry A) (X.left x) =
      formMap 1 ((U (X.left x)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A (X.left x)) := by
  have h1 {y : L} (hy : y ∈ X.left.source) : U (X.left y) = U' y ∧ b (X.left y) = b' y :=
    ⟨h.isBundleMap.apply_eq_of_regular h'.isBundleMap hX.isIdentification hU' hy,
      h.isBundleMap.shift_eq_of_regular h'.isBundleMap hX.isIdentification hU' hy⟩
  have hx' : s x < 2 * r := X.isNeckHalf_left.source_eq.subset hx
  have hr : max 0 (s x) < 2 * r := max_lt (by linarith [X.pos]) hx'
  obtain ⟨A', hA', h2⟩ := QuaternionBundle.exists_isConnection_comp hX.isIdentification hA
    (isClosed_le X.isNeckTime_left.contMDiff.continuous (continuous_const (y := max 0 (s x))))
    fun y (hy : s y ≤ max 0 (s x)) => X.isNeckHalf_left.source_eq.ge (hy.trans_lt hr)
  have h3 {y : L} (hy : max 0 (s y) = max 0 (s x)) :
      y ∈ X.left.source ∧ A (X.left y) = A' y := by
    have h4 : s y ≤ max 0 (s x) := (le_max_right _ _).trans hy.le
    exact ⟨X.isNeckHalf_left.source_eq.ge (h4.trans_lt hr), (h2 y h4).self_of_nhds.symm⟩
  rw [hX.term_eq l (h.isConnection_carry.2 hA) (h'.isConnection_carry.2 hA') hx' fun y hy => ?_,
    hk A' hA' x, hX.term_eq l hA hA' hx' fun y hy => (h3 hy).2, (h1 hx).1]
  obtain ⟨h4, h5⟩ := h3 hy
  rw [h.carry_apply, h'.carry_apply, (h1 h4).1, (h1 h4).2, h5]

include hU' in
/-- **Automorphisms keep a glued perturbation** if they keep the perturbations of the halves. -/
theorem IsGluedProblem.keeps [I₂.Boundaryless] [T2Space R]
    {P : Problem F.theory (Λ' × Λ'') (Φ' × Φ'')} {P' : Problem F'.theory Λ' Φ'}
    {P'' : Problem F''.theory Λ'' Φ''} (hX : X.IsGluedProblem P P' P'')
    {U'' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b'' : R → FormSpace} (h'' : F''.IsTurn F'' U'' b'')
    (hU'' : ∀ x ∈ X.right.source, lift x ∈ (regular : Set (Cover I₂ R)) → U (X.right x) = U'' x)
    {l : Λ' × Λ''} (hk' : h'.Keeps (P'.term l.1)) (hk'' : h''.Keeps (P''.term l.2)) :
    h.Keeps (P.term l) := fun A hA y => by
  by_cases hy : X.time y < r
  · obtain ⟨x, hx, rfl⟩ := X.left.image_source_eq_target.superset
      (X.isNeckHalf_left.target_eq.superset hy)
    exact keeps_left h h' hU' hX.left hk' hA hx
  · obtain ⟨x, hx, rfl⟩ := X.right.image_source_eq_target.superset
      (X.isNeckHalf_right.target_eq.superset (show -X.time y < r by linarith [X.pos]))
    exact keeps_left (X := X.swap) h h'' hU'' hX.right hk'' hA hx

end FurtherProofs.Orbifold.LongNeck
