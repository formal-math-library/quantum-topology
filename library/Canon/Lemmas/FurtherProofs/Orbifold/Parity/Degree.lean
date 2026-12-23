/-
The indices of connections on a cylinder with exponential limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cocycle
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Near

/-!
# Degrees of critical connections

The classes of critical connections of a closed three-orbifold have degrees modulo four, or modulo
two if it has vertices.  The index of the linearised equation at a connection on the cylinder which
tends exponentially to critical connections is the difference of their degrees.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsIndexDegree`: degrees modulo `ν`.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_isIndexDegree`: degrees exist.
* `FurtherProofs.Orbifold.SliceDatum.IsIndexDegree.index_eq`: connections with exponential
  limits.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] (N : SliceDatum J) {ν : ℕ}

/-- The connection `A` on the cylinder tends exponentially to `X` at the times `s`. -/
def TendsExp (A : ℝ × N.Slice → FormSpace) (X : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (s : Set ℝ) : Prop :=
  ∃ K : ℝ, ∃ δ > 0, ∀ t ∈ s, ∀ y, ‖A (t, y) - liftForm (X y)‖ ≤ K * Real.exp (-δ * |t|)

variable {N} in
/-- A connection with exponential limits is near each one which is constant far out. -/
private theorem isNear_of_tendsExp {A A₀ : ℝ × N.Slice → FormSpace}
    {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : N.bundle.cylinder.IsConnection A)
    (hA₀ : N.bundle.cylinder.IsConnection A₀) (hX : N.TendsExp A X (Iic 0))
    (hY : N.TendsExp A Y (Ici 0)) (h1 : ∀ t y, t < -2 → A₀ (t, y) = liftForm (X y))
    (h2 : ∀ t y, 2 < t → A₀ (t, y) = liftForm (Y y)) : N.frame.cylinder.IsNear A A₀ := by
  obtain ⟨K, δ, hδ, hK⟩ := hX
  obtain ⟨K', δ', hδ', hK'⟩ := hY
  refine QuaternionBundle.isNear_of_exp hA hA₀ (K := max |K| |K'|) (R := 3) (lt_min hδ hδ')
    fun t y ht => ?_
  have he {c d : ℝ} (hc : c ≤ max |K| |K'|) (hd : min δ δ' ≤ d) :
      c * Real.exp (-d * |t|) ≤ max |K| |K'| * Real.exp (-min δ δ' * |t|) :=
    mul_le_mul hc (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hd) (abs_nonneg t)))
      (Real.exp_pos _).le ((abs_nonneg K).trans (le_max_left _ _))
  rcases le_abs.1 ht with ht | ht
  · rw [h2 t y (by linarith)]
    exact (hK' t (mem_Ici.2 (by linarith)) y).trans
      (he ((le_abs_self K').trans (le_max_right _ _)) (min_le_right _ _))
  · rw [h1 t y (by linarith)]
    exact (hK t (mem_Iic.2 (by linarith)) y).trans
      (he ((le_abs_self K).trans (le_max_left _ _)) (min_le_left _ _))

/-- The function `δ` is a degree modulo `ν`: if a connection is constant far out, the index is the
difference of the degrees of its limits. -/
def IsIndexDegree (δ : N.CriticalClass → ZMod ν) : Prop :=
  ∀ ⦃s t : N.CriticalClass⦄ ⦃A : ℝ × N.Slice → FormSpace⦄ ⦃R : ℝ⦄ ⦃C : ℝ≥0⦄
    (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
      (∀ k, (N.cylinder.toEnd k).IsConstantAfter A (limits s t k) R) →
        ((N.perturbation.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod ν) = δ s - δ t

variable {N} in
private theorem isRegular_ends (hN : N.term.IsRegular) (k : Fin 1 ⊕ Fin 1) :
    (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
  rcases k with k | k <;> exact hN

/-- **Degrees exist** modulo the index which is lost in bubbles. -/
theorem exists_isIndexDegree (hN : N.term.IsRegular) (h : HasIndexStep ν J N.Slice) (hν : ν ∣ 4) :
    ∃ δ : N.CriticalClass → ZMod ν, N.IsIndexDegree δ := by
  obtain ⟨-, c, -, hc, hc', -⟩ := N.cylinder.exists_hasIndices (isRegular_ends hN)
    (N.isAdapted_family Unit) (Q := Sum.rec (fun _ => N.perturbation) fun _ => N.perturbation)
    fun k => by rcases k with k | k <;> exact N.isAdapted_family Unit
  exact exists_degree h hν (hc' (.inl 0)) fun s t A R C hA hb hC h => hc (.inl 0) hA hb hC h

variable {N} in
/-- The index at a connection with exponential limits is the difference of the degrees of the
limits. -/
theorem IsIndexDegree.index_eq {δ : N.CriticalClass → ZMod ν} (hδ : N.IsIndexDegree δ)
    (hN : N.term.IsRegular) {X Y : {b // N.term.IsCritical b}} {A : ℝ × N.Slice → FormSpace}
    {C : ℝ≥0} (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ y, ‖A y‖ ≤ K)
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) (hX : N.TendsExp A X.1 (Iic 0))
    (hY : N.TendsExp A Y.1 (Ici 0)) :
    (N.perturbation.sliceDeriv hA hb hC 0).IsFredholm ∧
      ((N.perturbation.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod ν) = δ ⟦X⟧ - δ ⟦Y⟧ := by
  obtain ⟨A₀, hA₀, h1, h2⟩ := N.exists_isConnection_cylinder X.2.1 Y.2.1
  have h3 (k : Fin 1 ⊕ Fin 1) : (N.cylinder.toEnd k).IsConstantAfter A₀ (limits ⟦X⟧ ⟦Y⟧ k) 3 := by
    rcases k with k | k
    · exact ⟨X, rfl, fun t z ht => h1 (t + -1) z (by linarith [show 3 < -1 * t from ht])⟩
    · exact ⟨Y, rfl, fun t z ht => h2 (t + 1) z (by linarith [show 3 < 1 * t from ht])⟩
  have h4 := N.cylinder.exists_norm_le hA₀ h3
  obtain ⟨h5, h6⟩ := N.cylinder.isFredholm_sliceDeriv (N.isAdapted_family Unit) (isRegular_ends hN)
    hA₀ h3 hA hb h4 hC (isNear_of_tendsExp hA hA₀ hX hY h1 h2)
  exact ⟨h5, (congrArg Int.cast h6).trans (hδ hA₀ h4 hC h3)⟩

end FurtherProofs.Orbifold.SliceDatum
