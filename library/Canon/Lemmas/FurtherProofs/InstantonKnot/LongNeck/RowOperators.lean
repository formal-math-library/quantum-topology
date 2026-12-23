/-
Operators which are glued over three pieces with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CommonBounds

/-!
# Glued operators on three pieces

Three pieces are joined in two necks.  Invertible operators over the pieces are glued to an operator
over the whole.  If both necks are long, then it is invertible, whatever their lengths are.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.exists_forall_isInvertible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  [MeasurableSpace M₂₃] [BorelSpace M₂₃] [SigmaCompactSpace M₂₃] [T2Space M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  [MeasurableSpace M₁] [BorelSpace M₁] [SigmaCompactSpace M₁] [T2Space M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  [MeasurableSpace M₂] [BorelSpace M₂] [SigmaCompactSpace M₂] [T2Space M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  [MeasurableSpace M₃] [BorelSpace M₃] [SigmaCompactSpace M₃] [T2Space M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  {η η' κ κ' : Type} [Finite η] [Finite η'] [Finite κ] [Finite κ'] {K : η → SliceDatum J}
  {K' : η' → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {P : Family F Unit} {P₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit} {P₂ : Family F₂ Unit}
  {P₃ : Family F₃ Unit} {S₁ : Slab a} {S₂ : Slab b} {t : ℝ}
  {b₁ : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {b₂ : ∀ k, {B // (Sum.elim K' K k).term.IsCritical B}}
  {b₃ : ∀ k, {B // (Sum.elim K' N' k).term.IsCritical B}}
  {Z₁ : M₁ → FormSpace} {Z₂ : M₂ → FormSpace} {Z₃ : M₃ → FormSpace} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
  {V₁ : F₁.imaginaryForms.jets × (Fin p₁ → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T₁.volume × (Fin q₁ → ℝ)}
  {V₂ : F₂.imaginaryForms.jets × (Fin p₂ → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T₂.volume × (Fin q₂ → ℝ)}
  {V₃ : F₃.imaginaryForms.jets × (Fin p₃ → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T₃.volume × (Fin q₃ → ℝ)}
  {K₁ : Set M₁} {K₂ : Set M₂} {K₃ : Set M₃}
  (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
  (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)
  (ht : 0 < t) (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t) (hS₂ : t ≤ S₂.lower)
  (hS₂' : S₂.upper ≤ 2 * b - t) (sD₂ : D.IsSliceHalfAt W₂ t P₂₃ () P₂ ())
  (sD₃ : D.swap.IsSliceHalfAt W₃ t P₂₃ () P₃ ()) (sC₁ : C.IsSliceHalfAt W₁ t P () P₁ ())
  (sC : C.swap.IsSliceHalfAt W₂₃ t P () P₂₃ ())
  (hZ₁ : W₁.IsConstant b₁ Z₁) (hZ₂ : W₂.IsConstant b₂ Z₂) (hZ₃ : W₃.IsConstant b₃ Z₃)
  (hb : ∀ k, b₁ (.inl k) = b₂ (.inr k)) (hb' : ∀ k, b₂ (.inl k) = b₃ (.inl k))
  (c₁ : corner V₁ = P₁.operator () Z₁) (c₂ : corner V₂ = P₂.operator () Z₂)
  (c₃ : corner V₃ = P₃.operator () Z₃) (l₁ : LivesIn K₁ V₁) (l₂ : LivesIn K₂ V₂)
  (l₃ : LivesIn K₃ V₃) (k₁ : ∀ x ∈ K₁, s₁ x < a / 2 ∧ s₁ x < S₁.lower)
  (k₂ : ∀ x ∈ K₂, s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper)
  (k₂' : ∀ x ∈ K₂, t₂ x < b / 2 ∧ t₂ x < S₂.lower)
  (k₃ : ∀ x ∈ K₃, s₃ x < b / 2 ∧ s₃ x < 2 * b - S₂.upper)
include h hA hA' hB hB' hC hC' hD hD' ht hS₁ hS₁' hS₂ hS₂' sD₂ sD₃ sC₁ sC hZ₁ hZ₂ hZ₃ hb hb' c₁ c₂
  c₃ l₁ l₂ l₃ k₁ k₂ k₂' k₃

/-- The operators over all three pieces are invertible if both necks are long. -/
private theorem isInvertible_of_le {n n' k : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (i₁ : IsInvertibleBy V₁ (max k (2 * k ^ 3))) (i₂ : IsInvertibleBy V₂ k)
    (i₃ : IsInvertibleBy V₃ k) (hk : 4 ≤ k) (hr : 8 * neckSlope ≤ a + n / 2 - t)
    (hkr : 640 * (max k (2 * k ^ 3)) ^ 2 * neckSlope * symbolBound ≤ a + n / 2 - t)
    (hr' : 8 * neckSlope ≤ b + n' / 2 - t)
    (hkr' : 640 * k ^ 2 * neckSlope * symbolBound ≤ b + n' / 2 - t) :
    ((C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
      hC.isIdentification_forms_left).glued
      ((hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)).operator ()
        (C.glue Z₁ (D.glue Z₂ Z₃)))
      (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
        hD.isIdentification_forms_left).glued
          ((hD.longerFamily hD' S₂ hn' P₂₃).operator () (D.glue Z₂ Z₃))
            (together V₃ V₂)) V₁)).IsInvertible := by
  have hG := W₂₃.isEndSystem.isCompact_le 0
  have hGX (x) (hx : x ∉ {x | W₂₃.time x ≤ 0}) : (D.longer S₂ n').toFun x = 1 :=
    hD.longer_eq_one_of_time_pos S₂ hn' hD' x (not_le.1 hx)
  have i := hD.isInvertibleBy_longer hD' S₂ hn' ht hS₂ hS₂' sD₂ sD₃
    (Q := hD.longerFamily hD' S₂ hn' P₂₃) ⟨rfl, fun _ => rfl⟩ hG hGX hb' hZ₂ hZ₃ c₂ c₃ i₂ i₃ l₂ l₃
    k₂' k₃ hk hr' hkr' (hL := hD.isIdentification_forms_left)
    (hR := hD.isIdentification_forms_right)
  have l := hD.livesIn_longer S₂ hn' hG hGX l₂ l₃ k₂' k₃ (D.glue Z₂ Z₃)
    (Q := hD.longerFamily hD' S₂ hn' P₂₃) (hL := hD.isIdentification_forms_left)
    (hR := hD.isIdentification_forms_right) rfl
  have e := h.isSliceHalfAt_right (S₂ := S₂) hn' ht.le hA hA' hD hD' sC sC₁
  have g : (A.longer S₂ n').components (C.glue Z₁ (D.glue Z₂ Z₃)) = C.glue Z₁ (D.glue Z₂ Z₃) := by
    rw [← h.glue_glue]
    exact hA.components_glue (fun k => hb' k) (hB'.isConstant_glue_swap hB hb hZ₁ hZ₂) hZ₃ S₂ hn'
  refine (h.isStretchedRight S₂ hB.isEndTime_right hn' hD.isEndTime_left).isInvertible_glued hC hC'
    S₁ hn ht hS₁ hS₁' (hA.longer_eq_one_of_time_pos S₂ hn' hA')
    (hD.longer_eq_one_of_time_pos S₂ hn' hD') (P₀ := hA.longerFamily hA' S₂ hn' P)
    (P₀'' := hD.longerFamily hD' S₂ hn' P₂₃)
    (Q := hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)) e.1 e.2 ⟨rfl, fun _ => rfl⟩ hb
    hZ₁ (hD'.isConstant_glue hD hb' hZ₂ hZ₃) (hD.components_glue hb' hZ₂ hZ₃ S₂ hn') g c₁
    Pieces.corner_glued rfl i₁ ?_ l₁ (K'' := D.right '' K₃ ∪ D.left '' K₂) ?_ k₁ ?_
    (hk.trans (le_max_left _ _)) hr hkr
  · exact i.mono (le_max_right _ _)
  · exact l
  · exact h.time_lt_right (ht.trans_le (by linarith)) (fun x hx => (k₃ x hx).1) k₂
      fun x hx => (k₂' x hx).1

/-- **Both necks are long**: the operators which are glued over all three pieces are invertible. -/
theorem IsRow.exists_forall_isInvertible (i₁ : V₁.IsInvertible) (i₂ : V₂.IsInvertible)
    (i₃ : V₃.IsInvertible) :
    ∃ R : ℝ, ∀ {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n'), R ≤ n → R ≤ n' →
      ((C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
        hC.isIdentification_forms_left).glued
        ((hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)).operator ()
          (C.glue Z₁ (D.glue Z₂ Z₃)))
        (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
          hD.isIdentification_forms_left).glued
            ((hD.longerFamily hD' S₂ hn' P₂₃).operator () (D.glue Z₂ Z₃))
              (together V₃ V₂)) V₁)).IsInvertible := by
  obtain ⟨k, R, hk, i₁, i₂, i₃, hR⟩ := exists_common_bounds i₁ i₂ i₃ neckSlope symbolBound t
  refine ⟨R, fun hn hn' r r' => ?_⟩
  have h1 := hR a C.pos.le r
  have h2 := hR b A.pos.le r'
  exact isInvertible_of_le h hA hA' hB hB' hC hC' hD hD' ht hS₁ hS₁' hS₂ hS₂' sD₂ sD₃ sC₁ sC hZ₁ hZ₂
    hZ₃ hb hb' c₁ c₂ c₃ l₁ l₂ l₃ k₁ k₂ k₂' k₃ hn hn' i₁ i₂ i₃ hk h1.1 h1.2.2 h2.1 h2.2.1

end FurtherProofs.InstantonKnot.LongNeck
