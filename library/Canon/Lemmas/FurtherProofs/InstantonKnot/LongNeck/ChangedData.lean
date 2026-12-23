/-
Metrics and perturbations on a long neck which are multiplied with functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedHalf

/-!
# Changed data

The metric and the perturbation of a manifold with a long neck are those of the halves.  This stays
so if they are multiplied with functions which correspond, on the manifold and on its halves, and if
they are written in the frames of another metric.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsChangedAt`: the multiples.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.change`: multiples on a half.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.stretchRight`,
  `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.stretchRight_swap`: other metrics on the right
  half.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ₁ Λ' Λ₁' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁'] [NormedSpace ℝ Λ₁']

/-- The metric of the family `Q` for the parameter `m` is that of `P` for the parameter `l`,
multiplied with `g`, and the perturbation is multiplied with `f`. -/
structure Family.IsChangedAt (Q : Family F Λ₁) (m : Λ₁) (P : Family F Λ) (l : Λ)
    (g : M → Matrix (Fin 4) (Fin 4) ℝ) (f : M → ℝ) : Prop where
  metric_eq (y : M) : (Q.metric m).toFun y = g y * (P.metric l).toFun y
  term_eq {A : M → FormSpace} (y : M) : F.IsConnection A → Q.term m A y = f y • P.term l A y

variable {P : Family F Λ} {l : Λ} {Q : Family F Λ₁} {m : Λ₁} {g : M → Matrix (Fin 4) (Fin 4) ℝ}
  {f : M → ℝ}

/-- Changed data in the frames of another metric. -/
theorem Family.IsChangedAt.stretch [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    (h : Q.IsChangedAt m P l g f) {G : T.Stretch} {C : Set M} (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) : (Q.stretch hC hG).IsChangedAt m (P.stretch hC hG) l g f where
  metric_eq y := (congrArg (· * (G.toFun y)⁻¹) (h.metric_eq y)).trans (mul_assoc _ _ _)
  term_eq {A} y hA := by
    rw [← G.components_components_inv A] at hA ⊢
    rw [Q.term_stretch hC hG, P.term_stretch hC hG,
      h.term_eq y ((F.isConnection_components G).1 hA)]

/-- More parameters on which the data do not depend. -/
theorem Family.IsChangedAt.comp {φ : Λ' → Λ₁} (hφ : ContDiff ℝ ∞ φ) {k : Λ'}
    (h : Q.IsChangedAt (φ k) P l g f) : (Q.comp hφ).IsChangedAt k P l g f :=
  ⟨h.metric_eq, h.term_eq⟩

/-- Each family is changed from itself. -/
theorem Family.isChangedAt_refl (P : Family F Λ) (l : Λ) :
    P.IsChangedAt l P l (fun _ => 1) fun _ => 1 :=
  ⟨fun _ => (one_mul _).symm, fun _ _ => (one_smul _ _).symm⟩

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r c d : ℝ}
  {X : LongNeck T' s T'' s' T r} {P' : Family F' Λ'} {l' : Λ'} {Q' : Family F' Λ₁'} {m' : Λ₁'}

/-- **Changed data on one half.** -/
theorem IsHalfAt.change (h : X.IsHalfAt c P l P' l') (hQ : Q.IsChangedAt m P l g f)
    {g' : L → Matrix (Fin 4) (Fin 4) ℝ} {f' : L → ℝ} (hQ' : Q'.IsChangedAt m' P' l' g' f')
    (hcd : c ≤ d) (hgf : ∀ x, s x < 2 * r - d → g (X.left x) = g' x ∧ f (X.left x) = f' x) :
    X.IsHalfAt d Q m Q' m' where
  metric_eq {x} hx := by
    rw [hQ.metric_eq, hQ'.metric_eq, (hgf x hx).1, (h.mono hcd).metric_eq hx]
  term_eq {A A' x} hA hA' hx hAA' := by
    rw [hQ.term_eq _ hA, hQ'.term_eq _ hA', (hgf x hx).2, (h.mono hcd).term_eq hA hA' hx hAA']

section Frames

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {G : T.Stretch}
  {G' : T''.Stretch} (hX : X.IsStretchedRight G G') (hc : 0 ≤ c) (hcr : c < r) {C : Set M}
  (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1)
include hc hcr

/-- **The left half** does not feel that the metric changes on the right one. -/
theorem IsHalfAt.stretchRight (h : X.IsHalfAt c P l P' l') :
    hX.neck.IsHalfAt c (P.stretch hC hG) l P' l' where
  metric_eq {x} hx := by
    have h1 : x ∈ X.left.source := X.isNeckHalf_left.source_eq.ge (hx.trans_le (by linarith))
    show (P.metric l).toFun (X.left x) * (G.toFun (X.left x))⁻¹ = _
    rw [hX.left x h1, inv_one, mul_one, h.metric_eq hx]
  term_eq {A A' x} hA hA' hx hAA' := by
    rw [← G.components_components_inv A] at hA hAA' ⊢
    rw [P.term_stretch hC hG]
    refine h.term_eq ((F.isConnection_components G).1 hA) hA' hx fun y hy => ?_
    have h1 : y ∈ X.left.source := X.isNeckHalf_left.source_eq.ge <|
      ((le_max_right _ _).trans_eq hy).trans_lt (max_lt (by linarith) (by linarith))
    exact (G.components_of_eq_one _ (hX.left y h1)).symm.trans (hAA' y hy)

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] in
/-- **The right half**, where the metric changes. -/
theorem IsHalfAt.stretchRight_swap [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
    {Λ'' : Type*} [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P'' : Family F'' Λ''} {l'' : Λ''}
    (h : X.swap.IsHalfAt c P l P'' l'') {C' : Set R} (hC' : IsCompact C')
    (hG' : ∀ x ∉ C', G'.toFun x = 1) :
    hX.neck.swap.IsHalfAt c (P.stretch hC hG) l (P''.stretch hC' hG') l'' where
  metric_eq {x} hx := by
    have h1 : x ∈ X.right.source := X.isNeckHalf_right.source_eq.ge (hx.trans_le (by linarith))
    exact congrArg₂ (fun B B' : Matrix (Fin 4) (Fin 4) ℝ => B * B'⁻¹) (h.metric_eq hx)
      (hX.right x h1)
  term_eq {A A'' x} hA hA'' hx hAA'' := by
    rw [← G.components_components_inv A] at hA hAA'' ⊢
    rw [← G'.components_components_inv A''] at hA'' hAA'' ⊢
    rw [P.term_stretch hC hG, P''.term_stretch hC' hG']
    refine h.term_eq ((F.isConnection_components G).1 hA) ((F''.isConnection_components G').1 hA'')
      hx fun y hy => ?_
    have h1 : y ∈ X.right.source := X.isNeckHalf_right.source_eq.ge <|
      ((le_max_right _ _).trans_eq hy).trans_lt (max_lt (by linarith) (by linarith))
    have h2 := hAA'' y hy
    rw [G.components_components_inv, G'.components_components_inv] at h2
    exact congrArg₂ (fun (B : Matrix (Fin 4) (Fin 4) ℝ) (a : FormSpace) =>
      (WithLp.toLp 2 fun i => ∑ j, B⁻¹ i j • a j : FormSpace)) (hX.right y h1) h2

end Frames

end LongNeck

end FurtherProofs.InstantonKnot
