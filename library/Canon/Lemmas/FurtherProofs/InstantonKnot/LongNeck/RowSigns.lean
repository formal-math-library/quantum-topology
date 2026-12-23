/-
The signs of the necks between three pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CommonSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EarlyBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LengthSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PaddedGlueing

/-!
# Signs of necks in two orders

Three pieces are joined in two necks, in two orders.  Each neck has a sign, which compares the signs
of the operators over its halves with that of the glued operator.  The product of the signs of the
necks is the same for both orders, since both of them glue the same operators over the pieces.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.eventually_mul_eq`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle.Ends

/-- The signs of the necks do not depend on those of the pieces. -/
private theorem mul_eq_mul_of_eq {p₁ q₁ p₂ q₂ p₃ : ℕ} {e₁ e₂ e₃ α β γ δ : ℤ} (h₁ : e₁ ≠ 0)
    (h₂ : e₂ ≠ 0) (h₃ : e₃ ≠ 0)
    (h : (-1) ^ (p₃ * (p₂ + p₁ + (q₂ + q₁))) * α *
        (e₃ * ((-1) ^ (p₂ * (p₁ + q₁)) * β * (e₂ * e₁))) =
      (-1) ^ ((p₃ + p₂) * (p₁ + q₁)) * γ * ((-1) ^ (p₃ * (p₂ + q₂)) * δ * (e₃ * e₂) * e₁)) :
    α * β = γ * δ := by
  have h4 : ((-1 : ℤ) ^ (p₃ * (p₂ + p₁ + (q₂ + q₁)) + p₂ * (p₁ + q₁)) * (e₃ * e₂ * e₁)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (mul_ne_zero h₃ h₂) h₁)
  have h5 : (p₃ + p₂) * (p₁ + q₁) + p₃ * (p₂ + q₂) =
      p₃ * (p₂ + p₁ + (q₂ + q₁)) + p₂ * (p₁ + q₁) := by ring
  refine mul_left_cancel₀ h4 ?_
  calc _ = (-1) ^ (p₃ * (p₂ + p₁ + (q₂ + q₁))) * α *
        (e₃ * ((-1) ^ (p₂ * (p₁ + q₁)) * β * (e₂ * e₁))) := by rw [pow_add]; ring
    _ = _ := h.trans (by rw [← h5, pow_add]; ring)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂] [SigmaCompactSpace M₁₂] [T2Space M₁₂]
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
  {Q : Perturbation F} {Q₁₂ : Perturbation F₁₂} {Q₂₃ : Perturbation F₂₃} {Q₁ : Perturbation F₁}
  {Q₂ : Perturbation F₂} {Q₃ : Perturbation F₃}
  {r : κ ⊕ κ' → ℕ} {r₁₂ : η' ⊕ κ → ℕ} {r₁₂' : κ ⊕ η' → ℕ} {r₂₃ : η ⊕ κ' → ℕ} {r₁ : η ⊕ κ → ℕ}
  {r₂ : η' ⊕ η → ℕ} {r₂' : η ⊕ η' → ℕ} {r₃ : η' ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d₁₂ : ∀ k, (Sum.elim K' N k).CriticalClass → ZMod 2}
  {d₁₂' : ∀ k, (Sum.elim N K' k).CriticalClass → ZMod 2}
  {d₂₃ : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2}
  {d₁ : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d₂ : ∀ k, (Sum.elim K' K k).CriticalClass → ZMod 2}
  {d₂' : ∀ k, (Sum.elim K K' k).CriticalClass → ZMod 2}
  {d₃ : ∀ k, (Sum.elim K' N' k).CriticalClass → ZMod 2}
  {o : ∀ k, (Sum.elim N N' k).Signs} {o₁₂ : ∀ k, (Sum.elim K' N k).Signs}
  {o₁₂' : ∀ k, (Sum.elim N K' k).Signs} {o₂₃ : ∀ k, (Sum.elim K N' k).Signs}
  {o₁ : ∀ k, (Sum.elim K N k).Signs} {o₂ : ∀ k, (Sum.elim K' K k).Signs}
  {o₂' : ∀ k, (Sum.elim K K' k).Signs} {o₃ : ∀ k, (Sum.elim K' N' k).Signs}
  {σ : W.SignSystem Q r d o} {σ₁₂ : W₁₂.SignSystem Q₁₂ r₁₂ d₁₂ o₁₂}
  {σ₁₂' : W₁₂.swap.SignSystem Q₁₂ r₁₂' d₁₂' o₁₂'} {σ₂₃ : W₂₃.SignSystem Q₂₃ r₂₃ d₂₃ o₂₃}
  {σ₁ : W₁.SignSystem Q₁ r₁ d₁ o₁} {σ₂ : W₂.SignSystem Q₂ r₂ d₂ o₂}
  {σ₂' : W₂.swap.SignSystem Q₂ r₂' d₂' o₂'} {σ₃ : W₃.SignSystem Q₃ r₃ d₃ o₃}
  {P : Family F Unit} {P₁₂ : Family F₁₂ Unit} {P₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit}
  {P₂ : Family F₂ Unit} {P₃ : Family F₃ Unit} {S₁ : Slab a} {S₂ : Slab b} {t c : ℝ}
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
  {ι : Type*} {l : Filter ι} {m : ι → ℝ} {hm : ∀ i, 0 ≤ m i} {χA χB χC χD : ι → ℤ}

section Left

variable (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)

omit [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M₁₂]
  [BorelSpace M₁₂] [SigmaCompactSpace M₁₂] [T2Space M₁₂] [MeasurableSpace M₂₃] [BorelSpace M₂₃]
  [SigmaCompactSpace M₂₃] [T2Space M₂₃] [MeasurableSpace M₁] [BorelSpace M₁] [SigmaCompactSpace M₁]
  [T2Space M₁] [MeasurableSpace M₃] [BorelSpace M₃] [SigmaCompactSpace M₃] [T2Space M₃] [Finite η]
  [Finite η'] [Finite κ] [Finite κ'] in
/-- The metrics with two longer necks. -/
private theorem isLengthOf_left {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n') :
    A.IsLengthOf S₂ ((hC.longerFamily hC' S₁ hn P).metric ())
      ((hC.longerFamily hC' S₁ hn P).term ()) n'
        (hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)) where
  metric_eq := by
    refine MetricFrame.Stretch.ext (funext fun y => ?_)
    show (C.longer S₁ n).toFun y * ((A.longer S₂ n').toFun y * (P.metric ()).toFun y) =
      (A.longer S₂ n').toFun y * ((C.longer S₁ n).toFun y * (P.metric ()).toFun y)
    rw [hC.longer_eq S₁ hn, hA.longer_eq S₂ hn', ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module
  term_eq _ := rfl

omit [MeasurableSpace M₂₃] [BorelSpace M₂₃] [SigmaCompactSpace M₂₃] [T2Space M₂₃] in
include h in
/-- **The third piece is joined to the first two.** -/
private theorem eventually_sign_left (hχA : IsNeckSign hA hA' S₂ l hm σ σ₁₂ σ₃ χA)
    (hχB : IsNeckSign hB hB' S₁ l hm σ₁₂' σ₁ σ₂' χB) (hσ : σ₁₂.HasSigns σ₁₂')
    (hl : Tendsto m l atTop) (ht : 0 < t) (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t)
    (hS₂ : t ≤ S₂.lower) (hS₂' : S₂.upper ≤ 2 * b - t) (sB₁ : B.IsSliceHalfAt W₁ t P₁₂ () P₁ ())
    (sB₂ : B.swap.IsSliceHalfAt W₂.swap t P₁₂ () P₂ ()) (sA : A.IsSliceHalfAt W₁₂ t P () P₁₂ ())
    (sA₃ : A.swap.IsSliceHalfAt W₃ t P () P₃ ()) (hP₁ : P₁.IsOver W₁ Q₁)
    (hP₂ : P₂.IsOver W₂.swap Q₂) (hP₃ : P₃.IsOver W₃ Q₃)
    (hP₁₂ : ∀ i, (hB.longerFamily hB' S₁ (hm i) P₁₂).IsOver W₁₂.swap Q₁₂)
    (hP₁₂' : ∀ i, (hB.longerFamily hB' S₁ (hm i) P₁₂).IsOver W₁₂ Q₁₂)
    (hP : ∀ i j, (hC.longerFamily hC' S₁ (hm i) (hA.longerFamily hA' S₂ (hm j) P)).IsOver W Q)
    (hZ₁ : W₁.IsConstant b₁ Z₁) (hZ₂ : W₂.IsConstant b₂ Z₂) (hZ₃ : W₃.IsConstant b₃ Z₃)
    (hb : ∀ k, b₁ (.inl k) = b₂ (.inr k)) (hb' : ∀ k, b₂ (.inl k) = b₃ (.inl k))
    (c₁ : corner V₁ = P₁.operator () Z₁) (c₂ : corner V₂ = P₂.operator () Z₂)
    (c₃ : corner V₃ = P₃.operator () Z₃) (i₁ : V₁.IsInvertible) (i₂ : V₂.IsInvertible)
    (i₃ : V₃.IsInvertible) (l₁ : LivesIn K₁ V₁) (l₂ : LivesIn K₂ V₂) (l₃ : LivesIn K₃ V₃)
    (k₁ : ∀ x ∈ K₁, s₁ x < a / 2 ∧ s₁ x < S₁.lower)
    (k₂ : ∀ x ∈ K₂, s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper)
    (k₂' : ∀ x ∈ K₂, t₂ x < b / 2 ∧ t₂ x < S₂.lower)
    (k₃ : ∀ x ∈ K₃, s₃ x < b / 2 ∧ s₃ x < 2 * b - S₂.upper) {x x₁ x₂ x₃}
    (hx : A.glue (B.glue Z₁ Z₂) Z₃ ∈ W.withLimits x) (hx₁ : Z₁ ∈ W₁.withLimits x₁)
    (hx₂ : Z₂ ∈ W₂.swap.withLimits x₂) (hx₃ : Z₃ ∈ W₃.withLimits x₃)
    {hAl : F₁₂.imaginaryForms.IsIdentification F.imaginaryForms A.left}
    {hAr : F₃.imaginaryForms.IsIdentification F.imaginaryForms A.right}
    {hBl : F₁.imaginaryForms.IsIdentification F₁₂.imaginaryForms B.left}
    {hBr : F₂.imaginaryForms.IsIdentification F₁₂.imaginaryForms B.right} :
    ∀ᶠ i in l, ∀ᶠ j in l, (σ.signs (hP i j) x).sign ⟨((), A.glue (B.glue Z₁ Z₂) Z₃), hx⟩
      ((A.swap.pieces (ImaginaryForm 4) hAr hAl).glued
        ((hC.longerFamily hC' S₁ (hm i) (hA.longerFamily hA' S₂ (hm j) P)).operator ()
          (A.glue (B.glue Z₁ Z₂) Z₃))
        (together V₃ ((B.swap.pieces (ImaginaryForm 4) hBr hBl).glued
          ((hB.longerFamily hB' S₁ (hm i) P₁₂).operator () (B.glue Z₁ Z₂)) (together V₂ V₁)))) =
      (-1) ^ (p₃ * (p₂ + p₁ + (q₂ + q₁))) * χA j * ((σ₃.signs hP₃ x₃).sign ⟨((), Z₃), hx₃⟩ V₃ *
        ((-1) ^ (p₂ * (p₁ + q₁)) * χB i * ((σ₂'.signs hP₂ x₂).sign ⟨((), Z₂), hx₂⟩ V₂ *
          (σ₁.signs hP₁ x₁).sign ⟨((), Z₁), hx₁⟩ V₁))) := by
  have hZ₂' := isConstant_swap.2 hZ₂
  have h1 := hB'.isConstant_glue hB hb hZ₁ hZ₂'
  have h2 := hB'.isConstant_glue_swap hB hb hZ₁ hZ₂
  have hD (i) : B.IsLengthOf S₁ (P₁₂.metric ()) (P₁₂.term ()) (m i)
    (hB.longerFamily hB' S₁ (hm i) P₁₂) := ⟨rfl, fun _ => rfl⟩
  filter_upwards [hχB.eventually_sign_glued hl ht hS₁ hS₁' sB₁ sB₂ hD hP₁₂ hP₁ hP₂ hb hZ₁ hZ₂' c₁ c₂
    i₁ i₂ l₁ l₂ k₁ k₂ (W₁₂.swap.near_subset _ h1.mem_near) hx₁ hx₂ (hL := hBl) (hR := hBr),
    hB.eventually_isInvertible_glued hB' hm hl ht hS₁ hS₁' sB₁ sB₂ hD hb hZ₁ hZ₂' c₁ c₂ i₁ i₂ l₁ l₂
      k₁ k₂ (hL := hBl) (hR := hBr)] with i h3 h4
  have h5 := h.isSliceHalfAt_left (S₁ := S₁) (hm i) ht.le hB hB' hC hC' sA sA₃
  have h7 := h.time_lt_left (ht.trans_le hS₂) (fun x hx => (k₁ x hx).1)
    (fun x hx => (k₂ x hx).1) k₂'
  refine (hχA.eventually_sign_glued hl ht hS₂ hS₂' h5.1 h5.2
    (fun j => isLengthOf_left hA hA' hC hC' (hm i) (hm j)) (hP i) (hP₁₂' i) hP₃ hb' h2 hZ₃
    Pieces.corner_glued c₃ h4 i₃ (B.swap.livesIn_glued hBr hBl l₂ l₁ _) l₃ h7 k₃ hx
    (W₁₂.near_subset _ h2.mem_near) hx₃).mono fun j hj => hj.trans ?_
  rw [hσ (hP₁₂' i) (hP₁₂ i) _ (W₁₂.swap.near_subset _ h1.mem_near) h4 Pieces.corner_glued, h3]

end Left

section Right

variable (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
  (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)

omit [MeasurableSpace M₁₂] [BorelSpace M₁₂] [SigmaCompactSpace M₁₂] [T2Space M₁₂] in
include h in
/-- **The first piece is joined to the last two.** -/
private theorem eventually_sign_right (hχC : IsNeckSign hC hC' S₁ l hm σ σ₁ σ₂₃ χC)
    (hχD : IsNeckSign hD hD' S₂ l hm σ₂₃ σ₂ σ₃ χD) (hl : Tendsto m l atTop) (ht : 0 < t)
    (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t) (hS₂ : t ≤ S₂.lower)
    (hS₂' : S₂.upper ≤ 2 * b - t) (sD₂ : D.IsSliceHalfAt W₂ t P₂₃ () P₂ ())
    (sD₃ : D.swap.IsSliceHalfAt W₃ t P₂₃ () P₃ ()) (sC₁ : C.IsSliceHalfAt W₁ t P () P₁ ())
    (sC : C.swap.IsSliceHalfAt W₂₃ t P () P₂₃ ()) (hP₁ : P₁.IsOver W₁ Q₁) (hP₂ : P₂.IsOver W₂ Q₂)
    (hP₃ : P₃.IsOver W₃ Q₃) (hP₂₃ : ∀ j, (hD.longerFamily hD' S₂ (hm j) P₂₃).IsOver W₂₃ Q₂₃)
    (hP : ∀ i j, (hC.longerFamily hC' S₁ (hm i) (hA.longerFamily hA' S₂ (hm j) P)).IsOver W Q)
    (hZ₁ : W₁.IsConstant b₁ Z₁) (hZ₂ : W₂.IsConstant b₂ Z₂) (hZ₃ : W₃.IsConstant b₃ Z₃)
    (hb : ∀ k, b₁ (.inl k) = b₂ (.inr k)) (hb' : ∀ k, b₂ (.inl k) = b₃ (.inl k))
    (c₁ : corner V₁ = P₁.operator () Z₁) (c₂ : corner V₂ = P₂.operator () Z₂)
    (c₃ : corner V₃ = P₃.operator () Z₃) (i₁ : V₁.IsInvertible) (i₂ : V₂.IsInvertible)
    (i₃ : V₃.IsInvertible) (l₁ : LivesIn K₁ V₁) (l₂ : LivesIn K₂ V₂) (l₃ : LivesIn K₃ V₃)
    (k₁ : ∀ x ∈ K₁, s₁ x < a / 2 ∧ s₁ x < S₁.lower)
    (k₂ : ∀ x ∈ K₂, s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper)
    (k₂' : ∀ x ∈ K₂, t₂ x < b / 2 ∧ t₂ x < S₂.lower)
    (k₃ : ∀ x ∈ K₃, s₃ x < b / 2 ∧ s₃ x < 2 * b - S₂.upper) {x x₁ x₂ x₃}
    (hx : C.glue Z₁ (D.glue Z₂ Z₃) ∈ W.withLimits x) (hx₁ : Z₁ ∈ W₁.withLimits x₁)
    (hx₂ : Z₂ ∈ W₂.withLimits x₂) (hx₃ : Z₃ ∈ W₃.withLimits x₃)
    {hCl : F₁.imaginaryForms.IsIdentification F.imaginaryForms C.left}
    {hCr : F₂₃.imaginaryForms.IsIdentification F.imaginaryForms C.right}
    {hDl : F₂.imaginaryForms.IsIdentification F₂₃.imaginaryForms D.left}
    {hDr : F₃.imaginaryForms.IsIdentification F₂₃.imaginaryForms D.right} :
    ∀ᶠ j in l, ∀ᶠ i in l, (σ.signs (hP i j) x).sign ⟨((), C.glue Z₁ (D.glue Z₂ Z₃)), hx⟩
      ((C.swap.pieces (ImaginaryForm 4) hCr hCl).glued
        ((hC.longerFamily hC' S₁ (hm i) (hA.longerFamily hA' S₂ (hm j) P)).operator ()
          (C.glue Z₁ (D.glue Z₂ Z₃)))
        (together ((D.swap.pieces (ImaginaryForm 4) hDr hDl).glued
          ((hD.longerFamily hD' S₂ (hm j) P₂₃).operator () (D.glue Z₂ Z₃)) (together V₃ V₂)) V₁)) =
      (-1) ^ ((p₃ + p₂) * (p₁ + q₁)) * χC i * ((-1) ^ (p₃ * (p₂ + q₂)) * χD j *
        ((σ₃.signs hP₃ x₃).sign ⟨((), Z₃), hx₃⟩ V₃ * (σ₂.signs hP₂ x₂).sign ⟨((), Z₂), hx₂⟩ V₂) *
          (σ₁.signs hP₁ x₁).sign ⟨((), Z₁), hx₁⟩ V₁) := by
  have h1 := hD'.isConstant_glue hD hb' hZ₂ hZ₃
  have hE (i) : D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) (m i)
    (hD.longerFamily hD' S₂ (hm i) P₂₃) := ⟨rfl, fun _ => rfl⟩
  filter_upwards [hχD.eventually_sign_glued hl ht hS₂ hS₂' sD₂ sD₃ hE hP₂₃ hP₂ hP₃ hb' hZ₂ hZ₃ c₂ c₃
    i₂ i₃ l₂ l₃ k₂' k₃ (W₂₃.near_subset _ h1.mem_near) hx₂ hx₃ (hL := hDl) (hR := hDr),
    hD.eventually_isInvertible_glued hD' hm hl ht hS₂ hS₂' sD₂ sD₃ hE hb' hZ₂ hZ₃ c₂ c₃ i₂ i₃ l₂ l₃
      k₂' k₃ (hL := hDl) (hR := hDr)] with j h3 h4
  have h5 := h.isSliceHalfAt_right (S₂ := S₂) (hm j) ht.le hA hA' hD hD' sC sC₁
  have h7 := h.time_lt_right (ht.trans_le (by linarith)) (fun x hx => (k₃ x hx).1) k₂
    fun x hx => (k₂' x hx).1
  have h8 (i) : C.IsLengthOf S₁ ((hA.longerFamily hA' S₂ (hm j) P).metric ())
    ((hA.longerFamily hA' S₂ (hm j) P).term ()) (m i)
      (hC.longerFamily hC' S₁ (hm i) (hA.longerFamily hA' S₂ (hm j) P)) := ⟨rfl, fun _ => rfl⟩
  refine (hχC.eventually_sign_glued hl ht hS₁ hS₁' h5.1 h5.2 h8 (fun i => hP i j) hP₁ (hP₂₃ j)
    hb hZ₁ h1 c₁ Pieces.corner_glued i₁ h4 l₁ (D.swap.livesIn_glued hDr hDl l₃ l₂ _) k₁ h7 hx hx₁
    (W₂₃.near_subset _ h1.mem_near)).mono fun i hi => hi.trans ?_
  rw [h3]

end Right

section Orders

variable (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
  (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)

omit [Finite η] [Finite η'] [Finite κ] [Finite κ'] in
include h hA hB hC hD in
/-- **Both orders** of glueing give operators with the same sign. -/
private theorem sign_glued_eq {X : Family F Unit} {X₁₂ : Family F₁₂ Unit} {X₂₃ : Family F₂₃ Unit}
    (hX : X.IsOver W Q) {x} (hx : C.glue Z₁ (D.glue Z₂ Z₃) ∈ W.withLimits x)
    (hx' : A.glue (B.glue Z₁ Z₂) Z₃ ∈ W.withLimits x)
    (hi : ((C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
      hC.isIdentification_forms_left).glued (X.operator () (C.glue Z₁ (D.glue Z₂ Z₃)))
        (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
          hD.isIdentification_forms_left).glued (X₂₃.operator () (D.glue Z₂ Z₃))
            (together V₃ V₂)) V₁)).IsInvertible) :
    (σ.signs hX x).sign ⟨((), A.glue (B.glue Z₁ Z₂) Z₃), hx'⟩
      ((A.swap.pieces (ImaginaryForm 4) hA.isIdentification_forms_right
        hA.isIdentification_forms_left).glued (X.operator () (A.glue (B.glue Z₁ Z₂) Z₃))
          (together V₃ ((B.swap.pieces (ImaginaryForm 4) hB.isIdentification_forms_right
            hB.isIdentification_forms_left).glued (X₁₂.operator () (B.glue Z₁ Z₂))
              (together V₂ V₁)))) =
    (σ.signs hX x).sign ⟨((), C.glue Z₁ (D.glue Z₂ Z₃)), hx⟩
      ((C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
        hC.isIdentification_forms_left).glued (X.operator () (C.glue Z₁ (D.glue Z₂ Z₃)))
          (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
            hD.isIdentification_forms_left).glued (X₂₃.operator () (D.glue Z₂ Z₃))
              (together V₃ V₂)) V₁)) := by
  have h1 := h.glue_glue Z₁ Z₂ Z₃
  have h2 := h.isThreePieces.swap.isTwoCuts (ImaginaryForm 4) hC.isIdentification_forms_right
    hC.isIdentification_forms_left hD.isIdentification_forms_right hD.isIdentification_forms_left
    hA.isIdentification_forms_right hA.isIdentification_forms_left hB.isIdentification_forms_right
    hB.isIdentification_forms_left
  simp only [h1]
  exact (σ.signs hX x).sign_eq_of_padded_eq Pieces.corner_glued Pieces.corner_glued hi
    h2.padded_glued_eq

variable
    (hχA : IsNeckSign hA hA' S₂ l hm σ σ₁₂ σ₃ χA) (hχB : IsNeckSign hB hB' S₁ l hm σ₁₂' σ₁ σ₂' χB)
    (hχC : IsNeckSign hC hC' S₁ l hm σ σ₁ σ₂₃ χC) (hχD : IsNeckSign hD hD' S₂ l hm σ₂₃ σ₂ σ₃ χD)
    (hσ : σ₁₂.HasSigns σ₁₂') (hσ₂ : σ₂.HasSigns σ₂')
    (hl : Tendsto m l atTop) (ht : 0 < t) (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t)
    (hS₂ : t ≤ S₂.lower) (hS₂' : S₂.upper ≤ 2 * b - t) (sB₁ : B.IsSliceHalfAt W₁ t P₁₂ () P₁ ())
    (sB₂ : B.swap.IsSliceHalfAt W₂.swap t P₁₂ () P₂ ()) (sA : A.IsSliceHalfAt W₁₂ t P () P₁₂ ())
    (sA₃ : A.swap.IsSliceHalfAt W₃ t P () P₃ ())
    (sD₂ : D.IsSliceHalfAt W₂ t P₂₃ () P₂ ())
    (sD₃ : D.swap.IsSliceHalfAt W₃ t P₂₃ () P₃ ()) (sC₁ : C.IsSliceHalfAt W₁ t P () P₁ ())
    (sC : C.swap.IsSliceHalfAt W₂₃ t P () P₂₃ ())
    (hP₁ : P₁.IsOver W₁ Q₁)
    (hP₂ : P₂.IsOver W₂ Q₂) (hP₂' : P₂.IsOver W₂.swap Q₂) (hP₃ : P₃.IsOver W₃ Q₃)
    (hP₁₂ : ∀ i, (hB.longerFamily hB' S₁ (hm i) P₁₂).IsOver W₁₂.swap Q₁₂)
    (hP₁₂' : ∀ i, (hB.longerFamily hB' S₁ (hm i) P₁₂).IsOver W₁₂ Q₁₂)
    (hP₂₃ : ∀ j, (hD.longerFamily hD' S₂ (hm j) P₂₃).IsOver W₂₃ Q₂₃)
    (hP : ∀ {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n'),
      (hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)).IsOver W Q)
    (hZ₁ : W₁.IsConstant b₁ Z₁) (hZ₂ : W₂.IsConstant b₂ Z₂) (hZ₃ : W₃.IsConstant b₃ Z₃)
    (hb : ∀ k, b₁ (.inl k) = b₂ (.inr k)) (hb' : ∀ k, b₂ (.inl k) = b₃ (.inl k))
    (c₁ : corner V₁ = P₁.operator () Z₁) (c₂ : corner V₂ = P₂.operator () Z₂)
    (c₃ : corner V₃ = P₃.operator () Z₃) (i₁ : V₁.IsInvertible) (i₂ : V₂.IsInvertible)
    (i₃ : V₃.IsInvertible) (l₁ : LivesIn K₁ V₁) (l₂ : LivesIn K₂ V₂) (l₃ : LivesIn K₃ V₃)
    (k₁ : ∀ x ∈ K₁, s₁ x < a / 2 ∧ s₁ x < S₁.lower)
    (k₂ : ∀ x ∈ K₂, s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper)
    (k₂' : ∀ x ∈ K₂, t₂ x < b / 2 ∧ t₂ x < S₂.lower)
    (k₃ : ∀ x ∈ K₃, s₃ x < b / 2 ∧ s₃ x < 2 * b - S₂.upper)
include h hχA hχB hχC hχD hσ hσ₂ hl ht hS₁ hS₁' hS₂ hS₂' sB₁ sB₂ sA sA₃ sD₂ sD₃ sC₁ sC hP₁ hP₂
  hP₂' hP₃ hP₁₂ hP₁₂' hP₂₃ hP hZ₁ hZ₂ hZ₃ hb hb' c₁ c₂ c₃ i₁ i₂ i₃ l₁ l₂ l₃ k₁ k₂ k₂' k₃

/-- **The signs of the necks** for data which are given on all pieces. -/
private theorem eventually_mul_eq_of_data {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x)
    (hi : ∃ R : ℝ, ∀ {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n'), R ≤ n → R ≤ n' →
      ((C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
        hC.isIdentification_forms_left).glued
        ((hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)).operator ()
          (C.glue Z₁ (D.glue Z₂ Z₃)))
        (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
          hD.isIdentification_forms_left).glued
            ((hD.longerFamily hD' S₂ hn' P₂₃).operator () (D.glue Z₂ Z₃))
              (together V₃ V₂)) V₁)).IsInvertible) :
    ∀ᶠ i in l, ∀ᶠ j in l, ∀ᶠ j' in l, ∀ᶠ i' in l, χA j * χB i = χC i' * χD j' := by
  obtain ⟨R, hi⟩ := hi
  have hZ := hC'.isConstant_glue hC hb hZ₁ (hD'.isConstant_glue hD hb' hZ₂ hZ₃)
  have hx := W.near_subset _ hZ.mem_near
  have hx' := hx
  rw [← h.glue_glue] at hx'
  have hx₁ := W₁.near_subset _ hZ₁.mem_near
  have hx₂ := W₂.near_subset _ hZ₂.mem_near
  have hx₂' := W₂.swap.near_subset _ (isConstant_swap.2 hZ₂).mem_near
  have hx₃ := W₃.near_subset _ hZ₃.mem_near
  have h1 := eventually_sign_left h hA hA' hB hB' hC hC' hχA hχB hσ hl ht hS₁ hS₁' hS₂ hS₂' sB₁ sB₂
    sA sA₃ hP₁ hP₂' hP₃ hP₁₂ hP₁₂' (fun i j => hP (hm i) (hm j)) hZ₁ hZ₂ hZ₃ hb hb' c₁ c₂ c₃ i₁ i₂
    i₃ l₁ l₂ l₃ k₁ k₂ k₂' k₃ hx' hx₁ hx₂' hx₃ (hAl := hA.isIdentification_forms_left)
    (hAr := hA.isIdentification_forms_right) (hBl := hB.isIdentification_forms_left)
    (hBr := hB.isIdentification_forms_right)
  have h2 := eventually_sign_right h hA hA' hC hC' hD hD' hχC hχD hl ht hS₁ hS₁' hS₂ hS₂' sD₂ sD₃
    sC₁ sC hP₁ hP₂ hP₃ hP₂₃ (fun i j => hP (hm i) (hm j)) hZ₁ hZ₂ hZ₃ hb hb' c₁ c₂ c₃ i₁ i₂ i₃ l₁ l₂
    l₃ k₁ k₂ k₂' k₃ hx hx₁ hx₂ hx₃ (hCl := hC.isIdentification_forms_left)
    (hCr := hC.isIdentification_forms_right) (hDl := hD.isIdentification_forms_left)
    (hDr := hD.isIdentification_forms_right)
  have h3 := hl.eventually_ge_atTop R
  have f₁ := (σ₁.signs hP₁ _).sign_eq_one_or (z := ⟨((), Z₁), hx₁⟩) c₁ i₁
  have f₂ := (σ₂.signs hP₂ _).sign_eq_one_or (z := ⟨((), Z₂), hx₂⟩) c₂ i₂
  have f₃ := (σ₃.signs hP₃ _).sign_eq_one_or (z := ⟨((), Z₃), hx₃⟩) c₃ i₃
  obtain ⟨C₀, hC₀⟩ := W.exists_isEmbedded
  filter_upwards [h1, h3] with i h1 ri
  filter_upwards [h1, h3] with j h1 rj
  filter_upwards [h2, h3] with j' h2 rj'
  filter_upwards [h2, h3] with i' h2 ri'
  rw [← hσ₂ hP₂ hP₂' hx₂ hx₂' i₂ c₂] at h1
  have h4 := sign_glued_eq h hA hB hC hD (σ := σ)
    (X₁₂ := hB.longerFamily hB' S₁ (hm i) P₁₂) (hP (hm i) (hm j)) hx hx' (hi (hm i) (hm j) ri rj)
  have h5 := sign_longerFamily_eq hA hA' hC hC' σ hR₀ hQ hP
    (isField_of_mem_constant ⟨hZ.isConnection, 1, hZ.apply_map⟩) hC₀ hx (p := p₃ + p₂ + p₁)
    (q := q₃ + q₂ + q₁) (V := fun n n' hn hn' =>
      (C.swap.pieces (ImaginaryForm 4) hC.isIdentification_forms_right
        hC.isIdentification_forms_left).glued
        ((hC.longerFamily hC' S₁ hn (hA.longerFamily hA' S₂ hn' P)).operator ()
          (C.glue Z₁ (D.glue Z₂ Z₃)))
        (together ((D.swap.pieces (ImaginaryForm 4) hD.isIdentification_forms_right
          hD.isIdentification_forms_left).glued
            ((hD.longerFamily hD' S₂ hn' P₂₃).operator () (D.glue Z₂ Z₃))
              (together V₃ V₂)) V₁)) (fun _ _ => Pieces.corner_glued)
    (fun _ _ _ _ => .glued (.together (.glued (.refl _) _ _ _) (.refl _)) _ _ _) hi (hm i) (hm j)
      (hm i') (hm j') ri rj ri' rj'
  refine mul_eq_mul_of_eq ?_ ?_ ?_ (h1.symm.trans (h4.trans (h5.trans h2)))
  · rcases f₁ with h | h <;> simp [h]
  · rcases f₂ with h | h <;> simp [h]
  · rcases f₃ with h | h <;> simp [h]

end Orders

omit [J.Boundaryless] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [Finite η] [Finite κ] in
/-- The ends in the other order. -/
private theorem isOver_swap {V : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)} :
    P.IsOver V.swap Q ↔ P.IsOver V Q := by
  have h : V.swap.IsReindexed V (.sumComm κ η) := by
    refine ⟨?_, ?_, rfl, ?_⟩ <;> rintro (k | k) <;> rfl
  exact h.isOver_iff

/-- **Three pieces are joined in two orders.**  The product of the signs of the necks is the same
for both of them, if all necks are long. -/
theorem IsRow.eventually_mul_eq [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (K' k).Slice]
    (h : IsRow A B C D) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
    (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W) (hD : D.JoinsEnds F₂₃ W₂ W₃)
    (hD' : D.HasOuterEnds W₂ W₃ W₂₃) (hχA : IsNeckSign hA hA' S₂ l hm σ σ₁₂ σ₃ χA)
    (hχB : IsNeckSign hB hB' S₁ l hm σ₁₂' σ₁ σ₂' χB)
    (hχC : IsNeckSign hC hC' S₁ l hm σ σ₁ σ₂₃ χC) (hχD : IsNeckSign hD hD' S₂ l hm σ₂₃ σ₂ σ₃ χD)
    (hσ : σ₁₂.HasSigns σ₁₂') (hσ₂ : σ₂.HasSigns σ₂') (hl : Tendsto m l atTop) {c e ρ R R₀ : ℝ}
    (hc : 0 < c) (hρ : 2 * ρ ≤ c) (hce : c + 3 ≤ e) (hea : e < a) (heb : e + 2 ≤ b)
    (hS₁ : c + 3 ≤ S₁.lower) (hS₁' : S₁.upper ≤ e) (hS₂ : c + 3 ≤ S₂.lower) (hS₂' : S₂.upper ≤ e)
    (h₁ : P₁.IsCylindricalAfter W₁ c) (h₂ : P₂.IsCylindricalAfter W₂ c)
    (h₃ : P₃.IsCylindricalAfter W₃ c) (hR : 0 < R) (hQ₁ : W₁.IsLate Q₁.toFun R)
    (hQ₂ : W₂.IsLate Q₂.toFun R) (hQ₃ : W₃.IsLate Q₃.toFun R)
    (r₁ : P₁.IsIn W₁ Q₁ (W₁.cylindricalData R)) (r₂ : P₂.IsIn W₂ Q₂ (W₂.cylindricalData R))
    (r₃ : P₃.IsIn W₃ Q₃ (W₃.cylindricalData R)) (hR₀ : 0 < R₀) (hQ : W.IsLateTerm Q R₀)
    (hQ₁₂ : W₁₂.IsLateTerm Q₁₂ R₀) (hQ₂₃ : W₂₃.IsLateTerm Q₂₃ R₀)
    {β : ∀ k, {B // (K k).term.IsCritical B}} {β' : ∀ k, {B // (K' k).term.IsCritical B}}
    {γ : ∀ k, {B // (N k).term.IsCritical B}} {γ' : ∀ k, {B // (N' k).term.IsCritical B}}
    (k₁ : P₁.HasBorder W₁ (Sum.rec β γ) ρ) (k₂ : P₂.HasBorder W₂ (Sum.rec β' β) ρ)
    (k₃ : P₃.HasBorder W₃ (Sum.rec β' γ') ρ) :
    ∀ᶠ i in l, ∀ᶠ j in l, ∀ᶠ j' in l, ∀ᶠ i' in l, χA j * χB i = χC i' * χD j' := by
  have hct : c ≤ c + 3 := by linarith
  have ht : 0 < c + 3 := by linarith
  obtain ⟨P₁₂, P₂₃, P, i₁₂, i₂₃, i, t₁₂, t₂₃, -, hB₁, hB₂, hD₁, hD₂, hA₁, hA₂, hC₁, hC₂⟩ :=
    h.exists_data hA hA' hB hB' hD hD' hc (by linarith) (by linarith) h₁ h₂ h₃
      (r₁.isSlicedAfter hR hQ₁) (r₂.isSlicedAfter hR hQ₂) (r₃.isSlicedAfter hR hQ₃) hR₀ hQ₁₂ hR₀
      hQ₂₃ hR₀ hQ
  obtain ⟨Z₁, p₁, q₁, V₁, hZ₁, c₁, i₁, l₁⟩ := k₁
  obtain ⟨Z₂, p₂, q₂, V₂, hZ₂, c₂, i₂, l₂⟩ := k₂
  obtain ⟨Z₃, p₃, q₃, V₃, hZ₃, c₃, i₃, l₃⟩ := k₃
  replace h₁ := h₁.mono hct
  replace h₂ := h₂.mono hct
  replace h₃ := h₃.mono hct
  -- the metrics and the terms
  have m₁ {x} (hx : 0 < W₁.time x) : (P₁.metric ()).toFun x = 1 :=
    eq_one_of_mem_cylindricalData (r₁.mem ()) hx
  have m₂ {x} (hx : 0 < W₂.time x) : (P₂.metric ()).toFun x = 1 :=
    eq_one_of_mem_cylindricalData (r₂.mem ()) hx
  have m₃ {x} (hx : 0 < W₃.time x) : (P₃.metric ()).toFun x = 1 :=
    eq_one_of_mem_cylindricalData (r₃.mem ()) hx
  have m₁₂ {x} (hx : 0 < W₁₂.time x) : (P₁₂.metric ()).toFun x = 1 :=
    eq_one_of_mem_cylindricalData (i₁₂.mem ()) hx
  have m₂₃ {x} (hx : 0 < W₂₃.time x) : (P₂₃.metric ()).toFun x = 1 :=
    eq_one_of_mem_cylindricalData (i₂₃.mem ()) hx
  have u₁ (k) : (W₁.toEnd k).IsSliceTermAfter (P₁.term ()) (c + 3) := fun _ hZ _ y hz =>
    h₁.term_map hZ ht.le hz y
  have u₂ (k) : (W₂.toEnd k).IsSliceTermAfter (P₂.term ()) (c + 3) := fun _ hZ _ y hz =>
    h₂.term_map hZ ht.le hz y
  have u₃ (k) : (W₃.toEnd k).IsSliceTermAfter (P₃.term ()) (c + 3) := fun _ hZ _ y hz =>
    h₃.term_map hZ ht.le hz y
  have sB₁ : B.IsSliceHalfAt W₁ (c + 3) P₁₂ () P₁ () := ⟨hB₁.mono hct, m₁, fun k => u₁ _⟩
  have sB₂ : B.swap.IsSliceHalfAt W₂.swap (c + 3) P₁₂ () P₂ () :=
    ⟨hB₂.mono hct, m₂, fun k => u₂ (.inr k)⟩
  have sD₂ : D.IsSliceHalfAt W₂ (c + 3) P₂₃ () P₂ () := ⟨hD₁.mono hct, m₂, fun k => u₂ _⟩
  have sD₃ : D.swap.IsSliceHalfAt W₃ (c + 3) P₂₃ () P₃ () := ⟨hD₂.mono hct, m₃, fun k => u₃ _⟩
  have sA : A.IsSliceHalfAt W₁₂ (c + 3) P () P₁₂ () :=
    ⟨hA₁, m₁₂, fun k Z hZ z y hz => t₁₂ _ Z hZ z y (hct.trans_lt hz)⟩
  have sA₃ : A.swap.IsSliceHalfAt W₃ (c + 3) P () P₃ () := ⟨hA₂, m₃, fun k => u₃ _⟩
  have sC₁ : C.IsSliceHalfAt W₁ (c + 3) P () P₁ () := ⟨hC₁.mono hct, m₁, fun k => u₁ _⟩
  have sC : C.swap.IsSliceHalfAt W₂₃ (c + 3) P () P₂₃ () :=
    ⟨hC₂.mono hct, m₂₃, fun k Z hZ z y hz => t₂₃ _ Z hZ z y (hct.trans_lt hz)⟩
  -- the classes of the data
  have o₁₂ (i) : (hB.longerFamily hB' S₁ (hm i) P₁₂).IsOver W₁₂.swap Q₁₂ :=
    hB.isOver_longerFamily hB' (hm i) hR₀ hQ₁₂.le_time (isOver_swap.2 i₁₂.toIsOver) fun _ _ hy =>
      sB₁.metric_eq_one_of_mem_slab hS₁ (by linarith)
        (fun x hx => m₁ (ht.trans (hB.isEndTime_left.lt_time ht.le hx))) hy
  have o₂₃ (i) : (hD.longerFamily hD' S₂ (hm i) P₂₃).IsOver W₂₃ Q₂₃ :=
    hD.isOver_longerFamily hD' (hm i) hR₀ hQ₂₃.le_time i₂₃.toIsOver fun _ _ hy =>
      sD₂.metric_eq_one_of_mem_slab hS₂ (by linarith)
        (fun x hx => m₂ (ht.trans (hD.isEndTime_left.lt_time ht.le hx))) hy
  have o {n n' : ℝ} (hn : 0 ≤ n) (hn' : 0 ≤ n') :=
    (h.isIn_longerFamily hA hA' hC hC' hD hD' hn hn' ht.le hS₁ (by linarith) hS₂ (by linarith) hR₀
      hQ.le_time i.toIsOver sA.toIsHalfAt sC₁.toIsHalfAt sC.toIsHalfAt sD₂.toIsHalfAt
      sD₃.toIsHalfAt (fun x hx => m₁₂ (ht.trans hx)) (fun x hx => m₂₃ (ht.trans hx))
      sC.isSliceTermAfter h₁ h₂ h₃ (r₁.mem ()) (r₂.mem ()) (r₃.mem ())).toIsOver
  -- the places of the further unknowns and equations
  have e₁ {x} (hx : W₁.time x ≤ ρ) : s₁ x < (c + 3) / 2 :=
    hB.isEndTime_left.lt_of_lt (by linarith) (by linarith)
  have e₂ {x} (hx : W₂.time x ≤ ρ) : s₂ x < (c + 3) / 2 :=
    hB.isEndTime_right.lt_of_lt (by linarith) (hx.trans_lt (by linarith))
  have e₂' {x} (hx : W₂.time x ≤ ρ) : t₂ x < (c + 3) / 2 :=
    hD.isEndTime_left.lt_of_lt (by linarith) (by linarith)
  have e₃ {x} (hx : W₃.time x ≤ ρ) : s₃ x < (c + 3) / 2 :=
    hA.isEndTime_right.lt_of_lt (by linarith) (by linarith)
  have k₁ (x) (hx : x ∈ {x | W₁.time x ≤ ρ}) : s₁ x < a / 2 ∧ s₁ x < S₁.lower :=
    ⟨(e₁ hx).trans_le (by linarith), (e₁ hx).trans_le (by linarith)⟩
  have k₂ (x) (hx : x ∈ {x | W₂.time x ≤ ρ}) : s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper :=
    ⟨(e₂ hx).trans_le (by linarith), (e₂ hx).trans_le (by linarith)⟩
  have k₂' (x) (hx : x ∈ {x | W₂.time x ≤ ρ}) : t₂ x < b / 2 ∧ t₂ x < S₂.lower :=
    ⟨(e₂' hx).trans_le (by linarith), (e₂' hx).trans_le (by linarith)⟩
  have k₃ (x) (hx : x ∈ {x | W₃.time x ≤ ρ}) : s₃ x < b / 2 ∧ s₃ x < 2 * b - S₂.upper :=
    ⟨(e₃ hx).trans_le (by linarith), (e₃ hx).trans_le (by linarith)⟩
  have hi := h.exists_forall_isInvertible hA hA' hB hB' hC hC' hD hD' ht hS₁ (by linarith) hS₂
    (by linarith) sD₂ sD₃ sC₁ sC hZ₁ hZ₂ hZ₃ (fun _ => rfl) (fun _ => rfl) c₁ c₂ c₃ l₁ l₂ l₃ k₁ k₂
    k₂' k₃ i₁ i₂ i₃
  exact eventually_mul_eq_of_data h hA hA' hB hB' hC hC' hD hD' hχA hχB hχC hχD hσ hσ₂ hl ht hS₁
    (by linarith) hS₂ (by linarith) sB₁ sB₂ sA sA₃ sD₂ sD₃ sC₁ sC r₁.toIsOver r₂.toIsOver
    (isOver_swap.2 r₂.toIsOver) r₃.toIsOver o₁₂ (fun i => isOver_swap.1 (o₁₂ i)) o₂₃ o hZ₁ hZ₂ hZ₃
    (fun _ => rfl) (fun _ => rfl) c₁ c₂ c₃ i₁ i₂ i₃ l₁ l₂ l₃ k₁ k₂ k₂' k₃ hR₀ hQ.le_time hi

end FurtherProofs.InstantonKnot.LongNeck
