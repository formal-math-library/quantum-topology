/-
Signs over a cylinder when a group moves one of the limits.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingLines

/-!
# Limits which move in an orbit

Signs over a cylinder in normal form are kept by a group which acts on the limits.  If only one of
the limits of an operator moves, along a one-parameter group, the signs do not jump either: the sign
by which they might jump is a homomorphism from the real numbers, which can be halved.

## Main results

* `FurtherProofs.InstantonKnot.IsNormalLine.exists_orientsMoving_smul`: **signs do not jump**.
* `FurtherProofs.InstantonKnot.IsNormalLine.exists_lineOperators_smul`: operators with slice
  terms.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

section Labels

variable {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {Γ : Type*} [Group Γ]
  [MulAction Γ 𝓛] {a : Γ →* E ≃L[ℝ] E} {b : Γ →* F ≃L[ℝ] F} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction E F}

/-- **Signs in normal form do not jump** if one limit moves along a one-parameter group. -/
theorem IsNormalLine.exists_orientsMoving_smul (hσ : IsNormalLine l Y 𝒟 a b C τ σ)
    (hΓ : IsLineAction l Y 𝒟 a b)
    (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (hc : ∃ c, ∀ᶠ i in l, ∀ᶠ j in l, (Y i j).IsBoundedBy c) {g : ℝ → Γ}
    (hg : ∀ x y, g (x + y) = g x * g y) {s : 𝓛}
    (hs : ∀ t, ∃ D, IsMoving D fun x => 𝒟 (g x • s) t) (t : 𝓛) :
    ∃ D, OrientsMoving D (fun x => 𝒟 (g x • s) t) fun x => σ (g x • s) t := by
  choose D hD using hs
  choose ς hς h0 using fun t => (hD t).exists_orientsMoving (z₀ := 0) (hσ.orients (g 0 • s) t)
  choose e he h1 using fun t x => (hσ.orients (g x • s) t).exists_isMultiple ((hς t).orients x)
    ((hD t).isOperatorClass x)
  have h2 (t t' : 𝓛) (x : ℝ) : e t x = e t' x := by
    have h2 := (hς t).eventually_multiplies (hς t') ((hσ.orients t' t).orientsMoving (D := 0)
      ⟨continuous_const, fun _ => (h s t' t).exists.choose_spec.second, fun hT _ => by
        rwa [Pi.zero_apply, Pi.zero_apply, sub_self, add_zero]⟩) hc (fun x => h (g x • s) t' t)
          (z₀ := 0) (χ := 1) (by
      filter_upwards [h (g 0 • s) t' t, hσ.multiplies (g 0 • s) t' t] with i h2 h3
      have h4 := h2.multiplies_of_isMultiple h3 (h0 t) (h0 t') (.refl _ _) (one_mul 1) (one_mul 1)
      rwa [one_mul, one_mul, one_mul] at h4) x
    obtain ⟨i, h2, h3, h4⟩ :=
      (h2.and ((h (g x • s) t' t).and (hσ.multiplies (g x • s) t' t))).exists
    have h5 := h3.multiplies_unique ((hς t').orients x) (hσ.orients t' t)
      (h3.multiplies_of_isMultiple h4 (h1 t x) (h1 t' x) (.refl _ _) (he t' x) (one_mul 1)) h2
    linear_combination e t' x * h5 - e t x * he t' x
  have h3 : e t 0 = 1 := by
    obtain ⟨p, q, S, hS, i⟩ := ((hD t).isOperatorClass 0).exists_isInvertible
    have h3 := (h0 t S hS i).symm.trans (h1 t 0 S hS i)
    have h4 := (hσ.orients _ _).mul_self hS i
    linear_combination -σ (g 0 • s) t S * h3 - (e t 0 - 1) * h4
  have h4 (x : ℝ) : e t (x + x) = 1 := by
    obtain ⟨c, hc, h4⟩ := (hς t).exists_isMultiple_carried (e := fun y => x + y) (a := a (g x))
      (b := fun _ => b (g x)) (hς (g x • t)) (fun y T hT => by
        rw [hg, mul_smul]
        exact hΓ.mem (g x) hT) fun y z => ⟨fun r => y + r * (z - y), by fun_prop, by fun_prop,
          continuous_const, by simp, by simp⟩
    have h5 (y : ℝ) : e t (x + y) = c * e t y := by
      obtain ⟨p, q, S, hS, i⟩ := ((hD t).isOperatorClass y).exists_isInvertible
      have h5 := h1 (g x • t) (x + y) (carried (a (g x)) (b (g x)) S) (by
        rw [corner_carried, hg, mul_smul]
        exact hΓ.mem (g x) hS) (isInvertible_carried i)
      rw [hg, mul_smul, h2 (g x • t) t] at h5
      have h6 := (hσ.isKept (g x) (g y • s) t S hS i).trans (one_mul _)
      have h7 := (congrArg (e t (x + y) * ·) h6).symm.trans (h5.symm.trans (h4 y S hS i))
      rw [h1 t y S hS i] at h7
      linear_combination σ (g y • s) t S * h7 -
        (e t (x + y) - c * e t y) * (hσ.orients _ _).mul_self hS i
    have h6 := h5 0
    rw [add_zero, h3, mul_one] at h6
    rw [h5, h6, hc]
  refine ⟨D t, (hς t).congr fun x p q S hS i => ?_⟩
  have h5 := h4 (x / 2)
  rw [add_halves] at h5
  rw [h1 t x S hS i, h5, one_mul, one_mul]

end Labels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)} {𝓛 Γ : Type*} [Group Γ]
  [MulAction Γ 𝓛] {a : Γ →* F'.jets ≃L[ℝ] F'.jets}
  {b : Γ →* Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Signs of operators with slice terms do not jump** if one limit moves along a one-parameter
group. -/
theorem IsNormalLine.exists_lineOperators_smul
    (hσ : IsNormalLine atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) a b C τ σ)
    (hi : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible)
    (hΓ : IsLineAction atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) a b) {g : ℝ → Γ}
    (hg : ∀ x y, g (x + y) = g x * g y) {s : 𝓛} (hs : Continuous fun x => β (g x • s)) (t : 𝓛) :
    ∃ D, OrientsMoving D (fun x => F.lineOperators F' γ L L' (β (g x • s)) (β t))
      fun x => σ (g x • s) t :=
  hσ.exists_orientsMoving_smul hΓ
    (fun r s t => .of_forall fun c => MetricBundle.isGlueing_lineOperators hF' hi c r s t)
    ⟨4, .of_forall fun c => (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono
      fun _ h => MetricFrame.End.isBoundedBy_laterPieces W hF' c h⟩ hg
    (fun t => MetricBundle.exists_isMoving_lineOperators hs continuous_const fun _ =>
      MetricBundle.isOperatorClass_lineOperators hF' (hi _) (hi t)) t

end FurtherProofs.InstantonKnot
