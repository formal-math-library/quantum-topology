/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.Fricke.Deformation
import Canon.Teichmuller.Decorated

/-!
# Functions on the decorated Teichmüller space that are analytic near a point

The functions that are real-analytic near a point in the sense of
`Teichmuller.DecoratedSpace.IsRealAnalytic` contain the lengths of closed curves and of horocycles,
and analytic functions of finitely many of them are of the same kind.

* `FurtherNotions.Fricke.IsAnalyticNear f x`: the function `f` is real-analytic near `x`.
* `FurtherNotions.Fricke.IsAnalyticNear.comp`: analytic functions of such functions.
-/

open UpperHalfPlane Topology Filter Set Teichmuller

noncomputable section

namespace FurtherNotions.Fricke

variable {S Sbar : Type*} [TopologicalSpace S] {ι : S → Sbar} {x : DecoratedSpace ι}

/-- The function `f` is, near the point `x` of the decorated Teichmüller space, a real-analytic
function of finitely many lengths of closed curves and horocycles. -/
def IsAnalyticNear (f : DecoratedSpace ι → ℝ) (x : DecoratedSpace ι) : Prop :=
  ∃ (k m : ℕ) (c : Fin k → C(Circle, S)) (q : Fin m → Puncture ι)
    (G : (Fin k → ℝ) × (Fin m → ℝ) → ℝ),
    AnalyticAt ℝ G
        (fun i => FiniteAreaSpace.lengthFunction (c i) x.forget,
          fun j => (x.horocycleLength (q j) : ℝ)) ∧
      ∀ᶠ y in 𝓝 x, f y = G (fun i => FiniteAreaSpace.lengthFunction (c i) y.forget,
        fun j => (y.horocycleLength (q j) : ℝ))

/-- The topology of the decorated space is that of the lengths. -/
theorem isInducing_lengths : IsInducing fun y : DecoratedSpace ι =>
    (fun c : C(Circle, S) => FiniteAreaSpace.lengthFunction c y.forget, y.horocycleLength) :=
  (IsInducing.prodMap (f := fun (x : FiniteAreaSpace S) (c : C(Circle, S)) =>
    FiniteAreaSpace.lengthFunction c x) ⟨rfl⟩ IsInducing.id).comp
      (f := fun y : DecoratedSpace ι => (y.forget, y.horocycleLength)) ⟨rfl⟩

/-- Lengths of closed curves are continuous. -/
theorem continuous_lengthFunction (c : C(Circle, S)) :
    Continuous fun y : DecoratedSpace ι => FiniteAreaSpace.lengthFunction c y.forget :=
  (continuous_apply c).comp (continuous_fst.comp isInducing_lengths.continuous)

/-- Lengths of horocycles are continuous. -/
theorem continuous_horocycleLength (q : Puncture ι) :
    Continuous fun y : DecoratedSpace ι => (y.horocycleLength q : ℝ) :=
  continuous_subtype_val.comp
    ((continuous_apply q).comp (continuous_snd.comp isInducing_lengths.continuous))

namespace IsAnalyticNear

variable {f g : DecoratedSpace ι → ℝ}

/-- A function that is analytic near a point is continuous there. -/
theorem continuousAt (hf : IsAnalyticNear f x) : ContinuousAt f x := by
  obtain ⟨k, m, c, q, G, hG, h⟩ := hf
  have hL : Continuous fun y : DecoratedSpace ι => ((fun i =>
      FiniteAreaSpace.lengthFunction (c i) y.forget, fun j => (y.horocycleLength (q j) : ℝ)) :
        (Fin k → ℝ) × (Fin m → ℝ)) :=
    (continuous_pi fun i => continuous_lengthFunction (c i)).prodMk
      (continuous_pi fun j => continuous_horocycleLength (q j))
  exact (ContinuousAt.comp (x := x) hG.continuousAt hL.continuousAt).congr (EventuallyEq.symm h)

/-- Only the values near the point matter. -/
theorem congr (hf : IsAnalyticNear f x) (h : ∀ᶠ y in 𝓝 x, g y = f y) : IsAnalyticNear g x := by
  obtain ⟨k, m, c, q, G, hG, hev⟩ := hf
  exact ⟨k, m, c, q, G, hG, by filter_upwards [h, hev] with y h1 h2 using h1.trans h2⟩

/-- An analytic function of finitely many functions analytic near a point. -/
theorem comp {K : Type*} [Fintype K] {f : K → DecoratedSpace ι → ℝ}
    (hf : ∀ i, IsAnalyticNear (f i) x) {H : (K → ℝ) → ℝ} (hH : AnalyticAt ℝ H fun i => f i x) :
    IsAnalyticNear (fun y => H fun i => f i y) x := by
  choose k m c q G hG hev using hf
  let c' : (Σ i, Fin (k i)) → C(Circle, S) := fun a => c a.1 a.2
  let q' : (Σ i, Fin (m i)) → Puncture ι := fun b => q b.1 b.2
  let σ := Fintype.equivFin (Σ i, Fin (k i))
  let τ := Fintype.equivFin (Σ i, Fin (m i))
  let L : ∀ i, ((Fin _ → ℝ) × (Fin _ → ℝ)) →L[ℝ] (Fin (k i) → ℝ) × (Fin (m i) → ℝ) := fun i =>
    ((ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (σ ⟨i, a⟩)).comp
        (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (τ ⟨i, b⟩)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hL : ∀ i (y : DecoratedSpace ι),
      L i (fun a => FiniteAreaSpace.lengthFunction (c' (σ.symm a)) y.forget,
        fun b => (y.horocycleLength (q' (τ.symm b)) : ℝ)) =
      (fun a => FiniteAreaSpace.lengthFunction (c i a) y.forget,
        fun b => (y.horocycleLength (q i b) : ℝ)) := fun i y =>
    Prod.ext (funext fun a => congrArg (fun d => FiniteAreaSpace.lengthFunction (c' d) y.forget)
        (σ.symm_apply_apply ⟨i, a⟩))
      (funext fun b => congrArg (fun d => (y.horocycleLength (q' d) : ℝ))
        (τ.symm_apply_apply ⟨i, b⟩))
  refine ⟨_, _, c' ∘ σ.symm, q' ∘ τ.symm, fun z => H fun i => G i (L i z), ?_, ?_⟩
  · refine AnalyticAt.comp_of_eq (g := H) hH (AnalyticAt.pi fun i =>
      (AnalyticAt.comp_of_eq (hG i) ((L i).analyticAt _) (hL i x))) (funext fun i => ?_)
    exact (congrArg (G i) (hL i x)).trans (hev i).self_of_nhds.symm
  · filter_upwards [eventually_all.2 hev] with y hy
    exact congrArg H (funext fun i => (hy i).trans (congrArg (G i) (hL i y).symm))

/-- Two analytic functions combined by an analytic function of two variables. -/
theorem comp₂ (hf : IsAnalyticNear f x) (hg : IsAnalyticNear g x) {H : ℝ → ℝ → ℝ}
    (hH : AnalyticAt ℝ (fun v : ℝ × ℝ => H v.1 v.2) (f x, g x)) :
    IsAnalyticNear (fun y => H (f y) (g y)) x :=
  comp (f := fun i : Bool => bif i then f else g) (x := x)
    (fun i => by cases i <;> assumption) (H := fun v => H (v true) (v false))
    (AnalyticAt.comp_of_eq (g := fun v : ℝ × ℝ => H v.1 v.2) (f := fun v : Bool → ℝ =>
      (v true, v false)) hH (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) true).prod
        (ContinuousLinearMap.proj false)).analyticAt _) rfl)

/-- An analytic function of an analytic function. -/
theorem comp₁ (hf : IsAnalyticNear f x) {H : ℝ → ℝ} (hH : AnalyticAt ℝ H (f x)) :
    IsAnalyticNear (fun y => H (f y)) x :=
  hf.comp₂ hf (H := fun a _ => H a) (AnalyticAt.comp_of_eq (g := H) hH analyticAt_fst rfl)

/-- Lengths of closed curves are analytic. -/
theorem of_lengthFunction (c : C(Circle, S)) :
    IsAnalyticNear (fun y : DecoratedSpace ι => FiniteAreaSpace.lengthFunction c y.forget) x :=
  ⟨1, 0, fun _ => c, Fin.elim0, fun v => v.1 0,
    (((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 0 → ℝ))).analyticAt _), .of_forall fun _ => rfl⟩

/-- Lengths of horocycles are analytic. -/
theorem of_horocycleLength (q : Puncture ι) :
    IsAnalyticNear (fun y : DecoratedSpace ι => (y.horocycleLength q : ℝ)) x :=
  ⟨0, 1, Fin.elim0, fun _ => q, fun v => v.2 0,
    (((ContinuousLinearMap.proj 0).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin 1 → ℝ))).analyticAt _), .of_forall fun _ => rfl⟩

/-- Constants are analytic. -/
theorem const (a : ℝ) : IsAnalyticNear (fun _ : DecoratedSpace ι => a) x :=
  ⟨0, 0, Fin.elim0, Fin.elim0, fun _ => a, analyticAt_const, .of_forall fun _ => rfl⟩

/-- Differences of analytic functions. -/
theorem sub (hf : IsAnalyticNear f x) (hg : IsAnalyticNear g x) :
    IsAnalyticNear (fun y => f y - g y) x :=
  hf.comp₂ hg (analyticAt_fst.sub analyticAt_snd)

/-- Products of analytic functions. -/
theorem mul (hf : IsAnalyticNear f x) (hg : IsAnalyticNear g x) :
    IsAnalyticNear (fun y => f y * g y) x :=
  hf.comp₂ hg (analyticAt_fst.mul analyticAt_snd)

/-- Quotients of analytic functions. -/
theorem div (hf : IsAnalyticNear f x) (hg : IsAnalyticNear g x) (h : g x ≠ 0) :
    IsAnalyticNear (fun y => f y / g y) x :=
  hf.comp₂ hg (analyticAt_fst.div analyticAt_snd h)

/-- The upper left entry of a matrix is analytic where the traces are. -/
theorem corner {a s t : DecoratedSpace ι → ℝ} (ha : IsAnalyticNear a x) (hs : IsAnalyticNear s x)
    (ht : IsAnalyticNear t x) (h1 : 1 < a x) :
    IsAnalyticNear (fun y => corner (a y) (s y) (t y)) x := by
  have hinv : IsAnalyticNear (fun y => (a y)⁻¹) x :=
    ha.comp₁ (analyticAt_inv (one_pos.trans h1).ne')
  exact (ht.sub (hinv.mul hs)).div (ha.sub hinv) (sub_inv_ne_zero h1)

/-- A matrix is analytic where four traces are. -/
theorem recover {a α δ s₀ s₁ s₂ s₃ : DecoratedSpace ι → ℝ} {b : ℝ} (ha : IsAnalyticNear a x)
    (hα : IsAnalyticNear α x) (hδ : IsAnalyticNear δ x) (h₀ : IsAnalyticNear s₀ x)
    (h₁ : IsAnalyticNear s₁ x) (h₂ : IsAnalyticNear s₂ x) (h₃ : IsAnalyticNear s₃ x)
    (ha1 : 1 < a x) (hb : b ≠ 0) (hαδ : α x * δ x ≠ 1) (i j : Fin 2) :
    IsAnalyticNear (fun y => recover (a y) (α y) (δ y) b (s₀ y) (s₁ y) (s₂ y) (s₃ y) i j) x := by
  have c₀ := ha.corner h₀ h₁ ha1
  have c₁ := ha.corner h₂ h₃ ha1
  have hd := h₀.sub c₀
  have hb' := const (x := x) b
  fin_cases i <;> fin_cases j
  · exact c₀
  · exact ((h₂.sub c₁).sub (hδ.mul hd)).div (((hα.mul hδ).sub (const 1)).div hb' hb)
      (div_ne_zero (sub_ne_zero.2 hαδ) hb)
  · exact (c₁.sub (hα.mul c₀)).div hb' hb
  · exact hd

end IsAnalyticNear

end FurtherNotions.Fricke
