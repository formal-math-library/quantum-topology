/-
The bundle with connection that fills in the punctures.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.Patching.ExhaustionTrivialisation
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Filling in the punctures of a bundle with connection

A cocycle with connection forms on a cover of an open part of a manifold, together with
trivialisations of it on punctured neighbourhoods of the missing points in which the connection
extends smoothly over the points, gives a bundle with connection on the whole manifold: one adds
one trivialising set round each missing point.  In Uhlenbeck's compactness theorem this is the
limit bundle, with second Chern number possibly smaller than that of the sequence.

## Main definitions

* `GaugePatching.FillingData`: the cocycle, the trivialisations round the punctures and the
  forms in all of them.
* `GaugePatching.FillingData.bundle`: the filled bundle.
* `GaugePatching.FillingData.connection`: the filled connection.
* `GaugePatching.chartForm`: a one-form given in coordinates on an open set.

## Main results

* `GaugePatching.FillingData.curvature_inl`, `GaugePatching.FillingData.curvature_inr`: the
  curvature of the filled connection.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace GaugePatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A cocycle `trans` with connection forms `form` on the sets `outer a`, and round each of the
punctures a set `inner s`, meeting no other `inner t`, with functions `triv s a` that trivialise
the cocycle on it and carry the forms to one form `innerForm s` defined on all of it. -/
structure FillingData (G : Submonoid 𝔸) (κ σ : Type w) where
  /-- The sets of the given cocycle. -/
  outer : κ → Set M
  /-- The sets round the punctures. -/
  inner : σ → Set M
  /-- The given sets are open. -/
  isOpen_outer : ∀ a, IsOpen (outer a)
  /-- The sets round the punctures are open. -/
  isOpen_inner : ∀ s, IsOpen (inner s)
  /-- The sets round different punctures are disjoint. -/
  disjoint_inner : ∀ s t, s ≠ t → Disjoint (inner s) (inner t)
  /-- All sets together cover the manifold. -/
  exists_mem : ∀ x, (∃ a, x ∈ outer a) ∨ ∃ s, x ∈ inner s
  /-- The cocycle. -/
  trans : κ → κ → M → 𝔸
  /-- The cocycle is smooth. -/
  contMDiffOn_trans : ∀ a b, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (trans a b) (outer a ∩ outer b)
  /-- The cocycle has values in the group. -/
  trans_mem : ∀ a b, ∀ x ∈ outer a ∩ outer b, trans a b x ∈ G
  /-- The cocycle is one on the diagonal. -/
  trans_self : ∀ a, ∀ x ∈ outer a, trans a a x = 1
  /-- The cocycle condition. -/
  trans_mul : ∀ a b c, ∀ x ∈ outer a ∩ outer b ∩ outer c, trans a b x * trans b c x = trans a c x
  /-- The given forms. -/
  form : κ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸
  /-- The given forms are smooth. -/
  smoothOn_form : ∀ a x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (form a))
    ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' outer a)
  /-- The given forms have values in the Lie algebra. -/
  form_mem : ∀ a, ∀ x ∈ outer a, ∀ v, form a x v ∈ Gauge.lieAlgebra G
  /-- The given forms obey the rule of change. -/
  form_compatible : ∀ a b, ∀ x ∈ outer a ∩ outer b, ∀ v : TangentSpace I x,
    form b x ![v] = trans b a x * form a x ![v] * trans a b x +
      trans b a x * NormedSpace.fromTangentSpace (trans a b x)
        (mfderiv I 𝓘(ℝ, 𝔸) (trans a b) x v)
  /-- The trivialisations round the punctures. -/
  triv : σ → κ → M → 𝔸
  /-- The trivialisations are smooth. -/
  contMDiffOn_triv : ∀ s a, ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (triv s a) (inner s ∩ outer a)
  /-- The trivialisations have values in the group. -/
  triv_mem : ∀ s a, ∀ x ∈ inner s ∩ outer a, triv s a x ∈ G
  /-- The trivialisations split the cocycle. -/
  triv_mul : ∀ s a b, ∀ x ∈ inner s ∩ (outer a ∩ outer b),
    triv s a x * trans a b x = triv s b x
  /-- The forms round the punctures. -/
  innerForm : σ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸
  /-- The forms round the punctures are smooth. -/
  smoothOn_innerForm : ∀ s x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (innerForm s))
    ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' inner s)
  /-- The forms round the punctures have values in the Lie algebra. -/
  innerForm_mem : ∀ s, ∀ x ∈ inner s, ∀ v, innerForm s x v ∈ Gauge.lieAlgebra G
  /-- The forms round the punctures are carried to the given ones by the trivialisations. -/
  innerForm_compatible : ∀ s a, ∀ x ∈ inner s ∩ outer a, ∀ v : TangentSpace I x,
    form a x ![v] = (triv s a x)⁻¹ʳ * innerForm s x ![v] * triv s a x +
      (triv s a x)⁻¹ʳ * NormedSpace.fromTangentSpace (triv s a x)
        (mfderiv I 𝓘(ℝ, 𝔸) (triv s a) x v)

variable {I M} {G : Submonoid 𝔸} {κ σ : Type w}

namespace FillingData

variable (d : FillingData I M G κ σ)

/-- The cover of the filled bundle. -/
def baseSet : κ ⊕ σ → Set M := Sum.elim d.outer d.inner

/-- The transition functions of the filled bundle. -/
def transition : κ ⊕ σ → κ ⊕ σ → M → 𝔸
  | .inl a, .inl b => d.trans a b
  | .inl a, .inr s => fun x => (d.triv s a x)⁻¹ʳ
  | .inr s, .inl a => d.triv s a
  | .inr _, .inr _ => fun _ => 1

/-- Two inner sets with a common point are the same. -/
theorem eq_of_mem_inner {s t : σ} {x : M} (hs : x ∈ d.inner s) (ht : x ∈ d.inner t) : s = t := by
  by_contra h
  exact Set.disjoint_left.1 (d.disjoint_inner s t h) hs ht

omit [IsManifold I ∞ M] in
/-- The inverse of a smooth function with invertible values is smooth. -/
theorem contMDiffOn_ringInverse [CompleteSpace 𝔸] {f : M → 𝔸} {W : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ f W) (hu : ∀ x ∈ W, IsUnit (f x)) :
    ContMDiffOn I 𝓘(ℝ, 𝔸) ∞ (fun x => (f x)⁻¹ʳ) W := by
  intro x hx
  obtain ⟨u, hu⟩ := hu x hx
  have hi : ContDiffAt ℝ ∞ Ring.inverse (f x) := hu ▸ contDiffAt_ringInverse ℝ u
  exact hi.contMDiffAt.comp_contMDiffWithinAt x (hf x hx)

/-- The filled bundle: one more trivialisation round each puncture. -/
def bundle [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) :
    Gauge.MatrixBundle.{w} I M G where
  ι := κ ⊕ σ
  baseSet := d.baseSet
  isOpen_baseSet i := by
    cases i with
    | inl a => exact d.isOpen_outer a
    | inr s => exact d.isOpen_inner s
  exists_mem x := by
    obtain ⟨a, ha⟩ | ⟨s, hs⟩ := d.exists_mem x
    exacts [⟨.inl a, ha⟩, ⟨.inr s, hs⟩]
  transition := d.transition
  contMDiffOn_transition i j := by
    cases i with
    | inl a =>
      cases j with
      | inl b => exact d.contMDiffOn_trans a b
      | inr s =>
        exact contMDiffOn_ringInverse ((d.contMDiffOn_triv s a).mono fun x hx => ⟨hx.2, hx.1⟩)
          fun x hx => (hG _ (d.triv_mem s a x ⟨hx.2, hx.1⟩)).1
    | inr s =>
      cases j with
      | inl a => exact d.contMDiffOn_triv s a
      | inr t => exact contMDiffOn_const
  transition_mem i j x hx := by
    cases i with
    | inl a =>
      cases j with
      | inl b => exact d.trans_mem a b x hx
      | inr s => exact (hG _ (d.triv_mem s a x ⟨hx.2, hx.1⟩)).2
    | inr s =>
      cases j with
      | inl a => exact d.triv_mem s a x hx
      | inr t => exact G.one_mem
  transition_self i x hx := by
    cases i with
    | inl a => exact d.trans_self a x hx
    | inr s => rfl
  transition_mul i j k x hx := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        cases k with
        | inl c => exact d.trans_mul a b c x ⟨⟨hi, hj⟩, hk⟩
        | inr s =>
          have hua := (hG _ (d.triv_mem s a x ⟨hk, hi⟩)).1
          have hub := (hG _ (d.triv_mem s b x ⟨hk, hj⟩)).1
          show d.trans a b x * (d.triv s b x)⁻¹ʳ = (d.triv s a x)⁻¹ʳ
          refine hua.mul_left_cancel ?_
          rw [← mul_assoc, d.triv_mul s a b x ⟨hk, hi, hj⟩, Ring.mul_inverse_cancel _ hua,
            Ring.mul_inverse_cancel _ hub]
      | inr s =>
        cases k with
        | inl c =>
          have hua := (hG _ (d.triv_mem s a x ⟨hj, hi⟩)).1
          show (d.triv s a x)⁻¹ʳ * d.triv s c x = d.trans a c x
          rw [← d.triv_mul s a c x ⟨hj, hi, hk⟩, Ring.inverse_mul_cancel_left _ _ hua]
        | inr t =>
          obtain rfl := d.eq_of_mem_inner hj hk
          exact mul_one _
    | inr s =>
      cases j with
      | inl b =>
        cases k with
        | inl c => exact d.triv_mul s b c x ⟨hi, hj, hk⟩
        | inr t =>
          obtain rfl := d.eq_of_mem_inner hi hk
          exact Ring.mul_inverse_cancel _ (hG _ (d.triv_mem s b x ⟨hi, hj⟩)).1
      | inr t =>
        obtain rfl := d.eq_of_mem_inner hi hj
        exact one_mul _

open scoped Classical in
/-- The forms of the filled connection, zero off their sets. -/
def filledForm : κ ⊕ σ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸
  | .inl a => fun x => if x ∈ d.outer a then d.form a x else 0
  | .inr s => fun x => if x ∈ d.inner s then d.innerForm s x else 0

/-- On its set a filled form over a given set is the given form. -/
theorem filledForm_inl {a : κ} {x : M} (hx : x ∈ d.outer a) :
    d.filledForm (.inl a) x = d.form a x :=
  if_pos hx

/-- On its set a filled form round a puncture is the form given there. -/
theorem filledForm_inr {s : σ} {x : M} (hx : x ∈ d.inner s) :
    d.filledForm (.inr s) x = d.innerForm s x :=
  if_pos hx

/-- The filled connection. -/
def connection [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) :
    (d.bundle hG).Connection where
  form := d.filledForm
  smoothOn i x₀ := by
    cases i with
    | inl a =>
      refine (d.smoothOn_form a x₀).congr fun z hz => ?_
      simp only [Manifold.formInChartB, d.filledForm_inl hz.2]
    | inr s =>
      refine (d.smoothOn_innerForm s x₀).congr fun z hz => ?_
      simp only [Manifold.formInChartB, d.filledForm_inr hz.2]
  mem_lieAlgebra i x hx v := by
    cases i with
    | inl a => rw [d.filledForm_inl hx]; exact d.form_mem a x hx v
    | inr s => rw [d.filledForm_inr hx]; exact d.innerForm_mem s x hx v
  form_eq_zero i x hx := by
    cases i with
    | inl a => exact if_neg hx
    | inr s => exact if_neg hx
  compatible i j x hx v := by
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        rw [d.filledForm_inl hx.1, d.filledForm_inl hx.2]
        exact d.form_compatible a b x hx v
      | inr s =>
        have hsa : x ∈ d.inner s ∩ d.outer a := ⟨hx.2, hx.1⟩
        rw [d.filledForm_inl hx.1, d.filledForm_inr hx.2, d.innerForm_compatible s a x hsa v]
        obtain ⟨u, hu⟩ := (hG _ (d.triv_mem s a x hsa)).1
        have hτ : MDifferentiableAt I 𝓘(ℝ, 𝔸) (d.triv s a) x :=
          ((d.contMDiffOn_triv s a).contMDiffAt
            (((d.isOpen_inner s).inter (d.isOpen_outer a)).mem_nhds hsa)).mdifferentiableAt
            (by simp)
        have hd : HasMFDerivAt I 𝓘(ℝ, 𝔸) (fun y => (d.triv s a y)⁻¹ʳ) x
            ((-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ↑u⁻¹ ↑u⁻¹).comp
              (mfderiv I 𝓘(ℝ, 𝔸) (d.triv s a) x)) :=
          HasMFDerivAt.comp x
            (g := Ring.inverse) (hu ▸ hasFDerivAt_ringInverse u).hasMFDerivAt hτ.hasMFDerivAt
        show _ = d.triv s a x * _ * (d.triv s a x)⁻¹ʳ + d.triv s a x *
          NormedSpace.fromTangentSpace ((d.triv s a x)⁻¹ʳ)
            (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (d.triv s a y)⁻¹ʳ) x v)
        rw [hd.mfderiv]
        show _ = d.triv s a x * _ * (d.triv s a x)⁻¹ʳ + d.triv s a x *
          -((↑u⁻¹ : 𝔸) * (NormedSpace.fromTangentSpace (d.triv s a x)
            (mfderiv I 𝓘(ℝ, 𝔸) (d.triv s a) x v)) * ↑u⁻¹)
        rw [← hu, Ring.inverse_unit]
        simp only [mul_add, add_mul, mul_neg, mul_assoc, Units.mul_inv, mul_one,
          Units.mul_inv_cancel_left]
        abel
    | inr s =>
      cases j with
      | inl a =>
        rw [d.filledForm_inl hx.2, d.filledForm_inr hx.1]
        exact d.innerForm_compatible s a x hx v
      | inr t =>
        obtain rfl := d.eq_of_mem_inner hx.1 hx.2
        have h1 : mfderiv I 𝓘(ℝ, 𝔸) ((d.bundle hG).transition (.inr s) (.inr s)) x = 0 :=
          mfderiv_const
        rw [h1]
        show _ = 1 * _ * 1 + 1 * _
        simp

/-- Over a given set the curvature of the filled connection is that of the given form. -/
theorem curvature_inl [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {a : κ} {x : M}
    (hx : x ∈ d.outer a) :
    (d.connection hG).curvature (.inl a) x =
      (Manifold.extDeriv I (d.form a) +
        Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) (d.form a) (d.form a)) x := by
  show Manifold.extDeriv I (d.filledForm (.inl a)) x + Manifold.wedgeOne I _ _ _ x = _
  rw [Manifold.extDeriv_congr_of_eqOn (d.isOpen_outer a) (fun y hy => d.filledForm_inl hy) hx]
  exact congrArg (_ + ·) (Manifold.wedgeOne_congr _ (d.filledForm_inl hx) (d.filledForm_inl hx))

/-- Round a puncture the curvature of the filled connection is that of the form given there. -/
theorem curvature_inr [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G) {s : σ} {x : M}
    (hx : x ∈ d.inner s) :
    (d.connection hG).curvature (.inr s) x =
      (Manifold.extDeriv I (d.innerForm s) +
        Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) (d.innerForm s) (d.innerForm s)) x := by
  show Manifold.extDeriv I (d.filledForm (.inr s)) x + Manifold.wedgeOne I _ _ _ x = _
  rw [Manifold.extDeriv_congr_of_eqOn (d.isOpen_inner s) (fun y hy => d.filledForm_inr hy) hx]
  exact congrArg (_ + ·) (Manifold.wedgeOne_congr _ (d.filledForm_inr hx) (d.filledForm_inr hx))

end FillingData

/-! ### Forms given in coordinates -/

/-- The one-form on `M` that has the values `b` in the coordinates `φ`. -/
def chartForm (φ : M → E) (b : E → E [⋀^Fin 1]→L[ℝ] 𝔸) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
  Manifold.pullback I 𝓘(ℝ, E) φ b

omit [IsManifold I ∞ M] in
/-- The value of a form given in coordinates. -/
theorem chartForm_apply (φ : M → E) (b : E → E [⋀^Fin 1]→L[ℝ] 𝔸) (x : M)
    (v : TangentSpace I x) :
    chartForm (I := I) φ b x ![v] = b (φ x) ![mfderiv I 𝓘(ℝ, E) φ x v] := by
  refine congrArg (b (φ x)) ?_
  funext i
  fin_cases i
  rfl

omit [IsManifold I ∞ M] in
/-- A form given in coordinates has its values where the coordinate form has them. -/
theorem chartForm_mem {φ : M → E} {b : E → E [⋀^Fin 1]→L[ℝ] 𝔸} {S : Set 𝔸} {x : M}
    (h : ∀ w, b (φ x) w ∈ S) (v : Fin 1 → TangentSpace I x) : chartForm (I := I) φ b x v ∈ S :=
  h _

omit [IsManifold I ∞ M] in
/-- A coordinate form read in a preferred chart of the model space is itself. -/
theorem formInChartB_self (b : E → E [⋀^Fin 1]→L[ℝ] 𝔸) (y : E) :
    Manifold.formInChartB 𝓘(ℝ, E) y b = b :=
  (Manifold.formInChart_modelSpace 𝓘(ℝ, E) (V := 𝔸) (k := 1) y b).trans (by rfl)

/-- A form given in coordinates by a smooth form is smooth. -/
theorem contDiffOn_formInChartB_chartForm {φ : M → E} {W : Set M} {O : Set E} (hW : IsOpen W)
    (hO : IsOpen O) (hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ W) (hWO : MapsTo φ W O)
    {b : E → E [⋀^Fin 1]→L[ℝ] 𝔸} (hb : ContDiffOn ℝ ∞ b O) (x₀ : M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (chartForm (I := I) φ b))
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W) := by
  intro z hz
  refine (Manifold.contDiffWithinAt_formInChart x₀ hz.1 ?_).mono
    (inter_subset_left.trans (extChartAt_target_subset_range x₀))
  refine Manifold.contDiffWithinAt_formInChart_pullback
    (eventually_of_mem (hW.mem_nhds hz.2) fun y hy => hφ.contMDiffAt (hW.mem_nhds hy)) ?_
  exact (formInChartB_self b _).symm ▸ (hb.contDiffAt (hO.mem_nhds (hWO hz.2))).contDiffWithinAt

/-! ### Trivialisations and conjugations -/

section Conjugation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {κ' : Type*}
  {U : κ' → Set F} {g g' : κ' → κ' → F → 𝔸}

end Conjugation

end GaugePatching

end
