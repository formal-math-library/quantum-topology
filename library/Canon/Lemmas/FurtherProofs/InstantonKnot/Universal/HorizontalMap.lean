/-
The parts of tangent vectors at irreducible connections as linear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalTransform

/-!
# The parts of tangent vectors as linear maps

The vertical and the horizontal part of a tangent vector at an irreducible connection, and the
curvature of the horizontal vectors, are extended linearly from the smooth one-forms with imaginary
values to all one-forms.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.smoothPart`: a projection to the smooth one-forms
  with imaginary values.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeMap`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalMap`: the two parts.
* `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalCurvatureForm`: the curvature.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {W X : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]

open Classical in
/-- The function `f` as a linear map, zero if it is not linear. -/
def linearize (f : W → X) : W →ₗ[ℝ] X := if h : IsLinearMap ℝ f then h.mk' f else 0

theorem linearize_apply {f : W → X} (h : IsLinearMap ℝ f) (w : W) : linearize f w = f w := by
  rw [linearize, dif_pos h, IsLinearMap.mk'_apply]

/-- The alternating function `f v w - f w v` of two vectors. -/
def alternate (f : W →ₗ[ℝ] W →ₗ[ℝ] X) : W [⋀^Fin 2]→ₗ[ℝ] X :=
  AlternatingMap.alternatizeUncurryFin
    { toFun w := AlternatingMap.ofSubsingleton ℝ W X (0 : Fin 1) (f w)
      map_add' v w := by ext; simp
      map_smul' c w := by ext; simp }

theorem alternate_apply (f : W →ₗ[ℝ] W →ₗ[ℝ] X) (v : Fin 2 → W) :
    alternate f v = f (v 0) (v 1) - f (v 1) (v 0) := by
  rw [alternate, AlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

end Algebra

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

section

variable (F : QuaternionBundle T) {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

theorem exists_smoothPart : ∃ L : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ]
    M → PiLp 2 fun _ : Fin n => ℍ[ℝ], (∀ b, F.IsConnection (L b)) ∧
      ∀ b, F.IsConnection b → L b = b := by
  let S : Submodule ℝ (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
    { carrier := {b | F.IsConnection b}
      add_mem' := fun hb hc => hb.add hc
      zero_mem' := isConnection_zero
      smul_mem' := fun c _ hb => hb.const_smul c }
  obtain ⟨L, hL⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  exact ⟨S.subtype ∘ₗ L, fun b => (L b).2, fun b hb =>
    congrArg Subtype.val (LinearMap.congr_fun hL ⟨b, hb⟩)⟩

/-- A linear projection of all one-forms to the smooth ones with imaginary values. -/
def smoothPart : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] M → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  F.exists_smoothPart.choose

variable {F}

theorem isConnection_smoothPart (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.IsConnection (F.smoothPart b) := F.exists_smoothPart.choose_spec.1 b

theorem smoothPart_apply (hb : F.IsConnection b) : F.smoothPart b = b :=
  F.exists_smoothPart.choose_spec.2 b hb

end

section

variable (F : QuaternionBundle T)

/-- The irreducible connections. -/
def irreducibles : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
  {A | F.IsConnection A ∧ F.IsIrreducible A}

variable (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The vertical part as a linear map. -/
def gaugeMap : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] M → ℍ[ℝ] :=
  linearize fun b => F.gaugePart A (F.smoothPart b)

/-- The horizontal part as a linear map. -/
def horizontalMap : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] M → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  linearize fun b => F.horizontalPart A (F.smoothPart b)

/-- The curvature of the horizontal vectors as an alternating map. -/
def horizontalCurvatureForm : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) [⋀^Fin 2]→ₗ[ℝ] (M → ℍ[ℝ]) :=
  (1 / 2 : ℝ) • alternate (linearize fun b => linearize fun c =>
    F.verticalCurvature A (F.horizontalMap A b) (F.horizontalMap A c))

end

variable {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u ξ : M → ℍ[ℝ]}

theorem mem_irreducibles_gaugeTransform [T2Space M] [BoundarylessManifold I M]
    (hA : A ∈ F.irreducibles) (hu : u ∈ F.gaugeGroup) : F.gaugeTransform u A ∈ F.irreducibles :=
  ⟨hA.1.gaugeTransform hu, hA.2.gaugeTransform hu⟩

theorem smoothPart_variation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {p : P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hB' : MapsTo B U F.irreducibles) (hp : p ∈ U) (v : P) :
    F.smoothPart (variation B p v) = variation B p v :=
  smoothPart_apply (isConnection_fderiv hU hB (fun _ hp => (hB' hp).1.2) hp v)

variable [T.HasGreen] (hA : A ∈ F.irreducibles)
include hA

theorem gaugeMap_apply (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeMap A b = F.gaugePart A (F.smoothPart b) :=
  linearize_apply ⟨fun b c => by
    rw [map_add, gaugePart_add hA.1.1 hA.2 (isConnection_smoothPart b) (isConnection_smoothPart c)],
    fun r b => by rw [map_smul, gaugePart_smul hA.1.1 hA.2 (isConnection_smoothPart b)]⟩ b

theorem horizontalMap_apply (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.horizontalMap A b = F.horizontalPart A (F.smoothPart b) :=
  linearize_apply ⟨fun b c => by
    rw [map_add, horizontalPart_add hA.1 hA.2 (isConnection_smoothPart b)
      (isConnection_smoothPart c)],
    fun r b => by rw [map_smul, horizontalPart_smul hA.1 hA.2 (isConnection_smoothPart b)]⟩ b

theorem isConnection_horizontalMap (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.IsConnection (F.horizontalMap A b) := by
  rw [horizontalMap_apply hA]
  exact isConnection_horizontalPart hA.1.1 (isConnection_smoothPart b)

theorem horizontalCurvatureForm_apply (b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.horizontalCurvatureForm A b =
      F.verticalCurvature A (F.horizontalMap A (b 0)) (F.horizontalMap A (b 1)) := by
  have hh := isConnection_horizontalMap hA
  have hs (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) := verticalCurvature_swap hA.1 hA.2 (hh c) (hh b)
  have h1 (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : IsLinearMap ℝ fun c =>
      F.verticalCurvature A (F.horizontalMap A b) (F.horizontalMap A c) :=
    ⟨fun c c' => by
      rw [hs, map_add, verticalCurvature_add hA.1 hA.2 (hh c) (hh c') (hh b), neg_add, hs b c,
        hs b c'],
    fun r c => by
      rw [hs, map_smul, verticalCurvature_smul hA.1 hA.2 (hh c) (hh b), ← smul_neg, hs b c]⟩
  have h2 : IsLinearMap ℝ fun b => linearize fun c =>
      F.verticalCurvature A (F.horizontalMap A b) (F.horizontalMap A c) :=
    ⟨fun b b' => LinearMap.ext fun c => by
      rw [LinearMap.add_apply, linearize_apply (h1 _), linearize_apply (h1 _),
        linearize_apply (h1 _), map_add, verticalCurvature_add hA.1 hA.2 (hh b) (hh b') (hh c)],
    fun r b => LinearMap.ext fun c => by
      rw [LinearMap.smul_apply, linearize_apply (h1 _), linearize_apply (h1 _), map_smul,
        verticalCurvature_smul hA.1 hA.2 (hh b) (hh c)]⟩
  rw [horizontalCurvatureForm, AlternatingMap.smul_apply, alternate_apply, linearize_apply h2,
    linearize_apply h2, linearize_apply (h1 _), linearize_apply (h1 _), hs (b 1) (b 0)]
  module

theorem horizontalCurvatureForm_eq_zero {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {i : Fin 2}
    (h : F.horizontalMap A (b i) = 0) : F.horizontalCurvatureForm A b = 0 := by
  have h1 (j : Fin 2) : F.horizontalMap A (Function.update b i 0 j) = F.horizontalMap A (b j) := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, map_zero, h]
    · rw [Function.update_of_ne hj]
  rw [horizontalCurvatureForm_apply hA, ← h1 0, ← h1 1, ← horizontalCurvatureForm_apply hA]
  exact (F.horizontalCurvatureForm A).map_coord_zero i (Function.update_self ..)

theorem horizontalMap_gaugeTransform [T2Space M] [BoundarylessManifold I M]
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (hb : F.IsConnection b) :
    F.horizontalMap (F.gaugeTransform u A) (conjForm u b) = conjForm u (F.horizontalMap A b) := by
  have h := mem_irreducibles_gaugeTransform hA hu
  rw [horizontalMap_apply h, horizontalMap_apply hA, smoothPart_apply hb,
    smoothPart_apply (hb.conjForm hu), horizontalPart_gaugeTransform hA.1 hA.2 hu hb]

theorem horizontalMap_covForm (hξ : F.IsSmooth ξ) (hξ' : ∀ x, (ξ x).re = 0) :
    F.horizontalMap A (F.covForm A ξ) = 0 := by
  rw [horizontalMap_apply hA, smoothPart_apply (isConnection_covForm hA.1 hξ hξ'),
    horizontalPart_covForm hA.1 hA.2 hξ hξ']

theorem horizontalCurvatureForm_gaugeTransform [T2Space M] [BoundarylessManifold I M]
    {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (hb : ∀ i, F.IsConnection (b i)) :
    F.horizontalCurvatureForm (F.gaugeTransform u A) (fun i => conjForm u (b i)) =
      fun x => (u x)⁻¹ * F.horizontalCurvatureForm A b x * u x := by
  have hh := isConnection_horizontalMap hA
  rw [horizontalCurvatureForm_apply (mem_irreducibles_gaugeTransform hA hu),
    horizontalCurvatureForm_apply hA, horizontalMap_gaugeTransform hA hu (hb 0),
    horizontalMap_gaugeTransform hA hu (hb 1),
    verticalCurvature_gaugeTransform hA.1 hA.2 hu (hh _) (hh _)]

omit hA

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {p : P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U)
  (hB : F.forms.IsSmoothFamily U B) (hB' : MapsTo B U F.irreducibles) (hp : p ∈ U)
include hU hB hB' hp

/-- The vertical parts of the derivatives of a family. -/
theorem gaugeMap_variation (v : P) :
    F.gaugeMap (B p) (variation B p v) = fun x => F.gaugeForm B p x v := by
  rw [gaugeMap_apply (hB' hp), smoothPart_variation hU hB hB' hp]
  exact funext fun x => (gaugeForm_apply hU hB (fun _ hp => (hB' hp).1.2)
    (fun _ hp => (hB' hp).2) hp x v).symm

/-- The horizontal parts of the derivatives of a family. -/
theorem horizontalMap_variation (v : P) : F.horizontalMap (B p) (variation B p v) =
    F.mixedCurvature B (F.gaugeForm B) p v := by
  rw [horizontalMap_apply (hB' hp), smoothPart_variation hU hB hB' hp,
    mixedCurvature_gaugeForm hU hB (fun _ hp => (hB' hp).1.2) (fun _ hp => (hB' hp).2) hp]
  rfl

/-- The curvature on the derivatives of a family. -/
theorem horizontalCurvatureForm_variation [I.Boundaryless] (v : Fin 2 → P) :
    F.horizontalCurvatureForm (B p) (fun i => variation B p (v i)) =
      fun x => localCurvature (fun q => F.gaugeForm B q x) univ p (v 0) (v 1) := by
  have h := mixedCurvature_gaugeForm hU hB (fun _ hp => (hB' hp).1.2) (fun _ hp => (hB' hp).2) hp
  rw [horizontalCurvatureForm_apply (hB' hp), horizontalMap_variation hU hB hB' hp,
    horizontalMap_variation hU hB hB' hp, localCurvature_gaugeForm hU hB
      (fun _ hp => (hB' hp).1.2) (fun _ hp => (hB' hp).2) hp, h, h]

end Family

end QuaternionBundle

end FurtherProofs.InstantonKnot
