/-
Almost complex structures over a cobordism as self-dual two-forms, and the deformed operators.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Closure
import Canon.Lemmas.FurtherProofs.SingularSigns.NormFrames

/-!
# Almost complex structures over a cobordism

An almost complex structure of `ℝ × S³` makes the sections over a cobordism complex.  If it is a
self-dual two-form of length one over the orbifold, then its complex structures are the products
with this form, and the operators which are deformed to their complex linear parts are deformed so
over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsOf`: the two-form of an almost complex
  structure.

## Main result

* `FurtherProofs.Orbifold.IsReadAs.deformedOperator`: the deformed operators.
-/

open scoped Quaternion
open SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm IsSmoothOver fieldForm formProduct readPath
  readValue toForm_imaginaryProduct)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

/-- The values of the deformed operator in the orthonormal frame. -/
theorem readValue_deformedOperator {N : Type*} {r : N → ℝ × ℍ[ℝ]} {V : ℝ → Set ℍ[ℝ]}
    {G R J : Gram4} {P : ℝ → Form → Form} {A : PairPath} {s : ℝ → ℝ} (φ : PairPath) (x : N) :
    readValue R r (deformedOperator V G P J A s φ) x =
      (1 - s (r x).1 / 2) • readValue R r (cobordismOperator V G P A φ) x -
        (s (r x).1 / 2) • readValue R r
          (valueStructure G J (cobordismOperator V G P A (oneFormStructure J φ))) x := by
  refine PiLp.ext (Fin.cases rfl fun i => ?_)
  simp only [readValue, deformedOperator]
  simp [Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, smul_comm _ (s (r x).1 / 2),
    smul_comm _ (1 - s (r x).1 / 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- The complex structures of sections which the almost complex structure `J` of `ℝ × S³` gives are
the products with the self-dual two-form `w` over the orbifold. -/
structure QuaternionBundle.TwoForm.IsOf (w : F.TwoForm) (V : ℝ → Set ℍ[ℝ]) (G R : Gram4)
    (r : X → ℝ × ℍ[ℝ]) (J : Gram4) : Prop where
  isSmoothOver (μ ν : Fin 4) : IsSmoothOver V fun t x => J t x μ ν
  readPath_eq (u : PairPath) {x : X} : (r x).2 ∈ V (r x).1 →
    readPath R r (oneFormStructure J u) x =
      -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (readPath R r u x)
  readValue_eq (u : PairPath) {x : X} : (r x).2 ∈ V (r x).1 →
    readValue R r (valueStructure G J u) x =
      -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) (readValue R r u x)

/-- **The deformed linearised operators** over the orbifold. -/
theorem IsReadAs.deformedOperator (h : IsCobordism V G A₀ R F r) {w : F.TwoForm} {J : Gram4}
    (hw : w.IsOf V G R r J) {P : ℝ → Form → Form} {A : PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : IsReadAs F V G R r (cobordismOperator V G P A) L) {s : ℝ → ℝ}
    (hs : T.IsBoundedCutoff fun x => s (r x).1) :
    IsReadAs F V G R r (deformedOperator V G P J A s) (w.deform hs L) := by
  intro φ hφ
  have hJφ : oneFormStructure J φ ∈ (cobordismSpaces V G).testSections :=
    SobolevData.applyMatrix_mem_testSections (S := cobordismSpaces V G) h.isReading.isOpen
      (C := fun t x => -(J t x).transpose) (fun i j => (hw.isSmoothOver j i).neg) hφ
  obtain ⟨h1, K, hK⟩ := hL φ hφ
  obtain ⟨h2, K', hK'⟩ := hL _ hJφ
  refine ⟨fun t x hx => ?_, K, ?_⟩
  · obtain ⟨h3, h4⟩ := h1 t x hx
    obtain ⟨h5, h6⟩ := h2 t x hx
    simp [SingularInstanton.deformedOperator, valueStructure, applyMatrix, h3, h4, h5, h6]
  obtain rfl : K' = w.jetStructure K := F.imaginaryForms.injective_jetValue <| by
    rw [w.jetValue_jetStructure]
    refine Lp.ext ?_
    filter_upwards [hK, hK', w.coeFn_lpStructure (F.imaginaryForms.jetValue K), h.ae_mem]
      with x e1 e2 e3 hx
    refine InstantonKnot.toForm.injective ?_
    rw [e3, map_neg, toForm_imaginaryProduct, e1.1, e2.1, hw.readPath_eq φ hx]
  set f := L K
  set g := L (w.jetStructure K)
  have e0 : w.deform hs L K =
      f - lpSmul (ImaginaryForm 4) hs ((2⁻¹ : ℝ) • (f + w.lpStructure g)) := by
    refine congrArg (fun u => f - lpSmul (ImaginaryForm 4) hs u) ?_
    change f - (2⁻¹ : ℝ) • (f - w.lpStructure g) = _
    module
  filter_upwards [hK, hK', h.ae_mem,
    Lp.coeFn_sub f (lpSmul (ImaginaryForm 4) hs ((2⁻¹ : ℝ) • (f + w.lpStructure g))),
    coeFn_lpSmul hs ((2⁻¹ : ℝ) • (f + w.lpStructure g)),
    Lp.coeFn_smul (2⁻¹ : ℝ) (f + w.lpStructure g), Lp.coeFn_add f (w.lpStructure g),
    w.coeFn_lpStructure g] with x e1 e2 hx e3 e4 e5 e6 e7
  refine ⟨e1.1, ?_⟩
  rw [readValue_deformedOperator, hw.readValue_eq _ hx, ← e1.2, ← e2.2, ← toForm_imaginaryProduct,
    e0, e3, Pi.sub_apply, e4, e5, Pi.smul_apply, e6, Pi.add_apply, e7]
  simp only [map_sub, map_add, map_smul, map_neg]
  module

end FurtherProofs.Orbifold
