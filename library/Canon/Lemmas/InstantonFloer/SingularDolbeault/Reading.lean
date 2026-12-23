/-
The operator `∂̄ + ∂̄*` of a cobordism and the standard homotopy over its orbifold.
-/
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts
import Canon.Lemmas.FurtherProofs.SingularCobordism.StructureForm
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismForms

/-!
# The standard homotopy of a cobordism over its orbifold

The linearised operator `D_A` of a connection over a cobordism is joined to `∂̄_A + ∂̄_A*`.  Both
operators are read over the orbifold of the cobordism.  There `∂̄_A + ∂̄_A*` is made from the
linearised operator without a perturbation by the two-form of the almost complex structure.

## Main definition

* `SingularInstanton.standardHomotopy`: the operators between `D_A` and `∂̄_A + ∂̄_A*`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.IsOf.toFun_eq`: the two-form of an almost
  complex structure.
* `FurtherProofs.Orbifold.IsReadAs.dolbeaultOperator`: the operator `∂̄_A + ∂̄_A*`.
* `FurtherProofs.Orbifold.IsReadAs.standardHomotopy`: **the standard homotopy.**
-/

open scoped Matrix Quaternion
open SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm component fieldForm formProduct productMatrix
  readPath readValue scalarPart)

noncomputable section

namespace SingularInstanton

/-- **The standard homotopy**: the operators `(1 - s) D_A + s (∂̄_A + ∂̄_A*)` over a cobordism for a
function `s` of the time. -/
def standardHomotopy (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (J : Gram4) (A : PairPath)
    (s : ℝ → ℝ) (u : PairPath) : PairPath := fun t =>
  (1 - s t) • cobordismOperator W G P A u t + s t • dolbeaultOperator W G J A u t

end SingularInstanton

namespace FurtherProofs.Orbifold

open OrbifoldSpace

set_option maxSynthPendingDepth 3

/-- The complex linear part of the map `P` that keeps only the functions, at almost every point. -/
theorem ae_toForm_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P I : Lp (ImaginaryForm 4) 2 μ → Lp (ImaginaryForm 4) 2 μ}
    {i : X → (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hP : ∀ f, ∀ᵐ x ∂μ, P f x = functionPart (f x))
    (hI : ∀ f, ∀ᵐ x ∂μ, InstantonKnot.toForm (I f x) = i x (InstantonKnot.toForm (f x)))
    (f g : Lp (ImaginaryForm 4) 2 μ) : ∀ᵐ x ∂μ,
      InstantonKnot.toForm ((f + (P g + I (P (I g)))) x) = InstantonKnot.toForm (f x) +
        (scalarPart (InstantonKnot.toForm (g x)) +
          i x (scalarPart (i x (InstantonKnot.toForm (g x))))) := by
  filter_upwards [Lp.coeFn_add f (P g + I (P (I g))), Lp.coeFn_add (P g) (I (P (I g))), hP g,
    hP (I g), hI g, hI (P (I g))] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.add_apply, map_add, map_add, h6, h3, h4, toForm_functionPart,
    toForm_functionPart, h5]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

/-- **The two-form of an almost complex structure** which is orthogonal for the metric. -/
theorem QuaternionBundle.TwoForm.IsOf.toFun_eq {w : F.TwoForm} (hw : w.IsOf V G R r J)
    (h : IsCobordism V G A₀ R F r) {x : X} (hx : (r x).2 ∈ V (r x).1)
    (hJ : J (r x).1 (r x).2 * J (r x).1 (r x).2 = -1 ∧ IsPositive (J (r x).1 (r x).2) ∧
      (J (r x).1 (r x).2)ᵀ * G (r x).1 (r x).2 * J (r x).1 (r x).2 = G (r x).1 (r x).2) :
    w.toFun x = structureForm G R J r x := by
  have e1 : r (proj (lift (I := I) x)) = r x := congrArg r (proj_lift x)
  have h1 := structureForm_eq (J := J) (y := lift x) h.isReading
  have h2 := h.isReading.det_pos (t := (r x).1) hx
  simp only [structureForm, readPath, readValue, Function.comp_apply, e1] at h1
  have h3 := fun u => ((h1 hx hJ.1 hJ.2.1 hJ.2.2).2 u).1
  set Q := R (r x).1 (r x).2
  let u : PairPath := fun _ =>
    (fun _ => ((Q⁻¹ 0 0 : ℝ) : ℍ[ℝ]), fun k _ => ((Q⁻¹ k.succ 0 : ℝ) : ℍ[ℝ]))
  have h4 : readPath R r u x = WithLp.toLp 2 (Pi.single 0 1) := by
    refine PiLp.ext fun μ => ?_
    have h5 (ν : Fin 4) : component u ν (r x).1 (r x).2 = ((Q⁻¹ ν 0 : ℝ) : ℍ[ℝ]) :=
      Fin.cases rfl (fun _ => rfl) ν
    have h6 : ∑ ν, Q μ ν * Q⁻¹ ν 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ 0 := by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h2.ne')]
    have h7 : readPath R r u x μ = ((∑ ν, Q μ ν * Q⁻¹ ν 0 : ℝ) : ℍ[ℝ]) := by
      change ∑ ν, Q μ ν • component u ν (r x).1 (r x).2 = _
      simp [h5, Fin.sum_univ_succ, ← Quaternion.coe_mul_eq_smul]
    rw [h7, h6]
    by_cases h8 : μ = 0
    · subst h8
      simp
    · simp [h8]
  have h5 := (hw.readPath_eq u hx).symm.trans (h3 u)
  have h6 (m : PiLp 2 fun _ : Fin 3 => ℝ) (i : Fin 3) : (-formProduct ℍ[ℝ] (fieldForm m)
      (WithLp.toLp 2 (Pi.single 0 1))) i.succ = ((-m i : ℝ) : ℍ[ℝ]) := by
    have e0 : fieldForm m 0 = 0 := rfl
    have e1 : fieldForm m 1 = m 0 := rfl
    have e2 : fieldForm m 2 = m 1 := rfl
    have e3 : fieldForm m 3 = m 2 := rfl
    rw [PiLp.neg_apply, InstantonKnot.formProduct_apply]
    fin_cases i <;> simp [Fin.sum_univ_succ, productMatrix, InstantonKnot.symbolMatrix, e0, e1, e2,
      e3, ← Quaternion.coe_mul_eq_smul]
  refine PiLp.ext fun i => ?_
  have h7 := congrArg (fun a => (a i.succ).re) h5
  rw [← h4] at h6
  exact neg_injective (((congrArg QuaternionAlgebra.re (h6 _ i)).symm.trans h7).trans
    (congrArg QuaternionAlgebra.re (h6 _ i)))

variable [I.Boundaryless]

/-- **The operator `∂̄_A + ∂̄_A*`** over the orbifold. -/
theorem IsReadAs.dolbeaultOperator (h : IsCobordism V G A₀ R F r) {w : F.TwoForm}
    (hw : w.IsOf V G R r J) (hJ : ∀ t, ∀ x ∈ V t, J t x * J t x = -1 ∧ IsPositive (J t x) ∧
      (J t x)ᵀ * G t x * J t x = G t x) {A : PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : IsReadAs F V G R r (cobordismOperator V G 0 A) L) :
    IsReadAs F V G R r (dolbeaultOperator V G J A) (w.dolbeaultPart L) := by
  intro φ hφ
  have hC := hL.deformedOperator h hw (s := fun _ => 1) (isBoundedCutoff_const T 1) φ hφ
  rw [w.deform_one] at hC
  obtain ⟨-, K', hC⟩ := hC
  obtain ⟨-, K, hK⟩ := hL φ hφ
  refine ⟨fun t x hx => ?_, K, ?_⟩
  · simp [SingularInstanton.dolbeaultOperator, SingularInstanton.restrict, hx]
  obtain rfl : K' = K := F.imaginaryForms.injective_jetValue <| Lp.ext <| by
    filter_upwards [hK, hC] with x e1 e2
    exact InstantonKnot.toForm.injective (e2.1.trans e1.1.symm)
  have e0 : w.dolbeaultPart L K' = w.complexPart L K' +
      (functionPart.compLpL 2 T.volume (L K' - w.complexPart L K') + w.lpStructure
        (functionPart.compLpL 2 T.volume (w.lpStructure (L K' - w.complexPart L K')))) := by
    rw [w.dolbeaultPart_eq]
    rfl
  filter_upwards [hK, hC, h.ae_mem, Lp.coeFn_sub (L K') (w.complexPart L K'),
    ae_toForm_add (fun f => functionPart.coeFn_compLpL (μ := T.volume) f)
      (i := fun x a => -formProduct ℍ[ℝ] (fieldForm (w.toFun x)) a) (fun f => by
        filter_upwards [w.coeFn_lpStructure f] with x h1
        rw [h1, map_neg, InstantonKnot.toForm_imaginaryProduct])
      (w.complexPart L K') (L K' - w.complexPart L K')] with x e1 e2 hx e3 e4
  refine ⟨e1.1, ?_⟩
  have k1 : (r ∘ proj) (lift (I := I) x) = r x := congrArg r (proj_lift x)
  have k2 (u : PairPath) : readValue R (r ∘ proj) u (lift (I := I) x) = readValue R r u x :=
    congrArg (readValue R r u) (proj_lift x)
  have k3 : structureForm G R J (r ∘ proj) (lift (I := I) x) = w.toFun x :=
    (congrArg (structureForm G R J r) (proj_lift x)).trans (hw.toFun_eq h hx (hJ _ _ hx)).symm
  have k4 := readValue_dolbeaultOperator (J := J) (y := lift x) h.isReading
    (by rwa [k1]) (by rw [k1]; exact (hJ _ _ hx).1) (by rw [k1]; exact (hJ _ _ hx).2.1)
    (by rw [k1]; exact (hJ _ _ hx).2.2) A φ
  simp only [k2, k3, ← e1.2, ← e2.2] at k4
  rw [k4, e0, e4, e3, Pi.sub_apply, map_sub]

/-- **The standard homotopy** over the orbifold. -/
theorem IsReadAs.standardHomotopy (h : IsCobordism V G A₀ R F r) {w : F.TwoForm}
    (hw : w.IsOf V G R r J) (hJ : ∀ t, ∀ x ∈ V t, J t x * J t x = -1 ∧ IsPositive (J t x) ∧
      (J t x)ᵀ * G t x * J t x = G t x) {A : PairPath} {P : ℝ → Form → Form}
    {L L₀ : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : IsReadAs F V G R r (cobordismOperator V G P A) L)
    (hL₀ : IsReadAs F V G R r (cobordismOperator V G 0 A) L₀) {s : ℝ → ℝ}
    (hs : T.IsBoundedCutoff fun x => s (r x).1) :
    IsReadAs F V G R r (standardHomotopy V G P J A s) (F.switch hs L (w.dolbeaultPart L₀)) := by
  intro φ hφ
  obtain ⟨h1, K, hK⟩ := hL φ hφ
  obtain ⟨h2, K', hK'⟩ := hL₀.dolbeaultOperator h hw hJ φ hφ
  obtain rfl : K' = K := F.imaginaryForms.injective_jetValue <| Lp.ext <| by
    filter_upwards [hK, hK'] with x e1 e2
    exact InstantonKnot.toForm.injective (e2.1.trans e1.1.symm)
  refine ⟨fun t x hx => ?_, K', ?_⟩
  · obtain ⟨h3, h4⟩ := h1 t x hx
    obtain ⟨h5, h6⟩ := h2 t x hx
    simp [SingularInstanton.standardHomotopy, h3, h4, h5, h6]
  filter_upwards [hK, hK', Lp.coeFn_sub (L K') (lpSmul (ImaginaryForm 4) hs
      (L K' - w.dolbeaultPart L₀ K')), coeFn_lpSmul hs (L K' - w.dolbeaultPart L₀ K'),
    Lp.coeFn_sub (L K') (w.dolbeaultPart L₀ K')] with x e1 e2 a1 a2 a3
  refine ⟨e1.1, ?_⟩
  have h3 : readValue R r (SingularInstanton.standardHomotopy V G P J A s φ) x =
      (1 - s (r x).1) • readValue R r (cobordismOperator V G P A φ) x +
        s (r x).1 • readValue R r (SingularInstanton.dolbeaultOperator V G J A φ) x := by
    refine PiLp.ext (Fin.cases rfl fun i => ?_)
    simp only [readValue, SingularInstanton.standardHomotopy]
    simp [Finset.sum_add_distrib, Finset.smul_sum, smul_comm _ (s (r x).1),
      smul_comm _ (1 - s (r x).1)]
  rw [h3, ← e1.2, ← e2.2]
  refine (congrArg InstantonKnot.toForm a1).trans ?_
  rw [Pi.sub_apply, a2, a3, Pi.sub_apply]
  simp only [map_sub, map_smul]
  module

end FurtherProofs.Orbifold
