/-
The index of the deformation operator at a connection with a parallel section of imaginary units.
-/
import Canon.Lemmas.Manifold.AlmostComplexShear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weight
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# The index at a parallel section of imaginary units

Let a section of imaginary units be parallel for a connection.  The one-forms with imaginary values
are the sums of its multiples by real one-forms and of forms with values in a complex line.  So the
indices of the deformation operators on imaginary and on real one-forms are equal modulo two, with
any exponential weight.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsParallelUnit.even_index_sub`: the indices.
-/

open scoped Manifold ContDiff Quaternion ENNReal RealInnerProductSpace
open Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {X X₀ Y Y₀ : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup X₀] [Module ℝ X₀]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Y₀] [Module ℝ Y₀]

/-- The space `X` is the sum of the image of `i` and of a space with a complex structure `S / 2`. -/
private structure IsSplit (i : X₀ →ₗ[ℝ] X) (p : X →ₗ[ℝ] X₀) (S : X →ₗ[ℝ] X) : Prop where
  retract (a : X₀) : p (i a) = a
  proj (u : X) : p (S u) = 0
  square (u : X) : S (S u) = (4 : ℝ) • (i (p u) - u)

variable {i : X₀ →ₗ[ℝ] X} {p : X →ₗ[ℝ] X₀} {S : X →ₗ[ℝ] X} {i' : Y₀ →ₗ[ℝ] Y} {p' : Y →ₗ[ℝ] Y₀}
  {S' : Y →ₗ[ℝ] Y}

private theorem IsSplit.even [FiniteDimensional ℝ X] (h : IsSplit i p S) :
    Even ((finrank ℝ X : ℤ) - finrank ℝ X₀) := by
  have h1 := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun a => ⟨i a, h.retract a⟩, finrank_top] at h1
  rw [← h1, Nat.cast_add, add_sub_cancel_left]
  have hk : ∀ u ∈ p.ker, ((2⁻¹ : ℝ) • S) u ∈ p.ker := fun u _ => by simp [h.proj]
  refine (Int.even_coe_nat _).2 (LinearMap.even_finrank_of_comp_self_eq_neg_id
    (LinearMap.restrict _ hk) (LinearMap.ext fun u => Subtype.ext ?_))
  show (2⁻¹ : ℝ) • S ((2⁻¹ : ℝ) • S u) = -u
  rw [map_smul, h.square, show p u = 0 from u.2, map_zero]
  module

private theorem IsSplit.of_injective (h : IsSplit i' p' S') {j : X →ₗ[ℝ] Y} {j₀ : X₀ →ₗ[ℝ] Y₀}
    (hj : Function.Injective j) (hj₀ : Function.Injective j₀) (hi : ∀ a, j (i a) = i' (j₀ a))
    (hp : ∀ u, j₀ (p u) = p' (j u)) (hS : ∀ u, j (S u) = S' (j u)) : IsSplit i p S where
  retract a := hj₀ (by rw [hp, hi, h.retract])
  proj u := hj₀ (by rw [hp, hS, h.proj, map_zero])
  square u := hj (by rw [hS, hS, h.square, map_smul, map_sub, hi, hp])

/-- The indices of operators which respect two such sums. -/
private theorem IsSplit.even_index_sub (h : IsSplit i p S) (h' : IsSplit i' p' S')
    {D : X →ₗ[ℝ] Y} {D₀ : X₀ →ₗ[ℝ] Y₀} (hi : ∀ a, D (i a) = i' (D₀ a))
    (hp : ∀ u, D₀ (p u) = p' (D u)) (hS : ∀ u, D (S u) = S' (D u)) [FiniteDimensional ℝ D.ker]
    [FiniteDimensional ℝ (Y ⧸ D.range)] : Even (D.index - D₀.index) := by
  have h1 : IsSplit (i.restrict (p := D₀.ker) (q := D.ker) fun a ha => by
        rw [LinearMap.mem_ker, hi, ha, map_zero])
      (p.restrict (p := D.ker) (q := D₀.ker) fun u hu => by
        rw [LinearMap.mem_ker, hp, hu, map_zero])
      (S.restrict (p := D.ker) (q := D.ker) fun u hu => by
        rw [LinearMap.mem_ker, hS, hu, map_zero]) :=
    ⟨fun a => Subtype.ext (h.retract a), fun u => Subtype.ext (h.proj u),
      fun u => Subtype.ext (h.square u)⟩
  have h2 : IsSplit (D₀.range.mapQ D.range i' (by rintro _ ⟨a, rfl⟩; exact ⟨i a, hi a⟩))
      (D.range.mapQ D₀.range p' (by rintro _ ⟨u, rfl⟩; exact ⟨p u, hp u⟩))
      (D.range.mapQ D.range S' (by rintro _ ⟨u, rfl⟩; exact ⟨S u, hS u⟩)) := by
    constructor <;> intro u <;> induction u using Submodule.Quotient.induction_on with | _ u => ?_
    · exact congrArg D₀.range.mkQ (h'.retract u)
    · exact congrArg D₀.range.mkQ (h'.proj u)
    · exact congrArg D.range.mkQ (h'.square u)
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, sub_sub_sub_comm]
  exact h1.even.sub h2.even

end Algebra

/-- The commutator with a quaternion, on one-forms with imaginary values. -/
private def lieForm : ℍ[ℝ] →ₗ[ℝ] ImaginaryForm 4 →ₗ[ℝ] ImaginaryForm 4 :=
  (((mapForm 4 ∘ₗ (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip)).compr₂
    imaginaryPart.toLinearMap).flip ∘ₗ toForm.toLinearMap).flip

/-- The products of real one-forms with a quaternion. -/
private def timesForm : ℍ[ℝ] →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => ℝ) →ₗ[ℝ] ImaginaryForm 4 :=
  (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ ℍ[ℝ]).flip).compr₂ imaginaryPart.toLinearMap

/-- The components of one-forms along a quaternion. -/
private def partForm : ℍ[ℝ] →ₗ[ℝ] ImaginaryForm 4 →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  ((mapForm 4 ∘ₗ innerₗ ℍ[ℝ]).flip ∘ₗ toForm.toLinearMap).flip

private theorem toForm_lieForm (p : ℍ[ℝ]) (u : ImaginaryForm 4) (j : Fin 4) :
    toForm (lieForm p u) j = ⁅p, toForm u j⁆ := by
  refine congrArg (fun a : FormSpace => a j) (toForm_imaginaryPart fun i => ?_)
  show (p * toForm u i - toForm u i * p).re = 0
  simp
  ring

private theorem toForm_timesForm {p : ℍ[ℝ]} (hp : p.re = 0) (a : PiLp 2 fun _ : Fin 4 => ℝ)
    (j : Fin 4) : toForm (timesForm p a) j = a j • p :=
  congrArg (fun a : FormSpace => a j) (toForm_imaginaryPart fun i => by
    show (a i • p).re = 0
    simp [hp])

private theorem partForm_apply (p : ℍ[ℝ]) (u : ImaginaryForm 4) (j : Fin 4) :
    partForm p u j = ⟪p, toForm u j⟫ := rfl

/-- The algebra of an imaginary unit. -/
private theorem isSplit_of_unit {p : ℍ[ℝ]} (hp : p.re = 0) (h : ‖p‖ = 1) :
    IsSplit (timesForm p) (partForm p) (lieForm p) := by
  have h1 : p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    have h2 := Quaternion.normSq_eq_norm_mul_self p
    rw [h, Quaternion.normSq_def', hp] at h2
    linarith
  have h0 (u : ImaginaryForm 4) (j : Fin 4) := re_toForm u j
  refine ⟨fun a => PiLp.ext fun j => ?_, fun u => PiLp.ext fun j => ?_,
    fun u => toForm.injective (PiLp.ext fun j => ?_)⟩
  · rw [partForm_apply, toForm_timesForm hp, inner_smul_right, real_inner_self_eq_norm_sq, h]
    simp
  · rw [partForm_apply, toForm_lieForm, Ring.lie_def, Quaternion.inner_def]
    simp [hp, h0]
    ring
  · rw [toForm_lieForm, toForm_lieForm, map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply,
      toForm_timesForm hp, partForm_apply, Quaternion.inner_def]
    ext
    · simp [Ring.lie_def, hp, h0]
      ring
    · simp [Ring.lie_def, hp, h0]
      linear_combination (-4 * (toForm u j).imI) * h1
    · simp [Ring.lie_def, hp, h0]
      linear_combination (-4 * (toForm u j).imJ) * h1
    · simp [Ring.lie_def, hp, h0]
      linear_combination (-4 * (toForm u j).imK) * h1

private theorem imaginarySymbol_lieForm (k : Fin 4) (p : ℍ[ℝ]) (u : ImaginaryForm 4) :
    imaginarySymbol k (lieForm p u) = lieForm p (imaginarySymbol k u) :=
  toForm.injective <| PiLp.ext fun j => by
    rw [toForm_imaginarySymbol, toForm_lieForm, toForm_imaginarySymbol, valueSymbol_apply,
      valueSymbol_apply]
    simp [toForm_lieForm, Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub]

private theorem imaginarySymbol_timesForm (k : Fin 4) {p : ℍ[ℝ]} (hp : p.re = 0)
    (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    imaginarySymbol k (timesForm p a) = timesForm p (valueSymbol ℝ k a) :=
  toForm.injective <| PiLp.ext fun j => by
    rw [toForm_imaginarySymbol, toForm_timesForm hp, valueSymbol_apply, valueSymbol_apply]
    simp [toForm_timesForm hp, Finset.sum_smul, smul_smul]

private theorem valueSymbol_partForm (k : Fin 4) (p : ℍ[ℝ]) (u : ImaginaryForm 4) :
    valueSymbol ℝ k (partForm p u) = partForm p (imaginarySymbol k u) := PiLp.ext fun j => by
  rw [partForm_apply, toForm_imaginarySymbol, valueSymbol_apply, valueSymbol_apply, inner_sum]
  simp only [partForm_apply, inner_smul_right, smul_eq_mul]

/-- The commutators with quaternions are derivations. -/
private theorem lieForm_neg_add (a p : ℍ[ℝ]) (r : ℝ) (u : ImaginaryForm 4) :
    lieForm (-⁅a, p⁆) u + (lieForm a (lieForm p u) + r • lieForm p u) =
      lieForm p (lieForm a u + r • u) := toForm.injective <| PiLp.ext fun j => by
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, toForm_lieForm, Ring.lie_def]
  noncomm_ring

private theorem timesForm_neg_add {a p : ℍ[ℝ]} (hp : p.re = 0) (r : ℝ)
    (b : PiLp 2 fun _ : Fin 4 => ℝ) :
    timesForm (-⁅a, p⁆) b + (lieForm a (timesForm p b) + r • timesForm p b) =
      timesForm p (r • b) := toForm.injective <| PiLp.ext fun j => by
  have h : (-⁅a, p⁆).re = 0 := by
    simp [Ring.lie_def]
    ring
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, toForm_lieForm,
    toForm_timesForm hp, toForm_timesForm h]
  rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc]
  module

private theorem partForm_neg_add {a p : ℍ[ℝ]} (r : ℝ) (u : ImaginaryForm 4) :
    partForm (-⁅a, p⁆) u + r • partForm p u = partForm p (lieForm a u + r • u) :=
  PiLp.ext fun j => by
  have h := re_toForm u j
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, toForm_lieForm, partForm_apply,
    Ring.lie_def, Quaternion.inner_def]
  simp [h]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {s : M → ℍ[ℝ]} {φ : M → ℝ}

open MetricBundle QuaternionBundle

private theorem isParallelPairing_lieForm (F : QuaternionBundle T) :
    IsParallelPairing F.toMetricBundle F.imaginaryForms F.imaginaryForms lieForm :=
  ((isParallel_imaginaryPart.comp_pairing F.isParallelPairing_lie.forms).flip.comp
    isParallel_toForm).flip

private theorem isParallelPairing_timesForm (F : QuaternionBundle T) :
    IsParallelPairing F.toMetricBundle (trivial T ℝ).forms F.imaginaryForms timesForm :=
  isParallel_imaginaryPart.comp_pairing F.isParallelPairing_smul.flip.forms

private theorem isParallelPairing_partForm (F : QuaternionBundle T) :
    IsParallelPairing F.toMetricBundle F.imaginaryForms (trivial T ℝ).forms partForm :=
  (F.isParallelPairing_inner.forms.flip.comp isParallel_toForm).flip

namespace QuaternionBundle.IsParallelUnit

variable (hs : F.IsParallelUnit A s)
include hs

omit [FiniteDimensional ℝ E] in
private theorem deriv_eq (x : M) (k : Fin 4) : F.deriv k s x = -⁅A x k, s x⁆ := by
  have h := congrArg (fun a : FormSpace => a k) (hs.covForm_eq_zero x)
  rw [covForm_apply] at h
  exact eq_neg_of_add_eq_zero_left h

omit [FiniteDimensional ℝ E] in
private theorem isBounded (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) : F.IsBounded s := by
  obtain ⟨K, hK⟩ := hb
  refine ⟨hs.isSmooth, max 1 (∑ _ : Fin 4, 2 * K), fun x =>
    ⟨(hs.norm_eq_one x).trans_le (le_max_left _ _), le_max_of_le_right ?_⟩⟩
  refine (PropertyP.norm_le_sum_norm _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [gradient_apply, hs.deriv_eq, norm_neg, Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hs.norm_eq_one, mul_one, one_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ k).trans (hK x)) zero_le_two

end QuaternionBundle.IsParallelUnit

section Operator

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {G : MetricBundle T V} {G' : MetricBundle T V'} {B : ℍ[ℝ] →ₗ[ℝ] V →ₗ[ℝ] V'}
  {γ : Fin 4 → V →L[ℝ] V} {γ' : Fin 4 → V' →L[ℝ] V'} {c : M → Fin 4 → V → V}
  {c' : M → Fin 4 → V' → V'} {D : G.jets →L[ℝ] Lp V 2 T.volume}
  {D' : G'.jets →L[ℝ] Lp V' 2 T.volume}

/-- The operator `D` has the symbol `γ`, and `c` are the terms which it adds to the covariant
derivatives. -/
private def IsTwisted (G : MetricBundle T V) (γ : Fin 4 → V →L[ℝ] V) (c : M → Fin 4 → V → V)
    (D : G.jets →L[ℝ] Lp V 2 T.volume) : Prop :=
  ∀ J, D J =ᵐ[T.volume] fun x => ∑ k, γ k (G.jetGradient J x k + c x k (G.jetValue J x))

private theorem IsTwisted.apply_pairJets (hD : IsTwisted G γ c D) (hD' : IsTwisted G' γ' c' D')
    (hB : IsParallelPairing F.toMetricBundle G G' B) (hs : F.IsBounded s)
    (hγ : ∀ x k v, γ' k (B (s x) v) = B (s x) (γ k v))
    (h : ∀ x k v, B (F.deriv k s x) v + c' x k (B (s x) v) = B (s x) (c x k v)) (J : G.jets) :
    D' (pairJets hB hs J) = fieldMulL T.volume _ (hs.memLp B) (D J) := by
  refine Lp.ext ?_
  filter_upwards [hD J, hD' (pairJets hB hs J), coeFn_jetValue_pairJets hB hs J,
    coeFn_pairJet_snd B hs J.1, coeFn_fieldMulL (hs.memLp B) (D J)] with x h1 h2 h3 h4 h5
  have h6 (k : Fin 4) : G'.jetGradient (pairJets hB hs J) x k =
      B (s x) (G.jetGradient J x k) + B (F.deriv k s x) (G.jetValue J x) :=
    congrArg (fun b : PiLp 2 fun _ : Fin 4 => V' => b k) h4
  rw [h2, h5, h1, h3]
  refine Eq.trans ?_ (map_sum (B (s x)) _ _).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h6, add_assoc, h, ← map_add, hγ]

private theorem isTwisted_imaginaryForms (hA : F.IsConnection A) (hφ : T.IsExponent φ)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume) :
    IsTwisted F.imaginaryForms imaginarySymbol
      (fun x k u => lieForm (A x k) u + frameDeriv T.frame k φ x • u)
      (F.imaginaryForms.diracOperator imaginarySymbol
        (fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ)) := fun J => by
  have h0 (x : M) (u : ImaginaryForm 4) : imaginaryBracket (imaginaryPart (A x)) u =
      ∑ k, imaginarySymbol k (lieForm (A x k) u) := toForm.injective <| by
    rw [toForm_imaginaryBracket, toForm_imaginaryPart (hA.2 x), formBracket_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toForm_imaginarySymbol]
    exact congrArg _ (PiLp.ext fun j => (toForm_lieForm _ _ _).symm)
  rw [diracOperator_eq_add]
  filter_upwards [coeFn_diracOperator_zero (γ := imaginarySymbol) J,
    coeFn_fieldMulL hm (F.imaginaryForms.jetValue J),
    T.coeFn_weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue J),
    Lp.coeFn_add (F.imaginaryForms.diracOperator imaginarySymbol 0 J)
      ((fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ) (F.imaginaryForms.jetValue J)),
    Lp.coeFn_add (fieldMulL T.volume _ hm (F.imaginaryForms.jetValue J))
      (T.weightTerm imaginarySymbol hφ (F.imaginaryForms.jetValue J))] with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, _root_.add_apply, h5, Pi.add_apply, h2, h3, h0]
  simp only [map_add, map_smul, Finset.sum_add_distrib]

private theorem isTwisted_trivial (hφ : T.IsExponent φ) :
    IsTwisted (trivial T ℝ).forms (valueSymbol ℝ) (fun x k a => frameDeriv T.frame k φ x • a)
      ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) (T.weightTerm (valueSymbol ℝ) hφ)) :=
  fun J => by
  rw [diracOperator_eq_add]
  filter_upwards [coeFn_diracOperator_zero (γ := valueSymbol ℝ) J,
    T.coeFn_weightTerm (valueSymbol ℝ) hφ ((trivial T ℝ).forms.jetValue J),
    Lp.coeFn_add ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 J)
      (T.weightTerm (valueSymbol ℝ) hφ ((trivial T ℝ).forms.jetValue J))] with x h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_smul]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The index modulo two.**  Let a section of imaginary units be parallel.  With any weight the
index of the deformation operator on imaginary one-forms differs from that on real ones by an even
number. -/
theorem QuaternionBundle.IsParallelUnit.even_index_sub (hs : F.IsParallelUnit A s)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hφ : T.IsExponent φ)
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume)
    (hL : (F.imaginaryForms.diracOperator imaginarySymbol
      (fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ)).IsFredholm) :
    Even ((F.imaginaryForms.diracOperator imaginarySymbol
      (fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ)).toLinearMap.index -
        ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ)
          (T.weightTerm (valueSymbol ℝ) hφ)).toLinearMap.index) := by
  have hs' := hs.isBounded hb
  have hD := isTwisted_imaginaryForms hA hφ hm
  have hD₀ := isTwisted_trivial (T := T) hφ
  have h0 (x : M) := isSplit_of_unit (hs.re_eq_zero x) (hs.norm_eq_one x)
  have h1 : IsSplit (fieldMulL T.volume _ (hs'.memLp timesForm)).toLinearMap
      (fieldMulL T.volume _ (hs'.memLp partForm)).toLinearMap
      (fieldMulL T.volume _ (hs'.memLp lieForm)).toLinearMap := by
    refine ⟨fun a => Lp.ext ?_, fun u => Lp.ext ?_, fun u => Lp.ext ?_⟩
    · filter_upwards [coeFn_fieldMulL (hs'.memLp timesForm) a, coeFn_fieldMulL (hs'.memLp partForm)
        (fieldMulL T.volume _ (hs'.memLp timesForm) a)] with x h1 h2
      exact h2.trans ((congrArg (partForm (s x)) h1).trans ((h0 x).retract _))
    · filter_upwards [coeFn_fieldMulL (hs'.memLp lieForm) u, coeFn_fieldMulL (hs'.memLp partForm)
        (fieldMulL T.volume _ (hs'.memLp lieForm) u), Lp.coeFn_zero (PiLp 2 fun _ : Fin 4 => ℝ) 2
          T.volume] with x h1 h2 h3
      exact h2.trans ((congrArg (partForm (s x)) h1).trans (((h0 x).proj _).trans h3.symm))
    · set v := fieldMulL T.volume _ (hs'.memLp partForm) u with hv
      filter_upwards [coeFn_fieldMulL (hs'.memLp lieForm) u, coeFn_fieldMulL (hs'.memLp lieForm)
        (fieldMulL T.volume _ (hs'.memLp lieForm) u), coeFn_fieldMulL (hs'.memLp partForm) u,
        coeFn_fieldMulL (hs'.memLp timesForm) v, Lp.coeFn_sub (fieldMulL T.volume _
          (hs'.memLp timesForm) v) u, Lp.coeFn_smul (4 : ℝ) (fieldMulL T.volume _
            (hs'.memLp timesForm) v - u)] with x h1 h2 h3 h4 h5 h6
      refine h2.trans ((congrArg (lieForm (s x)) h1).trans (((h0 x).square _).trans ?_))
      refine Eq.trans ?_ h6.symm
      rw [Pi.smul_apply, h5, Pi.sub_apply, h4, hv, h3]
      rfl
  have := hL.finite_ker
  have := hL.finite_coker
  refine IsSplit.even_index_sub
    (i := (pairJets (isParallelPairing_timesForm F) hs').toLinearMap)
    (p := (pairJets (isParallelPairing_partForm F) hs').toLinearMap)
    (S := (pairJets (isParallelPairing_lieForm F) hs').toLinearMap)
    (h1.of_injective (j := F.imaginaryForms.jetValue.toLinearMap)
      (j₀ := (trivial T ℝ).forms.jetValue.toLinearMap) F.imaginaryForms.injective_jetValue
        (trivial T ℝ).forms.injective_jetValue (fun _ => rfl) (fun _ => rfl) fun _ => rfl) h1
    (hD₀.apply_pairJets hD _ hs' (fun x k a => imaginarySymbol_timesForm k (hs.re_eq_zero x) a)
      fun x k a => ?_)
    (hD.apply_pairJets hD₀ _ hs' (fun x k u => valueSymbol_partForm k (s x) u) fun x k u => ?_)
    (hD.apply_pairJets hD _ hs' (fun x k u => imaginarySymbol_lieForm k (s x) u) fun x k u => ?_)
  · rw [hs.deriv_eq]
    exact timesForm_neg_add (hs.re_eq_zero x) _ a
  · rw [hs.deriv_eq]
    exact partForm_neg_add _ u
  · rw [hs.deriv_eq]
    exact lieForm_neg_add _ _ _ u

end Operator

end FurtherProofs.InstantonKnot
