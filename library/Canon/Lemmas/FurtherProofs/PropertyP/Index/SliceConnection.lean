/-
Connections with a limit on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndField
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation

/-!
# Connections with a limit on a product end

On a product end let a connection be near a connection on the slices far out.  Its deformation
operator is that of the zero connection with a term whose limit on the slices is the bracket with
the latter.  So the index is given by the spectral flow between the limits.

## Main definitions

* `FurtherProofs.PropertyP.sliceBracket`: the bracket with a connection on a slice.
* `FurtherProofs.PropertyP.connectionTerm`: the operator on the slices.
* `FurtherProofs.PropertyP.HasFormLimit`: forms with a limit on the slices.

## Main results

* `FurtherProofs.PropertyP.formTurn_formBracket`: the bracket in a turned frame.
* `FurtherProofs.PropertyP.IsProductEnd.exists_hasSliceLimit`: the term of the connection.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

/-- **The bracket in a turned frame.** -/
theorem formTurn_formBracket {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (a b : FormSpace) :
    formTurn (valueTurn R) (formBracket a b) = formBracket (formTurn R a) (formTurn R b) := by
  have h1 : ∀ l, bracketWith (formTurn R a l) = ∑ k, R l k • bracketWith (a k) := fun l => by
    ext v : 1
    simp [formTurn_apply, Finset.sum_mul, Finset.mul_sum, smul_sub]
  have h2 : ∀ l, mapForm (bracketWith (formTurn R a l)) (formTurn R b) =
      ∑ k, R l k • mapForm (bracketWith (a k)) (formTurn R b) := fun l => by
    ext i : 1
    simp [h1]
  rw [formBracket_eq_sum, formBracket_eq_sum, map_sum]
  simp only [formTurn_deformationSymbol hR, formTurn_mapForm, h2, map_sum, map_smul]
  exact Finset.sum_comm

section Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {β : Fin 3 → N → ℍ[ℝ]}

/-- The bracket of forms on a product with a connection on the slices. -/
def sliceBracket (β : Fin 3 → N → ℍ[ℝ]) (y : N) : FormSpace →L[ℝ] FormSpace :=
  formBracket (toForm (Fin.cons 0 β) y)

omit [TopologicalSpace N] in
theorem inner_sliceBracket (β : Fin 3 → N → ℍ[ℝ]) (y : N) (v w : FormSpace) :
    ⟪sliceBracket β y v, w⟫ = ⟪v, sliceBracket β y w⟫ :=
  inner_formBracket rfl v w

theorem IsConnection.continuous_sliceBracket (hβ : IsConnection J q β) :
    Continuous (sliceBracket β) := by
  refine formBracket.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  exact Fin.cases continuous_const (fun i => (hβ i).1.continuous) i

theorem IsConnection.isTwistedField_sliceBracket (hβ : IsConnection J q β) (hq : ∀ g, q g ≠ 0) :
    IsTwistedField (sliceBracket β) (twistForm q) imaginaryForms (twistForm q) imaginaryForms where
  mem y v _ := formBracket_mem_imaginaryForms _ v
  smul g y v := by
    have h1 : toForm (Fin.cons 0 β) (g • y) = twistForm q g (toForm (Fin.cons 0 β) y) := by
      ext i : 1
      refine Fin.cases ?_ (fun i => (hβ i).2.2 g y) i
      simp [toForm]
    rw [sliceBracket, h1, formBracket_twistForm (hq g)]
    rfl

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {β : Fin 3 → N → ℍ[ℝ]}

theorem IsConnection.memLp_top_sliceBracket (hβ : IsConnection J q β)
    (hf : IsLocalFrameOn J E' ∞ f univ) : MemLp (sliceBracket β) ∞ (frameVolume f) := by
  have := SeibergWitten.secondCountableTopology_of_compact hf
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (E := FormSpace →L[ℝ] FormSpace)
    hβ.continuous_sliceBracket.continuousOn
  exact memLp_top_of_bound (f := sliceBracket β)
    hβ.continuous_sliceBracket.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

/-- **The term of a connection in the operator on the slices.** -/
def connectionTerm (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (hβ : IsConnection J q β) : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) :=
  twistedField (frameVolume f) (sliceBracket β) (hβ.memLp_top_sliceBracket hf)
    (hβ.isTwistedField_sliceBracket ht'.ne_zero)

theorem connectionTerm_mem_symmOps (ht' : IsTwist f q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (hβ : IsConnection J q β) : connectionTerm ht' hf hβ ∈ symmOps _ :=
  twistedField_mem_symmOps _ _ (inner_sliceBracket β)

/-- Far out the form `A` is near the form `β` on the slices. -/
def HasFormLimit {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (τ : M → ℝ)
    (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M)
    (A : Fin 4 → M → ℍ[ℝ]) (β : Fin 3 → N → ℍ[ℝ]) : Prop :=
  ∀ ε > 0, ∃ T, ∀ x, T < τ x → ∀ i,
    ‖A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ ≤ ε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [BoundarylessManifold J N] [T2Space N] [MulAction G M] [Fintype G]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
  {A : Fin 4 → M → ℍ[ℝ]} {hA : IsConnection I q A}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}

/-- **The term of a connection with a limit on the slices.** -/
theorem exists_hasSliceLimit (hβ : IsConnection J q β) (hlim : HasFormLimit τ R j A β) :
    ∃ B, h.HasSliceLimit hf he ht ht' B (connectionTerm ht' hf hβ) ∧ deformationOperator ht hA hm =
      deformationOperator ht h0 hm0 + B ∘L twistedValue (twistForm q) imaginaryForms he := by
  have h1 : (fun x => formBracket (toForm A x)) =
      deformationPotential he A - deformationPotential he 0 := funext fun x => by
    rw [Pi.sub_apply, deformationPotential_eq, add_sub_cancel_left]
    rfl
  have hB : MemLp (fun x => formBracket (toForm A x)) ∞ (frameVolume e) := by
    rw [h1]
    exact MemLp.sub (E := FormSpace →L[ℝ] FormSpace) hm hm0
  have hBr : IsTwistedField (fun x => formBracket (toForm A x)) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms :=
    ⟨fun x v _ => formBracket_mem_imaginaryForms _ v, fun g x v => by
      have h2 : toForm A (g • x) = twistForm q g (toForm A x) := by
        ext i : 1
        exact (hA i).2.2 g x
      rw [h2, formBracket_twistForm (ht.ne_zero g)]⟩
  refine ⟨twistedField (frameVolume e) _ hB hBr, h.hasSliceLimit_twistedField hf he ht ht' hB hBr
    hβ.continuous_sliceBracket _ _ (inner_sliceBracket β) fun ε hε => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hlim (ε / 64) (by positivity)
    refine ⟨T, fun x hx => ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_⟩
    set y := (j.symm x).2
    have hR := h.turn_mem y
    have hR' := (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
    obtain ⟨-, hS, -⟩ := h.isTurnField he ht ht'
    set b := toForm A x - formTurn (R y)ᵀ (toForm (Fin.cons 0 β) y)
    have h2 : ‖b‖ ≤ ε / 32 := by
      have h3 : ∀ i, ‖b i‖ ≤ ε / 64 := fun i => by
        refine (congrArg norm ?_).trans_le (hT x hx i)
        simp only [b, PiLp.sub_apply, formTurn_apply, Fin.sum_univ_succ (n := 3), toForm,
          Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, smul_zero, zero_add]
        rfl
      rw [PiLp.norm_eq_of_L2]
      refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, show (4 • (ε / 64) ^ 2 : ℝ) =
        (ε / 32) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : (formTurn (valueTurn (R y)) ∘L formBracket (toForm A x) -
        sliceBracket β y ∘L formTurn (R y)) v =
          formBracket (formTurn (R y) b) (formTurn (R y) v) := by
      rw [map_sub, hS, map_sub, _root_.sub_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        formTurn_formBracket hR]
      rfl
    rw [h3]
    refine (norm_formBracket_le _ _).trans ?_
    rw [norm_formTurn hR', norm_formTurn hR', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  · refine Eq.trans ?_ (twistedOperator_add (he := he) ht ht.isTwistedSymbol_deformationSymbol
      (twistedField (frameVolume e) _ hm0 (ht.isTwistedField_deformationPotential h0))
      (twistedField (frameVolume e) _ hB hBr))
    refine congrArg (twistedOperator ht ht.isTwistedSymbol_deformationSymbol he)
      (ContinuousLinearMap.ext fun u => Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_twistedField hm (ht.isTwistedField_deformationPotential hA) u,
      coeFn_twistedField hm0 (ht.isTwistedField_deformationPotential h0) u,
      coeFn_twistedField hB hBr u, Lp.coeFn_add
        (twistedField (frameVolume e) _ hm0 (ht.isTwistedField_deformationPotential h0) u).1
        (twistedField (frameVolume e) _ hB hBr u).1]
      with x h2 h3 h4 h5
    refine h2.trans (Eq.trans ?_ h5.symm)
    rw [Pi.add_apply, h3, h4, deformationPotential_eq]
    rfl

end IsProductEnd

end FurtherProofs.PropertyP
