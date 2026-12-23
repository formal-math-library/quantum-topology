/-
Signs of families of equations on two equivalent manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Coincidence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CoherentSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Motion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TurnAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UniqueSigns

/-!
# Signs on equivalent manifolds

Let two manifolds with ends be equivalent.  Coherent signs are unique up to a common factor, so the
numbers of solutions of families of metrics and perturbations and of their images differ by a common
sign, if all these families contain the same datum.  The metrics of the families may move.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.exists_number_eq_mul`: the
  common sign.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type*} [Finite κ] {S : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends S ε} {x : ∀ k, (S k).CriticalClass}
  {Q : Perturbation F} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] in
/-- The parameters at one connection. -/
private theorem continuous_parameter {K : Set (Λ × (M → FormSpace))} {A : M → FormSpace}
    (hA : ∀ l, (l, A) ∈ K) : Continuous (Y := T.FieldSpace K) fun l => ⟨(l, A), hA l⟩ :=
  LipschitzWith.continuous (K := 1) fun l l' => by
    rw [ENNReal.coe_one, one_mul]
    exact max_le le_rfl ((T.sectionDist_self A).trans_le zero_le)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {W' : F'.Ends S ε} {R : ℝ}
  (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
include hj

namespace QuaternionBundle.IsEquivalence.IsImage

section

variable {P : Family F Λ} {P' : Family F' Λ}
  (hI : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))

/-- The linearised equations at a connection correspond, for each parameter. -/
private theorem operator_carry (l : Λ) {A : M → FormSpace} (hA : F.theory.IsField A)
    (J : F.imaginaryForms.jets) : P'.operator l (h.carry A)
      ((hI.transfer P.continuous_metric P'.continuous_metric).jets J) =
        (hI.transfer P.continuous_metric P'.continuous_metric).values l (P.operator l A J) := by
  have hf : ContDiff ℝ ∞ fun _ : Unit => l := contDiff_const
  have h1 : h.IsImage ((P.comp hf).problem fun _ _ => ()) ((P'.comp hf).problem fun _ _ => ()) :=
    ⟨fun _ => hI.isIsometry l, fun _ => hI.term_eq l, fun _ => hI.condition_eq l⟩
  have h2 := (h1.isMatching hj (fun _ _ _ => rfl) ()).fieldOperator_apply ((), A) J
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨L, hL, -⟩ := P.exists_operator_eq l hA (F.imaginaryForms.isEmbedded hC)
  obtain ⟨L₀, hL₀, -⟩ := (P.comp hf).exists_operator_eq () hA (F.imaginaryForms.isEmbedded hC)
  obtain ⟨L', hL', -⟩ := P'.exists_operator_eq l (h.isField_carry.2 hA)
    (F'.imaginaryForms.isEmbedded hC')
  obtain ⟨L₀', hL₀', -⟩ := (P'.comp hf).exists_operator_eq () (h.isField_carry.2 hA)
    (F'.imaginaryForms.isEmbedded hC')
  have e1 : ((P.comp hf).problem fun _ _ => ()).fieldOperator ((), A) = P.operator l A :=
    Problem.fieldOperator_congr (P := (P.comp hf).problem fun _ _ => ())
      (P' := P.problem fun _ _ => ()) rfl rfl hL₀ hL
  have e2 : ((P'.comp hf).problem fun _ _ => ()).fieldOperator ((), h.carry A) =
      P'.operator l (h.carry A) :=
    Problem.fieldOperator_congr (P := (P'.comp hf).problem fun _ _ => ())
      (P' := P'.problem fun _ _ => ()) rfl rfl hL₀' hL'
  rw [e1] at h2
  refine (congrArg (fun D : F'.imaginaryForms.jets →L[ℝ] _ => D _) e2.symm).trans (h2.trans ?_)
  exact Lp.ext ((h1.coeFn_values _ _ () _).trans (hI.coeFn_values _ _ l _).symm)

end

variable {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2} {o₀ : ∀ k, (S k).Signs}
  {Q' : Perturbation F'} (σ : W.SignSystem Q r d o₀)
  (σ' : W'.SignSystem Q' r d o₀) {p : Family F Unit} {p' : Family F' Unit}

/-- **The numbers of solutions on equivalent manifolds** differ by a common sign. -/
theorem exists_number_eq_mul (hp : p.IsOver W Q) (hp' : p'.IsOver W' Q')
    (hS : ∀ k, (S k).term.IsRegular)
    (h0 : h.IsImage (p.problem fun _ _ => ()) (p'.problem fun _ _ => ())) :
    ∃ e : ℤˣ, ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : Family F Λ} {P' : Family F' Λ} (hP : P.IsOver W Q) (hP' : P'.IsOver W' Q'),
        h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) → ∀ {l : Λ},
          P.AgreesAt l p () → P'.AgreesAt l p' () → ∀ V x,
            σ'.number hP' V x = e * σ.number hP V x := by
  have := Fintype.ofFinite κ
  have h1 := h0.isMatching (W := W) (W' := W') hj (fun _ _ _ => rfl) ()
  obtain ⟨e, he⟩ := (σ.isCoherent hp).exists_isMultiple
    (h1.isCoherent_signs (σ'.isCoherent hp')) hp.toIsCylindrical hS
  refine ⟨e, fun {Λ} _ _ _ {P P'} hP hP' hI {l} hl hl' V x => ?_⟩
  have h2 : (hI.transfer P.continuous_metric P'.continuous_metric).isomorphism.IsTurned
      (σ.signs hP x) (σ'.signs hP' x) e := by
    rintro ⟨⟨l₁, A⟩, hA⟩ ⟨z', hz'⟩ hAf rfl m n L hL hi
    have hc : ∀ l, (l, A) ∈ {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x} := fun _ => hA
    have hc' : ∀ l, (l, h.carry A) ∈ {z : Λ × (N → FormSpace) | z.2 ∈ W'.withLimits x} :=
      fun _ => hz'
    obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
    have h3 : ((σ.signs hP x).comap (continuous_parameter hc)).IsTurned
        ((σ'.signs hP' x).comap (continuous_parameter hc')) l l
          (hI.transfer P.continuous_metric P'.continuous_metric).jets
            ((hI.transfer P.continuous_metric P'.continuous_metric).values l) e := by
      refine ⟨operator_carry hj hI l hAf, fun {m n L} hL hi => ?_⟩
      have h4 : (hI.transfer P.continuous_metric P'.continuous_metric).values l =
          (h0.transfer p.continuous_metric p'.continuous_metric).values () := by
        refine ContinuousLinearEquiv.ext (funext fun f => Lp.ext ((hI.coeFn_values _ _ l f).trans
          (.trans (ae_of_all _ fun y => toForm.injective ?_) (h0.coeFn_values _ _ () f).symm)))
        have h6 : (P.problem fun _ _ => ()).metric l = (p.problem fun _ _ => ()).metric () := hl.1
        have h7 : (P'.problem fun _ _ => ()).metric l = (p'.problem fun _ _ => ()).metric () :=
          hl'.1
        rw [hI.toForm_value, h0.toForm_value, h6, h7]
      obtain ⟨L₁, hL₁, -⟩ := P.exists_operator_eq l hAf (F.imaginaryForms.isEmbedded hC)
      obtain ⟨L₂, hL₂, -⟩ := p.exists_operator_eq () hAf (F.imaginaryForms.isEmbedded hC)
      have h5 : P.operator l A = p.operator () A :=
        Problem.fieldOperator_congr (P := P.problem fun _ _ => ()) (P' := p.problem fun _ _ => ())
          hl.1 hl.2 hL₁ hL₂
      refine (σ'.sign_eq hP' hp' hl' x hz' _).trans ?_
      refine Eq.trans ?_ (congrArg ((e : ℤ) * ·) (σ.sign_eq hP hp hl x hA L).symm)
      refine Eq.trans (congrArg _ ?_) (he x ⟨((), A), hA⟩ (hL.trans h5) hi)
      rw [h4]
      rfl
    exact (h3.of_preconnectedSpace (P.continuous_operator hAf (F.imaginaryForms.isEmbedded hC))
      (P'.continuous_operator (h.isField_carry.2 hAf) (F'.imaginaryForms.isEmbedded hC'))
        (fun l => Ends.isFredholm_operator_of_mem_withLimits hP.toIsCylindrical hS (hP.posDef l)
          hAf hA)
          (hI.continuous_values P.continuous_metric P'.continuous_metric)
            (fun l J => operator_carry hj hI l hAf J) l₁).sign_carried hL hi
  have h3 := F'.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  exact h2.number_eq (C := {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V})
    (C' := {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V}) (fun z hz => hz.2.1) (fun z hz => hz.2.1)
      (fun z hz => and_congr_left' (h.carry_mem_withLimits hj)) fun z hz w hw =>
        ((σ'.isCoherent hP').isInvariant x).sgn_eq h3 hz.1.isField hw.1.isField hz.2.1 hw.2.1

end QuaternionBundle.IsEquivalence.IsImage

end FurtherProofs.InstantonKnot
