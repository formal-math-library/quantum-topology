/-
Systems of signs over four-orbifolds which belong to a self-dual two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns

/-!
# Systems of signs which belong to a two-form

A self-dual two-form of length one which is given at the ends of a four-orbifold chooses signs of
the operators with given limits.  They orient the linearised equations of all families of metrics
and perturbations together.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.BelongsTo`: systems of signs which
  belong to a two-form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.exists_signSystem`: **they exist.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.isMultiple`: **orientations which
  belong to a two-form are unique.**
-/

open Set
open FurtherProofs.InstantonKnot (gaugeSign hull)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
  {w : F.TwoForm} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- The signs of a system **belong to the two-form `w`**, for all families of metrics and
perturbations. -/
def SignSystem.BelongsTo {Q : Perturbation F} (σ : W.SignSystem Q r d o₀)
    (D : ∀ k, (N k).NormalSigns) (w : F.TwoForm) : Prop :=
  ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsOver W Q), W.IsOrientedBy D r w (σ.signs hP)

/-- **Systems of signs which belong to a two-form exist.** -/
theorem IsAtEnds.exists_signSystem (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (hN : ∀ k, (N k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    (hd : ∀ k B, (D k).degree (.inl B) = d k ⟦B⟧)
    (ho₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) j).term.IsCritical B}),
      (((N k).cylinder.nearSigns (o₀ k) univ x).comap (continuous_subtype_val
        (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull ((N k).lines 1 ((N k).term.limitTerm (x (.inl 0)).2.1)
            ((N k).term.limitTerm (x (.inr 0)).2.1)))
          fun _ => (D k).signs (.inl (x (.inr 0))) (.inl (x (.inl 0)))) (Q : Perturbation F) :
    ∃ σ : W.SignSystem Q r d o₀, σ.BelongsTo D w := by
  obtain ⟨σ, h⟩ := hw.exists_areFormSigns hN hr
  have h1 := h.areLabelSigns.areGaugeSigns hN hw.hasComplexSigns
  classical
  refine ⟨{
    signs := fun {Λ _ _ _ P} hP => P.signs W h1 hP.continuous_metricAt
      fun _ _ A hA => hP.operator_mem_labelClass A.2 hA
    isCoherent := fun {Λ _ _ _ P} hP => isCoherent_signs hN (fun k => (D k).areNormalSigns)
      h.areLabelSigns hd ho₀ hw.hasComplexSigns
      (fun x G => (zero_add (∑ k, (D k).degree (x k))).symm ▸ h.hasParity x G) hP.toIsCylindrical
    sign_eq := fun hP hP' l l' h' _ A _ _ _ S => congrArg (fun G => if hF : F.theory.IsField A then
      gaugeSign F.jetAction F.lpAction (fun B => {A : F.Field | A.1 ∈ W.near B})
        (fun B => σ fun k => .inl (B k)) ⟨A, hF⟩ G S else 0)
          ((MetricFrame.Metric.mk.injEq ..).mpr h'.1 : hP.metricAt l = hP'.metricAt l') },
    fun {Λ _ _ _ P} hP => ⟨σ, h, fun l G hG B A hA hB p q R hR hi => ?_⟩⟩
  obtain rfl : hP.metricAt l = G := (MetricFrame.Metric.mk.injEq ..).mpr hG
  exact ((P.isGivenBy_signs W h1 hP.continuous_metricAt
    (fun _ _ A hA => hP.operator_mem_labelClass A.2 hA) univ B).sign_eq
      (y := ⟨⟨(l, A), mem_univ l, hB⟩, hA⟩) hR hi).symm

/-- **Coherent orientations which belong to a two-form are unique.** -/
theorem IsOrientedBy.isMultiple {P : Family F Unit} {o o' : ∀ x, P.Signs (W.withLimits x)}
    (h : W.IsOrientedBy D r w o) (h' : W.IsOrientedBy D r w o') (ho : W.IsCoherent r d o₀ P o)
    (ho' : W.IsCoherent r d o₀ P o') (hP : P.IsCylindrical W) (hN : ∀ k, (N k).term.IsRegular)
    (x : ∀ k, (N k).CriticalClass) : (o x).IsMultiple 1 (o' x) := by
  obtain ⟨σ, hσ, h⟩ := h
  obtain ⟨σ', hσ', h'⟩ := h'
  obtain ⟨e, he⟩ := ho.exists_isMultiple ho' hP hN
  obtain ⟨B, rfl⟩ : ∃ B : ∀ k, {B // (N k).term.IsCritical B}, (fun k => ⟦B k⟧) = x :=
    ⟨fun k => (x k).out, funext fun k => (x k).out_eq⟩
  obtain ⟨A, hA⟩ := W.exists_mem_constant B
  have hB := constant_subset_near hA
  have hF := isField_of_mem_constant hA
  have h1 := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := ()) hF hB
  have h2 := hσ.areLabelSigns.orientsMoving fun k => .inl (B k)
  obtain ⟨p, q, S, hS, i⟩ := (h2.isOperatorClass (hP.metricAt ())).exists_corner_eq h1
  have h3 := hS ▸ h1
  obtain rfl : e = 1 := Units.ext <| mul_right_cancel₀
    (left_ne_zero_of_mul_eq_one ((h2.orients (hP.metricAt ())).mul_self h3 i)) <|
      (congrArg ((e : ℤ) * ·) (h () (hP.metricAt ()) rfl B hF hB S hS i)).trans <|
        (he (fun k => ⟦B k⟧) ⟨((), A), W.near_subset B hB⟩ (S := S) hS i).symm.trans <|
          (h' () (hP.metricAt ()) rfl B hF hB S hS i).symm.trans <|
            hσ.isMultiple hσ' hN _ (hP.metricAt ()) S h3 i
  exact he _

end FurtherProofs.Orbifold.QuaternionBundle.Ends
