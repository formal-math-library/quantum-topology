/-
Signs over four-orbifolds which belong to a self-dual two-form for one family.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSystems

/-!
# Signs which belong to a two-form for one family

The signs of a system over a four-orbifold belong to a self-dual two-form of length one if they do
so for one family of metrics and perturbations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.of_isMultiple`: the same signs belong
  to the same two-form.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.belongsTo_of_isOrientedBy`: **one
  family is enough.**
-/

open Set
open FurtherProofs.InstantonKnot (exists_corner_eq hull)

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

/-- The same signs belong to the same two-form. -/
theorem IsOrientedBy.of_isMultiple {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} {o o' : ∀ x, P.Signs (W.withLimits x)}
    (h : W.IsOrientedBy D r w o) (ho : ∀ x, (o x).IsMultiple 1 (o' x)) :
    W.IsOrientedBy D r w o' := by
  obtain ⟨σ, hσ, h⟩ := h
  exact ⟨σ, hσ, fun l G hG B A hA hB p q R hR hi =>
    (h l G hG B hA hB R hR hi).trans ((ho (fun k => ⟦B k⟧) ⟨(l, A), W.near_subset B hB⟩
      (S := R) hR hi).trans (one_mul _)).symm⟩

/-- **One family of metrics and perturbations** shows that signs belong to a two-form. -/
theorem SignSystem.belongsTo_of_isOrientedBy {Q : Perturbation F} {σ : W.SignSystem Q r d o₀}
    {P : Family F Unit} {hP : P.IsOver W Q} (h : W.IsOrientedBy D r w (σ.signs hP))
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (hN : ∀ k, (N k).term.IsRegular) (hr : ∀ j k, ε j = ε k → r j = r k → j = k)
    (hd : ∀ k B, (D k).degree (.inl B) = d k ⟦B⟧)
    (ho₀ : ∀ k (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N k)
      (fun _ : Fin 1 => N k) j).term.IsCritical B}),
      (((N k).cylinder.nearSigns (o₀ k) univ x).comap (continuous_subtype_val
        (p := fun y => (N k).bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
          (fun _ => hull ((N k).lines 1 ((N k).term.limitTerm (x (.inl 0)).2.1)
            ((N k).term.limitTerm (x (.inr 0)).2.1)))
          fun _ => (D k).signs (.inl (x (.inr 0))) (.inl (x (.inl 0)))) :
    σ.BelongsTo D w := by
  obtain ⟨τ, hτ⟩ := hw.exists_signSystem hN hr hd ho₀ Q
  obtain ⟨e, he⟩ := τ.exists_isMultiple σ hN
  have h1 := (hτ hP).isMultiple h (τ.isCoherent hP) (σ.isCoherent hP) hP.toIsCylindrical hN
  refine fun {Λ _ _ _ P'} hP' => (hτ hP').of_isMultiple fun x => ?_
  obtain rfl : e = 1 := by
    obtain ⟨B, rfl⟩ : ∃ B : ∀ k, {B // (N k).term.IsCritical B}, (fun k => ⟦B k⟧) = x :=
      ⟨fun k => (x k).out, funext fun k => (x k).out_eq⟩
    obtain ⟨A, hA⟩ := W.exists_mem_constant B
    have hB := constant_subset_near hA
    obtain ⟨p, q, S, hS, i⟩ := exists_corner_eq (isFredholm_operator (l := ())
      hP.toIsCylindrical hN (hP.isStraight ()) (isField_of_mem_constant hA) hB)
    have h2 := (τ.signs hP fun k => ⟦B k⟧).sign_eq_one_or (z := ⟨((), A), W.near_subset B hB⟩) hS i
    exact Units.ext (mul_right_cancel₀ (Int.isUnit_iff.2 h2).ne_zero
      ((he hP _ ⟨((), A), W.near_subset B hB⟩ hS i).symm.trans
        (h1 _ ⟨((), A), W.near_subset B hB⟩ hS i)))
  exact he hP' x

end FurtherProofs.Orbifold.QuaternionBundle.Ends
