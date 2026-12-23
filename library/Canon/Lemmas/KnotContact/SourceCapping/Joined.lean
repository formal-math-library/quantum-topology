/-
The capping operators that are joined to those of the source.
-/
import Canon.Lemmas.KnotContact.PositiveEquations
import Canon.Lemmas.KnotContact.SourceCapping.Corresponding
import Canon.Lemmas.KnotContact.SourceCapping.Path
import Canon.Lemmas.KnotContact.SourceCapping.TurnedSolutions

/-!
# Capping operators joined to those of the source

The sign of a problem is constant along a path of capping operators.  So the capping operators with
the orientation of an operator of the source are those that a path of capping operators joins to it.

## Main results

* `KnotContact.CappingOperator.IsPath.hasSign`: the sign is constant.
* `KnotContact.SourceCapping.exists_cappingOperator`: the operators of the source and all others.
-/

open Filter Set Topology
open scoped ContDiff
open Supplements (endOperator)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}

namespace CappingOperator.IsPath

variable {A : ℝ → CappingOperator J c} {P : EndProblem} {σ : ℤˣ}

/-- The operators of a path have the sign one against each other, for equations that carry the
orientations of all of them. -/
theorem hasSign_one (h : HasMorseChords K) (hA : IsPath A) {t t' : ℝ}
    {Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ}
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, (A (t + s * (t' - t))).IsPositive Q) :
    (endOperator (A t').frame (A t').potential Q).toProblem.HasSign
      (endOperator (A t).frame (A t).potential Q) (radialVector J c) 1 := by
  have h0 := hQ 0 ⟨le_rfl, zero_le_one⟩
  rw [zero_mul, add_zero] at h0
  have htop := (h0.isCap h).isFramed
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (h0.isCap h).exists_realisation
  obtain ⟨ρ, hρ⟩ := hA.exists_eq_far
  have h1 := EndProblem.HasSign.of_family R htop (F := fun s => (A (t + s * (t' - t))).frame)
    (B := fun s => (A (t + s * (t' - t))).potential) (ψ := fun _ => Fin.elim0) (q := fun _ => Q)
    (ρ := ρ) (σ := 1)
    (hA.contDiff_frame.comp (f := fun x : ℝ × ℝ => (t + x.1 * (t' - t), x.2)) (by fun_prop))
    (hA.contDiffOn_potential.comp (f := fun x : ℝ × ℂ => (t + x.1 * (t' - t), x.2)) (by fun_prop)
      fun x hx => ⟨mem_univ _, hx.2⟩)
    (fun j => j.elim0) (fun _ j => j.elim0) (fun i => isContinuousForm_const (h0.1 i))
    (fun s => ⟨fun x hx => ((hρ _).1 x hx).trans ((hρ t).1 x hx).symm,
      fun z hz hzR => ((hρ _).2 z hz hzR).trans ((hρ t).2 z hz hzR).symm⟩)
    (fun s => (A _).totallyReal) (fun s hs => (hQ s hs).isFraming)
    (by
      simp only [zero_mul, add_zero]
      exact EndProblem.hasSign_self R htop)
  simp only [one_mul, add_sub_cancel] at h1
  exact h1

/-- **The sign is constant** along a path of capping operators. -/
theorem hasSign (h : HasMorseChords K) (hA : IsPath A)
    (hP : ∀ (t : ℝ) (Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ),
      P.IsComparable (endOperator (A t).frame (A t).potential Q) (radialVector J c))
    (h0 : ∀ Q, (A 0).IsPositive Q →
      P.HasSign (endOperator (A 0).frame (A 0).potential Q) (radialVector J c) σ) (t : ℝ) :
    ∀ Q, (A t).IsPositive Q →
      P.HasSign (endOperator (A t).frame (A t).potential Q) (radialVector J c) σ := by
  let S (t : ℝ) : Prop := ∀ Q, (A t).IsPositive Q →
    P.HasSign (endOperator (A t).frame (A t).potential Q) (radialVector J c) σ
  have key (t₀ : ℝ) : ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, ∀ t' ∈ Metric.ball t₀ ε, S t → S t' := by
    obtain ⟨Q, hQ⟩ := hA.exists_isPositive t₀
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
    refine ⟨ε, hε, fun t ht t' ht' hσ Q' hQ' => ?_⟩
    have h1 := hball t ht
    have h2 := hball t' ht'
    obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (h1.isCap h).exists_realisation
    obtain ⟨W', E', _, _, _, _, _, _, ⟨R'⟩⟩ := (h2.isCap h).exists_realisation
    have h3 := (hσ Q h1).trans R (h1.isCap h).isFramed (h2.isCap h).isFramed
      (h1.isComparable h h2).isOver (hP t Q).isOver (hP t Q).isFramed
      (hA.hasSign_one h fun s hs => hball _ ((convex_ball t₀ ε).add_smul_sub_mem ht ht' hs))
    have h4 := h3.trans R' (h2.isCap h).isFramed (hQ'.isCap h).isFramed
      (h2.isComparable h hQ').isOver (hP t' Q).isOver (hP t' Q).isFramed (h2.hasSign h hQ')
    rwa [mul_one, mul_one] at h4
  have hS : IsClopen {t | S t} := by
    refine ⟨⟨?_⟩, ?_⟩
    · refine Metric.isOpen_iff.2 fun t₀ ht₀ => ?_
      obtain ⟨ε, hε, h1⟩ := key t₀
      exact ⟨ε, hε, fun t ht hS => ht₀ (h1 t ht t₀ (Metric.mem_ball_self hε) hS)⟩
    · refine Metric.isOpen_iff.2 fun t₀ ht₀ => ?_
      obtain ⟨ε, hε, h1⟩ := key t₀
      exact ⟨ε, hε, fun t ht => h1 t₀ (Metric.mem_ball_self hε) t ht ht₀⟩
  exact (hS.eq_univ ⟨0, h0⟩).ge (mem_univ t)

end CappingOperator.IsPath

namespace SourceCapping

variable (S : SourceCapping (c.cappingEnds J))

/-- The capping operators with the orientation of an operator of the source are joined. -/
theorem corresponds_iff_exists_isPath (hl : IsLifted J) (h : HasMorseChords K)
    {C : CappingOperator J c} (hC : S.Corresponds C) (C' : CappingOperator J c) :
    S.Corresponds C' ↔ ∃ A, CappingOperator.IsPath A ∧ A 0 = C ∧ A 1 = C' := by
  have key {A : ℝ → CappingOperator J c} (hA : CappingOperator.IsPath A) (h0 : A 0 = C) (t : ℝ) :
      S.Corresponds (A t) :=
    hA.hasSign h (fun t Q => S.isComparable_cappingOperator hl h (A t) Q) (h0 ▸ hC) t
  refine ⟨fun hC' => ?_, fun ⟨A, hA, h0, h1⟩ => h1 ▸ key hA h0 1⟩
  obtain ⟨A, hA, h0, h1⟩ := C.exists_path h C'
  exact ⟨A, hA, h0, h1.resolve_right fun h1 => Module.Ray.ne_neg_self _
    ((S.existsUnique_corresponds hl h C').unique hC'
      (h1 ▸ key hA h0 1 : S.Corresponds (C'.reorient (-1))))⟩

/-- **The operators of the source and all others.**  An operator of the source, after a full turn if
the degree is positive, is a capping operator.  The capping operators with its orientation are those
that a path of capping operators joins to it. -/
theorem exists_cappingOperator (hJ : IsCylindrical J) (hl : IsLifted J) (h : HasMorseChords K) :
    ∃ C : CappingOperator J c, C.frame = S.completed.frame ∧
      C.potential = S.completed.potential ∧ ∀ C' : CappingOperator J c,
        S.Corresponds C' ↔ ∃ A, CappingOperator.IsPath A ∧ A 0 = C ∧ A 1 = C' := by
  have hE := S.areEndsOf_completed
  obtain ⟨h1, h2, h3, -⟩ := S.isOver_completed
    (C := (S.completed.frame, S.completed.potential, ⟨0, Fin.elim0⟩)) hE
  obtain ⟨C, hF, hB⟩ : ∃ C : CappingOperator J c, C.frame = S.completed.frame ∧
      C.potential = S.completed.potential := by
    obtain ⟨f, -, hf⟩ := S.exists_isFramedBy_completed (a := 1) (b := c.degree) rfl
      (by unfold ReebChord.cappingEnds ReebChord.degree; split_ifs <;> simp_all) one_le_two
      (by unfold ReebChord.degree; split_ifs <;> simp) (n := c.degree + 2) (by omega)
    obtain ⟨C, _, hC⟩ := (FurtherNotions.ConormalCaps.framedCapping S.completed.frame
      S.completed.potential _ h1 h2 h3 hJ ((c.isStatic_iff hJ hl).2 hE) hf).exists_framed_eq
    exact ⟨C, congrArg FramedCapping.frame hC, congrArg FramedCapping.potential hC⟩
  obtain ⟨o, ho, -⟩ := S.existsUnique_corresponds hl h C
  exact ⟨{ C with orientation := o }, hF, hB, S.corresponds_iff_exists_isPath hl h ho⟩

end SourceCapping

end KnotContact

end
