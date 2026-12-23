/-
Capping and cocapping operators of a link and the capping operators of the source.
-/
import Canon.Lemmas.KnotContact.BothSigns
import Canon.Lemmas.KnotContact.SourceCapping.LinkEnds
import Canon.Lemmas.KnotContact.SourceCapping.TurnedSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialCaps

/-!
# Capping operators of a link from those of the source

An operator of the source at a negative puncture is a capping operator.  One at a positive puncture
is a cocapping operator, except in degree two.  There it is not onto, but with another term of order
zero it becomes a cocapping operator with the same orientation.

## Main results

* `KnotContact.SourceCapping.exists_isCapping`: at a negative puncture.
* `KnotContact.SourceCapping.exists_isCocapping`: at a positive puncture.
-/

open Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace EndOperator

variable {C : EndOperator} {r : Vec}

/-- The equations after one is reversed. -/
theorem forms_negForm (C : EndOperator) (i : Fin C.index) :
    (C.negForm i).forms = Function.update C.forms i (-C.forms i) :=
  funext₂ fun j ξ => (Function.apply_update (fun _ (f : (ℂ → Vec) → ℝ) => f ξ) C.forms i
    (-C.forms i) j).symm

/-- The problem of an operator with an equation reversed. -/
theorem toProblem_negForm (C : EndOperator) (i : Fin C.index) : (C.negForm i).toProblem =
    { C.toProblem with
      form := Function.update C.toProblem.form i fun ξ => -C.toProblem.form i ξ } :=
  congrArg (fun f => (⟨C.frame, C.potential, 0, Fin.elim0, C.index, f⟩ : EndProblem))
    (C.forms_negForm i)

/-- An operator with an equation reversed is framed. -/
theorem IsFramed.negForm (h : C.IsFramed r) (i : Fin C.index) : (C.negForm i).IsFramed r :=
  ⟨h.1, h.2.1, h.2.2.1, (C.toProblem_negForm i ▸ h.isComparable.neg i :
    (C.negForm i).toProblem.IsComparable C r).isFramed⟩

/-- **An operator with equations has both orientations.** -/
theorem IsCap.hasSign_or {P : EndProblem} (hC : C.IsCap r) (hP : P.IsComparable C r)
    (i : Fin C.index) : P.HasSign C r 1 ∨ P.HasSign (C.negForm i) r 1 := by
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := hC.exists_realisation
  obtain ⟨σ, hσ, -⟩ := hP.existsUnique_hasSign R hC.isFramed
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact .inl hσ
  have h1 := (EndProblem.hasSign_self R hC.isFramed).neg R i
  rw [← C.toProblem_negForm] at h1
  have h2 := hσ.trans R hC.isFramed (hC.isFramed.negForm i)
    ⟨hC.isFramed.1, hC.isFramed.2.1, hC.isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
    hP.isOver hP.isFramed h1
  exact .inr (by simpa using h2)

end EndOperator

/-- If both rotations are negative, the constant radial sections are the only solutions. -/
theorem ClosingPath.dbarOperator_eq_zero_iff {E : CappingEnds} (P : ClosingPath E)
    (hE : ∀ i, E.halfTurns i < 0) {ξ : ℂ → Vec}
    (hξ : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) P.frame E.radial) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ = 0 ↔
      ∃ a : ℝ, ξ = a • upperHalf.indicator fun _ => E.radial := by
  obtain ⟨h1, h2⟩ := P.indicator_radial
  set κ := upperHalf.indicator fun _ => E.radial
  refine ⟨fun h => ⟨(P.axis.repr (ξ (-6)) 2).re, ?_⟩, ?_⟩
  · set a := (P.axis.repr (ξ (-6)) 2).re with ha
    have hk := (discSectionSpace (Fin.elim0 : Fin 0 → ℝ) P.frame E.radial).smul_mem (-a) h1
    have h3 := P.eq_zero_of_re (F := P.frame) (B := 0) (b := fun _ => 0) (ν := fun _ => 1)
      (ρ := fun _ => 1) (k := 0) (C := 1) (N := ![0, 0, 1]) (v := ξ + -a • κ)
      (fun i => by fin_cases i <;> simp) (fun i => ?_) (fun s => by simpa using P.range_frame s)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) contDiffOn_const (fun _ _ => one_ne_zero)
      (fun _ _ => by simp [planeDbar]) (fun _ => by simp) (fun _ _ => by simp)
      ((discSectionSpace (Fin.elim0 : Fin 0 → ℝ) P.frame E.radial).add_mem hξ hk) ?_
      fun i j hj => ?_
    · rwa [neg_smul, add_neg_eq_zero] at h3
    · have h4 (j : Fin 2) : P.angle j.castSucc / Real.pi < 0 :=
        div_neg_of_neg_of_pos ((P.angle_mem j).2.trans_le (mul_nonpos_of_nonpos_of_nonneg
          (by exact_mod_cast Int.add_one_le_of_lt (hE j)) Real.pi_pos.le)) Real.pi_pos
      fin_cases i
      · simpa using h4 0
      · simpa using h4 1
      · simp [P.angle_two]
    · rw [dbarOperator_add hξ.2.1 hk.2.1, dbarOperator_smul h1.2.1, h, h2, smul_zero, add_zero]
    · fin_cases i
      · simp at hj
      · simp at hj
      · obtain rfl : j = 0 := by simpa using hj
        have h4 : κ (-6) = P.axis 2 :=
          (indicator_of_mem (by simp [upperHalf]) _).trans P.axis_two.symm
        simp [h4, ← ha, ← Complex.coe_smul]
  · rintro ⟨a, rfl⟩
    rw [dbarOperator_smul h1.2.1, h2, smul_zero]

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}

/-- A cocapping operator with an equation reversed is one. -/
theorem IsCocapping.negForm {C : EndOperator} (hC : IsCocapping J c C) (i : Fin C.index) :
    IsCocapping J c (C.negForm i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC
  refine ⟨h1, h2, h3, h4.negForm i, fun j => ?_⟩
  change Fin C.index at j
  rw [C.forms_negForm, Function.update_apply]
  split_ifs
  exacts [Submodule.neg_mem (Submodule.span ℝ _) (h5 i), h5 j]

namespace SourceCapping

variable (hJ : IsCylindrical J) (hl : IsLifted J) (h : HasMorseLinkChords K p)
include hJ hl h

/-- **Negative punctures.**  An operator of the source, after a full turn if the degree is positive,
is a capping operator with the same orientation. -/
theorem exists_isCapping (S : SourceCapping (c.cappingEnds J false)) : ∃ C, IsCapping J c C ∧
    C.frame = S.completed.frame ∧ C.potential = S.completed.potential ∧
      S.completed.HasSign C (c.radial J) 1 := by
  have hE := S.areEndsOf_completed
  have h2 := c.degree_le_two
  obtain ⟨f, -, hf⟩ := S.exists_isFramedBy_completed (a := 1) (b := c.degree) rfl (by
    unfold LinkChord.cappingEnds
    generalize c.degree = d at h2
    interval_cases d <;> simp +decide) one_le_two h2 (n := c.capIndex)
    (by unfold LinkChord.capIndex; omega)
  let C : EndOperator := (S.completed.frame, S.completed.potential,
    ⟨c.capIndex, fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)⟩)
  obtain ⟨h1, h2, h3, -⟩ := S.isOver_completed (C := C) hE
  have hC : IsCapping J c C :=
    ⟨rfl, ⟨hJ, (c.exists_isStaticBeyond_iff false hJ hl).2 hE⟩, h1, h2, h3, hf⟩
  rcases (hC.isCap h).hasSign_or (S.isComparable_completed (hC.isCap h) hE
    (c.index_cappingEnds false J).symm) ⟨0, Nat.succ_pos _⟩ with h4 | h4
  exacts [⟨C, hC, rfl, rfl, h4⟩, ⟨_, hC.negForm _, rfl, rfl, h4⟩]

omit hJ hl h in
private theorem completed_eq (S : SourceCapping (c.cappingEnds J true)) (h0 : c.degree = 2) :
    S.completed = S.toEndProblem := by
  rw [completed]
  simp [LinkChord.cappingEnds, h0]

omit hJ hl h in
/-- Values frame an operator of the source at a positive puncture.  In degree two, where it is not
onto, its term of order zero must be changed. -/
private theorem exists_isFramedBy (S : SourceCapping (c.cappingEnds J true)) :
    ∃ B : ℂ → Vec →L[ℝ] Vec, ContDiffOn ℝ ∞ B upperHalf ∧
      (∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0) ∧
      (c.degree ≠ 2 → B = S.completed.potential) ∧ ∃ f : Fin c.cocapIndex → ℂ →₀ (Vec →L[ℝ] ℝ),
        (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ z ≠ 0) ∧
          (⟨0, Fin.elim0, S.completed.frame, B, c.radial J, 0, Fin.elim0⟩ :
            DiscProblem).IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  by_cases h0 : c.degree = 2
  · obtain ⟨B, R, h1, h2, f, hf, h3⟩ := exists_isFramedBy_of_hasIndex (F := S.frame) (B := 0)
      (r := c.radial J) (n := c.cocapIndex) contDiffOn_const fun B' R h1 h2 => by
        have h3 := S.hasIndex_of_turn (ν := fun _ => 1) (k := 0) h1 h2 contDiffOn_const
          (fun _ _ => one_ne_zero) (fun _ _ _ => by simp) fun s => by simpa using S.range_frame s
        simpa +decide [LinkChord.cocapIndex, LinkChord.cappingEnds, h0] using h3
    exact ⟨B, h1, ⟨R, h2⟩, fun h4 => absurd h0 h4, f, fun i z hz => ⟨(hf i z hz).le, fun hz0 => by
      simpa [hz0] using hf i z hz⟩, S.completed_eq h0 ▸ h3⟩
  · have hd := c.degree_le_two
    have hE := S.areEndsOf_completed
    obtain ⟨f, hf0, hf⟩ := S.exists_isFramedBy_completed (a := 0) (b := 1 - c.degree)
      (by simp [LinkChord.cappingEnds]) (by
        unfold LinkChord.cappingEnds
        generalize c.degree = d at hd h0
        interval_cases d <;> simp_all +decide) zero_le_two (by omega) (n := c.cocapIndex)
        (by unfold LinkChord.cocapIndex; omega)
    exact ⟨_, (S.isOver_completed (C := (S.completed.frame, S.completed.potential,
      ⟨0, Fin.elim0⟩)) hE).3, hE.imp fun _ h => h.2.2, fun _ => rfl, f, hf0, hf⟩

/-- **Positive punctures.**  A cocapping operator has the boundary condition and the orientation of
an operator of the source, after a full turn in degree zero.  Only in degree two, where the operator
of the source is not onto, its term of order zero is another one. -/
theorem exists_isCocapping (S : SourceCapping (c.cappingEnds J true)) : ∃ C, IsCocapping J c C ∧
    C.frame = S.completed.frame ∧ (c.degree ≠ 2 → C.potential = S.completed.potential) ∧
      S.completed.HasSign C (c.radial J) 1 := by
  have hd := c.degree_le_two
  have hE := S.areEndsOf_completed
  obtain ⟨B, hB, ⟨R₀, hB0⟩, hd2, f, hf0, hf⟩ := S.exists_isFramedBy
  let C : EndOperator :=
    (S.completed.frame, B, ⟨c.cocapIndex, fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)⟩)
  have hE' : (c.cappingEnds J true).AreEndsOf C.frame C.potential := hE.of_eq_zero ⟨R₀, hB0⟩
  obtain ⟨h1, h2, -, -⟩ := S.isOver_completed (C := C) hE'
  have hC : IsCocapping J c C := by
    refine ⟨hd, rfl, ⟨hJ, (c.exists_isStaticBeyond_iff true hJ hl).2 hE'⟩, ⟨h1, h2, hB, hf⟩,
      fun i => sum_mem_discForms fun z hz => ⟨(hf0 i z hz).1, fun _ => ?_⟩⟩
    simpa using (hf0 i z hz).2
  have hS := S.isComparable_completed (hC.isCap h) hE'
    ((Nat.cast_sub hd).trans (c.index_cappingEnds true J).symm)
  by_cases h0 : c.degree = 2
  -- with equations one is reversed, without equations the term of order zero is changed again
  swap
  · rcases (hC.isCap h).hasSign_or hS ⟨0, by change 0 < 2 - c.degree; omega⟩ with h3 | h3
    exacts [⟨C, hC, rfl, hd2, h3⟩, ⟨_, hC.negForm _, rfl, hd2, h3⟩]
  have hC0 : C.index = 0 := Nat.sub_eq_zero_of_le h0.ge
  have hCF : C.frame = S.frame := congrArg EndProblem.frame (S.completed_eq h0)
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := (hC.isCap h).exists_realisation
  obtain ⟨σ, hσ, -⟩ := hS.existsUnique_hasSign R hC.2.2.2.1
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨C, hC, rfl, hd2, hσ⟩
  obtain ⟨hκ, -⟩ := S.indicator_radial
  have hn (i : Fin 2) : (c.cappingEnds J true).halfTurns i < 0 := by
    fin_cases i <;> simp [LinkChord.cappingEnds, h0]
  obtain ⟨D, h3, ⟨h4, R₁, h5⟩, h6, h7, h8⟩ := (hC.isCap h).exists_hasSign_neg_one hC0 (B := 0)
    ⟨contDiffOn_const, R₀, fun z hz hs => (hB0 z hz hs).symm⟩ (hCF ▸ hκ)
    (l := fun _ => Complex.reCLM.comp ((S.axis.coord 2).toContinuousLinearMap.restrictScalars ℝ))
    contDiffOn_const (fun z hz => by simp [hz, ← S.axis_two])
    fun ξ hξ => S.dbarOperator_eq_zero_iff hn (hCF ▸ hξ)
  have hDE : (c.cappingEnds J true).AreEndsOf D.frame D.potential :=
    h3 ▸ hE.of_eq_zero ⟨max R₀ R₁, fun z hz hs =>
      (h5 z hz ((le_max_right _ _).trans hs)).trans (hB0 z hz ((le_max_left _ _).trans hs))⟩
  have h9 := hσ.trans R hC.2.2.2.1 h7 ⟨h7.1, h7.2.1, h4, R₁, fun s _ => congrFun h3 s, h5⟩
    hS.isOver hS.isFramed h8
  exact ⟨D, ⟨hd, h6.trans hC0.symm, ⟨hJ, (c.exists_isStaticBeyond_iff true hJ hl).2 hDE⟩, h7,
    fun i => (Fin.cast h6 i).elim0⟩, h3, fun h => absurd h0 h, by simpa using h9⟩

end SourceCapping

end KnotContact

end
