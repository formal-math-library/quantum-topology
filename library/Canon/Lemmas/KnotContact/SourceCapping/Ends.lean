/-
The capping operators of Ekholm, Etnyre, Ng and Sullivan have the ends of their chords.
-/
import Canon.Lemmas.KnotContact.SourceCapping.Solutions
import Canon.Lemmas.KnotContact.SourceCapping.Turn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule

/-!
# The ends of the capping operators of the source

The capping operators of the source, before and after a full turn, are comparable to every operator
that has the same boundary planes far out, no term of order zero there, and the same index.  So they
have a sign against it.

## Main definitions

* `KnotContact.CappingEnds.index`: the index of the completed operators.
* `KnotContact.CappingEnds.AreEndsOf`: the operators with these ends.

## Main results

* `KnotContact.ClosingPath.totallyReal`: the boundary planes are totally real.
* `KnotContact.SourceCapping.isComparable_completed`: the operators are comparable.
* `KnotContact.ClosingPath.exists_hasSign`: every sign belongs to an orientation.
-/

open Complex (I)
open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {E : CappingEnds}

/-- The index of the completed capping operators of the source. -/
def CappingEnds.index (E : CappingEnds) : ℤ :=
  E.halfTurns 0 + E.halfTurns 1 + 3 + bif E.hasFullTurn then 2 else 0

/-- Far out the boundary condition `F` has the planes of `E`, and the term of order zero `B`
vanishes. -/
def CappingEnds.AreEndsOf (E : CappingEnds) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (B : ℂ → Vec →L[ℝ] Vec) : Prop :=
  ∃ R : ℝ, (∀ s ≥ R, F s = E.right) ∧ (∀ s ≤ -R, F s = E.left) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → B z = 0

/-- Other terms of order zero that vanish far out have the same ends. -/
theorem CappingEnds.AreEndsOf.of_eq_zero {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec}
    (h : E.AreEndsOf F B) (hB : ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = 0) :
    E.AreEndsOf F B' := by
  obtain ⟨R, h1, h2, -⟩ := h
  obtain ⟨R', h3⟩ := hB
  exact ⟨max R R', fun s hs => h1 s ((le_max_left _ _).trans hs),
    fun s hs => h2 s (hs.trans (neg_le_neg (le_max_left _ _))),
    fun z hz hs => h3 z hz ((le_max_right _ _).trans hs)⟩

/-- The planes of a closing path are totally real. -/
theorem ClosingPath.totallyReal (P : ClosingPath E) (s : ℝ) :
    LinearIndependent ℂ fun i => P.frame s (Pi.single i 1) :=
  linearIndependent_of_mem_range P.axis (fun i => Complex.exp_ne_zero
    (P.angle i * closingTime s * I)) fun i => P.range_frame s ▸ Submodule.subset_span ⟨i, rfl⟩

/-- The constant radial section is a solution. -/
theorem ClosingPath.indicator_radial (P : ClosingPath E) :
    upperHalf.indicator (fun _ => E.radial) ∈
        discSections (Fin.elim0 : Fin 0 → ℝ) P.frame E.radial ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 (upperHalf.indicator fun _ => E.radial) = 0 := by
  have hr (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h1 : EqOn (upperHalf.indicator fun _ => E.radial) (fun _ => E.radial) upperHalf :=
    fun z hz => indicator_of_mem hz _
  refine ⟨⟨fun z hz => indicator_of_notMem (puncturedHalf_elim0 ▸ hz) _,
    puncturedHalf_elim0.symm ▸ contDiffOn_const.congr h1, fun s _ => ?_, fun i => i.elim0, 1, ?_⟩,
    funext fun z => ?_⟩
  · rw [h1 (hr s), P.range_frame]
    exact Submodule.subset_span ⟨2, by simp [P.angle_two, P.axis_two]⟩
  · refine (isExpDecaying_zero 1).congr (R := 0) fun w hw _ => ?_
    have h2 := add_exp_mem hw 0
    rw [Complex.ofReal_zero, zero_add] at h2
    rw [h1 h2, one_smul, sub_self]
  · rw [dbarOperator]
    split_ifs with hz
    · rw [puncturedHalf_elim0] at hz
      rw [fderivWithin_congr h1 (h1 hz)]
      simp
    · rfl

/-- An equation of a framing reversed. -/
theorem EndProblem.IsFramed.neg {P : EndProblem} {r : Vec} (h : P.IsFramed r)
    (i : Fin P.equations) :
    IsFramed { P with form := Function.update P.form i fun ξ => -P.form i ξ } r := by
  rw [IsFramed, ← gaugedBorder_id] at h
  rw [IsFramed, ← gaugedBorder_id, gaugedBorder_update]
  exact h.negRow (fun q hq => Submodule.neg_mem (Submodule.span ℝ _) hq) i

/-- An equation reversed before a full turn. -/
theorem EndProblem.withFullTurn_neg (P : EndProblem) (e : Module.Basis (Fin 3) ℂ Vec)
    (i : Fin P.equations) :
    withFullTurn { P with form := Function.update P.form i fun ξ => -P.form i ξ } e =
      { P.withFullTurn e with
        form := Function.update (P.withFullTurn e).form (Fin.castAdd 2 i)
          fun ξ => -(P.withFullTurn e).form (Fin.castAdd 2 i) ξ } := by
  obtain ⟨F, B, u, ψ, n, q⟩ := P
  refine congrArg (fun f => (⟨fun s => ((fullTurn e s).restrictScalars ℝ).comp (F s),
    gaugePotential (fun z => (fullTurn e z).inverse) B, u, fun j z => fullTurn e z (ψ j z), n + 2,
    f⟩ : EndProblem)) (funext₂ fun k ξ => ?_)
  change Fin n at i
  change Fin (n + 2) at k
  have h1 (f : Fin n → (ℂ → Vec) → ℝ) (g : Fin 2 → (ℂ → Vec) → ℝ) :
      Fin.append (Function.update f i fun ξ => -f i ξ) g k ξ =
        Function.update (Fin.append f g) (Fin.castAdd 2 i)
          (fun ξ => -Fin.append f g (Fin.castAdd 2 i) ξ) k ξ := by
    induction k using Fin.addCases with
    | left k =>
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, (Fin.castAdd_injective n 2).ne_iff]
    | right k =>
      rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
      exact fun h => (Nat.le_add_right n k).not_gt (i.isLt.trans_eq' (congrArg Fin.val h.symm))
  refine Eq.trans ?_ (h1 (fun i ξ => q i fun z => (fullTurn e z).inverse (ξ z))
    ![fun ξ => (e.coord 1 (ξ I)).re, fun ξ => (e.coord 1 (ξ I)).im])
  refine congrArg (fun f : Fin n → (ℂ → Vec) → ℝ => Fin.append f _ k ξ) (funext fun l => ?_)
  by_cases hl : l = i
  · simp [hl]
  · simp [hl]

namespace SourceCapping

variable (S : SourceCapping E) {C : EndOperator} {σ : ℤˣ}

theorem even_completed : Even S.completed.unknowns := by
  rw [completed]
  cases E.hasFullTurn <;> exact S.even_unknowns

/-- The number of equations of a completed operator. -/
theorem equations_completed :
    (S.completed.equations : ℤ) = S.completed.unknowns + E.index := by
  obtain ⟨h1, -, Φ, T, n, h2, h3, h4⟩ := S.hasIndex
  have h5 : (S.toEndProblem.problem E.radial).HasIndex
      (E.halfTurns 0 + E.halfTurns 1 + 3 + S.unknowns) :=
    ⟨h1, S.isFramed.1, Φ, T, n, ⟨h2.1, h2.2, h2.3, h2.4, h2.5, h2.6, h2.7, h2.8, h2.9, h2.10⟩, h3,
      by rw [← h4, Nat.cast_zero, add_zero]; rfl⟩
  have h6 : (S.equations : ℤ) = _ := h5.eq_of_isFramedBy (Q := S.form) S.isFramed
  rw [completed, CappingEnds.index]
  cases E.hasFullTurn
  · show (S.equations : ℤ) = S.unknowns + (_ + 0)
    rw [h6]
    ring
  · show ((S.equations + 2 : ℕ) : ℤ) = S.unknowns + (_ + 2)
    push_cast
    rw [h6]
    ring

/-- There are equations, for the constant radial section is a solution. -/
theorem equations_pos : 0 < S.equations := by
  refine Fin.pos_iff_nonempty.2 (not_isEmpty_iff.1 fun h => ?_)
  obtain ⟨h1, h2⟩ := S.indicator_radial
  have h3 := (S.isFramed.eq_zero h1 (p := 0) (by simp [h2]) fun i => h.elim i).1
  have h4 : I ∈ upperHalf := by simp [upperHalf]
  exact S.axis.ne_zero 2 (S.axis_two.trans ((Set.indicator_of_mem h4 _).symm.trans (congrFun h3 I)))

/-- The completed operator of the source has the given ends. -/
theorem areEndsOf_completed : E.AreEndsOf S.completed.frame S.completed.potential := by
  rw [completed]
  cases E.hasFullTurn
  · exact ⟨1, S.frame_right, S.frame_left, fun _ _ _ => rfl⟩
  have h1 (s : ℝ) (hs : 5 ≤ |s|) : (S.toEndProblem.withFullTurn S.axis).frame s = S.frame s := by
    refine ContinuousLinearMap.ext fun v => (fullTurn_apply S.axis s _).trans ?_
    rw [turnFactor_of_ge (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)]
    simp [toEndProblem]
  refine ⟨5, fun s hs => ?_, fun s hs => ?_, fun z hz h =>
    gaugePotential_fullTurn_of_gt S.axis hz (by linarith)⟩
  · exact (h1 s (le_trans hs (le_abs_self s))).trans (S.frame_right s (by linarith))
  · exact (h1 s (by linarith [neg_le_abs s])).trans (S.frame_left s (by linarith))

/-- **The completed operator** of the source is over every operator with the given ends. -/
theorem isOver_completed (hC : E.AreEndsOf C.frame C.potential) : S.completed.IsOver C := by
  obtain ⟨R, h1, h2, h3⟩ := hC
  obtain ⟨R', h1', h2', h3'⟩ := S.areEndsOf_completed
  have hr (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  refine ⟨?_, fun s => ?_, ?_, max R R', fun s hs => ?_, fun z hz hs => ?_⟩
  · rw [completed]
    cases E.hasFullTurn
    · exact S.contDiff_frame
    have h1 : ContDiff ℝ ∞ fun s : ℝ => fullTurn S.axis s :=
      (contDiffOn_fullTurn S.axis).comp_contDiff Complex.ofRealCLM.contDiff hr
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h1).clm_comp
      S.contDiff_frame
  · rw [completed]
    cases E.hasFullTurn
    · exact S.totallyReal s
    have h1 : (s : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
    exact (S.totallyReal s).map' (fullTurn S.axis s).toLinearMap
      (LinearMap.ker_eq_bot.2 (bijective_fullTurn S.axis (hr s) h1).1)
  · rw [completed]
    cases E.hasFullTurn
    exacts [contDiffOn_const, contDiffOn_gaugePotential_fullTurn S.axis]
  · rw [max_le_iff] at hs
    rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hs
    · exact (h1' s hs.2).trans (h1 s hs.1).symm
    · exact (h2' s (le_neg.1 hs.2)).trans (h2 s (le_neg.1 hs.1)).symm
  · rw [max_le_iff] at hs
    exact (h3' z hz hs.2).trans (h3 z hz hs.1).symm

/-- **A completed operator of the source is comparable** to every operator with the same ends and
index. -/
theorem isComparable_completed (hC : C.IsCap E.radial) (h : E.AreEndsOf C.frame C.potential)
    (hi : (C.index : ℤ) = E.index) : S.completed.IsComparable C E.radial := by
  refine ⟨S.isOver_completed h, S.isFramed_completed, (hC.exists_isGauge_iff
    (S.isOver_completed h) S.isFramed_completed).2 ?_, ?_⟩
  · have h1 := S.equations_completed
    rw [← hi] at h1
    exact_mod_cast h1
  obtain ⟨R, hR⟩ := S.image_far
  refine ⟨R, ?_⟩
  rw [completed]
  cases E.hasFullTurn
  · exact hR
  · exact fun j z hz h => (congrArg _ (hR j z hz h)).trans (map_zero (fullTurn S.axis z))

/-- With an equation reversed, an operator of the source has the other signs. -/
theorem exists_hasSign_neg (i : Fin S.equations) : ∃ S' : SourceCapping E,
    ∀ (top : EndOperator) (σ : ℤˣ), top.IsCap E.radial →
      S.completed.HasSign top E.radial σ → S'.completed.HasSign top E.radial (-σ) := by
  refine ⟨{ S with
    form := Function.update S.form i fun ξ => -S.form i ξ
    isFramed := EndProblem.IsFramed.neg (P := S.toEndProblem) S.isFramed i
    form_congr := fun k ξ η h => ?_ }, fun top σ htop hs => ?_⟩
  · by_cases hk : k = i
    · subst hk
      simpa using S.form_congr k ξ η h
    · simpa [hk] using S.form_congr k ξ η h
  obtain ⟨W, E', _, _, _, _, _, _, ⟨R⟩⟩ := htop.exists_realisation
  rw [completed] at hs ⊢
  cases h : E.hasFullTurn <;> rw [h] at hs
  · exact hs.neg R i
  · exact S.toEndProblem.withFullTurn_neg S.axis i ▸ hs.neg R (Fin.castAdd 2 i)

/-- **Every sign** belongs to an orientation of the operator of the source. -/
theorem _root_.KnotContact.ClosingPath.exists_hasSign (P : ClosingPath E) (hC : C.IsCap E.radial)
    (h : E.AreEndsOf C.frame C.potential) (hi : (C.index : ℤ) = E.index) (σ : ℤˣ) :
    ∃ S : SourceCapping E, S.completed.HasSign C E.radial σ := by
  obtain ⟨S, -⟩ := P.exists_sourceCapping
  obtain ⟨W, E', _, _, _, _, _, _, ⟨R⟩⟩ := hC.exists_realisation
  obtain ⟨τ, hτ, -⟩ := (S.isComparable_completed hC h hi).existsUnique_hasSign R hC.isFramed
  obtain ⟨S', hS'⟩ := S.exists_hasSign_neg ⟨0, S.equations_pos⟩
  rcases eq_or_ne τ σ with rfl | hne
  · exact ⟨S, hτ⟩
  · exact ⟨S', Int.units_ne_iff_eq_neg.1 hne.symm ▸ hS' C τ hC hτ⟩

end SourceCapping

end KnotContact

end
