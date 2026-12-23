/-
The continuation map depends only on the equation.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Equations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.FormSums

/-!
# The continuation map of an equation

Families of monopole equations with the same metric and the same perturbation have the same
continuation map.  If the only perturbations are those of the ends and a self-dual form, then there
is a family which does not change where the form vanishes.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_equation_eq`: this family.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.map_eq_of_equation_eq`: the map.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.IsMapOf.exists_family`: the map of an
  equation as that of such a family.
-/

open scoped ContDiff
open Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The equation of the ends and a self-dual form** belongs to a family which only changes on the
support of the form. -/
theorem Ends.exists_equation_eq {κ : Type} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    (W : S.Ends N ε) {η : M → PairSpace} (hη : S.IsForm η) :
    ∃ P : S.Family Unit, P.IsOver W ∧ (∀ m, ∃ k, P.neckTerm m = W.endTerm k) ∧
      P.core = tsupport η ∧ P.equation () = (W.equation 1).add fun _ => η := by
  let P : S.Family Unit :=
    { metric := fun _ => 1
      isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
      core := ∅
      isCompact_core := isCompact_empty
      metric_eq_one := fun _ _ _ => rfl
      form := fun _ => 0
      contMDiffOn_form := fun k => contMDiffOn_const.congr fun z _ =>
        map_zero (S.targets.turn k z.2)
      isForm := fun _ _ => ⟨rfl, rfl⟩
      form_eq_zero := fun _ _ _ => rfl
      Index := κ
      neckTerm := W.endTerm
      coefficient := fun _ _ => 1
      contDiff_coefficient := fun _ => contDiff_const
      support_subset := fun _ => .inr fun _ _ => rfl
      isSeparated := fun _ _ => .inl (.of_forall fun _ => rfl) }
  refine ⟨P.addForm (b := fun _ => 1) contDiff_const hη, ⟨fun _ _ => .one, fun k => ⟨k, rfl, rfl⟩,
    fun m hm => absurd rfl (hm m), fun m m' hm => ?_⟩, fun m => ⟨m, rfl⟩, empty_union _, ?_⟩
  · exact (W.isEndSystem.disjoint hm).mono (fun x hx => (Ends.mem_of_mem_support_endTerm hx).1)
      fun x hx => (Ends.mem_of_mem_support_endTerm hx).1
  · refine (Equation.mk.injEq ..).mpr ⟨rfl, funext₂ fun v x => ?_⟩
    rw [Family.addForm_term]
    simp [P, Family.term]

/-- **The problem of a family** depends only on the equation. -/
theorem Family.problem_eq_of_equation_eq {P P' : S.Family Unit}
    (h : P.equation () = P'.equation ()) :
    (P.problem fun _ _ => ()) = P'.problem fun _ _ => () :=
  (Problem.mk.injEq ..).mpr ⟨funext fun _ => congrArg Equation.metric h,
    funext fun _ => congrArg Equation.term h, rfl⟩

namespace Continuation

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {N N' : CountedDatum}
  {W : S.Continuation N N'}

/-- **The continuation map** depends only on the equation. -/
theorem map_eq_of_equation_eq {P P' : S.Family Unit} (hP : P.IsCylindrical W)
    (hP' : P'.IsCylindrical W) (h : P.equation () = P'.equation ()) : W.map hP = W.map hP' := by
  have h1 (x) : (W.signs.signs hP x).sgn (Ψ := Unit) = (W.signs.signs hP' x).sgn := by
    classical
    exact funext₂ fun z L => dite_congr (congrArg (fun Q : Problem S.theory Unit Unit =>
      z ∈ Q.solutions {z | z.2 ∈ withLimits W.toEnd x}) (Family.problem_eq_of_equation_eq h))
        (fun hz => W.signs.sign_eq hP hP'
          ⟨congrArg Equation.metric h, congrArg Equation.term h⟩ x _ hz _) fun _ => rfl
  exact congrArg mapOfMatrix (funext₂ fun a b => congrArg₂
    (fun (Q : Problem S.theory Unit Unit) s => Q.number _ s) (Family.problem_eq_of_equation_eq h)
      (h1 _))

/-- **The map of the equation of the ends and a self-dual form** is that of a family which only
changes on the supports of this form and of the one that makes it regular. -/
theorem IsMapOf.exists_family {ζ : M → PairSpace} {B : Set (M → PairSpace)}
    {F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)} (hζ : S.IsForm ζ)
    (hB : ∀ η ∈ B, S.IsForm η) (hF : W.IsMapOf ((Ends.equation W 1).add fun _ => ζ) B F) :
    ∃ (P : S.Family Unit) (η : _), η ∈ B ∧ P.IsOver W ∧
      (∀ m, ∃ k, P.neckTerm m = Ends.endTerm W k) ∧ P.core = tsupport (ζ + η) ∧
      P.equation () = ((Ends.equation W 1).add fun _ => ζ).add (fun _ => η) ∧
      ∃ h : P.IsRegularOver W (fun _ _ => ()) univ 2,
        W.map h.hasRegularEnds.toIsCylindrical = F := by
  obtain ⟨P, h, -, ⟨η, hη, h1⟩, rfl⟩ := hF
  obtain ⟨P', hP', h2, h3, h4⟩ := Ends.exists_equation_eq W (hζ.add (hB η hη))
  have h5 : P'.equation () = ((Ends.equation W 1).add fun _ => ζ).add fun _ => η := h4.trans <|
    congrArg (Equation.mk _) (funext fun v => (add_assoc _ _ _).symm)
  have h6 : P'.equation () = P.equation () := h5.trans h1.symm
  have h7 := Family.problem_eq_of_equation_eq h6
  have h8 : P'.HasRegularEnds W fun _ _ => () :=
    { hP'.isCylindrical with
      isRegular := h.hasRegularEnds.isRegular
      exists_lt_time := h.hasRegularEnds.exists_lt_time
      isCondition := h.hasRegularEnds.isCondition
      keepsAllowed := fun l v x hv => h.hasRegularEnds.keepsAllowed l v x (h7 ▸ hv) }
  exact ⟨P', η, hη, hP', h2, h3, h5, ⟨h8, h.isOpen, h.isCompact_closure,
    fun x => h7 ▸ h.isRegularTo x, fun x => h7 ▸ h.notMem_frontier x⟩,
      map_eq_of_equation_eq _ _ h6⟩

end Continuation

end FurtherProofs.MonopoleKnot.SpincBundle
