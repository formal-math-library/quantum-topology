import Canon.Lemmas.FurtherTheory.StrandClosure
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Jacobi.Forest.OneStrand
import Canon.Lemmas.Kontsevich.Bracketed.DiagramIntegral
import Canon.Lemmas.Kontsevich.Bracketed.OpenLogarithm
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Lemmas.StrandChord.ZigzagDeframe

/-!
# The factors `ν` modulo diagrams with a cycle

On one strand, chord diagrams with equally many chords agree modulo diagrams with a cycle.  The
strand with a minimum and a maximum has there the value of the associator at two equal arguments,
which is `1`; so the factors `ν` do not change the integral modulo diagrams with a cycle.

## Main results

* `FurtherNotions.BracketedIntegral.completedChordsToJacobi_withNu_sub_mem_cyclePart`.
* `FurtherNotions.BracketedIntegral.component_diagramIntegral_modEq`: the same for the integral of a
  diagram of a string link.
-/

noncomputable section

namespace FurtherNotions.BracketedIntegral

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace StrandChord StrandChord.Diagram

/-- The combinations of chord diagrams on intervals that are combinations of Jacobi diagrams with a
cycle. -/
def cycleIdeal (K : Type*) [CommRing K] (X : Type) [DecidableEq X] :
    TwoSidedIdeal (ChordAlgebra K X) :=
  .mk' {a | chordsToJacobi K (fun _ => false) a ∈ cyclePart K (skeletonKinds fun _ : X => false)}
    (by rw [Set.mem_ofPred_eq, map_zero]; exact Submodule.zero_mem _)
    (fun ha hb => by rw [Set.mem_ofPred_eq, map_add]; exact Submodule.add_mem _ ha hb)
    (fun ha => by rw [Set.mem_ofPred_eq, map_neg]; exact Submodule.neg_mem _ ha)
    (fun hb => by
      rw [Set.mem_ofPred_eq, chordsToJacobi_mul K fun _ => Or.inl rfl]
      exact stack_mem_cyclePart_left _ hb _)
    (fun ha => by
      rw [Set.mem_ofPred_eq, chordsToJacobi_mul K fun _ => Or.inl rfl]
      exact stack_mem_cyclePart_right _ _ ha)

/-- The elements of the ideal. -/
theorem mem_cycleIdeal {K : Type*} [CommRing K] {X : Type} [DecidableEq X] {a : ChordAlgebra K X} :
    a ∈ cycleIdeal K X ↔ chordsToJacobi K (fun _ => false) a ∈ cyclePart K _ :=
  TwoSidedIdeal.mem_mk' ..

/-- Chord diagrams on intervals modulo diagrams with a cycle. -/
abbrev modCycles (K : Type*) [CommRing K] (X : Type) [DecidableEq X] :
    ChordAlgebra K X →ₐ[K] (cycleIdeal K X).ringCon.Quotient :=
  (cycleIdeal K X).ringCon.mkₐ K

/-- Chord diagrams agree modulo diagrams with a cycle when their difference is a combination of
these. -/
theorem modCycles_eq_iff {K : Type*} [CommRing K] {X : Type} [DecidableEq X]
    {a b : ChordAlgebra K X} :
    modCycles K X a = modCycles K X b ↔
      chordsToJacobi K (fun _ => false) a - chordsToJacobi K (fun _ => false) b ∈
        cyclePart K (skeletonKinds fun _ : X => false) := by
  rw [← map_sub, ← mem_cycleIdeal, ← TwoSidedIdeal.rel_iff]
  exact RingCon.eq _

/-- One strand is the strand `x` of several. -/
theorem isJoining_single {X : Type} [DecidableEq X] (x : X) :
    IsJoining (skeletonKinds fun _ : Unit => false) (skeletonKinds fun _ : X => false)
      fun y => if y = x then [()] else [] := by
  refine ⟨⟨fun y => ?_, fun y z h => ?_, fun _ => ⟨x, by simp⟩⟩, fun y => Or.inr
    ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  · beta_reduce
    split_ifs <;> simp
  · beta_reduce
    split_ifs with h1 h2 <;> simp
    exact h (h1.trans h2.symm)

/-- Diagrams with a cycle still have one when strands are joined. -/
theorem joinSpace_mem_cyclePart {k : Type*} [CommRing k] {S T : Type} {κT : T → SiteKind}
    {κ : S → SiteKind} {c : S → List T} (hc : IsJoining κT κ c) {u : TangleSpace k κT}
    (hu : u ∈ cyclePart k κT) : joinSpace k hc u ∈ cyclePart k κ := by
  induction hu using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    rw [joinSpace_of]
    exact Submodule.subset_span ⟨_, hD, rfl⟩

variable {K : Type*} [Field K] [CharZero K] {X : Type} [DecidableEq X] [Fintype X]

/-- Chord diagrams with equally many chords, all on one strand, agree modulo diagrams with a
cycle. -/
theorem modCycles_pull_eq (x : X) {D E : StrandChord.Diagram (Fin 1)} (h : D.degree = E.degree) :
    modCycles K X (ChordAlgebra.pull K (fun y => if y = x then some 0 else none) (.of K _ D)) =
      modCycles K X (ChordAlgebra.pull K (fun y => if y = x then some 0 else none)
        (.of K _ E)) := by
  have hp : Function.Injective fun _ : Fin 1 => ((), 0) := fun _ _ _ => Subsingleton.elim _ _
  have hq : Function.Injective fun _ : Unit => (x, 0) := fun _ _ _ => rfl
  have hr : Function.Injective fun _ : Fin 1 => (x, 0) := fun _ _ _ => Subsingleton.elim _ _
  have key : ∀ F : StrandChord.Diagram (Fin 1), chordsToJacobi K (fun _ => false)
      (ChordAlgebra.pull K (fun y => if y = x then some 0 else none) (.of K _ F)) =
      joinSpace K (isJoining_single x) (chordsToJacobi K (fun _ => false)
        (.of K _ (F.glue (fun _ => ((), 0)) fun _ => false))) := fun F => by
    have h1 := ChordAlgebra.glue_of K hp (fun _ => false) F
    rw [Diagram.glueSign_eq_one fun _ _ => rfl, one_smul] at h1
    rw [← h1, ← chordsToJacobi_glue hq (isJoining_single x) ?_ ?_ K,
      ChordAlgebra.glue_glue K hp hq _ _ hr (t := fun _ => false) (fun _ => rfl)
        (fun _ _ _ h => absurd h (lt_irrefl _)) fun _ => rfl,
      ChordAlgebra.pull_eq_glue_of_injective (e := fun _ : Fin 1 => x)]
    · intro y i
      rw [Subsingleton.elim i 0]
      split_ifs with h
      · simp [h]
      · simpa using fun e => h e.symm
    · intro y i hi
      by_contra h
      rw [if_neg fun e => h e.symm] at hi
      cases hi
    · exact fun y => ⟨_, SiteKind.SameLegs.of_eq _ rfl, by split_ifs <;> simp⟩
  rw [modCycles_eq_iff, key, key, ← map_sub]
  refine joinSpace_mem_cyclePart _ (chordsToJacobi_sub_mem_cyclePart ?_)
  rw [Diagram.degree_glue hp, Diagram.degree_glue hp, h]

/-- Strands glued to one strand, which is the strand `x` of several, modulo diagrams with a cycle:
an algebra map. -/
def glueHom {ι : Type} [DecidableEq ι] (x : X) {p : ι → Fin 1 × ℕ} (hp : Function.Injective p)
    (r : ι → Bool) : ChordAlgebra K ι →ₐ[K] (cycleIdeal K X).ringCon.Quotient :=
  let π : ChordAlgebra K (Fin 1) →ₐ[K] (cycleIdeal K X).ringCon.Quotient :=
    (modCycles K X).comp (ChordAlgebra.pull K fun y => if y = x then some 0 else none)
  AlgHom.ofLinearMap (π.toLinearMap ∘ₗ ChordAlgebra.glue K p r)
    (by rw [LinearMap.comp_apply, ChordAlgebra.glue_one hp]; exact map_one π)
    (fun a b => by
      have hπ : ∀ {D E : StrandChord.Diagram (Fin 1)}, D.degree = E.degree →
        π (.of K _ D) = π (.of K _ E) := modCycles_pull_eq x
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      induction a using ChordAlgebra.induction_smul_of with
      | zero => simp only [zero_mul, map_zero]
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
      | smul_of c D =>
        induction b using ChordAlgebra.induction_smul_of with
        | zero => simp only [mul_zero, map_zero]
        | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
        | smul_of c' E =>
          simp only [smul_mul_smul_comm, map_smul]
          congr 1
          rw [← map_mul (ChordAlgebra.of K ι), ChordAlgebra.glue_of K hp, ChordAlgebra.glue_of K hp,
            ChordAlgebra.glue_of K hp, Diagram.glueSign_mul, map_zsmul, map_zsmul, map_zsmul,
            smul_mul_smul_comm, ← map_mul, ← map_mul]
          congr 1
          exact hπ (by simp only [Diagram.degree_mul, Diagram.degree_glue hp]))

/-- The strand with a minimum and a maximum has the value `1` modulo diagrams with a cycle, on every
strand: it is the value of the associator at two equal arguments. -/
theorem map_modCycles_onComponent_zigzag
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (x : X) :
    PowerSeries.map (modCycles K X).toRingHom (QTangleDecomposition.onComponent x
      (QTangleDecomposition.zigzag.compositeValue (associatorOfSeries K φ)) :
        CompletedChordAlgebra K X) = 1 := by
  let p : Fin 3 → Fin 1 × ℕ := ![(0, 1), (0, 4), (0, 5)]
  let r : Fin 3 → Bool := ![true, false, true]
  have hp : Function.Injective p := by decide
  let g := glueHom (K := K) x hp r
  have h1 : PowerSeries.map (modCycles K X).toRingHom (QTangleDecomposition.onComponent x
      (QTangleDecomposition.zigzag.compositeValue (associatorOfSeries K φ)) :
        CompletedChordAlgebra K X) = PowerSeries.map g.toRingHom
          (associatorOfSeries K φ : CompletedChordAlgebra K (Fin 3)) := by
    ext d
    rw [FurtherTheory.compositeValue_zigzag, QTangleDecomposition.onComponent,
      CompletedChordAlgebra.coe_pull]
    exact congrArg (fun a => modCycles K X (ChordAlgebra.pull K _ a))
      (CompletedChordAlgebra.component_glue ..)
  have h2 : g (.of K _ (chord 0 1)) = g (.of K _ (chord 1 2)) := by
    have h : ∀ i j, i ≠ j → xor (r i) (r j) = true → g (.of K _ (chord i j)) =
        (-1 : ℤ) • modCycles K X (ChordAlgebra.pull K (fun y => if y = x then some 0 else none)
          (.of K _ ((chord i j).glue p r))) := fun i j hij hr => by
      rw [← glueSign_chord_of_xor hij hr, ← map_zsmul, ← map_zsmul, ← ChordAlgebra.glue_of K hp]
      rfl
    rw [h 0 1 (by decide) rfl, h 1 2 (by decide) rfl]
    exact congrArg _ (modCycles_pull_eq x (by
      rw [Diagram.degree_glue hp, Diagram.degree_glue hp, degree_chord, degree_chord]))
  rw [h1, associatorOfSeries, CompletedChordAlgebra.coe_evalChords, one_smul, one_smul,
    Associator.map_eval, h2]
  have h3 := hφ.eval_add_left (S := (cycleIdeal K X).ringCon.Quotient) (x := 0)
    (y := g (.of K _ (chord 1 2))) (w := g (.of K _ (chord 1 2))) (Commute.zero_left _)
    (Commute.refl _)
  rw [zero_add] at h3
  exact h3.trans (hφ.eval_right _)

/-- **Factors `ν` on the components do not change the value of a diagram modulo diagrams with a
cycle.** -/
theorem completedChordsToJacobi_withNu_sub_mem_cyclePart
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (D : QTangleDecomposition X) (n : X → ℕ)
    (d : ℕ) :
    (completedChordsToJacobi K (fun _ => false) (D.withNu (associatorOfSeries K φ) n)).1 d -
      (completedChordsToJacobi K (fun _ => false) (D.compositeValue (associatorOfSeries K φ))).1 d ∈
      cyclePart K (skeletonKinds fun _ : X => false) := by
  let ρ : CompletedChordAlgebra K X →+* PowerSeries (cycleIdeal K X).ringCon.Quotient :=
    (PowerSeries.map (modCycles K X).toRingHom).comp
      (GradedCompletion (ChordAlgebra.degreePart K X)).val.toRingHom
  have h0 := CompletedChordAlgebra.component_zero_evalChords K 1 hφ.groupLike.component_zero
  have h1 : ∀ x, ρ (QTangleDecomposition.onComponent x (nu (associatorOfSeries K φ))) = 1 :=
    fun x => by
    have h := congrArg (fun a => ρ (QTangleDecomposition.onComponent x a))
      (QTangleDecomposition.nu_mul_zigzag _ h0)
    simp only [QTangleDecomposition.onComponent, map_mul, map_one] at h
    have h' : ρ (QTangleDecomposition.onComponent x (QTangleDecomposition.zigzag.compositeValue
      (associatorOfSeries K φ))) = 1 := map_modCycles_onComponent_zigzag hφ x
    rw [← h]
    exact (mul_one _).symm.trans (congrArg _ h'.symm)
  have h2 : ρ (D.withNu (associatorOfSeries K φ) n) =
      ρ (D.compositeValue (associatorOfSeries K φ)) := by
    rw [QTangleDecomposition.withNu, map_mul, map_list_prod, List.map_map,
      List.prod_eq_one fun y hy => ?_, one_mul]
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact (congrArg ρ (map_pow _ _ _)).trans ((map_pow ρ _ _).trans
      ((congrArg (· ^ _) (h1 x)).trans (one_pow _)))
  exact modCycles_eq_iff.mp (congrArg (PowerSeries.coeff d) h2)

/-- The integral of a diagram of a string link is its composite value modulo diagrams with a
cycle. -/
theorem component_diagramIntegral_modEq {m : ℕ}
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (D : QTangleDecomposition (Fin m)) (d : ℕ) :
    GradedCompletion.component _ d (diagramIntegral (associatorOfSeries K φ) D) ≡
      (completedChordsToJacobi K (fun _ => false) (D.compositeValue (associatorOfSeries K φ))).1 d
      [SMOD cyclePart K fun _ : Fin m => SiteKind.interval] := by
  let Z := completedChordsToJacobi K (fun _ => false)
    (D.withNu (associatorOfSeries K φ) D.numMinima)
  have h : GradedCompletion.component _ d (diagramIntegral (associatorOfSeries K φ) D) = Z.1 d :=
    PowerSeries.coeff_mk (R := TangleSpace K fun _ : Fin m => SiteKind.interval) d Z.1
  rw [h]
  exact SModEq.sub_mem.mpr (completedChordsToJacobi_withNu_sub_mem_cyclePart hφ D D.numMinima d)

end FurtherNotions.BracketedIntegral
