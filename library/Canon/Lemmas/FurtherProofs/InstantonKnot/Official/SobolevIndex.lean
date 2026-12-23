/-
Framings of the operators of critical connections over weighted Sobolev spaces.
-/
import Canon.Lemmas.GaugeAnalysis.AdmissiblePerturbedLinear
import Canon.Lemmas.GaugeAnalysis.FramingIndex
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.InstantonFloer.Admissible.DeterminantOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.FlowLines

/-!
# Framings of critical connections over weighted Sobolev spaces

The operator that orients a critical connection has framings over the weighted Sobolev spaces.  They
have the index of its framings over the smooth weighted sections.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isFraming`: the framings.
* `FurtherProofs.InstantonKnot.Official.index_eq`,
  `FurtherProofs.InstantonKnot.Official.index_eq_of_isFraming`: their index.
* `FurtherProofs.InstantonKnot.Official.card_determinantOrientation`: the two orientations.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border IsLinearOn relSign)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- Between zero spaces a framing has as many unknowns as equations. -/
private theorem level_eq_of_subsingleton {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [Subsingleton U] [Subsingleton T] {D : U → T} {U0 : Set U}
    {T0 : Set T} {Q0 : Set (U → ℝ)} (h0 : 0 ∈ T0) {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) :
    b.m = b.n := by
  obtain ⟨-, -, -, hs, hu⟩ := hb
  have key (x : U × (Fin b.m → ℝ)) (hx : x.1 ∈ U0) :
      Border.extend D b.ψ b.Q b.M x = (0, b.M.mulVecLin x.2) := by
    have h : b.Q x.1 = 0 := by
      have h1 := hs 0 _ hx
      rwa [Subsingleton.elim ((0 : ℝ) • x.1) x.1, zero_smul] at h1
    exact Prod.ext (Subsingleton.elim _ _) (by simp [Border.extend, h])
  have hb : Function.Bijective b.M.mulVecLin := by
    refine ⟨fun p q h => ?_, fun y => ?_⟩
    · obtain ⟨x, ⟨hx, -⟩, -⟩ := hu 0 h0 0
      exact congrArg Prod.snd ((hu 0 h0 (b.M.mulVecLin p)).unique (y₁ := (x.1, p)) (y₂ := (x.1, q))
        ⟨hx, key (x.1, p) hx⟩ ⟨hx, (key (x.1, q) hx).trans (by rw [h])⟩)
    · obtain ⟨x, ⟨hx, h⟩, -⟩ := hu 0 h0 y
      exact ⟨x.2, congrArg Prod.snd ((key x hx).symm.trans h)⟩
  simpa using (LinearEquiv.ofBijective _ hb).finrank_eq

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {w : Set M} {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}
  {P : BifoldBundle A}
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))} {α : FrameOneForm A}
  (hα : α ∈ criticalForms g π L)

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The operator that orients a critical connection belongs to a sliding family. -/
private theorem exists_isSlidingFamily : ∃ K D, IsSlidingFamily (I := I) g ho hA hα.1 K D ∧
    D 0 ⊥ = endOperator ξ π L α := by
  obtain ⟨K, hK⟩ := exists_isSlidingFamily_of_isFlowLine (I := I) ho hA ξ hα.1 hα.1
    ((isFlowLine_const_iff hα.1 hα.1).2 ⟨hα, rfl, rfl⟩)
  refine ⟨K, _, hK, ?_⟩
  have h (t : ℝ) : withLimits α α (fun _ => α) (t + ⊥) = α :=
    congrArg (withLimits α α fun _ => α) (EReal.add_bot _)
  have h' (t : ℝ) : switchTime (t + 0) = Real.smoothTransition (-t) :=
    congrArg switchTime (add_zero _)
  simp only [switchedOperator, h, h', endOperator]

section Empty

variable (A) [IsEmpty M]

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private theorem isEmpty_index : IsEmpty A.Index :=
  ⟨fun i => isEmptyElim (A.chart i 0)⟩

private theorem subsingleton_paths : Subsingleton (FramePairPath A) :=
  have := isEmpty_index A
  inferInstanceAs (Subsingleton (ℝ → (A.Index → _) × (A.Index → _)))

private theorem subsingleton_classes : Subsingleton (SectionClass A) :=
  have := subsingleton_paths A
  (Submodule.Quotient.mk_surjective (nullPaths A)).subsingleton

variable {A} in
private theorem sobolevSpace_eq_top (P : BifoldBundle A) (ε : ℝ) (k : ℕ) :
    sobolevSpace P ε k = ((⊤ : Submodule ℝ (SectionClass A)) : Set _) :=
  have := isEmpty_index A
  have := subsingleton_classes A
  eq_univ_of_forall fun _ => ⟨0, fun _ => 0, Subsingleton.elim _ _,
    fun _ => zero_mem_testSections P, tendsToIn_iff.2 ⟨isEmptyElim, isEmptyElim⟩⟩

end Empty

include ho hA hα

/-- **The operator of a critical connection is linear** on the weighted Sobolev spaces. -/
theorem eventually_isLinearOn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn
    (InstantonFloer.Admissible.extend P ε (endOperator ξ π L α)) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have := subsingleton_classes A
    exact .of_forall fun ε => ⟨⟨⊤, (sobolevSpace_eq_top P ε 1).symm,
      fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩, ⊤,
        (sobolevSpace_eq_top P ε 0).symm⟩
  obtain ⟨K, D, hK, h0⟩ := exists_isSlidingFamily ho hA ξ hα
  exact hK.eventually_realises.mono fun ε h => h0 ▸
    FloerAnalysis.Orientation.Realisation.isLinearOn _ (h 0 ⊥).2

/-- The operator of a critical connection preserves smooth sections with compact support. -/
theorem endOperator_mem_testSections [Nonempty M] {u : FramePairPath A} (hu : u ∈ testSections P) :
    endOperator ξ π L α u ∈ testSections P := by
  obtain ⟨K, D, hK, h0⟩ := exists_isSlidingFamily ho hA ξ hα
  exact h0 ▸ hK.mem_testSections 0 ⊥ hu

/-- **A critical connection has framings** over the weighted Sobolev spaces. -/
theorem exists_isFraming : ∃ b, IsFraming P (endOperator ξ π L α) b := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have := subsingleton_classes A
    refine ⟨⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, ⟨fun j => j.elim0, fun i => i.elim0⟩,
      .of_forall fun ε => ?_⟩
    rw [sobolevSpace_eq_top, sobolevSpace_eq_top]
    exact ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun _ _ _ =>
        ⟨0, ⟨trivial, Prod.ext (Subsingleton.elim _ _) (funext fun i => i.elim0)⟩,
          fun _ _ => Prod.ext (Subsingleton.elim _ _) (funext fun i => i.elim0)⟩⟩
  obtain ⟨K, D, hK, h0⟩ := exists_isSlidingFamily ho hA ξ hα
  exact h0 ▸ hK.exists_isFraming 0 ⊥

/-- **The framings of a critical connection** are framings over smooth sections. -/
theorem isFraming_iff [Nonempty M] {b : Border (FramePairPath A) (FramePairPath A)} :
    IsFraming P (endOperator ξ π L α) b ↔ IsTestBorder P b ∧ b.IsFraming (endOperator ξ π L α)
      (weightedSections P) (weightedSections P) (testForms A) := by
  obtain ⟨K, D, hK, h0⟩ := exists_isSlidingFamily ho hA ξ hα
  exact h0 ▸ hK.isFraming_iff 0 ⊥

/-- **The index of a framing** over the weighted Sobolev spaces. -/
theorem index_eq {b b' : Border (FramePairPath A) (FramePairPath A)}
    (hb : IsFraming P (endOperator ξ π L α) b) (hb' : IsFraming P (endOperator ξ π L α) b') :
    (b.n : ℤ) - b.m = b'.n - b'.m := by
  obtain ⟨ε, h, h1, h2⟩ := (eventually_isLinearOn ho hA ξ hα).and (hb.2.and hb'.2) |>.exists
  exact index_eq_index h h1 h2

/-- **The index of a framing** over the weighted Sobolev spaces is that over smooth sections. -/
theorem index_eq_of_isFraming {b b' : Border (FramePairPath A) (FramePairPath A)}
    (hb : IsFraming P (endOperator ξ π L α) b) (hb' : b'.IsFraming (endOperator ξ π L α)
      (weightedSections P) (weightedSections P) (evalForms A)) : (b.n : ℤ) - b.m = b'.n - b'.m := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have := subsingleton_paths A
    have := subsingleton_classes A
    obtain ⟨ε, h⟩ := hb.2.exists
    rw [level_eq_of_subsingleton zero_mem_weightedSections hb', show b.m = b.n from
      level_eq_of_subsingleton (b := classBorder b) (sobolevSpace_eq_top P ε 0 ▸ trivial) h,
      sub_self, sub_self]
  have h := ((isFraming_iff ho hA ξ hα).1 hb).2
  exact index_eq_index (Q0 := univ) (isLinearOn_endOperator_of_isConnection π L ho ξ hα.1)
    ⟨h.1, fun _ => mem_univ _, h.2.2⟩ ⟨hb'.1, fun _ => mem_univ _, hb'.2.2⟩

/-- **A critical connection has two orientations.** -/
theorem card_determinantOrientation :
    Nat.card (DetOrientation P (endOperator ξ π L α)) = 2 := by
  have hl := eventually_isLinearOn ho hA ξ hα
  obtain ⟨b, hb⟩ := exists_isFraming ho hA ξ hα
  refine InstantonFloer.Admissible.card_determinantOrientation hl hb fun c hc => ?_
  obtain ⟨s, hs⟩ : ∃ s, HasRelSign P (endOperator ξ π L α) c b s := by
    rcases isEmpty_or_nonempty M with hM | hM
    · have := subsingleton_classes A
      refine ⟨relSign id ((⊤ : Submodule ℝ (SectionClass A)) : Set _)
        ((⊤ : Submodule ℝ (SectionClass A)) : Set _) (classForms A) (classBorder c) (classBorder b),
          .of_forall fun ε => ?_⟩
      rw [sobolevSpace_eq_top, sobolevSpace_eq_top,
        Subsingleton.elim (InstantonFloer.Admissible.extend P ε _) id]
    · obtain ⟨K, D, hK, h0⟩ := exists_isSlidingFamily ho hA ξ hα
      rw [← h0] at hb hc ⊢
      exact ⟨_, (hK.hasRelSign_iff hc hb).2 rfl⟩
  obtain ⟨ε, h1, h2⟩ := ((hs.mul hl hc hb hc (hs.symm hl)).and (hc.hasRelSign_self hl)).exists
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one s (h1.symm.trans h2)) with rfl | rfl
  exacts [.inl hs, .inr hs]

end FurtherProofs.InstantonKnot.Official
