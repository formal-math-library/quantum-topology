import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Published2.JacobiDiagram.CircleChord
import Canon.Published2.JacobiDiagram.ConnSumSeries
import Canon.Published2.LinkIntegral.Series

/-!
# The series of configuration space integrals in low degree

The part of degree zero of the series of a link is the empty diagram.  An exponential of chords on
one circle changes the part of degree one by a multiple of the diagram with one chord.  This diagram
is the part of degree one of the anomaly of Bott and Taubes.
-/

open MeasureTheory Jacobi Jacobi.Diagram Published2.JacobiDiagram

namespace Published2.LinkIntegral

/-- Two tangent vectors exchanged in a two-form change its sign. -/
theorem apply_pair_swap {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) : ω ![v, u] = -ω ![u, v] := by
  refine (congrArg ω ?_).trans (ω.toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide))
  ext i
  fin_cases i <;> rfl

/-- Value: for a graph with one edge the product is the propagator at the two ends of the edge, on
the two tangent vectors. -/
theorem edgeProduct_singleChord
    (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (p : Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3))
    (w : HalfEdge (Fin 0) (Fin 2) → Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3)) :
    edgeProduct η singleChord {Sum.inr 0} p w =
      η (p (Sum.inr 0), p (Sum.inr 1))
        ![(w (Sum.inr 0) (Sum.inr 0), w (Sum.inr 0) (Sum.inr 1)),
          (w (Sum.inr 1) (Sum.inr 0), w (Sum.inr 1) (Sum.inr 1))] := by
  have hu : (Finset.univ : Finset (Equiv.Perm (HalfEdge (Fin 0) (Fin 2)))) =
      {1, Equiv.swap (Sum.inr 0) (Sum.inr 1)} := by decide
  have hne : (1 : Equiv.Perm (HalfEdge (Fin 0) (Fin 2))) ≠ Equiv.swap (Sum.inr 0) (Sum.inr 1) := by
    decide
  rw [edgeProduct, hu, Finset.sum_pair hne]
  simp only [Finset.card_singleton, pow_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
    one_mul, Finset.prod_singleton, Equiv.Perm.one_apply, singleChord, Equiv.swap_apply_left,
    Equiv.swap_apply_right, vertexOf, Equiv.Perm.sign_swap (show
      (Sum.inr 0 : HalfEdge (Fin 0) (Fin 2)) ≠ Sum.inr 1 by decide), Units.val_neg, Int.cast_neg]
  rw [apply_pair_swap]
  ring

variable {S : Type}

/-- Value: the integral of the empty diagram is one. -/
theorem integral_empty (η : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (D : TangleDiagram S) [IsEmpty D.V] [IsEmpty D.L] (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral η D ∅ γ = 1 := by
  have h1 : IsProbabilityMeasure (volume : Measure (D.L → ℝ)) := ⟨by simp [volume_pi]⟩
  have h2 : IsProbabilityMeasure (volume : Measure (D.V → EuclideanSpace ℝ (Fin 3))) :=
    ⟨by simp [volume_pi]⟩
  have hdom : configurationSpace D γ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨isEmptyElim, fun s => ⟨[], ?_, List.Pairwise.nil⟩,
      fun a => ?_⟩
    · rw [show D.legs s = [] from List.eq_nil_iff_forall_not_mem.2 fun l _ => isEmptyElim l]
    · rcases a with v | l
      · exact isEmptyElim v
      · exact isEmptyElim l
  have hform : ∀ x, configurationForm η D ∅ γ x = 1 := fun x => by
    simp [configurationForm, edgeProduct, HalfEdge]
  show ∫ x in configurationSpace D γ, _ = _
  rw [hdom, Measure.restrict_univ]
  simp only [hform]
  simp [Measure.volume_eq_prod]

/-- Value: the part of degree zero is the empty diagram. -/
theorem term_zero {S : Type} [Fintype S] [LinearOrder S] (k : Type*) [CommRing k]
    [Algebra ℝ k] (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    term k γ 0 = TangleSpace.of k _ (TangleDiagram.empty S) := by
  have hL : IsEmpty (Σ i : S, Fin ((0 : S → ℕ) i)) := ⟨fun l => l.2.elim0⟩
  have hH : IsEmpty (HalfEdge (Fin 0) (Σ i : S, Fin ((0 : S → ℕ) i))) :=
    ⟨fun h => h.elim (fun a => a.1.elim0) hL.false⟩
  rw [term, mul_zero, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
    Finset.piAntidiag_zero, Finset.sum_singleton]
  let G₀ : Diagram (Fin 0) (Σ i : S, Fin ((0 : S → ℕ) i)) :=
    ⟨Equiv.refl _, fun h => hH.elim h, fun h => hH.elim h⟩
  have h₀ : G₀.IsLoopFree ∧ G₀.IsLegLinked := ⟨fun h => hH.elim h, fun v => v.elim0⟩
  have hG : ∀ G : Diagram (Fin 0) (Σ i : S, Fin ((0 : S → ℕ) i)), G = G₀ := fun G => by
    ext x
    exact hH.elim x
  refine (finsum_eq_single _ ⟨G₀, h₀⟩ fun G hne => absurd (Subtype.ext (hG G.1)) hne).trans ?_
  have hiso : TangleDiagram.Iso (fun _ => SiteKind.circle) (diagramOn 0 G₀ h₀.2)
      (TangleDiagram.empty S) := by
    refine ⟨Equiv.equivOfIsEmpty (Fin 0) Empty, Equiv.equivOfIsEmpty (Σ i : S, Fin _) Empty, ?_,
      fun _ => List.IsRotated.refl _⟩
    ext x
    rcases x with ⟨v, -⟩ | l
    · exact Empty.elim v
    · exact Empty.elim l
  have h1 : integral gaussForm (diagramOn 0 G₀ h₀.2) ∅ γ = 1 := by
    have : IsEmpty (diagramOn 0 G₀ h₀.2).V := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (diagramOn 0 G₀ h₀.2).L := hL
    exact integral_empty gaussForm _ γ
  rw [TangleSpace.of_iso hiso]
  refine (congrArg (· • _) ?_).trans (one_smul _ _)
  rw [← map_one (algebraMap ℝ k)]
  refine congrArg _ ((congrArg₂ (· / ·) ((congrArg (integral gaussForm _ · γ)
    (Finset.eq_empty_of_forall_notMem fun h _ => hH.elim h)).trans h1) ?_).trans (div_one 1))
  simp [numberings]

/-- On one circle an exponential changes the part of degree one of a series with constant term one
by the part of degree one of the exponent. -/
theorem connSumAll_exp_term_one {k : Type*} [Field k] [CharZero k]
    (a : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (x : GradedCompletion.space (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (hx : x.1 0 = TangleSpace.of k _ (TangleDiagram.empty Unit)) :
    (connSumAll k (fun _ => Or.inr rfl) (fun _ => GradedCompletion.exp a) x).1 1 =
      x.1 1 + GradedCompletion.component _ 1 a := by
  have h : (fun _ : Unit => GradedCompletion.exp a) = Pi.mulSingle () (GradedCompletion.exp a) := by
    funext i
    rw [Pi.mulSingle_eq_same]
  have h1 : connSumAll k (fun _ => Or.inr rfl) (Pi.mulSingle () (GradedCompletion.exp a)) =
      connSumSeries k () (Or.inr rfl) (GradedCompletion.exp a) :=
    MonoidHom.noncommPiCoprod_mulSingle (fun s : Unit => (connSumSeries k
      (κ := fun _ => SiteKind.circle) s (Or.inr rfl)).toMonoidHom) () _
  rw [h, h1, connSumSeries_apply, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton,
    GradedCompletion.component_zero_exp]
  refine congrArg₂ (· + ·) (one_mul (x.1 1 : ClosedSpace k)) ?_
  refine (congrArg₂ (fun b y => TangleSpace.connSum k _ () (Or.inr rfl) b y)
    (GradedCompletion.component_one_exp a) hx).trans ?_
  exact mul_one (GradedCompletion.component _ 1 a : ClosedSpace k)

/-- The class of the graph with one edge between two legs on the circle is the diagram with one
chord. -/
theorem closedClass_singleChord (k : Type*) [Field k] [CharZero k] :
    singleChord.closedClass k = circleChord k := by
  rw [Diagram.closedClass, dif_pos (show singleChord.IsLegLinked from fun v => v.elim0),
    circleChord]
  refine (TangleSpace.of_iso ⟨(Equiv.equivOfIsEmpty (Fin 0) Empty : Fin 0 ≃ Empty),
    Equiv.refl (Fin 2), ?_, fun s => SiteKind.SameLegs.of_eq _ ?_⟩).symm
  · ext z
    rcases z with ⟨v, -⟩ | l
    · exact v.elim
    · change Fin 2 at l
      fin_cases l <;> rfl
  · rfl

/-- The part of degree one of the anomaly is the diagram with one chord. -/
theorem component_one_bottTaubesAnomaly (k : Type*) [Field k] [CharZero k] [Algebra ℝ k] :
    GradedCompletion.component (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) 1
      (bottTaubesAnomaly k) = circleChord k :=
  (PowerSeries.coeff_mk _ _).trans
    ((bottTaubesAnomalyTerm_one k).trans (closedClass_singleChord k))

end Published2.LinkIntegral
