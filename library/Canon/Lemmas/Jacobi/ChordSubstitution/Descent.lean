import Canon.Jacobi.TwoLegged
import Canon.Lemmas.Jacobi.ChordSubstitution.DescentSection
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The descent of an endomorphism to series modulo the one-term relation

A filtered endomorphism of the series of closed Jacobi diagrams that is the identity on the
associated graded space gives, between the section by deframing and the projection, an
automorphism of the series modulo the one-term relation with the same property. It has the values
of the endomorphism on the series killed by the removal of a chord, among them the Kontsevich
integrals of framing zero. The terms of degree at least two of a symmetrized two-legged series
are killed by the removal, so they vanish if their images modulo the one-term relation do.

## Main definitions and results

* `Jacobi.oneTermDescent`: the induced endomorphism.
* `Jacobi.oneTermDescent_bijective`, `Jacobi.oneTermDescent_graded`: its properties.
* `Jacobi.oneTermDescent_kontsevich`: its values on the Kontsevich integrals.
* `Jacobi.component_eq_zero_of_oneTermPart_completedSymmetrization`: a two-legged series with
  symmetrization zero modulo the one-term relation in a degree at least two has no term there.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- The images of all parts of a series modulo the one-term relation. -/
def oneTermParts :
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      ((n : ℕ) → ClosedSpace.FIQuotient k n) :=
  LinearMap.pi (oneTermPart k)

/-- The series with deframed parts in given classes modulo the one-term relation. -/
def oneTermLiftSeries :
    ((n : ℕ) → ClosedSpace.FIQuotient k n) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) :=
  (GradedCompletion.equivPi _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun n => oneTermLift k n ∘ₗ LinearMap.proj n

/-- The terms of the lifted series are the deframed lifts. -/
theorem component_oneTermLiftSeries (x : (n : ℕ) → ClosedSpace.FIQuotient k n) (d : ℕ) :
    GradedCompletion.component _ d (oneTermLiftSeries k x) = (oneTermLift k d (x d) :) :=
  GradedCompletion.component_mk (fun n => oneTermLift k n (x n)) d

/-- The lift of series splits the projection. -/
theorem oneTermParts_oneTermLiftSeries (x : (n : ℕ) → ClosedSpace.FIQuotient k n) :
    oneTermParts k (oneTermLiftSeries k x) = x :=
  funext fun n => (congrArg (ClosedSpace.FIQuotient.mk k n)
    (Subtype.ext (component_oneTermLiftSeries k x n))).trans (mk_oneTermLift k (x n))

/-- The lift of series fixes the series killed by the removal of a chord. -/
theorem oneTermLiftSeries_oneTermParts
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hx : ∀ d, TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (GradedCompletion.component _ d x) = 0) :
    oneTermLiftSeries k (oneTermParts k x) = x :=
  GradedCompletion.ext fun d => (component_oneTermLiftSeries k _ d).trans
    (congrArg Subtype.val (oneTermLift_mk_of_removeChord_eq_zero k
      ⟨GradedCompletion.component _ d x, GradedCompletion.component_mem d x⟩ (hx d)))

/-- The endomorphism of the series modulo the one-term relation given by an endomorphism of the
series and the section by deframing. -/
def oneTermDescent
    (Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) :
    ((n : ℕ) → ClosedSpace.FIQuotient k n) →ₗ[k] ((n : ℕ) → ClosedSpace.FIQuotient k n) :=
  oneTermParts k ∘ₗ Φ ∘ₗ oneTermLiftSeries k

/-- The descent of the identity is the identity. -/
theorem oneTermDescent_id : oneTermDescent k LinearMap.id = LinearMap.id :=
  LinearMap.ext (oneTermParts_oneTermLiftSeries k)

variable {k}
  {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}

/-- The descent has the values of the endomorphism on the series killed by the removal of a
chord. -/
theorem oneTermDescent_oneTermParts
    {x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hx : ∀ d, TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (GradedCompletion.component _ d x) = 0) :
    oneTermDescent k Φ (oneTermParts k x) = oneTermParts k (Φ x) :=
  congrArg (fun y => oneTermParts k (Φ y)) (oneTermLiftSeries_oneTermParts k hx)

/-- The descent keeps the filtration and is the identity on the associated graded space. -/
theorem oneTermDescent_graded
    (hΦ : ∀ N x, x ∈ GradedCompletion.degreeGE _ N → Φ x ∈ GradedCompletion.degreeGE _ N ∧
      GradedCompletion.component _ N (Φ x) = GradedCompletion.component _ N x)
    (N : ℕ) (x : (n : ℕ) → ClosedSpace.FIQuotient k n) (hx : ∀ d < N, x d = 0) :
    (∀ d < N, oneTermDescent k Φ x d = 0) ∧ oneTermDescent k Φ x N = x N := by
  have hmem : oneTermLiftSeries k x ∈ GradedCompletion.degreeGE _ N :=
    GradedCompletion.mem_degreeGE.mpr fun d hd => by
      rw [component_oneTermLiftSeries, hx d hd, map_zero]
      rfl
  obtain ⟨hge, hN⟩ := hΦ N _ hmem
  refine ⟨fun d hd => ?_, ?_⟩
  · refine (congrArg (ClosedSpace.FIQuotient.mk k d) (Subtype.ext ?_)).trans (map_zero _)
    exact GradedCompletion.mem_degreeGE.mp hge d hd
  · refine (congrArg (ClosedSpace.FIQuotient.mk k N) (Subtype.ext ?_)).trans
      (mk_oneTermLift k (x N))
    exact hN.trans (component_oneTermLiftSeries k x N)

/-- A filtered endomorphism of a product of modules that is the identity on the associated graded
space is bijective. -/
theorem bijective_of_graded_eq_self {R : Type*} [Ring R] {M : ℕ → Type*}
    [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (f : ((n : ℕ) → M n) →ₗ[R] ((n : ℕ) → M n))
    (hf : ∀ N x, (∀ d < N, x d = 0) → f x N = x N) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun x hx => funext fun N => ?_, fun y => ?_⟩
  · induction N using Nat.strong_induction_on with
    | _ N ih => rw [← hf N x ih, hx]
  let trunc : ∀ N, (∀ d < N, M d) → (n : ℕ) → M n :=
    fun N g n => if h : n < N then g n h else 0
  let g : ∀ N, M N := fun N => Nat.strongRec (fun N r => y N - f (trunc N r) N) N
  have hg : ∀ N, g N = y N - f (trunc N fun d _ => g d) N := fun N =>
    Nat.strongRec.eq_def (fun N r => y N - f (trunc N r) N) N
  refine ⟨g, funext fun N => ?_⟩
  have hrest := hf N (g - trunc N fun d _ => g d) fun d hd => by
    simp [trunc, hd]
  have hsplit : f g = f (trunc N fun d _ => g d) + f (g - trunc N fun d _ => g d) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, Pi.add_apply, hrest, Pi.sub_apply, show trunc N (fun d _ => g d) N = 0 from
    dif_neg (lt_irrefl N), sub_zero, hg N, add_sub_cancel]

/-- **The descent is bijective.** -/
theorem oneTermDescent_bijective
    (hΦ : ∀ N x, x ∈ GradedCompletion.degreeGE _ N → Φ x ∈ GradedCompletion.degreeGE _ N ∧
      GradedCompletion.component _ N (Φ x) = GradedCompletion.component _ N x) :
    Function.Bijective (oneTermDescent k Φ) :=
  bijective_of_graded_eq_self _ fun N x hx => (oneTermDescent_graded hΦ N x hx).2

/-- **The descent has the values of the endomorphism on the Kontsevich integrals of knots of
framing zero.** -/
theorem oneTermDescent_kontsevich
    (Φ : GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)) →ₗ[ℂ]
      GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    oneTermDescent ℂ Φ (fun n => oneTermPart ℂ n
        (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K 0))) =
      fun n => oneTermPart ℂ n
        (Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K 0))) := by
  refine oneTermDescent_oneTermParts fun d => ?_
  have h : GradedCompletion.component (degreePart ℂ (fun _ : Unit => SiteKind.circle)) d
      (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K 0)) =
      ofChordSpace ℂ (ChordDiagram.unframedSection ℂ 1 (Kontsevich.finalIntegral K d)) := by
    rw [Kontsevich.finalFramedIntegral_zero hK]
    exact PowerSeries.coeff_mk (R := ClosedSpace ℂ) d fun e => ofChordSpace ℂ
      (Kontsevich.framedIntegral.toFramed (Kontsevich.finalIntegral K) e :
        ChordDiagram.Space ℂ 1)
  rw [h, removeChord_ofChordSpace_unframedSection]

/-! ### Two-legged series -/

variable (k)

/-- The removal of a chord kills a connected diagram with a trivalent vertex. -/
theorem removeChord_of_connected {D : TangleDiagram Unit} (hc : D.graph.Connected) (v : D.V) :
    TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (TangleSpace.of k (fun _ : Unit => SiteKind.circle) D) = 0 := by
  classical
  rw [removeChord_of, splitSum]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hn
  · rw [LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_of, if_neg, zero_smul]
    rintro ⟨hV, hL⟩
    by_cases h0 : c (Sum.inl v) = 0
    · exact (Fintype.card_eq_zero_iff.mp hV).false ⟨v, h0⟩
    · have : IsEmpty (D.part c hn 0).L :=
        ⟨fun l => h0 ((hn.eq_of_linked (hc.2 (Sum.inl v) (Sum.inr l.1))).trans l.2)⟩
      have h2 := congrFun hL ()
      rw [numLegs_eq_zero_of_card _ Fintype.card_eq_zero] at h2
      simp [chordFeet] at h2
  · rfl

/-- The removal of a chord kills the symmetrization of the terms of degree at least two of a
two-legged series. -/
theorem removeChord_component_completedSymmetrization
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) {i : ℕ} (hi : 2 ≤ i) :
    TangleSpace.removeChord circle_ne_circledAsterisk () ()
      (GradedCompletion.component (degreePart k (fun _ : Unit => SiteKind.circle)) i
        (completedSymmetrization k β)) = 0 := by
  rw [completedSymmetrization, GradedCompletion.component_mapL]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (hβ i)
  · rintro _ ⟨D, hc, hL, hd, rfl⟩
    have hn : D.numLegs () ≤ 2 := le_of_eq <| by
      rw [← hL, ← sum_numLegs_eq_card D, Finset.univ_unique, Finset.sum_singleton]
    have hV : 0 < Fintype.card D.V := by
      have h : (Fintype.card D.V + Fintype.card D.L) / 2 = i := hd
      omega
    rw [symmetrizationAt_of_of_numLegs_le_two k ⟨Or.inl rfl, rfl⟩ _ D hn]
    exact removeChord_of_connected k hc (Fintype.card_pos_iff.mp hV).some
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb, add_zero]
  · intro r a _ ha
    simp only [map_smul, ha, smul_zero]

/-- A series of open diagrams whose symmetrization has no term of a degree has none itself. -/
theorem component_eq_zero_of_completedSymmetrization
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} {i : ℕ}
    (h : GradedCompletion.component (degreePart k (fun _ : Unit => SiteKind.circle)) i
      (completedSymmetrization k β) = 0) :
    GradedCompletion.component (degreePart k (fun _ : Unit => SiteKind.asterisk)) i β = 0 := by
  have hb : completedSymmetrization k (GradedCompletion.ofHomogeneous _ i
      ⟨_, GradedCompletion.component_mem i β⟩) = completedSymmetrization k 0 := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_zero, map_zero, completedSymmetrization, GradedCompletion.component_mapL,
      GradedCompletion.component_ofHomogeneous]
    split_ifs with hd
    · subst hd
      rw [completedSymmetrization, GradedCompletion.component_mapL] at h
      exact h
    · exact map_zero _
  have h0 := congrArg
    (GradedCompletion.component (degreePart k (fun _ : Unit => SiteKind.asterisk)) i)
    ((completedSymmetrization_bijective k).1 hb)
  rwa [GradedCompletion.component_ofHomogeneous_self, map_zero] at h0

/-- **A two-legged series whose symmetrization vanishes modulo the one-term relation in a degree
at least two has no term in that degree.** -/
theorem component_eq_zero_of_oneTermPart_completedSymmetrization
    {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hβ : IsTwoLegged k β) {i : ℕ} (hi : 2 ≤ i)
    (h : oneTermPart k i (completedSymmetrization k β) = 0) :
    GradedCompletion.component (degreePart k (fun _ : Unit => SiteKind.asterisk)) i β = 0 := by
  set a : degreePart k (fun _ : Unit => SiteKind.circle) i :=
    ⟨GradedCompletion.component _ i (completedSymmetrization k β),
      GradedCompletion.component_mem i _⟩
  have hfix := oneTermLift_mk_of_removeChord_eq_zero k a
    (removeChord_component_completedSymmetrization k hβ hi)
  have hz : ClosedSpace.FIQuotient.mk k i a = 0 := h
  rw [hz, map_zero] at hfix
  exact component_eq_zero_of_completedSymmetrization k (congrArg Subtype.val hfix).symm

end Jacobi

end
