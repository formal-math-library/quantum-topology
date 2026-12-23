/-
Movies to many orientations of one link diagram bound its Khovanov homology from below.
-/
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Khovanov.FilteredRankBound
import Canon.Lemmas.Lee.CircleInvariant
import Canon.Lemmas.Lee.LinkingHeights
import Canon.Lemmas.Lee.PlaneMovieInvariance

/-!
# Movies to several orientations of one diagram

Let a set `A` of choices of reversed components of a link diagram be given, all with as many
negative crossings as the diagram, and for each of them a connected movie of Euler
characteristic `E` from a crossingless circle.  The canonical classes of these orientations are
independent, of homological degree `0`, and of quantum degree at least `E - 1`.  So the rational
Khovanov groups `H^{0,j}` with `E - 1 ≤ j` have at least as many dimensions as `A` has elements.

## Main results

* `KhovanovB.card_le_sum_finrank_homology_of_reversals`: the count without movies.
* `KhovanovB.card_le_sum_finrank_homology_of_planeMovies`: with movies.
-/

namespace KhovanovB

open Diagram Diagram.PD Module

variable {k : ℕ} {Q : PD} {o : Q.Orientation}

/-- The smoothing that goes with directions negated on some components differs from the oriented
one exactly at the crossings of a negated and a kept component. -/
theorem orientedState_eq_bne_of_out_eq {o' : Q.Orientation} {comp : Q.Dart → Fin k}
    {ε : Fin k → Bool} (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) (c : Q.Crossing) :
    Q.orientedState o' c = (Q.orientedState o c != (ε (comp (c, 0)) != ε (comp (c, 1)))) := by
  rw [Q.orientedState_apply o', Q.orientedState_apply o, ho, ho]
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases ε (comp (c, 0)) <;>
    cases ε (comp (c, 1)) <;> cases Q.oddOver c <;> rfl

/-- Two orientations with as many negative crossings give one filtration of Lee homology. -/
theorem leeFiltration_congr {o' : Q.Orientation}
    (h : (Finset.univ.filter fun c => Q.sign o' c = -1).card =
      (Finset.univ.filter fun c => Q.sign o c = -1).card) (n : ℤ) :
    leeFiltration Q o' n = leeFiltration Q o n := by
  have key : ∀ o'' : Q.Orientation, (Finset.univ.filter fun c => Q.sign o'' c = 1).card =
      Fintype.card Q.Crossing - (Finset.univ.filter fun c => Q.sign o'' c = -1).card :=
    fun o'' => by
    have hd : (Finset.univ.filter fun c => Q.sign o'' c = 1) =
        (Finset.univ.filter fun c => Q.sign o'' c = -1)ᶜ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rw [sign_eq_ite_orientedState]
      split <;> decide
    rw [hd, Finset.card_compl]
  have hpos := (key o').trans (by rw [h, ← key o])
  unfold leeFiltration qFiltration
  rw [h, hpos]

/-- The canonical classes of all choices of reversed components are independent; those that
keep the number of negative crossings have homological degree `0`. -/
theorem exists_independent_leeCanonical {D : PlaneDiagram k} {comp : Q.Dart → Fin k}
    {par : Q.Dart → ℝ} (hm : Q.IsMarking o D comp par) :
    ∃ x : (Fin k → Bool) → {y : EnhancedState Q // y.IsAlternating},
      LinearIndependent ℚ (fun ε => leeCanonical Q.isPlanar (x ε)) ∧
      ∀ ε (o' : Q.Orientation), (∀ d, o'.out d = (o.out d != ε (comp d))) →
        (x ε).1.state = Q.orientedState o' ∧
        ((Finset.univ.filter fun c => Q.sign o' c = -1).card =
            (Finset.univ.filter fun c => Q.sign o c = -1).card →
          leeCanonical Q.isPlanar (x ε) ∈ leeHomologyDegree Q o 0) := by
  classical
  have hP : Q.IsPlanar := Q.isPlanar
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨x₀, hx₀⟩ := exists_isAlternating_orientedState hP o
  choose x hx using fun ε : Fin k → Bool => exists_altDiff_eq Q.isNumbering_edgeComponent x₀
    (fun C => bif ε (e C) then (1 : ZMod 2) else 0)
  have hinj : Function.Injective x := by
    intro ε ε' hεε
    funext i
    have h1 := congrFun ((hx ε).symm.trans ((congrArg _ hεε).trans (hx ε'))) (e.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    revert h1
    cases ε i <;> cases ε' i <;> decide
  refine ⟨x, ?_, fun ε o' ho' => ?_⟩
  · refine LinearIndependent.of_comp (leeCoordEquiv hP).toLinearMap ?_
    have h : (leeCoordEquiv hP).toLinearMap ∘ (fun ε => leeCanonical hP (x ε)) =
        (fun y => (Pi.basisFun ℚ {y : EnhancedState Q // y.IsAlternating}) y) ∘ x := by
      funext ε
      simp only [Function.comp_apply, LinearEquiv.coe_coe, leeCoordEquiv_leeCanonical,
        Pi.basisFun_apply]
    rw [h]
    exact (Pi.basisFun ℚ _).linearIndependent.comp _ hinj
  have hst : (x ε).1.state = Q.orientedState o' := by
    funext c
    rw [EnhancedState.IsAlternating.state_eq_bne_altDiff x₀ (x ε) c, hx₀,
      orientedState_eq_bne_of_out_eq ho' c, hx ε]
    simp only [he]
    cases ε (comp (c, 0)) <;> cases ε (comp (c, 1)) <;> rfl
  refine ⟨hst, fun hn => (mem_leeHomologyDegree_iff o 0 _).2 ⟨⟨leeCanonicalCycle (x ε).1,
      leeDifferential_leeCanonicalCycle hP (x ε).2⟩,
    fun y hy => ?_, (leeCanonical_eq_mk hP (x ε)).symm⟩⟩
  rw [leeCanonicalCycle_height _ y hy, sub_eq_zero, ← hn]
  unfold EnhancedState.height
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [congrFun hst c, sign_eq_ite_orientedState o' c]
  cases Q.orientedState o' c <;> simp

/-- The rational Khovanov groups of homological degree `0` of a marked code have at least as many
dimensions as there are choices of reversed components keeping the number of negative
crossings. -/
theorem card_le_sum_finrank_homology_of_reversals {D : PlaneDiagram k} {comp : Q.Dart → Fin k}
    {par : Q.Dart → ℝ} (hm : Q.IsMarking o D comp par) (A : Finset (Fin k → Bool)) {a M : ℤ}
    (hneg : ∀ ε ∈ A, ∀ o' : Q.Orientation, (∀ d, o'.out d = (o.out d != ε (comp d))) →
      (Finset.univ.filter fun c => Q.sign o' c = -1).card =
        (Finset.univ.filter fun c => Q.sign o c = -1).card)
    (hM : ∀ x : EnhancedState Q, a ≤ x.qDegree
        + ((Finset.univ.filter fun c => Q.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => Q.sign o c = -1).card : ℤ) ∧
      x.qDegree + ((Finset.univ.filter fun c => Q.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => Q.sign o c = -1).card : ℤ) ≤ M) :
    A.card ≤ ∑ j ∈ Finset.Icc a M, finrank ℚ (homology ℚ Q o 0 j) := by
  obtain ⟨x, hli, hx⟩ := exists_independent_leeCanonical hm
  let v : A → LeeHomology Q := fun ε => leeCanonical Q.isPlanar (x ε.1)
  have hmem : ∀ ε : A, v ε ∈ leeHomologyDegree Q o 0 ⊓ leeFiltration Q o a := by
    rintro ⟨ε, hε⟩
    obtain ⟨o', ho'⟩ := hm.exists_orientation_reorient ε
    refine ⟨(hx ε o' ho').2 (hneg ε hε o' ho'), ?_⟩
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (v ⟨ε, hε⟩)
    exact Submodule.mem_map.2 ⟨z, (mem_qFiltration_iff Q o a _).2 fun y _ => (hM y).1, hz⟩
  have hv : LinearIndependent ℚ v := hli.comp _ Subtype.val_injective
  calc A.card = finrank ℚ ↥(Submodule.span ℚ (Set.range v)) := by
        rw [finrank_span_eq_card hv, Fintype.card_coe]
    _ ≤ finrank ℚ ↥(leeHomologyDegree Q o 0 ⊓ leeFiltration Q o a) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))
    _ ≤ _ := finrank_leeHomologyDegree_inf_leeFiltration_le Q o fun y => (hM y).2

/-- **Movies to several orientations of one diagram.**  Let the oriented code `(Q, o)` be read off
a plane diagram `D`, let `A` be a set of choices of components of `D`, each of which, reversed,
leaves the number of negative crossings as it is, and let every such reversed diagram, with its
components numbered anew, be related by Reidemeister moves to the last level of a connected movie
of Euler characteristic `E` from a closed curve without crossings.
Then the rational Khovanov groups of `(Q, o)` of homological degree `0` and quantum degree at
least `E - 1` have at least `A.card` dimensions together. -/
theorem card_le_sum_finrank_homology_of_planeMovies (hk : k ≠ 0) {D : PlaneDiagram k}
    {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ} (hm : Q.IsMarking o D comp par)
    (A : Finset (Fin k → Bool)) {E M : ℤ}
    (hneg : ∀ ε ∈ A, ∀ o' : Q.Orientation, (∀ d, o'.out d = (o.out d != ε (comp d))) →
      (Finset.univ.filter fun c => Q.sign o' c = -1).card =
        (Finset.univ.filter fun c => Q.sign o c = -1).card)
    (hmovie : ∀ ε ∈ A, ∃ (m : PlaneMovie) (D₀ : PlaneDiagram 1) (D₁ : PlaneDiagram k)
      (σ : Equiv.Perm (Fin k)), D₀.crossings = ∅ ∧ m.level 0 = ⟨1, D₀⟩ ∧
      m.level (Fin.last m.length) = ⟨k, D₁⟩ ∧
      D₁.NumberedEquivalentWithin Set.univ ((D.reorient ε).reindex σ) ∧
      m.IsConnected ∧ m.euler = E)
    (hM : ∀ x : EnhancedState Q, x.qDegree
      + ((Finset.univ.filter fun c => Q.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => Q.sign o c = -1).card : ℤ) ≤ M) :
    A.card ≤ ∑ j ∈ Finset.Icc (E - 1) M, finrank ℚ (homology ℚ Q o 0 j) := by
  classical
  obtain ⟨x, hli, hx⟩ := exists_independent_leeCanonical hm
  let v : A → LeeHomology Q := fun ε => leeCanonical Q.isPlanar (x ε.1)
  have hmem : ∀ ε : A, v ε ∈ leeHomologyDegree Q o 0 ⊓ leeFiltration Q o (E - 1) := by
    rintro ⟨ε, hε⟩
    obtain ⟨o', ho'⟩ := hm.exists_orientation_reorient ε
    have hQ : Q.Presents o' (D.reorient ε) := ⟨comp, _, hm.reorient ε ho'⟩
    have hn := hneg ε hε o' ho'
    have hst := (hx ε o' ho').1
    refine ⟨(hx ε o' ho').2 hn, ?_⟩
    obtain ⟨m, D₀, D₁, σ, hD₀, h0, hN, h12, hconn, hE⟩ := hmovie ε hε
    obtain ⟨X₀, hX₀⟩ := D₀.exists_isCodeOf (ℓ := fun _ => (0 : ℕ))
      (Function.injective_of_subsingleton _)
    have hzero : rasmussenS X₀.code X₀.orient = 0 :=
      rasmussenS_of_numCrossings_eq_zero _ hX₀.isPlanar
        (hX₀.presents.numCrossings_eq.trans (D₀.crossingNumber_eq_zero_iff.2 hD₀))
        hX₀.numComponents_eq
    have hs : sMin X₀.code X₀.orient = -1 := by
      have h5 := (rasmussen_of_isPlanar X₀.orient hX₀.isPlanar hX₀.numComponents_eq).2.2.2.2.1
      omega
    have hfil := leeCanonical_mem_leeFiltration_of_planeMovie m hconn hk h0 hN hX₀ h12
      (hQ.reindex σ) (x ε) hst
    rw [hs, hE, leeFiltration_congr hn, show -1 + E = E - 1 by ring] at hfil
    exact hfil
  have hv : LinearIndependent ℚ v := hli.comp _ Subtype.val_injective
  calc A.card = finrank ℚ ↥(Submodule.span ℚ (Set.range v)) := by
        rw [finrank_span_eq_card hv, Fintype.card_coe]
    _ ≤ finrank ℚ ↥(leeHomologyDegree Q o 0 ⊓ leeFiltration Q o (E - 1)) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))
    _ ≤ _ := finrank_leeHomologyDegree_inf_leeFiltration_le Q o hM

end KhovanovB
