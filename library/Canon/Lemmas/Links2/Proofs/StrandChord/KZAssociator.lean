import Canon.Lemmas.Links2.Proofs.KZ.Series
import Canon.Lemmas.Links2.Proofs.StrandChord.Associator
import Canon.Lemmas.RingTheory.GradedCompletionDeriv

/-!
# The Knizhnik–Zamolodchikov associator on three strands

The proofs put the chords on three strands into the series of Le and Murakami, whose variables are
`2 π i A` and `2 π i B`.  Officially the chords divided by `2 π i` are put into the associator of
the Knizhnik–Zamolodchikov equation, a series in `A` and `B`.  The results are the same series of
chord diagrams.

## Main results

* `Published2.Links.StrandWords.chordSeriesEquiv_kzAssociator`: the two associators are equal.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord GradedCompletion
open Canon.FiniteType (ChordSeries kzSeries)

section Homogeneous

variable {R A X : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- A product of elements of degree one has one term. -/
theorem component_prod_ofHomogeneous (l : List (𝒜 1)) (n : ℕ) :
    component 𝒜 n (l.map (ofHomogeneous 𝒜 1)).prod =
      if n = l.length then (l.map Subtype.val).prod else 0 := by
  induction l generalizing n with
  | nil => exact component_one n
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.prod_cons]
    cases n with
    | zero => rw [component_zero_ofHomogeneous_one_mul, if_neg (by omega)]
    | succ n =>
      rw [component_succ_ofHomogeneous_one_mul, ih, mul_ite, mul_zero]
      simp only [Nat.add_right_cancel_iff]

/-- The value of a homogeneous polynomial at elements of degree one has one term. -/
theorem component_lift_ofHomogeneous (w : X → 𝒜 1) {k : ℕ} {a : FreeAlgebra R X}
    (ha : a ∈ FreeAlgebra.gradedPart R X k) (n : ℕ) :
    component 𝒜 n (FreeAlgebra.lift R (fun i => ofHomogeneous 𝒜 1 (w i)) a) =
      if n = k then FreeAlgebra.lift R (fun i => (w i : A)) a else 0 := by
  rw [show FreeAlgebra.gradedPart R X k = _ from Canon.FreeSeries.freeGrading_eq_span k] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    simpa [Canon.FreeSeries.wordProd, map_list_prod, Function.comp_def] using
      component_prod_ofHomogeneous (l.map w) n
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, map_add, ha, hb, map_add]
    split_ifs <;> simp
  | smul r a _ ha => rw [map_smul, map_smul, ha, map_smul, smul_ite, smul_zero]

end Homogeneous

/-- **The two Knizhnik–Zamolodchikov associators agree** as series of chord diagrams on three
strands. -/
theorem chordSeriesEquiv_kzAssociator :
    chordSeriesEquiv ℂ 3 Canon.FiniteType.kzAssociator = StrandChord.kzAssociator := by
  let w : Fin 2 → ChordAlgebra.degreePart ℂ (Fin 3) 1 :=
    ![⟨_, ChordAlgebra.of_chord_mem_degreePart ℂ 0 1⟩,
      ⟨_, ChordAlgebra.of_chord_mem_degreePart ℂ 1 2⟩]
  let v : Fin 2 → ChordSeries ℂ 3 := ![ChordSeries.singleChord 0 1, ChordSeries.singleChord 1 2]
  have hv (a : FreeAlgebra ℂ (Fin 2)) : chordSeriesEquiv ℂ 3 (FreeAlgebra.lift ℂ v a) =
      FreeAlgebra.lift ℂ (fun i => ofHomogeneous _ 1 (w i)) a := by
    refine AlgHom.congr_fun (φ₁ := (chordSeriesEquiv ℂ 3 :
      ChordSeries ℂ 3 →ₐ[ℂ] CompletedChordAlgebra ℂ (Fin 3)).comp (FreeAlgebra.lift ℂ v))
      (FreeAlgebra.hom_ext (funext fun i => ?_)) a
    refine (congrArg (chordSeriesEquiv ℂ 3) (FreeAlgebra.lift_ι_apply v i)).trans
      (Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ i).symm)
    fin_cases i
    · exact chordSeriesEquiv_singleChord 0 1
    · exact chordSeriesEquiv_singleChord 1 2
  refine GradedCompletion.ext fun n => ?_
  have h₁ : component (ChordAlgebra.degreePart ℂ (Fin 3)) n
      (chordSeriesEquiv ℂ 3 Canon.FiniteType.kzAssociator) =
      FreeAlgebra.lift ℂ (fun i => (w i : ChordAlgebra ℂ (Fin 3)))
        (Canon.GradedCompletion.component n kzSeries) := by
    refine (Completion.component_equiv n _).trans ?_
    rw [Canon.FiniteType.kzAssociator, Canon.FreeSeries.subst,
      Canon.GradedCompletion.component_extend, map_sum]
    refine (Finset.sum_congr rfl fun k _ => (Completion.component_equiv n _).symm.trans
      ((congrArg _ (hv _)).trans (component_lift_ofHomogeneous w
        (Canon.GradedCompletion.component_mem k kzSeries) n))).trans ?_
    simp
  have h₂ : Canon.GradedCompletion.component n kzSeries =
      Associator.scaleVars (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (Fin 2) (component _ n KZ.phi) :=
    congrArg (PowerSeries.coeff n) KZ.kzSeries_eq
  refine h₁.trans (Eq.trans ?_ (component_map _ _ n KZ.phi).symm)
  rw [h₂]
  refine AlgHom.congr_fun (φ₁ := (FreeAlgebra.lift ℂ _).comp (Associator.scaleVars _ _))
    (FreeAlgebra.hom_ext (funext fun i => ?_)) _
  fin_cases i <;> simp [Associator.scaleVars, w]

end Published2.Links.StrandWords
