import Canon.Lemmas.StatementNotions.Mutation.BracketIso
import Canon.Published3.Khovanov.GeneratorBidegree

/-!
# The generators of Wehrli's bracket

The proof that mutation keeps Khovanov homology over `𝔽₂` splits the circles of every smoothing off
the formal bracket of a link diagram. This leaves one generator for each state and each set of
circles of its smoothing. These generators are the official enhanced states of the code of the
diagram, with the official bigrading and the coefficients of Khovanov's differential modulo two.

## Main results

* `Published3.Links.codeGrading_eq_generatorBidegree`: the bigrading of an enhanced state.
* `Published3.Links.exists_generator_equiv_enhancedState`: the generators, their bigrading and the
  matrix of the differential.
-/

open BarNatan Diagram KhovanovB KhovanovB.Wehrli

namespace Published3.Links

/-- **Bigrading of enhanced states.** The two gradings of an enhanced state in the complex of an
oriented code are the official ones. -/
theorem codeGrading_eq_generatorBidegree (D : PD) (o : D.Orientation) (x : EnhancedState D) :
    codeGrading D o x = generatorBidegree o x := by
  refine Prod.ext rfl ?_
  simp only [codeGrading, generatorBidegree, EnhancedState.quantumDegree, EnhancedState.pDegree,
    EnhancedState.qDegree, EnhancedState.homologicalDegree, EnhancedState.height]
  ring

/-- The entries of the matrix of the edge maps between the states `s` and `u` of a code, modulo
two, are the coefficients of Khovanov's differential. -/
theorem differentialCoeff_cast_eq (X : OrientedTangleDiagram [])
    {L : ∀ s : X.State, ((OrientedTangleDiagram.toPD X).Circle s → Bool) ≃
      Finset (X.smoothing s).Loop}
    (hedge : ∀ (s : X.State) (c : Fin X.numCrossings), s c = false →
      ∀ (ℓ : (OrientedTangleDiagram.toPD X).Circle s → Bool)
        (ℓ' : (OrientedTangleDiagram.toPD X).Circle (Function.update s c true) → Bool),
        edgeIncidence mulCoeff comulCoeff (OrientedTangleDiagram.toPD X) c ⟨s, ℓ⟩
            ⟨Function.update s c true, ℓ'⟩ =
          (X.cubeCob s (Function.update s c true)).khovanovEntry
            (L s ℓ) (L (Function.update s c true) ℓ')) (p q : Generator X) :
    (differentialCoeff (OrientedTangleDiagram.toPD X) ⟨q.1, (L q.1).symm q.2⟩
      ⟨p.1, (L p.1).symm p.2⟩ : ZMod 2) = generatorMatrix X p q := by
  obtain ⟨s, P⟩ := p
  obtain ⟨u, Q⟩ := q
  have hsign : ∀ (n : ℕ) (x : ℤ), (((-1) ^ n * x : ℤ) : ZMod 2) = x := fun n x => by
    simp [ZMod.neg_eq_self_mod_two]
  show ((cubeIncidence mulCoeff comulCoeff (OrientedTangleDiagram.toPD X) ⟨s, (L s).symm P⟩
    ⟨u, (L u).symm Q⟩ : ℤ) : ZMod 2) = if IsCubeEdge s u then _ else _
  rw [cubeIncidence]
  by_cases he : IsCubeEdge s u
  · obtain ⟨c, hc, rfl⟩ := he.exists_update
    rw [if_pos he]
    refine (congrArg Int.cast (Finset.sum_eq_single c (fun c' _ hc' => mul_eq_zero_of_right _
      (if_neg fun h => ?_)) fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · exact Bool.false_ne_true (h.1.symm.trans ((Function.update_of_ne hc' _ _).symm.trans
        ((congrFun h.2.1 c').trans (Function.update_self _ _ _))))
    · exact (hsign _ _).trans (congrArg Int.cast ((hedge s c hc _ _).trans (congrArg₂
        (fun P Q => (X.cubeCob s (Function.update s c true)).khovanovEntry P Q)
          ((L s).apply_symm_apply P) ((L _).apply_symm_apply Q))))
  · rw [if_neg he]
    refine (congrArg Int.cast (Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _
      (if_neg fun h => he ?_))).trans Int.cast_zero
    obtain rfl : u = Function.update s c true := h.2.1
    exact isCubeEdge_update h.1

/-- **Generators of the bracket.** The generators of the formal bracket of a link diagram, with its
circles split off, correspond to the enhanced states of its code. Corresponding generators have one
state and one bigrading, and the matrix of the bracket is that of Khovanov's differential over
`𝔽₂`. -/
theorem exists_generator_equiv_enhancedState (X : OrientedTangleDiagram []) :
    ∃ β : Generator X ≃ EnhancedState X.toCode.1,
      (∀ p, (β p).state = p.1) ∧
      (∀ p, generatorBidegree X.toCode.2 (β p) = generatorGrading X p) ∧
      ∀ p q, (differentialCoeff X.toCode.1 (β q) (β p) : ZMod 2) = generatorMatrix X p q := by
  obtain ⟨L, hdeg, hedge⟩ := X.exists_labelEquiv
  refine ⟨(Equiv.sigmaCongrRight fun s : X.State => (L s).symm).trans
    (EnhancedState.equivSigma X.toCode.1).symm, fun _ => rfl, fun ⟨s, P⟩ => ?_,
      differentialCoeff_cast_eq X hedge⟩
  rw [← codeGrading_eq_generatorBidegree]
  have h := hdeg s ((L s).symm P)
  rw [Equiv.apply_symm_apply] at h
  refine Prod.ext ?_ ?_
  · exact congrArg (fun m : ℕ => (cubeHeight s : ℤ) - m) X.numNegative_toPD
  · exact congrArg₂ (fun a b : ℤ => a - 2 * b)
      (congrArg₂ (fun a b : ℤ => a + b) h.symm (congrArg Nat.cast X.numPositive_toPD))
      (congrArg Nat.cast X.numNegative_toPD)

end Published3.Links
