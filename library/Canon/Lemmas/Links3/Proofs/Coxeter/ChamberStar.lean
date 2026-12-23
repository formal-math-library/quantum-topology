/-
The sets of Deligne's covering for a finite Coxeter group.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.Coxeter.Deligne.Cover
import Canon.Lemmas.Links3.Proofs.Coxeter.Roots
import Canon.Published3.Coxeter.ChamberStar

/-!
# The sets of Deligne's covering

The covering of the complement of a complexified reflection arrangement is built in coordinates of
the dual space, where the sign of a positive root is read off from the descents of a group element.
The complement, the open set of the fundamental chamber and the fundamental domain are the official
ones.

## Main results

* `Published3.Links.ChamberStar.tubeArrangementComplement_eq`,
  `Published3.Links.ChamberStar.arrangementComplementDual_eq`: the complement, over the interior of
  the Tits cone and for a finite group.
* `Published3.Links.ChamberStar.chamberStar_eq`: the open set of the fundamental chamber.
* `Published3.Links.ChamberStar.exists_coverSpace_equiv`: the points of the covering space are the
  pairs of an element of the Artin group and a point of the fundamental domain.
-/

namespace Published3.Links.ChamberStar

variable {B : Type*} (M : CoxeterMatrix B)

/-- **The complement in the tube** consists of the points of the complement in coordinates whose
real part lies in the interior of the Tits cone. -/
theorem tubeArrangementComplement_eq : M.tubeArrangementComplement =
    {p ∈ M.arrangementComplementDual | p.1 ∈ interior M.titsCone} := by
  rw [M.tubeArrangementComplement_eq]
  exact Set.ext fun p => and_comm

variable [Fintype B] [DecidableEq B]

/-- **The complement in coordinates is the complement in the tube** for a finite Coxeter group, for
which the Tits cone is the whole space. -/
theorem arrangementComplementDual_eq [Finite M.Group] :
    M.arrangementComplementDual = M.tubeArrangementComplement := by
  rw [tubeArrangementComplement_eq]
  refine Set.ext fun p => ⟨fun hp => ⟨hp, M.mem_interior_titsCone_iff.2 ?_⟩, fun hp => hp.1⟩
  obtain ⟨w, hw⟩ := M.exists_nonneg_of_finite p.1
  exact ⟨w, hw, inferInstance⟩

/-- **The open sets of the fundamental chamber agree.** -/
theorem chamberStar_eq : M.chamberStar = Coxeter.chamberStar M := by
  have h1 : ∀ (w : M.Group) (s : B) (f : B → ℝ),
      M.dualTitsRepresentation w f s = f ⬝ᵥ M.root w s := fun w s f => by
    rw [M.dualTitsRepresentation_apply, dotProduct_comm]
    rfl
  have h2 : ∀ (w : M.Group) (s : B), 0 ≤ M.root w s ↔ ¬M.toCoxeterSystem.IsLeftDescent w s :=
    fun w s => ⟨fun h hd => M.root_ne_zero w s (le_antisymm (M.root_nonpos w s hd) h),
      M.root_nonneg w s⟩
  ext p
  simp only [CoxeterMatrix.chamberStar, Coxeter.chamberStar, ← CoxeterRoot.range_root,
    Set.mem_ofPred_eq, Set.forall_mem_range, Prod.forall, h2, CoxeterMatrix.pairAct, h1,
    ← imp_iff_not_or, ne_eq]

omit [Fintype B] [DecidableEq B] in
/-- **The fundamental domains agree.** -/
theorem fundamentalPairs_eq :
    CoxeterMatrix.fundamentalPairs (B := B) = Coxeter.fundamentalDomain B := by
  refine Set.ext fun p => forall_congr' fun s => ?_
  rw [CoxeterMatrix.LexPos, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    exacts [⟨.inl h, fun h' => absurd h' h.ne'⟩, ⟨.inr h.1.symm, fun _ => h.2⟩]
  · rintro ⟨h | h, h'⟩
    exacts [.inl h, .inr ⟨h.symm, h' h.symm⟩]

omit [Fintype B] [DecidableEq B] in
/-- **The points of the covering space** are the pairs of an element of the Artin group and a point
of the fundamental domain. -/
theorem exists_coverSpace_equiv :
    ∃ e : M.CoverSpace ≃ M.BraidGroup × Coxeter.fundamentalDomain B,
      ∀ x, (e x).1 = x.deck ∧ ((e x).2 : (B → ℝ) × (B → ℝ)) = x.base :=
  ⟨⟨fun x => (x.deck, ⟨x.base, fundamentalPairs_eq.le x.base.2⟩),
    fun y => ⟨y.1, ⟨y.2, fundamentalPairs_eq.ge y.2.2⟩⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩

end Published3.Links.ChamberStar
