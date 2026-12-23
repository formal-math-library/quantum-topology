/-
The Reidemeister torsion of a finite CW complex, in a proof's version and officially.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerBased
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverComparison
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# The Reidemeister torsion

A proof has its own version `Canon.IsReidemeisterTorsion` of the Reidemeister torsion of a finite CW
complex `X` with respect to a ring homomorphism from `ℤ[H₁(X)]` to a field.  It is the official
`Topology.CWComplex.IsReidemeisterTorsion` of every maximal abelian covering of `X`.

## Main results

* `isTorsion_choices_iff`: the torsion of one based complex.
* `isReidemeisterTorsion_iff`: the Reidemeister torsions.
-/

open Set Filter Topology Topology.CWComplex

noncomputable section

namespace Published2.Links.Torsion

universe v

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : Canon.MaximalAbelianCover X x} {F : Type v} [Field F]
  (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F)

/-- **The torsion of a based complex** of the proof's version, `0` if the complex is not acyclic, is
the official torsion for the same lifts, orientations and order of the cells. -/
theorem isTorsion_choices_iff (K : Canon.CellularChainComplex P) (t : F) :
    (choices K).family.IsTorsion P.isQuotientCoveringMap φ (choices K).sign (choices K).order t ↔
      (¬ (K.complex.baseChange φ).IsAcyclic ∧ t = 0) ∨
        ∃ h : (K.complex.baseChange φ).IsAcyclic, t = h.torsion := by
  have hd := d_twistedBasis K φ
  have hac := Canon.BasedChainComplex.Coordinates.acyclic_iff (B := K.complex.baseChange φ) hd
  have ht : (choices K).family.IsTorsion P.isQuotientCoveringMap φ (choices K).sign
      (choices K).order t ↔ t = _root_.Torsion.acyclicTorsion
        (twistedCellularChainComplex P.isQuotientCoveringMap φ) ((choices K).twistedBasis φ) := by
    refine ⟨?_, fun h => ⟨_, (choices K).twistedBasis_apply φ, h⟩⟩
    rintro ⟨c, hc, h⟩
    obtain rfl : c = (choices K).twistedBasis φ := funext fun n => Module.Basis.eq_of_apply_eq
      fun j => (hc n j).trans ((choices K).twistedBasis_apply φ n j).symm
    exact h
  rw [ht]
  by_cases h : (K.complex.baseChange φ).IsAcyclic
  · have h1 : _root_.Torsion.acyclicTorsion _ ((choices K).twistedBasis φ) = h.torsion :=
      Canon.BasedChainComplex.Coordinates.acyclicTorsion_eq (B := K.complex.baseChange φ) hd h
    rw [h1]
    exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => h'.elim (fun h' => absurd h h'.1) fun ⟨_, h'⟩ => h'⟩
  · rw [_root_.Torsion.acyclicTorsion, dif_neg fun h' => h (hac.1 h')]
    exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => h'.elim And.right fun ⟨h', _⟩ => absurd h' h⟩

omit [T2Space X] in
/-- Every choice of a fundamental family, of orientations and of an order of the cells belongs to a
complex of the proof's version. -/
theorem exists_choices_eq [RelCWComplex.Finite (univ : Set X)] (f : FundamentalFamily P.proj)
    (o : ∀ n, cell (univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set X) n) :
    ∃ (c : Choices P) (h : c.rank = k), c.family = f ∧ c.sign = o ∧ h ▸ c.order = ord := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X)) (D := ∅))
  refine ⟨⟨m, k, fun i hi => ?_, ord, fun i j => o i (ord i j),
    fun i j => ⟨f.lift i (ord i j), f.apply_lift i (ord i j)⟩⟩, rfl, ?_, ?_, rfl⟩
  · exact Nat.eq_zero_of_not_pos fun h => (hm i hi.le).elim (ord i ⟨0, h⟩)
  · refine FundamentalFamily.ext (funext fun n => funext fun i => ?_)
    exact congrArg (f.lift n) ((ord n).apply_symm_apply i)
  · exact funext fun n => funext fun i => congrArg (o n) ((ord n).apply_symm_apply i)

/-- **The Reidemeister torsions are the official ones**, for every maximal abelian covering of the
finite CW complex and every ring homomorphism from the group ring of `H₁(X)` to a field. -/
theorem isReidemeisterTorsion_iff [RelCWComplex.Finite (univ : Set X)]
    (P : Canon.MaximalAbelianCover X x) (t : F) : Canon.IsReidemeisterTorsion φ t ↔
      Topology.CWComplex.IsReidemeisterTorsion P.isQuotientCoveringMap φ t := by
  constructor
  · rintro ⟨P', K, hK⟩
    have := Canon.locallyPathConnectedSpace_of_finite X
    obtain ⟨e', he'⟩ := P'.isQuotientCoveringMap.surjective x
    obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x
    obtain ⟨ψ, -, hψ, heq⟩ := Canon.MaximalAbelianCover.exists_map P' P ⟨e', he'⟩ ⟨e, he⟩
    exact ⟨_, _, _, _, (isTorsion_choices_iff φ (K.mapCover ψ hψ heq) t).2 hK⟩
  · rintro ⟨f, o, k, ord, h⟩
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := exists_choices_eq f o ord
    obtain ⟨K, rfl⟩ := bijective_choices.2 c
    exact ⟨P, K, (isTorsion_choices_iff φ K t).1 h⟩

end Published2.Links.Torsion
