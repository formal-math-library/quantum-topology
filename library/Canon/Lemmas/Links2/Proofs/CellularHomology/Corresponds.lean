/-
Cellular cycles that represent singular classes, and the bases that determine an orientation.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerSign
import Canon.Lemmas.Links2.Proofs.HomologyOrientation.Basic
import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PositiveBasisExists
import Canon.Published2.CellularHomology

/-!
# Real cellular homology and singular homology

A `Canon.CellularChainComplex` lists the cells of a finite CW complex `X` with orientations, and has
a real chain complex of matrices.  Its chains are the official real cellular chains `C_n(X; ℝ)` in
coordinates, for the basis of the oriented cells.  In these coordinates
`Canon.CellularChainComplex.Represents`, the relation between a real cellular chain and a real
singular homology class, is the official relation `Published2.CellularHomology.Corresponds` between
classes in cellular and in singular homology, and `Canon.CellularChainComplex.IsPositiveBasis` is
the official `Published2.CellularHomology.Determines`.

## Main definitions

* `Published2.Links.CellularHomology.cellBasis`: the basis of the oriented cells.
* `Published2.Links.CellularHomology.homologyEquiv`: the homology in coordinates.

## Main results

* `Published2.Links.CellularHomology.represents_iff`: the relations between classes agree.
* `Published2.Links.CellularHomology.isPositiveBasis_iff`: the bases that determine a homology
  orientation agree.
-/

open AlgebraicTopology CategoryTheory Module Set Topology

noncomputable section

namespace Published2.Links.CellularHomology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : Canon.MaximalAbelianCover X x} (K : Canon.CellularChainComplex P)

omit [T2Space X] in
/-- A CW complex is a copy of itself. -/
theorem isCellCopy_refl : CWComplex.IsCellCopy (Homeomorph.refl X)
    fun n => Equiv.refl (RelCWComplex.cell (univ : Set X) n) := fun _ _ _ => rfl

/-- The basis of the official real cellular chains `C_n(X; ℝ)` that consists of the cells, with the
orientations and in the order of the proof's version. -/
def cellBasis : ∀ n, Basis (Fin (K.complex.rank n)) ℝ
    ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) univ).X n) :=
  (CWComplex.exists_basis_real_copy K isCellCopy_refl).choose

theorem cellBasis_apply (n : ℕ) (j : Fin (K.complex.rank n)) :
    cellBasis K n j = ((K.orientation n j : ℤ) : ℝ) •
      RelCWComplex.cellClass ℝ (id : X → X) univ n (Canon.cellMap n (K.order n j)) :=
  (CWComplex.exists_basis_real_copy K isCellCopy_refl).choose_spec.1 n j _ fun _ => rfl

/-- In the basis of the oriented cells the differential has the matrices of the proof's version. -/
theorem d_cellBasis (n : ℕ) (j : Fin (K.complex.rank (n + 1))) :
    ((RelCWComplex.cellularChainComplexB ℝ (id : X → X) univ).d (n + 1) n).hom
        (cellBasis K (n + 1) j) = ∑ k, K.realComplex.differential n k j • cellBasis K n k :=
  (CWComplex.exists_basis_real_copy K isCellCopy_refl).choose_spec.2 n j

/-- The proof's real cellular complex is the official complex `C_*(X; ℝ)`. -/
def complexIso : Torsion.chainComplex K.realComplex ≅
    RelCWComplex.cellularChainComplexB ℝ (id : X → X) univ :=
  Torsion.chainComplexIso (B := K.realComplex) (cellBasis K) (d_cellBasis K)

/-- The homology of the proof's real cellular complex is that of the official complex `C_*(X; ℝ)`:
the class of a cycle goes to the class of the combination of oriented cells. -/
def homologyEquiv (n : ℕ) : K.realComplex.Homology n ≃ₗ[ℝ]
    (RelCWComplex.cellularChainComplexB ℝ (id : X → X) univ).homology n :=
  Canon.BasedChainComplex.Coordinates.homologyEquiv (B := K.realComplex) (d_cellBasis K) n

include K in
/-- A CW complex whose cells are listed by a `Canon.CellularChainComplex` is finite. -/
theorem finite : RelCWComplex.Finite (univ : Set X) := by
  have hfin : ∀ n, Finite (RelCWComplex.cell (univ : Set X) n) := fun n =>
    Finite.of_equiv _ (K.order n)
  have : RelCWComplex.FiniteDimensional (univ : Set X) := ⟨by
    refine Filter.eventually_atTop.2 ⟨K.complex.length + 1, fun n hn => ?_⟩
    have h0 := K.complex.rank_eq_zero n hn
    exact ⟨fun a => (h0 ▸ (K.order n).symm a).elim0⟩⟩
  have : RelCWComplex.FiniteType (univ : Set X) := ⟨hfin⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType _

include K in
/-- The total real homology of such a complex is finite dimensional. -/
theorem finiteDimensional : FiniteDimensional ℝ (Canon.TotalRealHomology X) := by
  have := finite K
  obtain ⟨-, -, b, -⟩ := K.exists_orientation_isPositiveBasis fun i => finBasis ℝ _
  exact Module.Finite.of_basis b

/-- **The relations between cellular and singular homology agree.**  A real cellular chain `v` and
a real singular homology class `c` are related in the proof's version exactly when `v` is a cycle
and its homology class and `c` correspond to each other officially. -/
theorem represents_iff {n : ℕ} (v : K.realComplex.Chains n)
    (c : (Canon.singularChainsOver ℝ X).homology n) :
    K.Represents n v c ↔ ∃ hv : v ∈ K.realComplex.cycles n,
      Published2.CellularHomology.Corresponds ℝ n
        (homologyEquiv K n (K.realComplex.homologyMk n ⟨v, hv⟩))
        (homologyCopy ℝ (Homeomorph.refl X) n c) := by
  have hfin := finite K
  have key : ∀ (v : K.realComplex.cycles n) (c : (Canon.singularChainsOver ℝ X).homology n),
      K.Represents n (v : K.realComplex.Chains n) c →
        Published2.CellularHomology.Corresponds ℝ n
          (homologyEquiv K n (K.realComplex.homologyMk n v))
          (homologyCopy ℝ (Homeomorph.refl X) n c) := fun v c h =>
    CWComplex.isCellularRepresentative_of_represents K isCellCopy_refl
      (CWComplex.exists_basis_real_copy K isCellCopy_refl).choose_spec.1 (d_cellBasis K) v c h
  constructor
  · intro h
    obtain ⟨z, -, -, w, -, hw⟩ := id h
    have hv : v ∈ K.realComplex.cycles n :=
      Canon.CellularChainComplex.Represents.mem_cycles
        (Canon.ChainHomology.d_iCycles (Canon.singularChainsOver ℝ X) n z (n - 1)) hw
    exact ⟨hv, key ⟨v, hv⟩ c h⟩
  · rintro ⟨hv, h⟩
    obtain ⟨c', hc'⟩ := K.exists_represents hv
    obtain ⟨e, he⟩ := RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ (X := X) n
    have heq := ((he _ _).1 (key ⟨v, hv⟩ c' hc')).symm.trans ((he _ _).1 h)
    exact (homologyCopy ℝ (Homeomorph.refl X) n).injective heq ▸ hc'

/-- **The bases of the cellular homology that determine a homology orientation agree.**  A basis of
the homology of the real cellular complex is positive for a homology orientation in the proof's
version exactly when the corresponding basis of the official cellular homology determines the
corresponding official homology orientation. -/
theorem isPositiveBasis_iff [FiniteDimensional ℝ (Canon.TotalRealHomology X)]
    (η : Canon.HomologyOrientation X) (hb : K.realComplex.HomologyBasis) :
    K.IsPositiveBasis η hb ↔ Published2.CellularHomology.Determines
      (fun n => (hb n).map (homologyEquiv K n)) (HomologyOrientation.orientationEquiv X η) := by
  have hfin := finite K
  choose f hf using K.exists_homologyEquiv
  let g : ∀ i, Basis (Fin (K.realComplex.betti i)) ℝ ((Canon.singularChainsOver ℝ X).homology i) :=
    fun i => (hb i).map (f i)
  let hS := fun i => (g i).map (homologyCopy ℝ (Homeomorph.refl X) i)
  have hcor : ∀ n j, Published2.CellularHomology.Corresponds ℝ n
      (((hb n).map (homologyEquiv K n)) j) (hS n j) := fun n j => by
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (hb n j)
    have h := ((represents_iff K _ _).1 (hf n z)).2
    have hz' : K.realComplex.homologyMk n z = hb n j := hz
    simp only [Subtype.coe_eta, hz'] at h
    exact h
  have hzero : ∀ i, K.realComplex.length < i → K.realComplex.betti i = 0 := fun i hi => by
    have := K.realComplex.rank_eq i
    have := K.realComplex.rank_eq_zero i hi
    omega
  have key : ∀ η, K.IsPositiveBasis η hb →
      (HomologyOrientation.orientationEquiv X η).IsPositive hS := by
    rintro η ⟨hN, b, hη, hbasis⟩
    let incl : (Σ i : Fin (K.realComplex.length + 1), Fin (K.realComplex.betti i)) →
        Σ i : ℕ, Fin (K.realComplex.betti i) := fun p => ⟨p.1, p.2⟩
    have hlt : ∀ i, Fin (K.realComplex.betti i) → i < K.realComplex.length + 1 := fun i j => by
      by_contra hi
      exact (hzero i (by omega) ▸ j).elim0
    have hincl : Function.Bijective incl := by
      refine ⟨?_, fun ⟨i, j⟩ => ⟨⟨⟨i, hlt i j⟩, j⟩, rfl⟩⟩
      rintro ⟨i, j⟩ ⟨i', j'⟩ e
      simp only [incl, Sigma.mk.inj_iff] at e
      obtain rfl := Fin.ext e.1
      exact congrArg _ (eq_of_heq e.2)
    let ε := (Equiv.ofBijective incl hincl).symm.trans (finSigmaFinEquiv.trans (finCongr hN))
    have hε : ∀ (i : ℕ) (j : Fin (K.realComplex.betti i)),
        ε ⟨i, j⟩ = finCongr hN (finSigmaFinEquiv ⟨⟨i, hlt i j⟩, j⟩) := fun i j =>
      congrArg (fun p => finCongr hN (finSigmaFinEquiv p))
        ((Equiv.ofBijective incl hincl).symm_apply_apply ⟨⟨i, hlt i j⟩, j⟩)
    refine (HomologyOrientation.isPositive_orientationEquiv_iff η b g ε ?_ ?_).2 hη
    · intro i j
      rw [hε, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, Finset.sum_range]
      rfl
    · intro i j
      obtain ⟨z, c, hz, hc, hb'⟩ := hbasis ⟨i, hlt i j⟩ j
      rw [hε, hb']
      refine congrArg _ (Canon.CellularChainComplex.Represents.eq_of_homologyMk_eq rfl hc ?_)
      have hg : g i j = f i (K.realComplex.homologyMk i z) := congrArg (f i) hz.symm
      exact hg ▸ hf i z
  constructor
  · exact fun h => ⟨hS, hcor, key η h⟩
  · rintro ⟨hS', hcor', hpos⟩
    have hS_eq : hS' = hS := funext fun n => Basis.eq_of_apply_eq fun j => by
      obtain ⟨e, he⟩ := RelCWComplex.exists_linearEquiv_isCellularRepresentative_id ℝ (X := X) n
      exact ((he _ _).1 (hcor' n j)).symm.trans ((he _ _).1 (hcor n j))
    obtain ⟨η', h'⟩ := K.exists_orientation_isPositiveBasis hb
    have := (HomologyOrientation.orientationEquiv X).injective ((key η' h').unique (hS_eq ▸ hpos))
    exact this ▸ h'

end Published2.Links.CellularHomology
