/-
Minus complexes of two diagrams from a correspondence of their discs of index one.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialEquiv
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DataChange
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Refl

/-!
# Minus complexes from corresponding discs

Let a bijection of the generators of two valid doubly pointed diagrams carry relative gradings
back, and let the discs of index one of a good path of the first correspond, with the same
multiplicities at the basepoints, to those of a path of the second whose discs of index at most
one are regular.  Then the two minus differentials are conjugate, and as the second path is
joined to good paths by continuation, the minus complexes of all good paths of the two diagrams
are equivalent up to shifts.  This is how a stabilisation is compared with the diagram.

## Main definitions

* `FloerAnalysis.DoublyPointed.indexOneOrbits`: the orbits of index one of given multiplicity.

## Main results

* `FloerAnalysis.DoublyPointed.differential_domLCongr_of_orbits`: the conjugacy.
* `FloerAnalysis.DoublyPointed.areEquivalentForGoodPaths_of_orbits`: the equivalence.
-/

open Set HeegaardFloer Metric
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The discs up to translation of the classes of index one and of multiplicity `n` at the
basepoint, from one generator to another. -/
def indexOneOrbits (P : DoublyPointed) (J : P.Path) (x y : P.D.Generator) (n : ℤ) :
    Set (Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)) :=
  {O | ∃ φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1,
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 ∧
      IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
        (torus (range ∘ P.D.upper)) x.1 y.1 φ}

variable {P Q : DoublyPointed}

/-- A coefficient of the minus differential counts the orbits of index one of its exponent. -/
theorem natCard_discs_eq (P : DoublyPointed) (J : P.Path) (x y : P.D.Generator)
    (k : Fin 1 →₀ ℕ) :
    Nat.card (MinusDifferential.Discs SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m) J k x.1 y.1) =
      (P.indexOneOrbits J x y (k 0)).ncard := by
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := J) (Tα := torus (range ∘ P.D.lower))
    (Tβ := torus (range ∘ P.D.upper)) (x := x.1) (y := y.1)
    (fun φ => HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ 1 ∧
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) φ μ → μ = 1) ∧
      ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
        (range ∘ P.D.upper) (P.D.w P.m) φ n ↔ n = k i)
  refine (Nat.card_congr e).trans ((Nat.card_coe_set_eq _).trans (congrArg Set.ncard ?_))
  ext O
  constructor
  · rintro ⟨φ, ⟨h1, -, h3⟩, hO⟩
    exact ⟨φ, h1, (h3 0 _).2 rfl, hO⟩
  · rintro ⟨φ, h1, h3, hO⟩
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves P.w_mem_offCurves
    refine ⟨φ, ⟨h1, fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
      P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses φ).unique hμ h1,
      fun i n => ?_⟩, hO⟩
    rw [Subsingleton.elim i 0]
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hwa hwb hn h3,
      fun hn => hn ▸ h3⟩

variable (e : P.D.Generator ≃ Q.D.Generator) {J : P.Path} {J' : Q.Path}

/-- **Conjugate differentials**, when the orbits of index one of each multiplicity are equally
many. -/
theorem differential_domLCongr_of_orbits
    (hfin : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1))
    (hfin' : ∀ x y : Q.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ Q.D.lower) (range ∘ Q.D.upper) J' x.1 y.1))
    (horb : ∀ (x y : P.D.Generator) (n : ℕ),
      Nonempty (P.indexOneOrbits J x y n ≃ Q.indexOneOrbits J' (e x) (e y) n))
    (v : P.D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    Q.differential J' (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) e (P.differential J v) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ Q.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ Q.D.upper)) := Q.D.finite_generator
  refine MinusDifferential.domLCongr_of_natCard e hfin hfin' (fun x y k => ?_) v
  obtain ⟨i⟩ := horb x y (k 0)
  exact (natCard_discs_eq Q J' (e x) (e y) k).trans (((Nat.card_coe_set_eq _).symm.trans
    ((Nat.card_congr i).symm.trans (Nat.card_coe_set_eq _))).trans
      (natCard_discs_eq P J x y k).symm)

/-- A complex equivalent up to shifts to the first is so to the second, when a bijection of the
generators conjugates the differentials and carries relative gradings back. -/
theorem AreRelativelyEquivalent.trans_generatorEquiv
    (hd : ∀ v, Q.differential J' (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) e (P.differential J v))
    (hgrad : ∀ M A, Q.IsRelativeGrading M A → P.IsRelativeGrading (M ∘ e) (A ∘ e))
    {R : DoublyPointed} {K : R.Path} (h : R.AreRelativelyEquivalent K P J) :
    R.AreRelativelyEquivalent K Q J' := by
  intro M₀ A₀ h₀ M A hM
  obtain ⟨a, b, f⟩ := h M₀ A₀ h₀ _ _ (hgrad M A hM)
  have := P.D.finite_generator
  have := R.D.finite_generator
  have := Q.D.finite_generator
  refine ⟨a, b, f.trans (FilteredHomotopyEquivalent.of_generatorEquiv f.2.1
    (Transport.isFilteredComplex_of_equiv (comp := (id : Fin 1 → Fin 1)) e f.2.1 hd) e
    (fun _ => rfl) (fun _ => rfl) fun x => ?_)⟩
  rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin 1) (ZMod 2)) e x 1]
  refine Eq.trans ?_ (hd _).symm
  simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

variable {e}

/-- **The equivalence from corresponding discs.**  Let the degeneration parities of good paths
vanish, let a bijection of the generators of two valid diagrams carry relative gradings back, and
let the orbits of index one of a good path of the first correspond, multiplicity by multiplicity,
to those of a path of the second whose discs of index at most one are regular.  Then good paths
of the two diagrams have minus complexes equivalent up to shifts. -/
theorem areEquivalentForGoodPaths_of_orbits [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hparity : ∀ R : DoublyPointed, IsValid R → ∀ B : AnalyticData R.D, ∀ K, R.IsGood B K →
      ∀ x : R.D.Generator, Degeneration.parity R.D.lower R.D.upper K x = 0)
    (hP : IsValid P) (hQ : IsValid Q)
    (hgrad : ∀ M A, Q.IsRelativeGrading M A → P.IsRelativeGrading (M ∘ e) (A ∘ e))
    {A : AnalyticData P.D} (hJ : P.IsGood A J) {A' : AnalyticData Q.D} (hJ' : A'.IsPath J')
    (hr' : MinusContinuation.HasRegularLowDiscs 3 J')
    (horb : ∀ (x y : P.D.Generator) (n : ℕ),
      Nonempty (P.indexOneOrbits J x y n ≃ Q.indexOneOrbits J' (e x) (e y) n)) :
    P.AreEquivalentForGoodPaths IsGood Q := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨M, L, hM⟩ := hP.exists_isRelativeGrading
  obtain ⟨M', L', hM'⟩ := hQ.exists_isRelativeGrading
  have hrJ := MinusContinuation.hasRegularLowDiscs_of_isMinusRegular hp ENNReal.ofNat_ne_top hP hM
    hJ.1 hJ.2
  have hd := differential_domLCongr_of_orbits e hrJ.finite hr'.finite horb
  have hsq : P.differential J ∘ₗ P.differential J = 0 :=
    hJ.differential_comp_self hP (hparity P hP A J hJ)
  have hsq' : Q.differential J' ∘ₗ Q.differential J' = 0 := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2)) e).surjective c
    rw [LinearMap.comp_apply, hd, hd, ← LinearMap.comp_apply, hsq]
    simp
  have hself : ∀ {R : DoublyPointed}, IsValid R → R.AreEquivalentForGoodPaths IsGood R :=
    fun {R} hR => areEquivalentForGoodPaths_self hR fun B K K' h h' =>
      IsGood.areRelativelyEquivalent h h' hR fun _ hI => hparity R hR B _ hI
  obtain ⟨K, hK, -⟩ := A'.toNearlySymmetricData.exists_of_holdsForGenericPath
    (Q.holdsForGenericPath_isGood A') (Q.holdsForGenericPath_isGood A')
  have hJK : Q.AreRelativelyEquivalent J' Q K :=
    MinusContinuation.areRelativelyEquivalent_of_hasRegularLowDiscs hp ENNReal.ofNat_ne_top hQ
      hJ' hK.1 hr'
      (MinusContinuation.hasRegularLowDiscs_of_isMinusRegular hp ENNReal.ofNat_ne_top hQ hM'
        hK.1 hK.2)
      hsq' (IsGood.differential_comp_self hK hQ (hparity Q hQ A' K hK))
  intro A₁ A₂ J₁ J₂ h₁ h₂
  exact ((((hself hP A₁ A J₁ J h₁ hJ).trans_generatorEquiv e hd hgrad)).trans hJK
    ⟨M', L', hM'⟩).trans (hself hQ A' A₂ K J₂ hK h₂) ⟨M', L', hM'⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

end
