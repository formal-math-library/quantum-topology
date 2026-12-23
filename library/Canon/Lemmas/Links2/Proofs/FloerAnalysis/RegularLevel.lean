import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusModelInvariance
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.Links2.Proofs.HeegaardFloer.NearlySymmetricPaths
import Canon.Published2.IndexOneDisks
import Canon.Published2.RegularPath

/-!
# Regular paths and finitely many discs

The proofs on stabilisation start from a path of almost complex structures for the data of a pointed
Heegaard diagram at which all discs that are not constant are regular. This is an official regular
path. In addition they ask that there are only finitely many discs of index one whose multiplicity
at a basepoint is at most a given level. This is not part of the official notion: for an admissible
diagram with one basepoint it is a theorem about regular paths.

## Main results

* `Published2.Links.FloerAnalysis.isRegularPath_iff`: the paths of the proofs are the official
  regular paths.
* `Published2.Links.FloerAnalysis.hasRegularDiscs_iff_finite`: what the proofs ask in addition is
  that the official disks of index one up to the level are finitely many.
* `Published2.Links.FloerAnalysis.hasRegularDiscs_of_isAdmissible`: for an admissible diagram with
  one basepoint this holds at every regular path, up to every natural number.
-/

open scoped Manifold ENNReal

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab

namespace Published2.Links.FloerAnalysis

open Published2.IndexOneDisks Published2.RegularPath

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **Regular paths agree.** A path of almost complex structures is a path for the data `A` at which
all discs that are not constant are regular exactly when it is an official regular path, for the
curves of the diagram and the marked points, the open set and the metric of `A`. -/
theorem isRegularPath_iff [Fact (1 ≤ (3 : ℝ≥0∞))] :
    IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric J ↔
      A.IsPath J ∧ D.IsMinusRegular 3 J := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hpath : J ∈ Published2.NearlySymmetricPaths.pathSpace (range ∘ D.lower) (range ∘ D.upper)
      A.marked A.nearDiagonal A.metric ↔ A.IsPath J :=
    (congrArg (J ∈ ·) (NearlySymmetricPaths.pathSpace_eq A.toNearlySymmetricData)).to_iff
  refine ⟨fun h => ⟨hpath.1 h.1, FloerTheory.GenericPaths.isMinusRegular_of_isTransverse A hp
    ENNReal.ofNat_ne_top (hpath.1 h.1) (GenericPaths.isTransverseStripFamily_const_iff.1 h.2)⟩,
    fun ⟨hJ, h⟩ => ⟨hpath.2 hJ, GenericPaths.isTransverseStripFamily_const_iff.2 ?_⟩⟩
  refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (TR.hasSmoothDiscs A) hp
    ENNReal.ofNat_ne_top ⟨J, hJ⟩ fun x y u hu ⟨z, z', hz⟩ => ?_
  refine h x y _ u ⟨hJ.1, hu.1, rfl, hu.2⟩ ?_
  by_contra! hc
  exact hz ((hc z).trans (hc z').symm)

variable (S : StabSetup D A J)

include S in
/-- The path of a point of stabilisation is an official regular path. -/
theorem isRegular_of_stabSetup :
    IsRegular (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric J :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  isRegularPath_iff.2 S.good

/-- The official disks of index one with multiplicity `n` at the basepoint. -/
private abbrev DisksAt (x y : D.Generator) (n : ℕ) : Type _ :=
  DisksOver (range ∘ D.lower) (range ∘ D.upper) J (fun _ : Fin 1 => D.w S.index) x.1 y.1 fun _ => n

/-- A disc of index one has one multiplicity at the basepoint, a natural number. -/
private theorem exists_mult {x y : D.Generator} (t : Degeneration.Disc D.lower D.upper J x y) :
    ∃ n : ℕ, ∀ k, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) t.1.1 k ↔
      k = n := by
  obtain ⟨k, hk, huniq⟩ := Degeneration.existsUnique_mult t.1.1 (D.w_notMem S.index)
  obtain ⟨u, hu, -⟩ := t.2.2
  lift k to ℕ using GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData S.good.1 hu
    (D.w_notMem S.index) hk
  exact ⟨k, fun m => ⟨huniq m, fun h => h ▸ hk⟩⟩

/-- **What the proofs ask in addition.** At a point of stabilisation of a pointed Heegaard diagram
the discs are regular up to the level, in the sense of the proofs, exactly when, between any two
generators, the official disks of index one whose multiplicity at the basepoint is at most the level
are finitely many. -/
theorem hasRegularDiscs_iff_finite [Fact (1 ≤ (3 : ℝ≥0∞))] :
    S.HasRegularDiscs ↔ ∀ x y : D.Generator,
      Finite (Σ n : {n : ℕ // ((n : ℤ) : WithTop ℤ) ≤ S.level}, DisksOver (range ∘ D.lower)
        (range ∘ D.upper) J (fun _ : Fin 1 => D.w S.index) x.1 y.1 fun _ => n) := by
  have heq (x y : D.Generator) : Nonempty (S.LowDiscs x y ≃
      Σ n : {n : ℕ // ((n : ℤ) : WithTop ℤ) ≤ S.level}, DisksAt S x y n) := by
    choose f hf using fun t : S.LowDiscs x y => exists_mult S t.1
    refine ⟨{
      toFun t := ⟨⟨f t, t.2 _ ((hf t _).2 rfl)⟩, ⟨t.1.1.1, fun μ => ⟨fun h =>
        (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses t.1.1.1).unique h t.1.1.2, fun h => h ▸ t.1.1.2⟩, fun _ => hf t⟩, t.1.2⟩
      invFun t := ⟨⟨⟨t.2.1.1, (t.2.1.2.1 1).2 rfl⟩, t.2.2⟩, fun n hn =>
        ((t.2.1.2.2 0 n).1 hn).symm ▸ t.1.2⟩
      left_inv t := rfl
      right_inv := ?_ }⟩
    rintro ⟨⟨n, hn⟩, ⟨φ, hφ⟩, u⟩
    have e : ∀ m : ℕ, (∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper)
        (D.w S.index) φ k ↔ k = m) → ∀ h h', (⟨⟨m, h⟩, ⟨φ, h'⟩, u⟩ :
          Σ n : {n : ℕ // ((n : ℤ) : WithTop ℤ) ≤ S.level}, DisksAt S x y n) =
            ⟨⟨n, hn⟩, ⟨φ, hφ⟩, u⟩ := by
      intro m hm _ _
      obtain rfl : m = n := Int.ofNat_inj.1 ((hφ.2 0 m).1 ((hm m).2 rfl))
      rfl
    exact e _ (hf ⟨⟨⟨φ, _⟩, u⟩, _⟩) _ _
  refine ⟨fun h x y => ?_, fun h => ⟨fun x y => ?_, fun x y φ μ _ _ _ u hu hne => ?_⟩⟩
  · have := h.finite x y
    exact .of_equiv _ (heq x y).some
  · have := h x y
    exact .of_equiv _ (heq x y).some.symm
  · obtain ⟨z, z', hz⟩ := hne
    refine S.good.2 x y φ u hu ?_
    by_contra! hc
    exact hz ((hc z).trans (hc z').symm)

/-- **Admissible diagrams.** For an admissible diagram with one basepoint and a natural number as
level, the discs at a point of stabilisation are regular up to the level in the sense of the proofs:
that the path is an official regular path is enough. -/
theorem hasRegularDiscs_of_isAdmissible [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1)
    (hD : D.IsAdmissible) {N : ℕ} (hN : S.level = ((N : ℤ) : WithTop ℤ)) : S.HasRegularDiscs where
  finite x y := by
    have h := FlavourLevels.finite_lowDiscs hk hD (A := A) (J := J) S.good S.index N x y
    simpa only [StabSetup.LowDiscs, hN, WithTop.coe_le_coe] using h
  regular x y φ _ _ _ _ u hu := fun ⟨z, z', hz⟩ => by
    refine S.good.2 x y φ u hu ?_
    by_contra! hc
    exact hz ((hc z).trans (hc z').symm)

end Published2.Links.FloerAnalysis
