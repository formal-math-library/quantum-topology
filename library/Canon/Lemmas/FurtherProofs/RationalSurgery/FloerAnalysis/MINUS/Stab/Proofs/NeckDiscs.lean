/-
The discs of a long neck model, given their confinement.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Regular
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Continuation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckHolomorphic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckSource

/-!
# The discs of a long neck

At a good path of a diagram let long neck models exist at a point and let their discs of
index at most one lie in the image of `Θ`.  For a short parameter all discs of index at most one
of the diagram, finitely many up to translation, lie in the domain of `Θ`, so they and the discs
of the model correspond, with equal indices and multiplicities, and those of the model are
regular.  Only the discs of multiplicity at most the level of the point take part.

## Main results

* `FloerAnalysis.Stab.StabSetup.eventually_fit_discs`: the discs of the diagram fit.
* `FloerAnalysis.Stab.IsNeckModel.bijOn_orbits`: the orbits of index one correspond.
* `FloerAnalysis.Stab.IsNeckModel.isRegularDisc_of_model`: the discs of the model are regular.
* `FloerAnalysis.Stab.IsNeckModel.hasRegularLowDiscs`: and finitely many, without a level.
* `FloerAnalysis.Stab.StabSetup.exists_model_orbits`: the model, at any number of basepoints.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PointedDiagram

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}

/-- The discs of index one up to translation, of multiplicity at most the level at the basepoint. -/
@[reducible] def StabSetup.LowDiscs (S : StabSetup D A J) (x y : D.Generator) : Type _ :=
  {n : Degeneration.Disc D.lower D.upper J x y //
    ∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) n.1.1 k →
      (k : WithTop ℤ) ≤ S.level}

/-- The path has, up to the level, finitely many discs of index one up to translation and only
regular non-constant discs of index at most one. -/
structure StabSetup.HasRegularDiscs [Fact (1 ≤ (3 : ℝ≥0∞))] (S : StabSetup D A J) : Prop where
  /-- The discs of index one are finitely many. -/
  finite : ∀ x y : D.Generator, Finite (S.LowDiscs x y)
  /-- The non-constant discs are regular. -/
  regular : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
      (n : WithTop ℤ) ≤ S.level) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        TR.IsRegularDisc 3 J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u

/-- Without a level these are the regular low discs. -/
theorem StabSetup.hasRegularDiscs_of_hasRegularLowDiscs [Fact (1 ≤ (3 : ℝ≥0∞))]
    (S : StabSetup D A J) (hJ : MinusContinuation.HasRegularLowDiscs 3 J) : S.HasRegularDiscs :=
  ⟨fun x y => @Subtype.finite _ (hJ.finite x y) _, fun x y φ μ h h1 _ => hJ.regular x y φ μ h h1⟩

/-- Such a path has no non-constant disc of index below one up to the level. -/
theorem StabSetup.HasRegularDiscs.one_le_index [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ : S.HasRegularDiscs)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
      (n : WithTop ℤ) ≤ S.level)
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ z z', u z ≠ u z') : 1 ≤ μ := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  by_contra hlt
  have hempty := (TR.regular_moduli hp ENNReal.ofNat_ne_top
    (A.hasDiscIndex hp ENNReal.ofNat_ne_top) (TR.hasSmoothDiscs A x y) (J := ⟨J, S.good.1⟩)
    (fun v hv => hJ.regular x y φ μ hμ (by omega) hlev v hv.1 hv.2) hμ).1 (by omega)
  exact eq_empty_iff_forall_notMem.1 hempty u ⟨hu, hne⟩

/-- **The discs of index at most one fit**, for short parameters, when their orbits of index one
are finitely many. -/
theorem StabSetup.eventually_fit_discs [Fact (1 ≤ (3 : ℝ≥0∞))] (S : StabSetup D A J)
    (hJ : S.HasRegularDiscs)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ x : D.Generator, S.IsFit O t x.1) ∧
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
          (n : WithTop ℤ) ≤ S.level) →
        ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ z, S.IsFit O t (v z) := by
  have := D.finite_generator
  have := fun x y : D.Generator => hJ.finite x y
  let N : Type _ := Σ x : D.Generator, Σ y : D.Generator, S.LowDiscs x y
  have : Finite N := inferInstance
  let rep : N → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => n.2.2.1.2.2.choose
  have hrep : ∀ n : N, rep n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) n.1.1 n.2.1.1 n.2.2.1.1.1 ∧
        n.2.2.1.2.1 = {f | IsTranslate (rep n) f} :=
    fun n => n.2.2.1.2.2.choose_spec
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set R : Set (SymmetricProductSpace D.Surface D.d) :=
    (range fun x : D.Generator => x.1) ∪ ⋃ n : N, range (rep n) with hR
  have hRc : IsCompact R :=
    (finite_range _).isCompact.union (isCompact_iUnion fun n => isCompact_range (rep n).continuous)
  have hRx : ∀ x ∈ R, S.coord.point 0 ∈ points x → x ∈ S.crossings := by
    rintro x (⟨g, rfl⟩ | hx) hp
    · refine absurd hp (notMem_points_of_mem_torus (fun k h => ?_) g.2.1)
      exact Set.disjoint_left.1 S.disjoint (S.coord.point_mem 0)
        (Or.inl (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    · obtain ⟨n, z, rfl⟩ := mem_iUnion.1 hx
      exact S.mem_crossings_of_mem_range n.2.2.1.1.2 le_rfl n.2.2.2 (hrep n).1 hp
  filter_upwards [S.eventually_isFit_of_isCompact hO hξ hRc hRx] with t ht
  refine ⟨fun x => ht _ (Or.inl ⟨x, rfl⟩), fun x y φ μ hμ hμ1 hlev v hv z => ?_⟩
  by_cases hne : ∃ z z', v z ≠ v z'
  · obtain rfl : μ = 1 := le_antisymm hμ1
      (hJ.one_le_index hlev hμ hv hne)
    let n : N := ⟨x, y, ⟨⟨φ, hμ⟩, {f | IsTranslate v f}, Exists.intro v ⟨hv, rfl⟩⟩, hlev⟩
    have hvn : v ∈ {f | IsTranslate (rep n) f} := by
      rw [← (hrep n).2]
      exact IsTranslate.refl v
    obtain ⟨r, hr, hrv⟩ := hvn
    refine ht _ (Or.inr (mem_iUnion.2 ⟨n, diskTranslation r hr z, ?_⟩))
    exact (hrv z _ ((eq_diskTranslation_iff hr z _).1 rfl)).symm
  · push Not at hne
    rw [hne z ⟨-Complex.I, by simp⟩, hv.2.1.1 _ rfl]
    exact ht _ (Or.inl ⟨x, rfl⟩)

variable {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- The images of the translates of a disc are the translates of its image. -/
theorem image_neckImage_orbit {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) :
    neckImage Θ '' {f | IsTranslate v f} = {g | IsTranslate (neckImage Θ v) g} := by
  have hf : ∀ f, IsTranslate v f → ∀ z, sumTuple (f z) (AngleTorus.mk 1 1) ∈ Θ.source := by
    rintro f ⟨r, hr, hrf⟩ z
    rw [hrf z _ ((eq_diskTranslation_iff hr z _).1 rfl)]
    exact hv _
  ext g
  constructor
  · rintro ⟨f, hfv, rfl⟩
    obtain ⟨r, hr, hrf⟩ := hfv
    exact ⟨r, hr, fun z z' hz => by
      rw [neckImage_apply (hf f ⟨r, hr, hrf⟩), neckImage_apply hv, hrf z z' hz]⟩
  · rintro ⟨r, hr, hrg⟩
    have hfv : IsTranslate v (v.comp (diskTranslation r hr)) := ⟨r, hr, fun z z' hz => by
      rw [ContinuousMap.comp_apply, (eq_diskTranslation_iff hr z z').2 hz]⟩
    refine ⟨_, hfv, ContinuousMap.ext fun z => ?_⟩
    rw [neckImage_apply (hf _ hfv), ContinuousMap.comp_apply,
      hrg z _ ((eq_diskTranslation_iff hr z _).1 rfl), neckImage_apply hv]

/-- The map of the discs is injective on those in the domain. -/
theorem neckImage_injective
    {v v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (hv' : ∀ z, sumTuple (v' z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (he : neckImage Θ v = neckImage Θ v') : v = v' := by
  refine glueDisk_injective (disjoint_sumOld D.Surface) (c := Sum.inr (AngleTorus.mk 1 1)) ⟨_, rfl⟩
    (fun _ _ _ => mem_sumOld_source _) (fun _ _ _ => mem_sumOld_source _)
    (ContinuousMap.ext fun z => ?_)
  show crossDisc v z = crossDisc v' z
  rw [crossDisc_apply, crossDisc_apply]
  refine Θ.injOn (hv z) (hv' z) ?_
  rw [← neckImage_apply hv, ← neckImage_apply hv', he]

variable (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
  (hfit : (∀ x : D.Generator, S.IsFit O t x.1) ∧
    ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
        (n : WithTop ℤ) ≤ S.level) →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ z, S.IsFit O t (v z))
  (hconf : ∀ (x y : (modelDiagram D c hc hdis).Generator)
    (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
    (∀ n : ℤ, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w S.index)) φ n →
        (n : WithTop ℤ) ≤ S.level) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ, ∀ z, u z ∈ Θ.target)

include hM hfit

/-- An old disc of index at most one gives a disc of the model of the same index and the same
multiplicities at the basepoints. -/
theorem IsNeckModel.exists_class_neckImage {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
      (n : WithTop ℤ) ≤ S.level)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    (∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) ∧
    ∃ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1,
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ μ ∧
      (∀ i n, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper)
        (oldMap c (D.w i)) ψ n ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n) ∧
      neckImage Θ v ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ := by
  have hs : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source := fun z =>
    IsNeckModel.sumTuple_mem_source S hM (hfit.2 x y φ μ hμ hμ1 hlev v hv z)
  obtain ⟨-, hW, rfl, hol⟩ := hv
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower
    (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses
    (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hs hW⟩ :
      WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper))
        (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
  obtain ⟨rfl, hn⟩ := hM.index_and_multiplicity_neckImage hs hW hμ hν
  exact ⟨hs, _, hν, hn, hM.isPath.1, _, rfl, hM.isHolomorphicDisk_neckImage hs hol⟩

include hconf

/-- A disc of the model of index at most one comes from an old disc of the same index and the
same multiplicities at the basepoints. -/
theorem IsNeckModel.exists_disc_of_model {x y : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1} {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) (hν1 : ν ≤ 1)
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w S.index)) ψ n →
        (n : WithTop ℤ) ≤ S.level)
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ∧
      (∀ i n, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper)
        (oldMap c (D.w i)) ψ n ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n) ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ ∧
      (∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) ∧ neckImage Θ v = u := by
  have hmem := hconf _ _ ψ ν hν hν1 hlev u hu
  obtain ⟨-, hW', hcl, hol'⟩ := hu
  obtain ⟨v, hW, hol, hs, he⟩ := hM.exists_eq_neckImage hW' hol' hmem
    (IsNeckModel.sumTuple_mem_source S hM (hfit.1 x))
    (IsNeckModel.sumTuple_mem_source S hM (hfit.1 y))
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1)
  subst he
  subst hcl
  obtain ⟨rfl, hn⟩ := hM.index_and_multiplicity_neckImage hs hW hμ hν
  exact ⟨_, v, hμ, hn, ⟨S.good.1.1, hW, rfl, hol⟩, hs, rfl⟩

/-- **The orbits of index one correspond**, for each condition on the multiplicities at the
basepoints. -/
theorem IsNeckModel.bijOn_orbits (x y : D.Generator) (Q : (Fin D.k → ℤ → Prop) → Prop)
    (hQ : ∀ M, Q M → ∀ n : ℤ, M S.index n → (n : WithTop ℤ) ≤ S.level) :
    BijOn (fun O => neckImage Θ '' O)
      {o | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          Q (fun i => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ) ∧
          o ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ}
      {o | ∃ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1,
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) ψ 1 ∧
          Q (fun i => IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) ψ) ∧
          o ∈ unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
            (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ} := by
  have hs : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {v}, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w S.index) φ n →
        (n : WithTop ℤ) ≤ S.level) →
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ →
      ∀ f, IsTranslate v f → ∀ z, sumTuple (f z) (AngleTorus.mk 1 1) ∈ Θ.source := by
    rintro φ v hμ hl hv f ⟨r, hr, hrf⟩ z
    rw [hrf z _ ((eq_diskTranslation_iff hr z _).1 rfl)]
    exact (hM.exists_class_neckImage hfit hμ le_rfl hl hv).1 _
  refine ⟨?_, ?_, ?_⟩
  · rintro - ⟨φ, hμ, hφQ, v, hv, rfl⟩
    obtain ⟨hvs, ψ, hψ, hn, hu⟩ := hM.exists_class_neckImage hfit hμ le_rfl (hQ _ hφQ) hv
    exact ⟨ψ, hψ, (funext fun i => funext fun n => propext
        (hn i n)) ▸ hφQ, _, hu, image_neckImage_orbit hvs⟩
  · rintro - ⟨φ, hμ, hφQ, v, hv, rfl⟩ - ⟨φ', hμ', hφQ', v', hv', rfl⟩ he
    refine Subset.antisymm (fun f hf => ?_) fun f hf => ?_
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 he (neckImage Θ f)).1 ⟨f, hf, rfl⟩
      exact neckImage_injective (hs hμ' (hQ _ hφQ') hv' g hg) (hs hμ (hQ _ hφQ) hv f hf) hgf ▸ hg
    · obtain ⟨g, hg, hgf⟩ := (Set.ext_iff.1 he (neckImage Θ f)).2 ⟨f, hf, rfl⟩
      exact neckImage_injective (hs hμ (hQ _ hφQ) hv g hg) (hs hμ' (hQ _ hφQ') hv' f hf) hgf ▸ hg
  · rintro - ⟨ψ, hψ, hψQ, u, hu, rfl⟩
    obtain ⟨φ, v, hμ, hn, hv, hvs, rfl⟩ :=
      hM.exists_disc_of_model hfit hconf hψ le_rfl (hQ _ hψQ) hu
    exact ⟨_, ⟨φ, hμ, (funext fun i => funext fun n => propext (hn i n)).symm ▸ hψQ, v, hv, rfl⟩,
      image_neckImage_orbit hvs⟩

/-- **The discs of the model up to the level are regular.** -/
theorem IsNeckModel.isRegularDisc_of_model [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ : S.HasRegularDiscs)
    (x' y' : (modelDiagram D c hc hdis).Generator)
    (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x'.1 y'.1) (ν : ℤ)
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) (hν1 : ν ≤ 1)
    (hlev : ∀ n : ℤ, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w S.index)) ψ n →
        (n : WithTop ℤ) ≤ S.level)
    (u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x'.1 y'.1 ψ)
    (hne : ∃ z z', u z ≠ u z') :
    TR.IsRegularDisc 3 J' (TR.lowerTorus (modelDiagram D c hc hdis))
      (TR.upperTorus (modelDiagram D c hc hdis)) x'.1 y'.1 u := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨φ, v, hμ, hn, hv, hs, rfl⟩ := hM.exists_disc_of_model hfit hconf hν hν1 hlev hu
  obtain ⟨z, z', hzz⟩ := hne
  have hvne : ∃ z z', v z ≠ v z' := ⟨z, z', fun h => hzz <| (neckImage_apply hs z).trans
    ((congrArg (fun w => Θ (sumTuple w (AngleTorus.mk 1 1))) h).trans
      (neckImage_apply hs z').symm)⟩
  have hreg := hJ.regular x y φ ν hμ hν1 (fun n h => hlev n ((hn _ n).2 h)) v hv hvne
  obtain ⟨φ₁, hφ₁⟩ := exists_crossingCoord_sum (X := D.Surface)
  have hc' := torusCircles_subset_crossNbhd (η := 1) one_pos
  have hglue := isRegularDisc_glueDisk (J' := sumPath J) hp ENNReal.ofNat_ne_top
    (contMDiffOn_sumOld D.Surface).1 (contMDiffOn_sumOld D.Surface).2
    (IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1))
    ((disjoint_sumOld _).mono_right (image_subset_range _ _)) hφ₁
    (image_mono hc'.1) (image_mono hc'.2)
    (fun _ _ _ => mem_sumOld_source _) (fun _ _ _ => mem_sumOld_source _)
    (Tα := torus (sumCurves D D.lower torusLower))
    (Tβ := torus (sumCurves D D.upper torusUpper)) rfl rfl S.good.1.1
    (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData S.good.1 hz)
    (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData S.good.1 hz)
    (isSplit_sumPath (image_subset_range _ _))
    (fun s hs _ _ z _ => scaleToI_one_of_isPath S.good.1 hs z)
    (fun _ _ => mem_sumOld_source _) (fun _ _ => mem_sumOld_source _)
    (fun _ _ _ => mem_sumOld_source _) hreg
  have := TR.isRegularDisc_of_intertwines hp ENNReal.ofNat_ne_top hM.contMDiffOn
    hM.contMDiffOn_symm hM.intertwines hM.lower_iff hM.upper_iff
    (fun z => show crossDisc v z ∈ Θ.source by rw [crossDisc_apply]; exact hs z)
    (IsNeckModel.sumTuple_mem_source S hM (hfit.1 x))
    (IsNeckModel.sumTuple_mem_source S hM (hfit.1 y)) hglue (neckImage Θ v) fun z => by
      show neckImage Θ v z = Θ (crossDisc v z)
      rw [crossDisc_apply]
      exact neckImage_apply hs z
  rw [hM.map_generator x, hM.map_generator y] at this
  exact this

/-- **The discs of index at most one of the model are regular and finitely many**, without a
level. -/
theorem IsNeckModel.hasRegularLowDiscs [Fact (1 ≤ (3 : ℝ≥0∞))] (htop : S.level = ⊤)
    (hJ : MinusContinuation.HasRegularLowDiscs 3 J) :
    MinusContinuation.HasRegularLowDiscs 3 J' := by
  refine ⟨fun x' y' => ?_, fun x' y' ψ ν hν hν1 u hu hne =>
    hM.isRegularDisc_of_model hfit hconf (S.hasRegularDiscs_of_hasRegularLowDiscs hJ) x' y' ψ ν
      hν hν1 (fun _ _ => htop ▸ le_top) u hu hne⟩
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨e⟩ := nonempty_sigma_equiv (J := J) (Tα := torus (range ∘ D.lower))
    (Tβ := torus (range ∘ D.upper)) (x := x.1) (y := y.1)
    (fun φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
  obtain ⟨e'⟩ := nonempty_sigma_equiv (J := J')
    (Tα := torus (range ∘ (modelDiagram D c hc hdis).lower))
    (Tβ := torus (range ∘ (modelDiagram D c hc hdis).upper))
    (x := (modelGenerator hc hdis x).1) (y := (modelGenerator hc hdis y).1)
    (fun ψ => IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ 1)
  have hb := hM.bijOn_orbits hfit hconf x y (fun _ => True) fun _ _ _ _ => htop ▸ le_top
  simp only [true_and] at hb
  exact @Finite.of_equiv _ _ (hJ.finite x y) ((e.trans hb.equiv).trans e'.symm)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- **A model from long necks.**  When long neck models exist at a point, their discs of index at
most one are confined and those of the old path are regular and finitely many, some model near the
point has a path of data whose discs of index at most one are regular and whose orbits of index
one correspond to the old ones, with all multiplicities at the basepoints. -/
theorem StabSetup.exists_model_orbits [Fact (1 ≤ (3 : ℝ≥0∞))] (S : StabSetup D A J)
    (htop : S.level = ⊤) (hJ : MinusContinuation.HasRegularLowDiscs 3 J) (hmodels : S.HasNeckModels)
    (hconfined : S.HasConfinedDiscs) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)),
      (c.coord 0).source ⊆ (S.coord.coord 0).source ∧
      c.point 0 ∈
        connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) ∧
      A'.IsPath J' ∧ MinusContinuation.HasRegularLowDiscs 3 J' ∧
      ∀ (x y : D.Generator) (Q : (Fin D.k → ℤ → Prop) → Prop),
        Nonempty ({o | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            x.1 y.1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          Q (fun i => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ) ∧
          o ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ} ≃
        {o | ∃ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1,
          IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
              (range ∘ (modelDiagram D c hc hdis).upper) ψ 1 ∧
            Q (fun i => IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
              (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) ψ) ∧
            o ∈ unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
              (torus (range ∘ (modelDiagram D c hc hdis).lower))
              (torus (range ∘ (modelDiagram D c hc hdis).upper))
              (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ}) := by
  obtain ⟨B, K, χ, O, -, -, hχ, hO, hξ, hev⟩ := hmodels
  obtain ⟨t, ⟨c, hc, hdis, β, A', J', Θ, hM⟩, hconf, hfit⟩ :=
    (hev.and ((hconfined B K χ O hχ hO hξ).and
      (S.eventually_fit_discs (S.hasRegularDiscs_of_hasRegularLowDiscs hJ) hO hξ))).exists
  have hconf := hconf c hc hdis β A' J' Θ hM
  exact ⟨c, hc, hdis, A', J', fun q hq => ((hM.shrunk.mem_source q).1 hq).1,
    hM.point_eq ▸ S.source_subset (S.coord.point_mem 0), hM.isPath,
    hM.hasRegularLowDiscs hfit hconf htop hJ,
    fun x y Q => ⟨(hM.bijOn_orbits hfit hconf x y Q fun _ _ _ _ => htop ▸ le_top).equiv⟩⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
