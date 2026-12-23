/-
Holomorphic discs carried from the model of one neck to that of another.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedOrbits
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.NeckTransfer
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.OuterDomain

/-!
# Discs of two necks

The map between parts of the symmetric products of the models of two necks that carries one path to
another carries the discs in its domain to the discs in its image, with the same multiplicities at
the old points away from the neck.

## Main definitions

* `FurtherTheory.FloerNaturality.IsClassOver c₀ f ψ`: a class with given multiplicities at the old
  points away from the neck.

## Main results

* `FurtherTheory.FloerNaturality.IsNeckTransfer.nonempty_sigma_equiv`: the unparametrised discs of
  classes with given multiplicities correspond.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

variable {D : PointedDiagram} {c₀ c₁ c : BoundaryCoordinates D.Surface 1}
  {hc₁ : (c₁.coord 0).target = ball 0 4}
  {hdis₁ : Disjoint (c₁.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The class `ψ` of the model has the multiplicities `f` at the old points outside the disc of
radius two of the coordinate `c₀`. -/
def IsClassOver (c₀ : BoundaryCoordinates D.Surface 1) (f : D.Surface → ℤ)
    {x y : (modelDiagram D c hc hdis).Generator}
    (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1) : Prop :=
  ∃ g, IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g ∧
    ∀ q ∉ (c₀.coord 0).symm '' closedBall 0 2,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c q) = f q

section Over

variable {l : ℝ} (hs : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
  (hdis₀ : Disjoint (c₀.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {f : D.Surface → ℤ}
  {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
    (modelGenerator hc hdis y).1} (h : IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ)
include h

/-- Two functions that a class has as multiplicities away from the neck are equal there. -/
theorem IsClassOver.eq {f' : D.Surface → ℤ} (h' : IsClassOver (hc := hc) (hdis := hdis) c₀ f' ψ)
    (hs : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1) {q : D.Surface}
    (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2)
    (hqc : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : f q = f' q := by
  obtain ⟨g, hg, hgf⟩ := h
  obtain ⟨g', hg', hgf'⟩ := h'
  rw [← hgf q hq hqc, ← hgf' q hq hqc]
  have hqm := (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
    (notMem_source_of_notMem_disc hs hl hq) hqc).2
  exact (hg' _ hqm _).1 ((hg _ hqm _).2 rfl)

include hs hl hdis₀

/-- A class of the model over a domain of the diagram has its index, and its domains continue it. -/
theorem IsClassOver.isModelDomain_and_index_eq {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) {g : ModelSurface c → ℤ}
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g) {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) : IsModelDomain D c f g ∧ ν = μ :=
  isModelDomain_of_eq_outside hs hl hdis₀ hμ hf hν hg fun _ hq hqc =>
    (IsClassOver.eq ⟨g, hg, fun _ _ _ => rfl⟩ h hs hl (f := fun p => g (oldMap c p)) hq hqc)

/-- A class of the model over a domain of the diagram has its index. -/
theorem IsClassOver.isMaslovIndex {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ μ := by
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower
    (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses ψ
  exact (h.isModelDomain_and_index_eq hs hl hdis₀ hμ hf hg hν).2 ▸ hν

/-- A class of the diagram with the multiplicities of a class of the model away from the neck has
every domain of the diagram that the latter is over. -/
theorem IsClassOver.isDomain (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ' : ∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f →
      IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ) :
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f := by
  have hreg : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
    fun hf p hp q hq => hf.eq_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hp hq
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  exact hf'.congr (eq_of_eq_outside hs.target₀ hdis₀ (hreg hf') (hreg hf) fun q hq hqc =>
    (hφ' f' hf').eq h hs hl hq hqc)

end Over

/-- Classes on two models with the same multiplicities away from the neck have the same index. -/
theorem isMaslovIndex_of_isClassOver {l₁ l : ℝ} (hs₁ : IsShrunkCoordinate c₁ c₀ l₁)
    (hl₁ : 4 * l₁ ≤ 1) (hs : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {x y : D.Generator}
    {ψ₁ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
      (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
      (modelGenerator hc₁ hdis₁ y).1}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1}
    (h : ∀ f, IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ →
      IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f ψ₁) {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) :
    IsMaslovIndex (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower)
      (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper) ψ₁ ν := by
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨g₁, hg₁, hgg⟩ := h (fun q => g (oldMap c q)) ⟨g, hg, fun _ _ _ => rfl⟩
  obtain ⟨ν₁, hν₁, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c₁ hc₁ hdis₁).isCurveFamily_lower
    (modelDiagram D c₁ hc₁ hdis₁).isCurveFamily_upper (modelDiagram D c₁ hc₁ hdis₁).crosses ψ₁
  rwa [← index_eq_of_eq_outside hs₁ hl₁ hs hl hdis₀ hν₁ hg₁ hν hg hgg]

variable {F : MinusContinuation.DiagramPath (modelDiagram D c₁ hc₁ hdis₁)}
  {P : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {T : OpenPartialHomeomorph (SymmetricProductSpace (ModelSurface c₁) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hT : IsNeckTransfer c₀ F P T)
include hT

/-- A disc in the domain joins two generators exactly when its image joins the corresponding
ones. -/
theorem IsNeckTransfer.isWhitneyDisk_iff {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c₁) (D.d + 1))}
    (hu : ∀ z, u z ∈ T.source)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hv : ∀ z, v z = T (u z)) :
    IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 v ↔
      IsWhitneyDisk (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1 u := by
  have hg : ∀ (g : D.Generator) z, v z = (modelGenerator hc hdis g).1 ↔
      u z = (modelGenerator hc₁ hdis₁ g).1 := fun g z => by
    rw [hv, ← hT.map_generator]
    exact T.injOn.eq_iff (hu z) (hT.generator_mem g)
  exact and_congr (forall₂_congr fun z _ => hg x z) <|
    and_congr (forall₂_congr fun z _ => hg y z) <|
      and_congr (forall₃_congr fun z _ _ => hv z ▸ hT.lower_iff _ (hu z))
        (forall₃_congr fun z _ _ => hv z ▸ hT.upper_iff _ (hu z))

variable {l₁ l : ℝ} (hs₁ : IsShrunkCoordinate c₁ c₀ l₁) (hl₁ : 4 * l₁ ≤ 1)
  (hs : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1) {x y : D.Generator}
include hs₁ hl₁ hs hl

/-- The classes of a disc and of its image have the same multiplicities at the old points away from
the neck. -/
theorem IsNeckTransfer.isClassOver_iff {f : D.Surface → ℤ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c₁) (D.d + 1))}
    (hu : ∀ z, u z ∈ T.source)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hv : ∀ z, v z = T (u z))
    (hW : IsWhitneyDisk (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
      (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
      (modelGenerator hc₁ hdis₁ y).1 u)
    (hW' : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 v) :
    IsClassOver (hc := hc) (hdis := hdis) c₀ f
        (Quot.mk _ ⟨v, hW'⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1) ↔
      IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f
        (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
          (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
          (modelGenerator hc₁ hdis₁ y).1) := by
  have heq : ∀ z, SymmetricProductSpace.map (modelCollapse c₁ c₀) (u z) =
      SymmetricProductSpace.map (modelCollapse c c₀) (v z) := fun z => by
    rw [hv z, hT.map_modelCollapse _ (hu z)]
  constructor
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨g', hg'⟩ := exists_isDomain
      (Quot.mk _ ⟨u, hW⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1)
    exact ⟨g', hg', fun q hq hqc =>
      (domain_oldMap_eq hs₁ hl₁ hs hl hW hW' heq hg' hg hq hqc).trans (hgf q hq hqc)⟩
  · rintro ⟨g, hg, hgf⟩
    obtain ⟨g', hg'⟩ := exists_isDomain
      (Quot.mk _ ⟨v, hW'⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1)
    exact ⟨g', hg', fun q hq hqc =>
      (domain_oldMap_eq hs₁ hl₁ hs hl hW hW' heq hg hg' hq hqc).symm.trans (hgf q hq hqc)⟩

/-- **A disc in the domain is carried to a disc** with the same multiplicities. -/
theorem IsNeckTransfer.exists_carriedDisc_mem
    (hP : IsAlmostComplexPath 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P)
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
      (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
      (modelGenerator hc₁ hdis₁ y).1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c₁) (D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F
      (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
      (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
      (modelGenerator hc₁ hdis₁ y).1 ψ) (huT : ∀ z, u z ∈ T.source) :
    ∃ ψ' : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1,
      carriedDisc T u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ' ∧
      ∀ f, IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ' ↔
        IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f ψ := by
  obtain ⟨-, hW, rfl, hol⟩ := hu
  have hW' := (hT.isWhitneyDisk_iff huT (carriedDisc_apply huT)).2 hW
  exact ⟨_, ⟨hP, hW', rfl, (isHolomorphicDisk_iff_of_intertwines hT.contMDiffOn hT.contMDiffOn_symm
    hT.intertwines huT (carriedDisc_apply huT)).2 hol⟩, fun f =>
      hT.isClassOver_iff hs₁ hl₁ hs hl huT (carriedDisc_apply huT) hW hW'⟩

/-- **A disc in the image comes from a disc** with the same multiplicities. -/
theorem IsNeckTransfer.exists_eq_carriedDisc
    (hF : IsAlmostComplexPath 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F)
    {ψ' : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ') (hvT : ∀ z, v z ∈ T.target) :
    ∃ (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c₁) (D.d + 1))),
      u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1 ψ ∧
      (∀ z, u z ∈ T.source) ∧ carriedDisc T u = v ∧
      ∀ f, IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ' ↔
        IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f ψ := by
  obtain ⟨-, hW', rfl, hol⟩ := hv
  let u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c₁) (D.d + 1)) :=
    ⟨fun z => T.symm (v z), T.continuousOn_symm.comp_continuous v.continuous hvT⟩
  have huT : ∀ z, u z ∈ T.source := fun z => T.map_target (hvT z)
  have huv : ∀ z, v z = T (u z) := fun z => (T.right_inv (hvT z)).symm
  have hW := (hT.isWhitneyDisk_iff huT huv).1 hW'
  exact ⟨_, u, ⟨hF, hW, rfl, (isHolomorphicDisk_iff_of_intertwines hT.contMDiffOn
    hT.contMDiffOn_symm hT.intertwines huT huv).1 hol⟩, huT,
    ContinuousMap.ext fun z => (carriedDisc_apply huT z).trans (huv z).symm, fun f =>
      hT.isClassOver_iff hs₁ hl₁ hs hl huT huv hW hW'⟩

/-- **The unparametrised discs correspond**, in the classes with given multiplicities at the old
points away from the neck, when the discs lie in the domain and in the image. -/
theorem IsNeckTransfer.nonempty_sigma_equiv
    (hF : IsAlmostComplexPath 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F)
    (hP : IsAlmostComplexPath 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P) {f : D.Surface → ℤ}
    (hsource : ∀ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1, IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1 ψ, ∀ z, u z ∈ T.source)
    (htarget : ∀ ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1, IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ, ∀ z, u z ∈ T.target) :
    Nonempty ((Σ ψ : {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
        (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
        (modelGenerator hc₁ hdis₁ y).1 // IsClassOver (hc := hc₁) (hdis := hdis₁) c₀ f ψ},
        unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c₁ hc₁ hdis₁).d → ℂ) F
          (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).lower))
          (torus (range ∘ (modelDiagram D c₁ hc₁ hdis₁).upper)) (modelGenerator hc₁ hdis₁ x).1
          (modelGenerator hc₁ hdis₁ y).1 ψ.1) ≃
      Σ ψ : {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 // IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ},
        unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
          (modelGenerator hc hdis y).1 ψ.1) := by
  refine nonempty_sigma_equiv_of_bijOn (F := carriedDisc T) ⟨?_, ?_, ?_⟩ fun ψ hψ u hu τ hτ => ?_
  · rintro u ⟨ψ, hψ, hu⟩
    obtain ⟨ψ', hu', h⟩ := hT.exists_carriedDisc_mem hs₁ hl₁ hs hl hP hu (hsource ψ hψ u hu)
    exact ⟨ψ', (h f).2 hψ, hu'⟩
  · rintro u ⟨ψ, hψ, hu⟩ u' ⟨ψ', hψ', hu'⟩ he
    exact eq_of_carriedDisc_eq (hsource ψ hψ u hu) (hsource ψ' hψ' u' hu') he
  · rintro v ⟨ψ', hψ', hv⟩
    obtain ⟨ψ, u, hu, -, rfl, h⟩ :=
      hT.exists_eq_carriedDisc hs₁ hl₁ hs hl hF hv (htarget ψ' hψ' v hv)
    exact ⟨u, ⟨ψ, (h f).1 hψ', hu⟩, rfl⟩
  · exact carriedDisc_comp (hsource ψ hψ u hu) _

end FurtherTheory.FloerNaturality

end
