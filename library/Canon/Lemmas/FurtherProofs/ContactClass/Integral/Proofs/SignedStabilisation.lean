/-
Stabilisations with long necks have isomorphisms over the integers.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PathChange
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StabilisationClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StretchedCopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GoodEdge

/-!
# Stabilisations over the integers

At a disc with long necks to vertices of some kind a stabilisation leads to one of these vertices.
Every system of orientations of the diagram induces one at that vertex, and every system there is
induced; the maps of the stabilisation for these systems are isomorphisms over the integers.  They
restrict to the subcomplexes on sets of generators which are given by points of the manifold on the
circles and which no domain leaves.

## Main results

* `FurtherProofs.ContactClass.mem_points_iff_of_appendsCrossing`: the points on the old circles.
* `FurtherProofs.ContactClass.exists_isSignedStabilisationMap`: the isomorphisms.
-/

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality.Placement
open FloerAnalysis.AnalyticBridge (IsRegular)
open Supplements.ContactIndependence (OrientsImages isStabilisedOrientation_of_orientsImages)
open FurtherProofs.FloerNaturality (HasLongNecks)
open StatementNotions (IsSignedStripCount)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **The points on the old circles** of a generator with the crossing appended are the old ones. -/
theorem mem_points_iff_of_appendsCrossing {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath} {K : StabilisationDatum D J}
    {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hp : K.IsPlacedBy ε D' J' h)
    {x : D.Generator} {y : D'.Generator} (hxy : K.AppendsCrossing ε h x.1 y.1) {q : D.Surface}
    (hq : q ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :
    q ∈ SymmetricProductSpace.points x.1 ↔
      ∃ q' ∈ SymmetricProductSpace.points y.1, D'.inclusion q' = D.inclusion q := by
  obtain ⟨p, σ, hpx, hpy⟩ := hxy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hold, -⟩ := hp
  have hι' := D'.isDiagram.complexStructure.isEmbedding.injective
  rw [← hpx, ← hpy]
  simp only [SymmetricProductSpace.mem_points_mk]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, ⟨σ.symm (some i), rfl⟩, ?_⟩
    rw [← hold _ (notMem_disc hq)]
    simp [joinTuple]
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    rw [← hold _ (notMem_disc hq)] at hi
    have h1 := h.injective (hι' hi)
    cases hσ : σ i with
    | none =>
      simp only [joinTuple, hσ, Option.elim_none] at h1
      exact absurd h1.symm (oldPart_ne_newPart hq (Or.inl crossing_mem.1))
    | some l =>
      simp only [joinTuple, hσ, Option.elim_some] at h1
      obtain ⟨a, ha, hax⟩ := x.2.1
      obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hpx.symm)
      exact ⟨l, (K.oldPart ε).injOn (mem_oldPart_source
        (Or.inl (mem_iUnion.2 ⟨π l, by rw [hπ]; exact ha (π l)⟩))) (mem_oldPart_source hq) h1⟩

/-- **The isomorphism of a stabilisation** for a system of orientations and one that it induces with
the old signed counts.  It restricts to subcomplexes on sets of generators that are given by points
on the old circles. -/
theorem exists_isSignedStabilisationMap_of_counts {n n' : FloerVertex X Flavour.hat s}
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {hε : ε ∈ Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ n'.diagram.Surface}
    (hg : n'.diagram.genus = n.diagram.genus + 1) (hp : K.IsPlacedBy ⟨ε, hε⟩ n'.diagram J' h)
    {hd' : 0 < n'.diagram.genus + 1 - 1} (hJ' : IsRegular n'.diagram hd' J')
    {F : n.diagram.SymProduct → n'.diagram.SymProduct}
    (hF : ∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∉ K.chart.symm '' closedBall 0 1) →
      K.AppendsCrossing ⟨ε, hε⟩ h x (F x))
    {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
    (ho : OrientsImages F (complexStructurePath n.diagram.SymProduct)
      (complexStructurePath n'.diagram.SymProduct) o o')
    (hc : ∀ (x y : n.diagram.spinGenerators s) (x' y' : n'.diagram.spinGenerators s),
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 x'.1.1 → K.AppendsCrossing ⟨ε, hε⟩ h y.1.1 y'.1.1 →
        orientedCount o' J' x' y' 0 = orientedCount o n.path x y 0) :
    ∃ (σ : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology o' J' Flavour.hat (n'.diagram.spinGenerators s))
      (c : n'.diagram.integralHomology o' J' Flavour.hat (n'.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology o' n'.path Flavour.hat (n'.diagram.spinGenerators s)),
      IsSignedStabilisationMap K ε J' o o' σ.toLinearMap ∧
      IsSignedStripCount o' J' n'.path c.toLinearMap ∧
      ∀ {ι : Type*} [Preorder ι] {T : ι → Set n.diagram.Generator}
        {T' : ι → Set n'.diagram.Generator}, Monotone T → Monotone T' →
        (∀ i, IsAbsorbing n'.diagram (T' i)) →
        (∀ i x y, (∀ q ∈ (⋃ i, range (n.diagram.lower i)) ∪ ⋃ i, range (n.diagram.upper i),
          q ∈ SymmetricProductSpace.points x.1 ↔ ∃ q' ∈ SymmetricProductSpace.points y.1,
            n'.diagram.inclusion q' = n.diagram.inclusion q) → (x ∈ T i ↔ y ∈ T' i)) →
        RestrictsTo (fun i => {x : n.diagram.spinGenerators s | x.1 ∈ T i})
          (fun i => {y : n'.diagram.spinGenerators s | y.1 ∈ T' i}) (σ.trans c) := by
  have h1 : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s),
      K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1 → signedPointCoefficient
        (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) (fun _ _ => 1) x y 0 = 1 :=
    fun x y hxy => if_pos ⟨rfl, hxy⟩
  have h0 : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (k : ℤ),
      ¬(k = 0 ∧ K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) → signedPointCoefficient
        (fun (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) =>
          K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1) (fun _ _ => 1) x y k = 0 :=
    fun x y k hk => if_neg hk
  obtain ⟨σ, hσ⟩ := exists_inducesOnHomology_of_appendsCrossing hp hc h1 h0
  obtain ⟨c, hcount, hcT⟩ := exists_isSignedStripCount hd' n'.isAdmissible hJ'
    (FloerTheory.GenericPaths.isRegular_of_mem hd' n'.mem_generic) o'
  refine ⟨σ, c, ⟨hg, hε, h, hp, isStabilisedOrientation_of_orientsImages hF ho, hσ⟩, hcount,
    fun {ι _ T T'} hT hT' habs hTT => ?_⟩
  have h2 : RestrictsTo (fun i => {x : n.diagram.spinGenerators s | x.1 ∈ T i})
      (fun i => {y : n'.diagram.spinGenerators s | y.1 ∈ T' i}) σ :=
    restrictsTo_of_appendsCrossing hp h1 h0 hσ (fun _ _ hij _ hx => hT hij hx)
      (fun _ _ hij _ hx => hT' hij hx) fun i x y hxy => hTT i x.1 y.1 fun q hq =>
        mem_points_iff_of_appendsCrossing hp hxy hq
  exact h2.trans (hcT hT' habs)

/-- **Stabilisations over the integers.**  At a disc with long necks to vertices with a property a
stabilisation leads to one of them by isomorphisms, for every system of orientations at either end.
They restrict to subcomplexes on sets of generators that are given by points on the old circles. -/
theorem exists_isSignedStabilisationMap {m : FloerVertex X Flavour.hat s}
    {z : OpenPartialHomeomorph m.diagram.Surface ℂ} {P : FloerVertex X Flavour.hat s → Prop}
    (hg : 0 < m.diagram.genus) (h : HasLongNecks m z P) :
    ∃ (m' : FloerVertex X Flavour.hat s) (K : StabilisationDatum m.diagram m.path) (ε : ℝ)
      (J' : m'.diagram.StructurePath), P m' ∧ K.IsGeneralPosition s ∧ IsLongNeck K ε s J' ∧
      Relator.BiTotal fun (o : m.diagram.Orientations) (o' : m'.diagram.Orientations) =>
        ∃ (σ : m.diagram.integralHomology o m.path Flavour.hat (m.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
            m'.diagram.integralHomology o' J' Flavour.hat (m'.diagram.spinGenerators s))
          (c : m'.diagram.integralHomology o' J' Flavour.hat (m'.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
            m'.diagram.integralHomology o' m'.path Flavour.hat (m'.diagram.spinGenerators s)),
          IsSignedStabilisationMap K ε J' o o' σ.toLinearMap ∧
          IsSignedStripCount o' J' m'.path c.toLinearMap ∧
          ∀ {ι : Type*} [Preorder ι] {T : ι → Set m.diagram.Generator}
            {T' : ι → Set m'.diagram.Generator}, Monotone T → Monotone T' →
            (∀ i, IsAbsorbing m'.diagram (T' i)) →
            (∀ i x y, (∀ q ∈ (⋃ i, range (m.diagram.lower i)) ∪ ⋃ i, range (m.diagram.upper i),
              q ∈ SymmetricProductSpace.points x.1 ↔ ∃ q' ∈ SymmetricProductSpace.points y.1,
                m'.diagram.inclusion q' = m.diagram.inclusion q) → (x ∈ T i ↔ y ∈ T' i)) →
            RestrictsTo (fun i => {x : m.diagram.spinGenerators s | x.1 ∈ T i})
              (fun i => {y : m'.diagram.spinGenerators s | y.1 ∈ T' i}) (σ.trans c) := by
  obtain ⟨hzm, hz, hdisj, hnear, -, hgen, hreg, hε⟩ := h
  have hd : 0 < m.diagram.genus + 1 - 1 := by omega
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd m.mem_generic
  obtain ⟨ε, ⟨m', hd', J', hP, ⟨e, hε4, h, hp⟩, hlong, hr'⟩, hε16, hsig⟩ := (hε.and_eventually
    (eventually_hasNeckSigns hd hr hzm hz hdisj hnear hreg)).exists
  obtain ⟨F, hF, hl, hl'⟩ := exists_partners (ε := ⟨ε, hε4⟩) hd hd' hε16 e hp m.isAdmissible
    m'.isAdmissible hr hr' hsig
  exact ⟨m', steepDatum hzm hz hdisj hnear m.mem_generic.1, ε, J', hP, hgen, hlong,
    fun o => (hl o).imp fun _ h => exists_isSignedStabilisationMap_of_counts e hp hr' hF h.1 h.2,
    fun o' => (hl' o').imp fun _ h => exists_isSignedStabilisationMap_of_counts e hp hr' hF h.1 h.2⟩

end FurtherProofs.ContactClass

end
