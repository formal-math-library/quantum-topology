/-
Changes of the analytic data carry the classes on the windows of a frame.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StretchedMap
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.MatchedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Frame
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Relation
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Perturbation
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Changes of the analytic data

A move that keeps the circles of a diagram keeps the classes on the generators with a point in each
of given sets, if it keeps the generators.  The continuation map of another path of structures
counts strips, which do not leave the windows of a frame.

## Main results

* `FurtherProofs.ContactClass.leadsAlong_of_isImage`: other records of one diagram.
* `FurtherProofs.ContactClass.leadsAlong_of_joined`: changes through regular choices.
* `FurtherProofs.ContactClass.leadsAlong_of_diagram_eq`: changes of the path.
-/

open Set Function FloerAnalysis FloerAnalysis.HS HeegaardFloer Manifold3 StatementNotions
  FurtherProofs.FloerNaturality FurtherTheory.FloerNaturality
open FloerAnalysis.AnalyticBridge (pointed data)
open Complex (I)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

/-- Tuples that correspond have points in the same subsets of the manifold. -/
theorem mem_meeting_iff_of_carries {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface → D'.Surface} (hI : ∀ p, D'.inclusion (h p) = D.inclusion p)
    (W : κ → Set X.carrier) {x : D.Generator} {y : D'.Generator} (hxy : Carries h x.1 y.1) :
    y ∈ meeting D' W ↔ x ∈ meeting D W := by
  obtain ⟨p, σ, hp, hy⟩ := hxy
  refine forall_congr' fun j => ?_
  rw [← hp, ← hy]
  simp only [SymmetricProductSpace.mem_points_mk]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨_, ⟨σ i, rfl⟩, hI (p (σ i)) ▸ hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    refine ⟨_, ⟨σ.symm i, rfl⟩, ?_⟩
    simpa [hI] using hi

/-- **Another record** of the same diagram, complex structure and path. -/
theorem leadsAlong_of_isImage {f : Flavour} {n n' : FloerVertex X f s} (W : κ → Set X.carrier)
    (h : n.IsImage (BasedDiffeomorphism.id X) n') : LeadsAlong W n n' := by
  obtain ⟨m, hm, hb⟩ := exists_isTautologicalMap_id h
  refine ⟨.ofBijective m hb, .diffeomorphism _ (BasedDiffeomorphism.isIsotopicToId_id X) m hm,
    fun a ha => ?_⟩
  obtain ⟨-, k, hk, hmk⟩ := hm
  exact ha.map hmk fun x y hx hy i _ j _ => if_neg fun hxy => hy
    ((mem_meeting_iff_of_carries (congrFun hk.1.2.2.2.1) W hxy.2).2 hx)

/-- The classes on generators that correspond are matched. -/
theorem isVertexClassOn_iff_of_equiv {f : Flavour} {n n' : FloerVertex X f s}
    {T : Set n.diagram.Generator} {T' : Set n'.diagram.Generator}
    (e : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s)
    (he : ∀ x, (e x).1 ∈ T' ↔ x.1 ∈ T) {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : InducesOnHomology (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id :
      n.diagram.spinGenerators s × f.levels → n'.diagram.spinGenerators s × f.levels)) m)
    (a : n.floerGroup) : IsVertexClassOn n T a ↔ IsVertexClassOn n' T' (m a) := by
  let E := e.prodCongr (.refl f.levels)
  have hE : Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map e id :
      n.diagram.spinGenerators s × f.levels → n'.diagram.spinGenerators s × f.levels) =
      (Finsupp.domLCongr E).toLinearMap :=
    LinearMap.ext fun v => (Finsupp.equivMapDomain_eq_mapDomain E v).symm
  rw [hE] at hm
  refine isClassOn_iff hm (Finsupp.domLCongr E).bijective (fun v hv p hp => ?_) (fun w hw =>
    ⟨Finsupp.equivMapDomain E.symm w, fun p hp => ?_, ?_⟩) a
  · rw [LinearEquiv.coe_coe, Finsupp.domLCongr_apply, Finsupp.mem_support_iff,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] at hp
    have := (he _).2 (hv _ (Finsupp.mem_support_iff.2 hp))
    simpa [E] using this
  · rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hp
    exact (he p.1).1 (hw _ (Finsupp.mem_support_iff.2 hp))
  · ext p
    simp

/-- **Changes through regular choices.** -/
theorem leadsAlong_of_joined {f : Flavour} {n n' : FloerVertex X f s}
    (W : κ → Set X.carrier)
    (h : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path) :
    LeadsAlong W n n' ∧ LeadsAlong W n' n := by
  obtain ⟨k, hk, m, hmk, hb⟩ := exists_bijective_sameGenerators f h
  have hs : IsStepMap n n' (LinearEquiv.ofBijective m hb).toLinearMap :=
    .perturbation h k hk m hmk
  obtain ⟨e, he⟩ := exists_equiv_spinGenerators s hk
  rw [show sameGenerators f s k = _ from levelMap_pointCoefficient_equiv e he _] at hmk
  have key := isVertexClassOn_iff_of_equiv (T := meeting n.diagram W) (T' := meeting n'.diagram W) e
    (fun x => mem_meeting_iff_of_carries (congrFun hk.2.2.2.1) W ((he x _).2 rfl)) hmk
  refine ⟨⟨_, hs, fun a => (key a).1⟩, ⟨_, .symm _ hs, fun a ha => (key _).2 ?_⟩⟩
  rwa [← LinearEquiv.ofBijective_apply (f := m) (hf := hb), LinearEquiv.apply_symm_apply]

/-- Tuples with a point in each of the windows. -/
theorem mem_meeting_iff {D : AnalyticDiagram X.orientation}
    {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ} {x : D.Generator} :
    x ∈ meeting D (fun j => D.inclusion '' square (Ψ j)) ↔ MeetsSquares Ψ x.1 :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ =>
    D.isDiagram.complexStructure.isEmbedding.injective.mem_set_image

/-- **Strips do not leave the windows** of a frame. -/
theorem meetsSquares_of_continuationCount {D : AnalyticDiagram X.orientation}
    (hd : 0 < D.genus + 1 - 1) {Z : Set D.Surface} {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ}
    (hΨ : IsFrame Z Ψ) (hZ : D.basepoint ∈ Z) (ha : Follows Z Ψ 1 (circleSet D.lower))
    (hb : Follows Z Ψ I (circleSet D.upper)) {J J' : D.StructurePath} {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hL : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric univ J
      J' T L) {x y : D.Generator}
    (hne : continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint L x.1 y.1 0 ≠ 0)
    (hx : MeetsSquares Ψ x.1) : MeetsSquares Ψ y.1 := by
  obtain ⟨u, φ, -, hm, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
    unfold continuationCount
    rw [h0, Nat.cast_zero])
  obtain ⟨N, R, hN, hpath, hNL⟩ := exists_isPathJoining_of_isStripFamily (data D hd) hL
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain (data D hd) (x := x) (y := y) (φ := φ)
    hpath (continuationModuli_congr (K := L) (K' := fun s t => N t s)
      (fun s hs t => (hNL s hs t).symm) φ ▸ hu)
  have hca := (pointed D hd).isCurveFamily_lower
  have hcb := (pointed D hd).isCurveFamily_upper
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hj, -⟩ := exists_boundary_jumps hca hcb hf
  have hB : IsClosed (circleSet D.upper) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hcb.continuous i)).isClosed
  have hoff : (circleSet D.lower ∪ (circleSet D.upper ∪ circleSet D.upper))ᶜ =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [union_self]
    rfl
  refine hΨ.meetsSquares_lower (f := f) hca ha hB hB hb hb (fun u hu v hv => ?_)
    (fun u hu => hf0 u (hoff ▸ hu)) hZ ((hf _ ((pointed D hd).w_notMem 0) 0).1 ((hm 0).2 rfl)).symm
    ⟨s, t, hs, ht, fun k θ hk => hj k θ fun j hj => hk (.inl (mem_iUnion.2 ⟨j, hj⟩))⟩
    (fun p hp => ?_) (fun p hp => ?_) hx
  · rw [hoff] at hu hv
    exact hf.eq_of_mem_connectedComponentIn (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) hu hv
  · rw [← ht', SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact .inl (mem_iUnion.2 ⟨i, _, rfl⟩)
  · rw [← hs', SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact .inl (mem_iUnion.2 ⟨i, _, rfl⟩)

variable {n n' : FloerVertex X Flavour.hat s} {Z : Set n.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}

/-- The isomorphism of the change to another path, with the family over the strip. -/
theorem exists_isContinuationMap (n : FloerVertex X Flavour.hat s) (hg : 0 < n.diagram.genus)
    {J : n.diagram.StructurePath} (hJ : J ∈ GenericPaths n.diagram) :
    ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)
      (c : n.floerGroup →ₗ[(ZMod 2)[X]]
        FloerVertex.floerGroup { n with path := J, mem_generic := hJ }),
      IsStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.marked
        n.diagram.nearDiagonal n.diagram.metric univ n.path J T K ∧
      IsRegularStripFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) K ∧
      InducesOnHomology (continuationChainMap n.diagram Flavour.hat s K) c ∧ Bijective c := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n.diagram.genus + 1 - 1 := by simpa using hg
  have h1 := FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic
  have h2 := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  obtain ⟨T, K, hK, hreg⟩ :=
    FloerTheory.ContinuationEdge.exists_isRegularStripFamily' n.diagram hd h1.1 h1.2 h2.1 h2.2
  obtain ⟨c, hc, -, hcb⟩ := exists_bijective_of_isStripFamily (A := data n.diagram hd) rfl
    (0 : Fin 1) (by norm_num) ENNReal.ofNat_ne_top (isClassClosed_spinGenerators' hd s) Flavour.hat
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor' hd n.isAdmissible)
    (hasStrongDomainAntichain_of_isAdmissibleFor n.diagram hd n.isAdmissible)
    (isLowRegular_vertex n hd _)
    (isLowRegular_vertex { n with path := J, mem_generic := hJ } hd _) hK
    fun x _ y _ φ u hu => hreg.1 x.1 x.2 y.1 y.2 φ u hu
  exact ⟨T, K, c, hK, hreg, hc, hcb⟩

/-- **Another path** of almost complex structures. -/
theorem leadsAlong_of_diagram_eq (hg : 0 < n.diagram.genus) (h : n.diagram = n'.diagram)
    (hΨ : IsFrame Z Ψ) (hZ : n.diagram.basepoint ∈ Z)
    (ha : Follows Z Ψ 1 (circleSet n.diagram.lower))
    (hb : Follows Z Ψ I (circleSet n.diagram.upper)) :
    LeadsAlong (fun j => n.diagram.inclusion '' square (Ψ j)) n n' := by
  have key : ∀ (J : n.diagram.StructurePath) (hJ : J ∈ GenericPaths n.diagram),
      LeadsAlong (fun j => n.diagram.inclusion '' square (Ψ j)) n
        { n with path := J, mem_generic := hJ } := fun J hJ => by
    obtain ⟨T, K, c, hK, hreg, hc, hcb⟩ := exists_isContinuationMap n hg hJ
    refine ⟨.ofBijective c hcb, .continuation c ⟨T, K, hK, hreg, hc⟩, fun a ha' => ?_⟩
    rw [continuationChainMap_eq_levelMap] at hc
    refine IsVertexClassOn.map (n' := { n with path := J, mem_generic := hJ }) hc
      (fun x y hx hy i hi j hj => ?_) ha'
    have hij : i - j = 0 := by rw [show i = 0 from hi, show j = 0 from hj, sub_zero]
    rw [hij]
    by_contra hne
    exact hy (mem_meeting_iff.2 (meetsSquares_of_continuationCount (by simpa using hg) hΨ hZ ha hb
      hK hne (mem_meeting_iff.1 hx)))
  obtain ⟨D', J', hw', hadm', hJ'⟩ := n'
  dsimp only at h
  subst h
  exact key J' hJ'

end FurtherProofs.ContactClass

end
