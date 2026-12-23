import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceInvariant
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepShapes
import Canon.Lemmas.LanglandsTheory.UnitLocus.ColourCuts

/-!
# The cuts around a trivial step

The bundles of a chain at two cuts agree when their identification off the points extends over
them.  This is cut out by finitely many parameters, so morphisms keep it and those with injective
maps of algebras reflect it; where it holds the two cuts have one lattice.  So the first step of
two is trivial when it is a point of the unit locus, and then the first two cuts of the two steps
have one lattice: the chains of two steps over their whole with trivial first step are unique.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.2.6 and Section 3.1.

## Main definitions

* `LanglandsTheory.UnitLocus.CutsExtend`: the bundles at two cuts agree.
* `LanglandsTheory.UnitAssociative.FirstStepExtends`: the first of two steps is trivial.

## Main results

* `LanglandsTheory.UnitLocus.cutsExtend_iff_of_injective`, `LanglandsTheory.UnitLocus.CutsExtend.map`
* `LanglandsTheory.Hecke.Frame.cutLattice_eq_of_cutsExtend`: one lattice.
* `LanglandsTheory.UnitAssociative.firstStepExtends_of_cutsExtend`,
  `LanglandsTheory.UnitAssociative.firstStepExtends_of_isStep`: from a step whose cuts agree, as at
  a point of the unit locus.
* `LanglandsTheory.UnitAssociative.exists_sliceHom_of_firstStepExtends`: uniqueness in a slice.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode le_topNode)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The bundles at two cuts around all labels agree. -/
abbrev CutsExtend [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))
    (n n' : ChainNode A.operation) : Prop :=
  ∃ d : (aroundAll n' ∅).disc A.points ⟶ (aroundAll n ∅).disc A.points, d.map = 𝟙 _ ∧
    NodesAgree A (le_topNode n.isHecke n ∅) (le_topNode n.isHecke n' ∅) d

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  (hl : Function.Surjective (labelMap f.operation))
  {n n' : ChainNode A.operation} {m m' : ChainNode B.operation}
  (e : aroundAll n ∅ ≤ (aroundAll m ∅).lift f.operation)
  (e' : aroundAll n' ∅ ≤ (aroundAll m' ∅).lift f.operation)

include hl e e' in
/-- Agreement at the target is the vanishing of the parameters of agreement at the source. -/
theorem exists_finset_cutsExtend :
    ∃ T : Finset A.algebra, (CutsExtend A n n' ↔ ∀ r ∈ T, r = 0) ∧
      (CutsExtend B m m' ↔ ∀ r ∈ T, f.map.hom r = 0) := by
  obtain ⟨T, hT⟩ := exists_finset_nodesAgree A (le_topNode n.isHecke n ∅)
    (le_topNode n.isHecke n' ∅) rfl rfl rfl
  obtain ⟨dA, hdA⟩ := exists_discHom A.points (n₀ := aroundAll n ∅) (n₁ := aroundAll n' ∅) rfl rfl
  obtain ⟨dB, hdB⟩ := exists_discHom B.points (n₀ := aroundAll m ∅) (n₁ := aroundAll m' ∅) rfl rfl
  have htop : topNode n.isHecke ≤ (topNode m.isHecke).lift f.operation :=
    ⟨Set.subset_univ _, fun j _ _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩,
      fun _ _ j _ _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩⟩
  have hA := hT A (𝟙 A) (le_topNode n.isHecke n ∅) (le_topNode n.isHecke n' ∅) dA hdA
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge rfl rfl rfl
    fun j _ => ⟨j, trivial, labelMap_id j⟩
  have hB := hT B f (le_topNode m.isHecke m ∅) (le_topNode m.isHecke m' ∅) dB hdB e e' htop
    rfl rfl rfl fun j _ => (hl j).imp fun _ hi => ⟨trivial, hi⟩
  refine ⟨T, ⟨fun ⟨d, hd, h⟩ => ?_, fun h => ⟨dA, hdA, hA.2 h⟩⟩,
    ⟨fun ⟨d, hd, h⟩ => ?_, fun h => ⟨dB, hdB, hB.2 h⟩⟩⟩
  · obtain rfl : d = dA := PuncturedDiscData.Hom.ext (hd.trans hdA.symm)
    exact hA.1 h
  · obtain rfl : d = dB := PuncturedDiscData.Hom.ext (hd.trans hdB.symm)
    exact hB.1 h

include hl e e' in
/-- **Morphisms keep agreement.** -/
theorem CutsExtend.map (h : CutsExtend A n n') : CutsExtend B m m' := by
  obtain ⟨T, hA, hB⟩ := exists_finset_cutsExtend f hl e e'
  exact hB.2 fun r hr => by rw [hA.1 h r hr, map_zero]

include hl e e' in
/-- **Morphisms with injective maps of algebras reflect it.** -/
theorem cutsExtend_iff_of_injective (hf : Function.Injective f.map.hom) :
    CutsExtend A n n' ↔ CutsExtend B m m' := by
  obtain ⟨T, hA, hB⟩ := exists_finset_cutsExtend f hl e e'
  exact ⟨fun h => h.map f hl e e',
    fun h => hA.2 fun r hr => (map_eq_zero_iff _ hf).1 (hB.1 h r hr)⟩

end LanglandsTheory.UnitLocus

namespace LanglandsTheory.Hecke.Frame

open LanglandsTheory.PointsDescend

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I] {b : FrameBase X H I} {A : ChainPoint.{u, w} X (hopfGroup k H)}
  {n : ℕ} {e : Fin n → Fin n → H}

/-- **Cuts at which the bundles agree have one lattice.** -/
theorem cutLattice_eq_of_cutsExtend (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A)
    (U U' : InputSet A.operation)
    (h : UnitLocus.CutsExtend A (fullNode f.isHecke U ∅) (fullNode f.isHecke U' ∅)) :
    f.cutLattice e U' = f.cutLattice e U := by
  obtain ⟨d, hd, t, ht⟩ := h
  obtain rfl : d = 𝟙 _ := PuncturedDiscData.Hom.ext hd
  have e₁ := (f.isTorsorLattice_cutLattice e U').push (g := AlgHom.id k A.algebra)
    (AlgHom.id_comp _)
    (y := functionsTestHom X (𝟙 ((fullNode f.isHecke U ∅).disc A.points))) (yK := 𝟙 _) hc
    (by
      rw [discHom_id, algHomEquivSpec_id, functionsTestHom, CategoryTheory.Functor.map_id,
        PuncturedDiscData.testHom_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by
      rw [puncturedHom_id, algHomEquivSpec_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
    t (MapOver.idMap _ rfl) (Category.id_comp _) (ht.trans (Category.id_comp _).symm)
    (f.isTorsorLattice_cutLattice e U)
  exact (pushLattice_id rfl _ _).symm.trans e₁

/-- Framed chains with one lattice at each chosen cut have one family. -/
theorem toFamily_push_eq_of (hc : FDComod.IsComatrix (k := k) e) {J E : Type u}
    (D : LatticeConditions b.affine e J E) {B : ChainPoint.{u, w} X (hopfGroup k H)}
    (f : Frame b A) (f' : Frame b B) {U : J → InputSet A.operation} {U' : J → InputSet B.operation}
    {h : D.Satisfies f.map.hom fun j => f.cutLattice e (U j)}
    {h' : D.Satisfies f'.map.hom fun j => f'.cutLattice e (U' j)}
    {g : A.algebra →ₐ[k] B.algebra} (hg : g.comp f.map.hom = f'.map.hom)
    (hl : ∀ j, pushLattice b.affine hg (f.cutLattice e (U j)) = f'.cutLattice e (U' j)) :
    (f.toFamily D U h).push hc g = f'.toFamily D U' h' :=
  LatticeConditions.Family.eq_of hg fun j =>
    (LatticeConditions.heq_pushLattice rfl hg _).trans (heq_of_eq (hl j))

end LanglandsTheory.Hecke.Frame

namespace LanglandsTheory.UnitAssociative

open LanglandsTheory.Hecke (IsMapOver)
open LanglandsTheory.LoopFamilies
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation)
open LanglandsTheory.PointsDescend (InputSet fullNode)

/-- The cut before two steps. -/
abbrev firstCut : ChainNode (stepsOperation.{u} 1) :=
  cutBefore {a : Fin 2 | a < 0} fun _ _ h (hb : _ < 0) => h.trans hb

/-- The cut between two steps. -/
abbrev middleCut : ChainNode (stepsOperation.{u} 1) :=
  cutBefore {a : Fin 2 | a ≤ 0} fun _ _ h (hb : _ ≤ 0) => h.le.trans hb

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The first of two steps has trivial modification. -/
abbrev FirstStepExtends [IsProper X.hom] (A : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (e : stepsOperation.{u} 1 = A.operation) : Prop :=
  UnitLocus.CutsExtend A (nodeAt e firstCut) (nodeAt e middleCut)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **A step whose cuts agree is trivial.** -/
theorem firstStepExtends_of_cutsExtend {Y G : RootedChainPoint.{u, u + 1} k H X}
    (hGh : (colour G.chain.operation).isHecke = true)
    (hC : UnitLocus.CutsExtend G.chain (ChainPoint.startNode hGh) (ChainPoint.endNode hGh))
    (h : IsStep (0 : Fin 2) Y G) (e : stepsOperation.{u} 1 = Y.chain.operation) :
    FirstStepExtends Y.chain e := by
  obtain ⟨Q, S, l, m, g, hl, hm, hg⟩ := h
  obtain ⟨_, eQ, lo, hla, lm⟩ := chain_of_isMapOver hl
  obtain ⟨eS, eQ', mo, hma, mm⟩ := chain_of_isMapOver hm
  obtain ⟨eS', eG, go, hga, gm⟩ := chain_of_isMapOver hg
  have : IsIso l.chain.map := lm ▸ (eqToIso hla).isIso_hom
  have : IsIso m.chain.map := mm ▸ (eqToIso hma).isIso_hom
  have : IsIso g.chain.map := gm ▸ (eqToIso hga).isIso_hom
  have inj : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) [IsIso f], Function.Injective f.hom :=
    fun f _ => (CommAlgCat.algEquivOfIso (asIso f)).injective
  have hQh : (colour Q.chain.operation).isHecke = true := isHecke_of_eq eQ.symm rfl
  have hSh : (colour S.chain.operation).isHecke = true := isHecke_of_eq eS.symm rfl
  obtain ⟨⟨hb₁, hl₁⟩, hb₂, hl₂⟩ := below_stepSpan.{u} (0 : Fin 2)
  obtain ⟨hlQ, hs₁, he₁, -⟩ := lift_ends eS eQ' mo hb₁ hl₁ hSh hQh
  obtain ⟨hlG, hs₂, he₂, -⟩ := lift_ends eS' eG go hb₂ hl₂ hSh hGh
  obtain ⟨hl₀, hs₀, he₀⟩ := lift_stepPart (0 : Fin 2) (c := firstCut) (c' := middleCut) rfl rfl
  obtain ⟨n₀, n₁⟩ := nodeAt_endNodes eQ rfl hQh
  have hS := (UnitLocus.cutsExtend_iff_of_injective g.chain hlG hs₂.ge he₂.ge (inj _)).2 hC
  have hQ := hS.map m.chain hlQ hs₁.ge he₁.ge
  exact (UnitLocus.cutsExtend_iff_of_injective l.chain (surjective_transport e eQ lo hl₀)
    (m := ChainPoint.startNode hQh) (m' := ChainPoint.endNode hQh)
    (by rw [← n₀]; exact (lift_transport e eQ lo hs₀).ge)
    (by rw [← n₁]; exact (lift_transport e eQ lo he₀).ge) (inj _)).2 hQ

/-- **A step in the unit locus is trivial.** -/
theorem firstStepExtends_of_isStep {Y : RootedChainPoint.{u, u + 1} k H X}
    {G : (grassmannianGerbe k H X 0).obj} (hG : G ∈ UnitLocus.unitLocus k H X 0)
    (h : IsStep (0 : Fin 2) Y G.obj.point) (e : stepsOperation.{u} 1 = Y.chain.operation) :
    FirstStepExtends Y.chain e := by
  have hGh : (colour G.obj.point.chain.operation).isHecke = true := G.obj.isHecke
  refine firstStepExtends_of_cutsExtend hGh ?_ h e
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom G.obj.point.chain.points
    (n₀ := (ChainPoint.startNode hGh).around Set.univ)
    (n₁ := (ChainPoint.endNode hGh).around Set.univ) rfl rfl
  have hn := UnitLocus.nodesAgree_of_isTrivialModification hG d hd
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_nodesAgree G.obj.point.chain
    (UnitLocus.startNode_le_offPoints G.obj)
    ((ChainPoint.endNode G.obj.isHecke).around_le_offPoints Set.univ) rfl rfl rfl
  have hsub : Set.univ ⊆ labelMap (𝟙 G.obj.point.chain.operation) '' Set.univ :=
    fun j _ => ⟨j, trivial, labelMap_id j⟩
  have h0 := (hT G.obj.point.chain (𝟙 G.obj.point.chain)
    (UnitLocus.startNode_le_offPoints G.obj)
    ((ChainPoint.endNode G.obj.isHecke).around_le_offPoints Set.univ) d hd
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    rfl rfl rfl hsub).1 hn
  exact ⟨d, hd, (hT G.obj.point.chain (𝟙 G.obj.point.chain) (le_topNode hGh _ ∅)
    (le_topNode hGh _ ∅) d hd (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    ((le_topNode hGh (ChainPoint.endNode hGh) Set.univ).trans (ChainNode.lift_id _).ge)
    rfl rfl rfl hsub).2 h0⟩

section Slice

variable {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (Hecke.chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (Hecke.chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (Hecke.chainBase k H X).obj b ⟶ (Hecke.chainBase k H X).obj c),
    (Hecke.chainBase k H X).map φ ≫ w = (Hecke.chainBase k H X).map g →
      ∃! χ : b ⟶ c, (Hecke.chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {v : Hecke.ChainFibre k H X (Hecke.outputPart (stepsOperation.{u} 1))}
  {n : ℕ} {c : Fin n → Fin n → H}

omit [Algebra.FiniteType k H] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The cuts of two steps are the first, the middle and the last. -/
theorem inputs_twoSteps (U : InputSet (stepsOperation.{u} 1)) :
    U = Hecke.endpointInputs (stepsOperation.{u} 1) false ∨ U.1 = {a : Fin 2 | a ≤ 0} ∨
      U = Hecke.endpointInputs (stepsOperation.{u} 1) true := by
  by_cases h₁ : (1 : Fin 2) ∈ U.1
  · refine Or.inr (Or.inr (Subtype.ext (Set.Subset.antisymm U.2.1 ?_)))
    intro (a : Fin 2) _
    fin_cases a
    · exact U.2.2 _ _ (Translations.precedes_stepsOperation (a := 0) (b := 1) Fin.zero_lt_one) h₁
    · exact h₁
  · by_cases h₀ : (0 : Fin 2) ∈ U.1
    · refine Or.inr (Or.inl (Set.ext fun (a : Fin 2) => ?_))
      fin_cases a <;> simp [h₀, h₁]
    · refine Or.inl (Subtype.ext (Set.eq_empty_of_forall_notMem fun (a : Fin 2) ha => ?_))
      fin_cases a
      exacts [h₀ ha, h₁ ha]

omit [Algebra.FiniteType k H] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A cut under an equality of operations. -/
theorem aroundAll_nodeAt_eq {ρ σ : FactorisationOperation.{u + 1}} (e : σ = ρ)
    (h : (colour σ).isHecke = true) (c : ChainNode ρ) (U : InputSet ρ) (hU : c.inputs = U.1) :
    aroundAll (nodeAt e.symm c) ∅ = fullNode h (Hecke.inputsAt e U) ∅ := by
  subst e
  exact ChainNode.ext rfl rfl hU

omit [Algebra.FiniteType k H] in
/-- With a trivial first step the middle cut has the lattice of the first. -/
theorem cutLattice_middle_eq (hc : FDComod.IsComatrix (k := k) c)
    (y : (Hecke.OutputSlice hC hC' v).obj) (h : FirstStepExtends y.1.1 y.1.2.symm)
    (U : InputSet (stepsOperation.{u} 1)) (hU : U.1 = {a : Fin 2 | a ≤ 0}) :
    (Hecke.sliceFrame (isHecke_stepsOperation 1) y).cutLattice c
        (Hecke.inputsAt (σ := y.1.1.operation) y.1.2 U) =
      (Hecke.sliceFrame (isHecke_stepsOperation 1) y).cutLattice c
        (Hecke.inputsAt (σ := y.1.1.operation) y.1.2 (Hecke.startInputs _)) := by
  have hy := (Hecke.sliceFrame (isHecke_stepsOperation 1) y).isHecke
  have e₀ := aroundAll_nodeAt_eq y.1.2 hy firstCut (Hecke.startInputs _)
    (Set.eq_empty_of_forall_notMem fun (a : Fin 2) (ha : a < 0) => by simp at ha)
  have e₁ := aroundAll_nodeAt_eq y.1.2 hy middleCut U hU.symm
  refine Hecke.Frame.cutLattice_eq_of_cutsExtend hc _ _ _ ?_
  have key : ∀ {n n' m m' : ChainNode y.1.1.operation}, aroundAll n ∅ = m → aroundAll n' ∅ = m' →
      UnitLocus.CutsExtend y.1.1 n n' → UnitLocus.CutsExtend y.1.1 m m' := by
    rintro n n' _ _ rfl rfl hn
    exact hn
  exact key e₀ e₁ h

omit [Algebra.FiniteType k H] in
/-- Points over one algebra with one parameter have one lattice at either end. -/
theorem pushLattice_endpointInputs_eq {ρ : FactorisationOperation.{u + 1}}
    (hρ : (colour ρ).isHecke = true) {v : Hecke.ChainFibre k H X (Hecke.outputPart ρ)}
    (hc : FDComod.IsComatrix (k := k) c) (y y' : (Hecke.OutputSlice hC hC' v).obj)
    {g : y.1.1.algebra →ₐ[k] y'.1.1.algebra}
    (hg : g.comp (Hecke.sliceFrame hρ y).map.hom = (Hecke.sliceFrame hρ y').map.hom) (ε : Bool) :
    Hecke.pushLattice _ hg ((Hecke.sliceFrame hρ y).cutLattice c
        (Hecke.inputsAt (σ := y.1.1.operation) y.1.2 (Hecke.endpointInputs ρ ε))) =
      (Hecke.sliceFrame hρ y').cutLattice c
        (Hecke.inputsAt (σ := y'.1.1.operation) y'.1.2 (Hecke.endpointInputs ρ ε)) :=
  (congrArg (Hecke.pushLattice _ hg)
      (Hecke.pushLattice_sliceFrame_endpoint hρ c hc y ε).symm).trans
    ((Hecke.pushLattice_comp (AlgHom.comp_id _) hg (AlgHom.comp_id _) hg _).trans
      (Hecke.pushLattice_sliceFrame_endpoint hρ c hc y' ε))

variable {y y' : (Hecke.OutputSlice hC hC' v).obj}

omit [Algebra.FiniteType k H] in
/-- With trivial first steps points with one parameter have one lattice at every cut. -/
theorem pushLattice_cutLattice_eq (hc : FDComod.IsComatrix (k := k) c)
    {g : y.1.1.algebra →ₐ[k] y'.1.1.algebra}
    (hg : g.comp (Hecke.sliceFrame (isHecke_stepsOperation 1) y).map.hom =
      (Hecke.sliceFrame (isHecke_stepsOperation 1) y').map.hom)
    (h : FirstStepExtends y.1.1 y.1.2.symm) (h' : FirstStepExtends y'.1.1 y'.1.2.symm)
    (U : InputSet (stepsOperation.{u} 1)) :
    Hecke.pushLattice _ hg ((Hecke.sliceFrame (isHecke_stepsOperation 1) y).cutLattice c
        (Hecke.inputsAt (σ := y.1.1.operation) y.1.2 U)) =
      (Hecke.sliceFrame (isHecke_stepsOperation 1) y').cutLattice c
        (Hecke.inputsAt (σ := y'.1.1.operation) y'.1.2 U) := by
  have hend := pushLattice_endpointInputs_eq (isHecke_stepsOperation 1) hc y y' hg
  rcases inputs_twoSteps U with rfl | hU | rfl
  · exact hend false
  · exact (congrArg (Hecke.pushLattice _ hg) (cutLattice_middle_eq hc y h U hU)).trans
      ((hend false).trans (cutLattice_middle_eq hc y' h' U hU).symm)
  · exact hend true

omit [Algebra.FiniteType k H] in
/-- **Two chains of two steps with trivial first steps over one chain of the whole are
isomorphic.** -/
theorem exists_sliceHom_of_firstStepExtends (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (he : y.1.1.algebra = y'.1.1.algebra)
    (hv : (Hecke.sliceParam (Hecke.chainBase k H X) hC hC'
        (Hecke.toOutputPart (stepsOperation.{u} 1)) v y) ≫ eqToHom he =
      Hecke.sliceParam (Hecke.chainBase k H X) hC hC'
        (Hecke.toOutputPart (stepsOperation.{u} 1)) v y')
    (h : FirstStepExtends y.1.1 y.1.2.symm) (h' : FirstStepExtends y'.1.1 y'.1.2.symm) :
    ∃ φ : y ⟶ y', ChainPoint.Hom.map φ.1.1 = eqToHom he := by
  refine
    (Hecke.existsUnique_sliceHom_of_cutFamily (isHecke_stepsOperation 1) c hc htop he ?_).exists
  have hmap : (eqToHom he).hom.comp (Hecke.sliceFrame (isHecke_stepsOperation 1) y).map.hom =
      (Hecke.sliceFrame (isHecke_stepsOperation 1) y').map.hom := by
    rw [Hecke.sliceFrame_map, Hecke.sliceFrame_map]
    exact congrArg CommAlgCat.Hom.hom hv
  exact Hecke.Frame.toFamily_push_eq_of hc _ _ _ hmap fun U =>
    pushLattice_cutLattice_eq hc hmap h h' U.down

end Slice

end LanglandsTheory.UnitAssociative

end
