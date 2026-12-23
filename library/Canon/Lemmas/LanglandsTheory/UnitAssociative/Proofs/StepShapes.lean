import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.StepParts
import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames
import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions

/-!
# The shapes of the steps of translation chains

At a coordinate the unit sections of a chain of steps by cocharacters differ by their sums, so
after images along the maps to the step `i` it is a point of the Grassmannian of the shape of the
`i`-th cocharacter, at the label of the chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_grassmannianPoint_of_isStep`: the steps.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open LanglandsTheory.Hecke (topNode le_topNode IsMapOver)
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation isHecke_outputPart
  translationChain translationPoint cocharacterLoops stepsSum stepsUnit)
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitAssociative

/-- Two successive cuts differ by one cocharacter. -/
theorem stepsSum_le_sub_lt {Λ : Type u} [AddCommGroup Λ] {n : ℕ} (l : Fin n → (Λ →+ ℤ))
    (i : Fin n) :
    stepsSum l {a | a ≤ i} - stepsSum l {a | a < i} = l i := by
  classical
  rw [stepsSum, stepsSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_gt, h.not_ge]
  · simp

/-- The cut of the steps before a set closed under predecessors. -/
def cutBefore {p : ℕ} (U : Set (Fin (p + 1))) (hU : ∀ a b : Fin (p + 1), a < b → b ∈ U → a ∈ U) :
    ChainNode (stepsOperation.{u} p) where
  support := Set.univ
  punctured := ∅
  inputs := U
  isHecke := isHecke_stepsOperation p
  punctured_subset := Set.empty_subset _
  inputs_subset := fun a _ => by rw [Translations.heckeInputs_stepsOperation]; trivial
  mem_of_precedes := fun a b h => by
    obtain ⟨_, -, -, h⟩ := h
    exact hU a b h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

/-- The disc of one point off the point maps to a node, punctured somewhere, of a chain whose
labels are all at its image. -/
def pointOffHom {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (a : R ⟶ C.algebra)
    (hC : ∀ j, C.points j = testHom a ≫ x) {ρ : FactorisationOperation.{u + 1}}
    (hρ : (colour ρ).isHecke = true) [Subsingleton (Label ρ)] (j₀ : Label ρ)
    (N : ChainNode C.operation) (hN : N.punctured.Nonempty) :
    (Translations.offNode hρ).disc (fun _ => x) ⟶ N.disc C.points where
  map := a
  exists_eq q hq := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨j₀, trivial, rfl⟩, (hC j).symm⟩
  mem_punctured p hp := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    obtain ⟨j₁, hj₁⟩ := hN
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨j₁, hj₁, hC j₁⟩)

variable {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  {ρ : FactorisationOperation.{u + 1}} {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)]
  {j₀ : Label ρ} {a : R ⟶ A.algebra} {hA : ∀ j, A.points j = testHom a ≫ x} {b : R ⟶ B.algebra}
  {hB : ∀ j, B.points j = testHom b ≫ x}
  {n₀ n₁ N : ChainNode A.operation} {hn₀ : n₀ ≤ N} {hn₁ : n₁ ≤ N} {hN : N.punctured.Nonempty}
  {m₀ m₁ M : ChainNode B.operation} {hm₀ : m₀ ≤ M} {hm₁ : m₁ ≤ M} {hM : M.punctured.Nonempty}
  {z : testScheme (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode hρ).disc fun _ => x)) ⟶ hopfGroup k H}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- Images of values at the point are values at the point. -/
theorem imageMap_comp_pointOffHom (hab : a ≫ f.map = b) (hT : N ≤ M.lift f.operation) :
    imageMap f hT ≫ functionsTestHom X (pointOffHom a hA hρ j₀ N hN) ≫ z =
      functionsTestHom X (pointOffHom b hB hρ j₀ M hM) ≫ z :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (ChainPoint.functionsTestHom_comp _ _ _
    (show a ≫ (imageHom f hT).map = b by rw [imageHom_map, hab])))

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **A move is one before an image along an isomorphism of algebras**, for values at the point. -/
theorem isMove_of_image [IsIso f.map] (hab : a ≫ f.map = b) (e₀ : m₀.lift f.operation = n₀)
    (e₁ : m₁.lift f.operation = n₁) (eN : M.lift f.operation = N)
    {s : Disc A n₀ ⟶ (A.torsor n₀).tot} {hs : s ≫ (A.torsor n₀).proj = 𝟙 _}
    {t : Disc A n₁ ⟶ (A.torsor n₁).tot} {ht : t ≫ (A.torsor n₁).proj = 𝟙 _}
    (h : IsMove hm₀ hm₁ (imageSection_proj f (h := e₀.ge) (hs := hs))
      (imageSection_proj f (h := e₁.ge) (hs := ht))
      (functionsTestHom X (pointOffHom b hB hρ j₀ M hM) ≫ z)) :
    IsMove hn₀ hn₁ hs ht (functionsTestHom X (pointOffHom a hA hρ j₀ N hN) ≫ z) := by
  subst eN
  obtain ⟨c, hc, -⟩ := existsUnique_isMove hn₀ hn₁ hs ht
  have key := (isMove_image (hm₀ := hm₀) (hm₁ := hm₁) f e₀.ge e₁.ge le_rfl hc).unique h
  rw [← imageMap_comp_pointOffHom f (hA := hA) (hN := hN) hab le_rfl] at key
  have := isIso_imageMap f (n := M.lift f.operation) rfl
  rwa [(cancel_epi _).1 key] at hc

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **Images of moves by values at the point are moves by values at the point.** -/
theorem isMove_image_point (hab : a ≫ f.map = b) (e₀ : n₀ ≤ m₀.lift f.operation)
    (e₁ : n₁ ≤ m₁.lift f.operation) (eN : N ≤ M.lift f.operation)
    {s : Disc A n₀ ⟶ (A.torsor n₀).tot} {hs : s ≫ (A.torsor n₀).proj = 𝟙 _}
    {t : Disc A n₁ ⟶ (A.torsor n₁).tot} {ht : t ≫ (A.torsor n₁).proj = 𝟙 _}
    (h : IsMove hn₀ hn₁ hs ht (functionsTestHom X (pointOffHom a hA hρ j₀ N hN) ≫ z)) :
    IsMove hm₀ hm₁ (imageSection_proj f (h := e₀) (hs := hs))
      (imageSection_proj f (h := e₁) (hs := ht))
      (functionsTestHom X (pointOffHom b hB hρ j₀ M hM) ≫ z) := by
  rw [← imageMap_comp_pointOffHom f (hA := hA) (hN := hN) hab eN]
  exact isMove_image f e₀ e₁ eN h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- **A point of the Grassmannian of one point with a move by the value of `l` at a coordinate has
the shape of `l`.** -/
theorem exists_grassmannianPoint_of_move {G : RootedChainPoint.{u, u + 1} k H X}
    (hop : G.chain.operation = identity (FactorisationColour.whole 0 true))
    (h : (colour G.chain.operation).isHecke = true) {a : R ⟶ G.chain.algebra}
    (hG : ∀ j, G.chain.points j = testHom a ≫ x)
    {ϖ : discRing ((Translations.offNode hρ).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode hρ).disc fun _ => x) : Type u)ˣ}
    (hϖ : ∀ i, pointDiscIdeal ((Translations.offNode hρ).disc fun _ => x).tuple i = Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt ((Translations.offNode hρ).disc fun _ => x).tuple
      ((Translations.offNode hρ).disc fun _ => x).puncturedLabels).hom ϖ) {l : Λ →+ ℤ}
    {s₀ : Disc G.chain (aroundAll (ChainPoint.startNode h) ∅) ⟶
      (G.chain.torsor (aroundAll (ChainPoint.startNode h) ∅)).tot}
    {hs₀ : s₀ ≫ (G.chain.torsor _).proj = 𝟙 _}
    {s₁ : Disc G.chain (aroundAll (ChainPoint.endNode h) ∅) ⟶
      (G.chain.torsor (aroundAll (ChainPoint.endNode h) ∅)).tot}
    {hs₁ : s₁ ≫ (G.chain.torsor _).proj = 𝟙 _} {hne : (topNode h).punctured.Nonempty}
    (hmove : IsMove (le_topNode h _ ∅) (le_topNode h _ ∅) hs₀ hs₁
      (functionsTestHom X (pointOffHom a hG hρ j₀ (topNode h) hne) ≫
        GrassmannianPoint.cocharacterPoint P l v)) :
    ∃ A : RootedGrassmannianPoint k H X 0, A.point = G ∧ HasPositionShape A P l := by
  let A : RootedGrassmannianPoint k H X 0 := ⟨G, hop, s₀, hs₀⟩
  have hN : topNode h ≤ A.offNode :=
    ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
  let d := pointOffHom a hG hρ j₀ A.offNode (hne.imp fun _ _ => trivial)
  refine ⟨A, rfl, s₁, hs₁, 1, (PuncturedDiscData.isSubtuple d).discMap.hom ϖ,
    Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v,
    fun i => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpi⟩ := d.exists_eq i.1 i.2
    rw [← (PuncturedDiscData.isSubtuple d).map_pointDiscIdeal (i := ⟨p, hp⟩) (j := i) hpi, hϖ,
      Ideal.map_span, Set.image_singleton]
  · refine (congrArg (fun w => (PuncturedDiscData.functionsFunctor.map d).hom w) hv).trans ?_
    exact congrArg (fun g => g.hom ϖ)
      (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple d).discMap
        (PuncturedDiscData.puncturedAt_le d))
  · rw [MonObj.comp_one, one_mul, ← cocharacterPoint_comp]
    have key : discMap hN ≫ functionsTestHom X (pointOffHom a hG hρ j₀ (topNode h) hne) =
        functionsTestHom X d :=
      ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id a)
    have h' := hmove.restrict hN
    rw [← Category.assoc, key] at h'
    exact h'

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A move from equal sections is a move. -/
theorem isMove_of_eq_of_eq {C : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
    {r r' : Disc C n ⟶ (C.torsor n).tot} (e : r = r') {hr : r ≫ (C.torsor n).proj = 𝟙 _}
    {hr' : r' ≫ (C.torsor n).proj = 𝟙 _}
    {t t' : Disc C m ⟶ (C.torsor m).tot} (e' : t = t') {ht : t ≫ (C.torsor m).proj = 𝟙 _}
    {ht' : t' ≫ (C.torsor m).proj = 𝟙 _}
    {c : Disc C N ⟶ hopfGroup k H} (h : IsMove hn hm hr ht c) : IsMove hn hm hr' ht' c := by
  subst e e'
  exact h

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The move between unit sections of a chain by cocharacters at a unit from the point**, read
as a value at the point. -/
theorem isMove_loopsChain_point {ρ' : FactorisationOperation.{u + 1}}
    (hρ' : (colour ρ').isHecke = true) [Subsingleton (Label ρ')]
    (d : (Translations.offNode hρ).disc (fun _ => x) ⟶ (Translations.offNode hρ').disc fun _ => x)
    (hd : d.map = 𝟙 R)
    (v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode hρ).disc fun _ => x) : Type u)ˣ)
    (l : Fin ρ'.src.index.card → (Λ →+ ℤ)) {n m N : ChainNode ρ'} (hn : n ≤ N) (hm : m ≤ N)
    (hne : N.punctured.Nonempty) (hN : N.support ⊆ N.punctured)
    (hs : Translations.unitSectionAt (G := hopfGroup k H) (x := x) n ≫
      ((Translations.loopsChain hρ' x (cocharacterLoops P l (Units.map
        (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v))).torsor n).proj =
          𝟙 _)
    (ht : Translations.unitSectionAt (G := hopfGroup k H) (x := x) m ≫
      ((Translations.loopsChain hρ' x (cocharacterLoops P l (Units.map
        (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v))).torsor m).proj =
          𝟙 _) :
    IsMove (C := Translations.loopsChain hρ' x (cocharacterLoops P l (Units.map
        (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v))) hn hm hs ht
      (functionsTestHom X (pointOffHom (C := Translations.loopsChain hρ' x (cocharacterLoops P l
          (Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v)))
          (𝟙 R) (fun _ => Translations.eq_testHom_id_comp) hρ j₀ N hne) ≫
        GrassmannianPoint.cocharacterPoint P (stepsSum l m.inputs - stepsSum l n.inputs) v) := by
  refine Eq.mp (congrArg (IsMove _ _ _ _) ?_)
    (Translations.isMove_cocharacterLoops P hn hm hN hs ht)
  rw [cocharacterPoint_comp]
  refine congrArg (GrassmannianPoint.cocharacterPoint P _) (Units.ext ?_)
  have e : d ≫ ChainNode.discHom (Translations.disjoint_point x) (Translations.offNode_le hρ' hN) =
      pointOffHom (C := Translations.loopsChain hρ' x (cocharacterLoops P l
        (Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v)))
        (𝟙 R) (fun _ => Translations.eq_testHom_id_comp) hρ j₀ N hne :=
    PuncturedDiscData.Hom.ext ((congrArg (· ≫ 𝟙 R) hd).trans (Category.comp_id _))
  exact ConcreteCategory.congr_hom ((PuncturedDiscData.functionsFunctor.map_comp _ _).symm.trans
    (congrArg PuncturedDiscData.functionsFunctor.map e)) v.val

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The steps of a translation chain at a coordinate have the shapes of its cocharacters**, at
its label. -/
theorem exists_grassmannianPoint_of_isStep {p : ℕ}
    {ϖ : discRing ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x) : Type u)ˣ}
    (hϖ : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple i =
        Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart.{u} p)).disc fun _ => x).puncturedLabels).hom ϖ)
    (l : Fin (p + 1) → (Λ →+ ℤ)) {i : Fin (p + 1)} {Y G : RootedChainPoint.{u, u + 1} k H X}
    (hY : Y.chain = (translationChain P v l).1) (h : IsStep i Y G) :
    ∃ A : RootedGrassmannianPoint k H X 0, A.point = G ∧ HasPositionShape A P (l i) ∧
      ∃ e : R = G.chain.algebra, ∀ j, G.chain.points j = testHom (eqToHom e) ≫ x := by
  obtain ⟨Q, S, f, m, g, hf, hm, hg⟩ := h
  obtain ⟨eY, eQ, fo, hfa, fm⟩ := chain_of_isMapOver hf
  obtain ⟨eS, eQ', mo, hma, mm⟩ := chain_of_isMapOver hm
  obtain ⟨eS', eG, go, hga, gm⟩ := chain_of_isMapOver hg
  obtain ⟨C, _, _, _, _, _, _, _, _, _⟩ := Y
  change C = _ at hY
  subst hY
  let f' : ChainPoint.Hom (translationChain P v l).1 Q.chain := f.chain
  let m' : ChainPoint.Hom S.chain Q.chain := m.chain
  let g' : ChainPoint.Hom S.chain G.chain := g.chain
  have : IsIso f'.map := fm ▸ (eqToIso hfa).isIso_hom
  have : IsIso m'.map := mm ▸ (eqToIso hma).isIso_hom
  have hQh : (colour Q.chain.operation).isHecke = true := isHecke_of_eq eQ.symm rfl
  have hSh : (colour S.chain.operation).isHecke = true := isHecke_of_eq eS.symm rfl
  have hGh : (colour G.chain.operation).isHecke = true := isHecke_of_eq eG.symm rfl
  have hYh : (colour (translationChain P v l).1.operation).isHecke = true :=
    isHecke_stepsOperation p
  let c := cutBefore.{u} {a : Fin (p + 1) | a < i} fun a b h (hb : b < i) => h.trans hb
  let c' := cutBefore.{u} {a : Fin (p + 1) | a ≤ i} fun a b h (hb : b ≤ i) => h.le.trans hb
  obtain ⟨⟨hb₁, hl₁⟩, hb₂, hl₂⟩ := below_stepSpan.{u} i
  obtain ⟨hlQ, hs₁, he₁, ht₁⟩ := lift_ends eS eQ' mo hb₁ hl₁ hSh hQh
  obtain ⟨hlG, hs₂, he₂, ht₂⟩ := lift_ends eS' eG go hb₂ hl₂ hSh hGh
  obtain ⟨hl₀, hs₀, he₀⟩ := lift_stepPart i (c := c) (c' := c') rfl rfl
  have hlf := surjective_transport eY eQ fo hl₀
  have hT : topNode hYh ≤ (topNode hQh).lift f'.operation :=
    ⟨Set.subset_univ _, fun j _ _ => (hlf j).imp fun _ hi => ⟨trivial, hi⟩,
      fun _ _ j _ _ => (hlf j).imp fun _ hi => ⟨trivial, hi⟩⟩
  obtain ⟨n₀, n₁⟩ := nodeAt_endNodes eQ rfl hQh
  have e₀ : aroundAll c ∅ ≤
      (aroundAll (ChainPoint.startNode hQh) ∅).lift f'.operation := by
    rw [← n₀]
    exact (lift_transport eY eQ fo hs₀).ge
  have e₁ : aroundAll c' ∅ ≤ (aroundAll (ChainPoint.endNode hQh) ∅).lift f'.operation := by
    rw [← n₁]
    exact (lift_transport eY eQ fo he₀).ge
  -- the labels
  let jY : Label (translationChain P v l).1.operation := (0 : Fin 1)
  obtain ⟨jQ, -⟩ := hlf jY
  let jS := labelMap m'.operation jQ
  obtain ⟨jG, -⟩ := hlG jS
  have aS : R = S.chain.algebra := hfa.trans hma.symm
  have hab : 𝟙 R ≫ f'.map = eqToHom hfa := (Category.id_comp _).trans fm
  have hac : eqToHom aS ≫ m'.map = eqToHom hfa := by
    rw [show m'.map = eqToHom hma from mm, eqToHom_trans]
  have had : eqToHom aS ≫ g'.map = eqToHom (aS.trans hga) := by
    rw [show g'.map = eqToHom hga from gm, eqToHom_trans]
  have hA : ∀ j, (translationChain P v l).1.points j = testHom (𝟙 R) ≫ x := fun _ =>
    Translations.eq_testHom_id_comp
  have hB : ∀ j, Q.chain.points j = testHom (eqToHom hfa) ≫ x := fun j =>
    (f'.points_eq j).trans (congrArg (fun w => testHom w ≫ x) fm)
  have hC : ∀ j, S.chain.points j = testHom (eqToHom aS) ≫ x := fun j => by
    obtain ⟨i', rfl⟩ := hlQ j
    have h' : S.chain.points (labelMap m'.operation i') =
        testHom (inv m'.map) ≫ Q.chain.points i' := by
      rw [m'.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
        PuncturedDiscData.testHom_id, Category.id_comp]
    rw [h', hB, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun w => testHom w ≫ x) ((IsIso.comp_inv_eq _).2 hac.symm)
  have hD : ∀ j, G.chain.points j = testHom (eqToHom (aS.trans hga)) ≫ x := fun j => by
    rw [g'.points_eq, hC, ← Category.assoc, ← PuncturedDiscData.testHom_comp, had]
  -- the move of the unit sections at the two cuts, and its images
  have hmove := isMove_loopsChain_point (P := P) (j₀ := (0 : Fin 1)) (isHecke_stepsOperation p)
    (Translations.offHom (isHecke_outputPart p) (isHecke_stepsOperation p) (𝟙 R)
      Translations.eq_testHom_id_comp) rfl v l (le_topNode hYh c ∅) (le_topNode hYh c' ∅)
    (⟨jY, trivial⟩ : (topNode hYh).punctured.Nonempty) subset_rfl (lift_fst _ _) (lift_fst _ _)
  rw [show stepsSum l (aroundAll c' ∅).inputs - stepsSum l (aroundAll c ∅).inputs = l i from
    stepsSum_le_sub_lt l i] at hmove
  have hQ := isMove_image_point (hm₀ := le_topNode hQh _ ∅) (hm₁ := le_topNode hQh _ ∅)
    (hB := hB) (hM := ⟨jQ, trivial⟩) f' hab e₀ e₁ hT hmove
  obtain ⟨s₀, hs₀', hσ₀⟩ := exists_imageSection_eq m' hs₁ _
    (imageSection_proj f' (h := e₀) (hs := lift_fst _ _))
  obtain ⟨s₁, hs₁', hσ₁⟩ := exists_imageSection_eq m' he₁ _
    (imageSection_proj f' (h := e₁) (hs := lift_fst _ _))
  have hS := isMove_of_image (hA := hC) (hN := ⟨jS, trivial⟩)
    (hn₀ := le_topNode hSh _ ∅) (hn₁ := le_topNode hSh _ ∅) m' hac hs₁ he₁ ht₁
    (isMove_of_eq_of_eq hσ₀.symm hσ₁.symm hQ)
  have hG := isMove_image_point (hm₀ := le_topNode hGh _ ∅) (hm₁ := le_topNode hGh _ ∅)
    (hB := hD) (hM := ⟨jG, trivial⟩) g' had hs₂.ge he₂.ge ht₂.ge hS
  obtain ⟨A, hA', hshape⟩ := exists_grassmannianPoint_of_move eG.symm hGh hD hϖ hv hG
  exact ⟨A, hA', hshape, aS.trans hga, hD⟩

end LanglandsTheory.UnitAssociative

end
