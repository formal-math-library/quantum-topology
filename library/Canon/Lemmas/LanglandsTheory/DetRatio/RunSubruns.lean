import Canon.Lemmas.LanglandsTheory.DetRatio.ReflectsComplement
import Canon.Lemmas.LanglandsTheory.DetRatio.RunSquareMaps

/-!
# The disc squares of sub-runs

For fewer labels and nodes to which the nodes of a run restrict there is a map of the disc squares
over one base, with maps of the sides that restrict sections and reflect partners.

## Main definitions

* `LanglandsTheory.subrunSquareHom`, `LanglandsTheory.subrunSideHom`

## Main results

* `LanglandsTheory.discSections_subrun`, `LanglandsTheory.carries_subrunSideHom`
* `LanglandsTheory.reflectsPartners_subrun`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Generic

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A triangle of maps of torsors commutes when it does after maps out of its lower corners. -/
theorem triangle_ext {Y₀ Y₀' Y Y' Z Z' : Over (Spec (CommRingCat.of k))} {P₀ : SchemeTorsor G Y₀}
    {P₀' : SchemeTorsor G Y₀'} {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'}
    {Q : SchemeTorsor G Z} {Q' : SchemeTorsor G Z'} {σ : Y₀ ⟶ Y₀'} {ι : Y₀ ⟶ Y} {ι' : Y₀' ⟶ Y'}
    {s : Y' ⟶ Y} {b : Y ⟶ Z} {b' : Y' ⟶ Z'} (p₀ : MapOver σ P₀ P₀') (e : MapOver ι P₀ P)
    (e' : MapOver ι' P₀' P') (p : MapOver s P' P) (r : MapOver b P Q) (r' : MapOver b' P' Q')
    (hb : σ ≫ ι' ≫ s = ι) {h : Q'.tot ⟶ Q.tot} {a : P₀.tot ⟶ Q.tot} {a' : P₀'.tot ⟶ Q'.tot}
    (he : e.hom ≫ r.hom = a) (he' : e'.hom ≫ r'.hom = a') (hp : p.hom ≫ r.hom = r'.hom ≫ h)
    (ha : p₀.hom ≫ a' ≫ h = a) : p₀.hom ≫ e'.hom ≫ p.hom = e.hom := by
  refine r.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hp, ← Category.assoc e'.hom, he', ha, he]
  · rw [Category.assoc, Category.assoc, p.isPullback.w, ← Category.assoc e'.hom, e'.isPullback.w,
      Category.assoc, ← Category.assoc p₀.hom, p₀.isPullback.w, Category.assoc, e.isPullback.w, hb]

/-- A commuting triangle read with equal objects and equal maps. -/
theorem comp_eq_of_heq {P Q R P' Q' R' : Over (Spec (CommRingCat.of k))} {a : P ⟶ Q}
    {b : Q ⟶ R} {c : P ⟶ R} {a' : P' ⟶ Q'} {b' : Q' ⟶ R'} {c' : P' ⟶ R'} (h : a ≫ b = c)
    (hP : P = P') (hQ : Q = Q') (hR : R = R') (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') :
    a' ≫ b' = c' := by
  subst hP; subst hQ; subst hR
  rw [← eq_of_heq ha, ← eq_of_heq hb, ← eq_of_heq hc, h]

/-- Maps of sides over one base reflect partners when a map of the bundles off the supports
commutes with both after maps out of the bundles on the curves. -/
theorem reflectsPartners_of_fst {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
    {c c' : DiscSquare H (X ⊗ testScheme R)} {φ : DiscSquare.Hom (testHom (𝟙 R)) c c'}
    {F F₁ : c.Side} {F' F₁' : c'.Side} (g : DiscSquare.Side.Hom φ F F')
    (g₁ : DiscSquare.Side.Hom φ F₁ F₁') {σ : c.Y₀ ⟶ c'.Y₀}
    (hσ : σ ≫ c'.ι ≫ X ◁ testHom (𝟙 R) = c.ι) (p₀ : MapOver σ c.P₀ c'.P₀)
    {Z Z' Z₁ Z₁' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H) Z}
    {Q' : SchemeTorsor (hopfGroup k H) Z'} {Q₁ : SchemeTorsor (hopfGroup k H) Z₁}
    {Q₁' : SchemeTorsor (hopfGroup k H) Z₁'} {b : X ⊗ testScheme R ⟶ Z}
    {b' : X ⊗ testScheme R ⟶ Z'} {b₁ : X ⊗ testScheme R ⟶ Z₁} {b₁' : X ⊗ testScheme R ⟶ Z₁'}
    (r : MapOver b F.P Q) (r' : MapOver b' F'.P Q') (r₁ : MapOver b₁ F₁.P Q₁)
    (r₁' : MapOver b₁' F₁'.P Q₁') (p : MapOver (X ◁ testHom (𝟙 R)) F'.P F.P)
    (hgp : g.p = p) (q₁ : MapOver (X ◁ testHom (𝟙 R)) F₁'.P F₁.P) (hgq : g₁.p = q₁)
    {h : Q'.tot ⟶ Q.tot} {a : c.P₀.tot ⟶ Q.tot} {a' : c'.P₀.tot ⟶ Q'.tot}
    {h₁ : Q₁'.tot ⟶ Q₁.tot} {a₁ : c.P₀.tot ⟶ Q₁.tot} {a₁' : c'.P₀.tot ⟶ Q₁'.tot}
    (he : F.e.hom ≫ r.hom = a) (he' : F'.e.hom ≫ r'.hom = a')
    (hp : p.hom ≫ r.hom = r'.hom ≫ h) (ha : p₀.hom ≫ a' ≫ h = a)
    (he₁ : F₁.e.hom ≫ r₁.hom = a₁) (he₁' : F₁'.e.hom ≫ r₁'.hom = a₁')
    (hp₁ : q₁.hom ≫ r₁.hom = r₁'.hom ≫ h₁) (ha₁ : p₀.hom ≫ a₁' ≫ h₁ = a₁) :
    ReflectsPartners g g₁ :=
  reflectsPartners_of_complement g g₁ hσ p₀
    (hgp ▸ triangle_ext p₀ F.e F'.e p r r' hσ he he' hp ha)
    (hgq ▸ triangle_ext p₀ F₁.e F₁'.e q₁ r₁ r₁' hσ he₁ he₁' hp₁ ha₁)

end Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L L' : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ n₀' : ChainNode B.chain.operation}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The map of algebras of a restriction to fewer labels. -/
theorem subrun_map (hsub : L' ⊆ L) :
    f.map ≫ (B.chain.discOnHom hsub).map = GlobalChain.Hom.map (𝟙 A) ≫ f.map := by
  show f.map ≫ 𝟙 _ = 𝟙 _ ≫ f.map
  rw [Category.comp_id, Category.id_comp]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The cuts under two nodes one restricting to the other. -/
theorem subrun_le (hL' : L'.Nonempty) (hle : n.around L ≤ n'.around L') :
    f.operation.lift (B.node (n.around L)) ≤
      (f.operation.lift (B.node (n'.around L'))).lift (GlobalChain.Hom.operation (𝟙 A)) :=
  (f.operation.lift_mono (B.node_mono hle) (B.node_support_nonempty hL')).trans
    (GlobalNode.lift_id _).ge

variable (n₀ n₀') in
/-- **The map of disc squares to that of fewer labels.** -/
def subrunSquareHom (hsub : L' ⊆ L) :
    DiscSquare.Hom (testHom (𝟙 B.chain.algebra)) (runDiscSquare f L n₀)
      (runDiscSquare f L' n₀') :=
  runSquareHom f f (B.chain.discOnHom hsub) n₀ n₀'

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Restriction on the discs, on the bundles of the chain. -/
theorem restrict_torsor_comm (hL' : L'.Nonempty) (hle : n.around L ≤ n'.around L') :
    (B.chain.restrict hle).hom ≫ (f.restriction (n.around L)).torsor.hom =
      (f.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor (𝟙 A) _).hom ≫
        (A.restrict (subrun_le f hL' hle)).hom := by
  rw [f.naturality hle hL']
  exact congrArg (_ ≫ ·) (A.restrict_trans _ _).symm

/-- **The map of the side of a node to that of a node to which it restricts.** -/
def subrunSideHom {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') :
    DiscSquare.Side.Hom (subrunSquareHom f n₀ n₀' hsub) (runSide f hL h) (runSide f hL' h') :=
  runSideHom f f (𝟙 A) (B.chain.discOnHom hsub) (subrun_map f hsub) h h' (subrun_le f hL' hle)
    (B.chain.restrict hle) (restrict_torsor_comm f hL' hle)

/-- **It restricts sections.** -/
theorem discSections_subrun {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') (t : B.chain.SectionsOn L n) :
    discSections (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle) (runBaseSection f hL h t) =
      runBaseSection f hL' h' (B.chain.sectionsRestrict hsub hle t) :=
  discSections_runGlobal f f (𝟙 A) (B.chain.discOnHom hsub) (subrun_map f hsub) h h'
    (subrun_le f hL' hle) (B.chain.restrict hle) (restrict_torsor_comm f hL' hle) t

omit [Algebra.FiniteType k H] in
/-- Its morphism of points is that of the bundles over the algebra of the discs. -/
theorem sideMap_subrunSideHom {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') :
    sideMap (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle) =
      baseCutHom f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub)
        (subrun_le f hL' hle) rfl rfl :=
  rfl

variable {n₁ n₁' : ChainNode B.chain.operation}

omit [Algebra.FiniteType k H] in
/-- **Values carried by restriction on the curve are carried by the maps of sides.** -/
theorem carries_subrunSideHom {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') (h₁ : ChainNode.AgreesOff n₁ n₀ L)
    (h₁' : ChainNode.AgreesOff n₁' n₀' L') (hle₁ : n₁.around L ≤ n₁'.around L')
    {S : StackLine (bunStack X (hopfGroup k H))}
    {a : f.LineRatio S (n.around L) (n₁.around L) rfl rfl}
    {a' : f.LineRatio S (n'.around L') (n₁'.around L') rfl rfl}
    {b : S.module (baseCutPoint f (n.around L) rfl) →ₗ[B.chain.algebra]
      S.module (baseCutPoint f (n₁.around L) rfl)}
    {b' : S.module (baseCutPoint f (n'.around L') rfl) →ₗ[B.chain.algebra]
      S.module (baseCutPoint f (n₁'.around L') rfl)}
    (hb : S.Carries (toBaseCut f (n.around L) rfl) (toBaseCut f (n₁.around L) rfl) a b)
    (hb' : S.Carries (toBaseCut f (n'.around L') rfl) (toBaseCut f (n₁'.around L') rfl) a' b')
    (ha : S.Carries (f.restrictCutMap hle hL' rfl rfl) (f.restrictCutMap hle₁ hL' rfl rfl) a a') :
    S.Carries (sideMap (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle))
      (sideMap (subrunSideHom f (hL := hL) (hL' := hL') hsub h₁ h₁' hle₁)) b b' :=
  carries_baseCutHom f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub)
    (subrun_le f hL' hle) (subrun_le f hL' hle₁) hb hb' ha

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The inputs of a node on the operation depend on those of the node alone. -/
theorem node_inputs_eq {m m' : ChainNode B.chain.operation} (hi : m.inputs = m'.inputs) :
    (B.node m).inputs = (B.node m').inputs := by
  obtain ⟨τ, c, e⟩ := B
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e
  subst e
  exact hi

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Off fewer labels the node of reference of the sub-run comes first. -/
theorem offPoints_lift_le (hsub : L' ⊆ L) (hL' : L'.Nonempty)
    (hle₀ : n₀.around L ≤ n₀'.around L') :
    f.operation.lift (B.node (n₀'.offPoints L')) ≤ f.operation.lift (B.node (n₀.offPoints L)) := by
  refine ⟨?_, fun a ha j hj => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, B.mem_node_punctured.2 (hsub (B.mem_node_punctured.1 hi)), rfl⟩
  · have hin : ∀ {m : ChainNode B.chain.operation} {S : Set _},
        (f.operation.lift (B.node (m.offPoints S))).inputs =
          (f.operation.lift (B.node (m.around S))).inputs := fun {m S} => by
      show f.operation.inputsOver _ ∪ _ = f.operation.inputsOver _ ∪ _
      rw [node_inputs_eq (m := m.offPoints S) (m' := m.around S) rfl]
    rw [hin, hin] at ha
    obtain ⟨i, hi, -⟩ := (f.operation.lift_mono (B.node_mono hle₀)
      (B.node_support_nonempty hL')).2 a (fun e => ha e.symm) j hj
    exact (B.mem_node_punctured.1 hi).elim

/-- The inclusion of the complement of the graphs in that of fewer. -/
def complementIncl (hsub : L' ⊆ L) : runComplement B L ⟶ runComplement B L' :=
  graphsComplementRelabel
    (fun q : {q // q ∈ (runDisc B.chain L').points} =>
      (⟨q.1, by
        obtain ⟨i, hi, e⟩ := (ChainNode.mem_pointsAt _).1 q.2
        exact (ChainNode.mem_pointsAt _).2 ⟨i, hsub hi, e⟩⟩ :
        {q // q ∈ (runDisc B.chain L).points}))
    (runDisc B.chain L).tuple

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It is an inclusion. -/
theorem complementIncl_ι (hsub : L' ⊆ L) :
    complementIncl hsub ≫ graphsComplementι (runDisc B.chain L').tuple =
      graphsComplementι (runDisc B.chain L).tuple :=
  graphsComplementRelabel_ι _ _

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It lies over restriction on the curve. -/
theorem complementIncl_toDomain (hsub : L' ⊆ L)
    (hoff : f.operation.lift (B.node (n₀'.offPoints L')) ≤
    f.operation.lift (B.node (n₀.offPoints L))) :
    complementIncl hsub ≫ complementToDomain f n₀' L' =
      complementToDomain f n₀ L ≫
        GlobalNode.restrictDomain A.points hoff := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, complementToDomain_ι, ← Category.assoc, complementIncl_ι, Category.assoc,
    GlobalNode.restrictDomain, GlobalNode.domainHom_ι, ← Category.assoc, complementToDomain_ι,
    LanglandsStatement.whiskerLeft_testHom_id, Category.comp_id]

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Along the identity of the algebra it is the inclusion. -/
theorem subrun_complement (hsub : L' ⊆ L) :
    complementIncl hsub ≫ graphsComplementι (runDisc B.chain L').tuple ≫
      X ◁ testHom (𝟙 B.chain.algebra) = graphsComplementι (runDisc B.chain L).tuple := by
  rw [LanglandsStatement.whiskerLeft_testHom_id, Category.comp_id, complementIncl_ι]

/-- The map of the bundles off the graphs. -/
def subrunOffMap (hsub : L' ⊆ L)
    (hoff : f.operation.lift (B.node (n₀'.offPoints L')) ≤
    f.operation.lift (B.node (n₀.offPoints L))) :
    MapOver (complementIncl hsub) (offCurve f n₀ L) (offCurve f n₀' L') :=
  (MapOver.ofPullback _ (complementToDomain f n₀' L')).lift
    ((MapOver.ofPullback _ (complementToDomain f n₀ L)).comp
      (A.restrict hoff))
    (complementIncl hsub) (complementIncl_toDomain f hsub hoff)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It is restriction on the bundles of the chain. -/
theorem subrunOffMap_fst (hsub : L' ⊆ L)
    (hoff : f.operation.lift (B.node (n₀'.offPoints L')) ≤
    f.operation.lift (B.node (n₀.offPoints L))) :
    (subrunOffMap f hsub hoff).hom ≫
        (MapOver.ofPullback _ (complementToDomain f n₀' L')).hom =
      (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom ≫
        (A.restrict hoff).hom := by
  have e : (subrunOffMap f hsub hoff).hom =
      ((MapOver.ofPullback _ (complementToDomain f n₀' L')).lift
        ((MapOver.ofPullback _ (complementToDomain f n₀ L)).comp
          (A.restrict hoff))
        (complementIncl hsub) (complementIncl_toDomain f hsub hoff)).hom := by
    unfold subrunOffMap
    rfl
  exact (congrArg (fun z => z ≫ (MapOver.ofPullback _ (complementToDomain f n₀' L')).hom) e).trans
    (MapOver.lift_hom_fst _ _ _ _)

omit [Algebra.FiniteType k H] in
/-- After the extension of a side, as after that of the bundle on the curve. -/
theorem runSide_e_comp {hL : L.Nonempty} (h : ChainNode.AgreesOff n n₀ L)
    {Z : Over (Spec (CommRingCat.of k))} (z : (baseCut f (n.around L) rfl).tot ⟶ Z) :
    (runSide f hL h).e.hom ≫ z = (offToCut f L h.around_le hL).hom ≫ z :=
  rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The bundle off the graphs goes to that of the chain by restriction. -/
theorem offToCut_fst {hL : L.Nonempty} (h : n.around L ≤ n₀.offPoints L) :
    (offToCut f L h hL).hom ≫ (baseCutFst f (n.around L) rfl).hom =
      (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom ≫
        (A.restrict (f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hL))).hom :=
  MapOver.lift_hom_fst _ _ _ _

omit [Algebra.FiniteType k H] in
/-- The extension of a side goes to the bundle of the chain by restriction. -/
theorem runSide_e_fst {hL : L.Nonempty} (h : ChainNode.AgreesOff n n₀ L) :
    (runSide f hL h).e.hom ≫ (baseCutFst f (n.around L) rfl).hom =
      (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom ≫
        (A.restrict (f.operation.lift_mono (B.node_mono h.around_le)
          (B.node_support_nonempty hL))).hom :=
  (runSide_e_comp f h (baseCutFst f (n.around L) rfl).hom).trans (offToCut_fst f h.around_le)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Restriction off the graphs, then that to a node, is restriction to it. -/
theorem subrunOffMap_restrict {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L')
    (hoff : f.operation.lift (B.node (n₀'.offPoints L')) ≤
    f.operation.lift (B.node (n₀.offPoints L))) :
    (subrunOffMap f hsub hoff).hom ≫
        ((MapOver.ofPullback _ (complementToDomain f n₀' L')).hom ≫
          (A.restrict (f.operation.lift_mono (B.node_mono h'.around_le)
            (B.node_support_nonempty hL'))).hom) ≫
        (GlobalChain.Hom.torsor (𝟙 A) _).hom ≫ (A.restrict (subrun_le f hL' hle)).hom =
      (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom ≫
        (A.restrict (f.operation.lift_mono (B.node_mono h.around_le)
          (B.node_support_nonempty hL))).hom := by
  rw [Category.assoc, ← Category.assoc (subrunOffMap f hsub hoff).hom, subrunOffMap_fst,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (A.restrict_trans _ _))).trans ?_
  rw [A.restrict_trans, A.restrict_trans]

/-- **The maps to the sides of a sub-run reflect partners** when the bundle off its graphs is a
restriction of that off the larger ones. -/
theorem reflectsPartners_subrun_of_lift_le {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') (h₁ : ChainNode.AgreesOff n₁ n₀ L)
    (h₁' : ChainNode.AgreesOff n₁' n₀' L') (hle₁ : n₁.around L ≤ n₁'.around L')
    (hoff : f.operation.lift (B.node (n₀'.offPoints L')) ≤
    f.operation.lift (B.node (n₀.offPoints L))) :
    ReflectsPartners (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle)
      (subrunSideHom f (hL := hL) (hL' := hL') hsub h₁ h₁' hle₁) :=
  reflectsPartners_of_fst (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle)
    (subrunSideHom f (hL := hL) (hL' := hL') hsub h₁ h₁' hle₁) (σ := complementIncl hsub)
    (subrun_complement hsub) (subrunOffMap f hsub hoff)
    (baseCutFst f (n.around L) rfl) (baseCutFst f (n'.around L') rfl)
    (baseCutFst f (n₁.around L) rfl) (baseCutFst f (n₁'.around L') rfl)
    (baseCutMap f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub) (subrun_le f hL' hle)
      rfl rfl) rfl
    (baseCutMap f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub) (subrun_le f hL' hle₁)
      rfl rfl) rfl
    (runSide_e_fst f h) (runSide_e_fst f h')
    (baseCutMap_fst f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub)
      (subrun_le f hL' hle))
    (comp_eq_of_heq (subrunOffMap_restrict f (hL := hL) (hL' := hL') hsub h h' hle hoff)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl) (runSide_e_fst f h₁)
    (runSide_e_fst f h₁')
    (baseCutMap_fst f f (𝟙 A) (B.chain.discOnHom hsub).map (subrun_map f hsub)
      (subrun_le f hL' hle₁))
    (comp_eq_of_heq (subrunOffMap_restrict f (hL := hL) (hL' := hL') hsub h₁ h₁' hle₁ hoff)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)

/-- **The maps to the sides of a sub-run reflect partners** when the nodes of reference restrict. -/
theorem reflectsPartners_subrun {hL : L.Nonempty} {hL' : L'.Nonempty} (hsub : L' ⊆ L)
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ n'.around L') (h₁ : ChainNode.AgreesOff n₁ n₀ L)
    (h₁' : ChainNode.AgreesOff n₁' n₀' L') (hle₁ : n₁.around L ≤ n₁'.around L')
    (hle₀ : n₀.around L ≤ n₀'.around L') :
    ReflectsPartners (subrunSideHom f (hL := hL) (hL' := hL') hsub h h' hle)
      (subrunSideHom f (hL := hL) (hL' := hL') hsub h₁ h₁' hle₁) :=
  reflectsPartners_subrun_of_lift_le f hsub h h' hle h₁ h₁' hle₁
    (offPoints_lift_le f hsub hL' hle₀)

end LanglandsTheory

end
