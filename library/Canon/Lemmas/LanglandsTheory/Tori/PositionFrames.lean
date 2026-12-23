import Canon.Lemmas.LanglandsTheory.ChainMoves.Push
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.PointDisc
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.PositionOn

/-!
# The move of a section of the second bundle of a point of the Grassmannian

Off the points the two bundles of a point of the Beilinson–Drinfeld Grassmannian are one bundle,
so a section of the second bundle on the disc has there a move from the trivialisation of the
first.  Moves go to moves along morphisms of points, and the positions of a rational point are the
shapes `a · l(ϖ)` of its moves.

## Main results

* `LanglandsTheory.exists_isMove_push`: moves go to moves.
* `LanglandsTheory.HasPositionShape`: a section whose move has the shape of a position.
* `LanglandsTheory.hasPosition_iff_shape`: at rational points these are the positions.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands InfinityCat LanglandsStatement
open scoped MonObj

namespace LanglandsStatement.RootedGrassmannianPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The disc around all points without the points. -/
abbrev offDisc (A : RootedGrassmannianPoint k H X n) : PuncturedDiscData X :=
  A.offNode.disc A.point.chain.points

/-- The restriction to the disc without the points. -/
abbrev offHom (A : RootedGrassmannianPoint k H X n) :
    A.point.chain.discOn Set.univ ⟶ A.offDisc :=
  ChainNode.discHom A.point.chain.disjoint
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)

end LanglandsStatement.RootedGrassmannianPoint

namespace LanglandsTheory

open LanglandsStatement.FactorisationOperation ChainMoves

/-- Reading a section in two steps is reading it in one. -/
theorem sectionAt_trans {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
    {n N N' : ChainNode C.operation} (h : n ≤ N) (h' : N ≤ N')
    (s : Disc C n ⟶ (C.torsor n).tot) (hs : s ≫ (C.torsor n).proj = 𝟙 _) :
    sectionAt (h.trans h') s hs = sectionAt h' (sectionAt h s hs) (sectionAt_proj h s hs) :=
  (eq_sectionAt _ _ _ (sectionAt_proj _ _ _) (by
    rw [← C.restrict_trans h h', ← Category.assoc, sectionAt_restrict, Category.assoc,
      sectionAt_restrict, ← Category.assoc, discMap_comp])).symm

/-- A move from a section is one from an equal section. -/
theorem isMove_of_eq {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
    {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
    {r r' : Disc C n ⟶ (C.torsor n).tot} (e : r = r') {hr : r ≫ (C.torsor n).proj = 𝟙 _}
    {t : Disc C m ⟶ (C.torsor m).tot} {ht : t ≫ (C.torsor m).proj = 𝟙 _} {b : Disc C N ⟶ G}
    (h : IsMove hn hm hr ht b) (hr' : r' ≫ (C.torsor n).proj = 𝟙 _) :
    IsMove hn hm hr' ht b := by
  subst e
  exact h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {A B : RootedGrassmannianPoint k H X n}

/-- The two restrictions off the points are one map of test schemes. -/
theorem discMap_start (A : RootedGrassmannianPoint k H X n) :
    discMap A.startNode_le_offNode = functionsTestHom X A.offHom :=
  ChainPoint.functionsTestHom_congr
    (f := ChainNode.discHom A.point.chain.disjoint A.startNode_le_offNode) (g := A.offHom) rfl

section Operation

variable {ρ ρ' : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true)
  (h' : (colour ρ').isHecke = true) (e : ρ = ρ') {f : ρ ⟶ ρ'}

/-- The node with all modifications made is its lift along an equality of operations. -/
theorem around_endNode_le_lift (hf : f = eqToHom e) :
    (ChainPoint.endNode h).around Set.univ ≤
      ((ChainPoint.endNode h').around Set.univ).lift f := by
  subst e hf
  rw [eqToHom_refl, ChainNode.lift_id]

/-- So is it off the points. -/
theorem offPoints_endNode_le_lift (hf : f = eqToHom e) :
    (ChainPoint.endNode h).offPoints Set.univ ≤
      ((ChainPoint.endNode h').offPoints Set.univ).lift f := by
  subst e hf
  rw [eqToHom_refl, ChainNode.lift_id]

end Operation

/-- The end node lifts along a morphism of points. -/
theorem endNode_le_lift (f : A ⟶ B) :
    (ChainPoint.endNode A.isHecke).around Set.univ ≤
      ((ChainPoint.endNode B.isHecke).around Set.univ).lift f.hom.chain.operation :=
  around_endNode_le_lift _ _ _ f.operation_eq

/-- The map of discs without the points of a morphism. -/
abbrev offPush (f : A ⟶ B) : A.offDisc ⟶ B.offDisc :=
  ChainNode.discHom A.point.chain.disjoint
      (offPoints_endNode_le_lift A.isHecke B.isHecke _ f.operation_eq) ≫
    ChainPoint.liftDiscHom f.hom.chain.operation f.hom.chain.map f.hom.chain.points_eq _

variable {s : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
    (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot}
  {hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _}
  {b : testScheme (PuncturedDiscData.functionsFunctor.obj A.offDisc) ⟶ hopfGroup k H}

/-- **Moves go to moves along morphisms of points.** -/
theorem exists_isMove_push
    (hb : IsMove A.startNode_le_offNode ((ChainPoint.endNode A.isHecke).around_le_offPoints _)
      A.frame_proj hs b) (f : A ⟶ B) :
    ∃ (s' : testScheme (PuncturedDiscData.functionsFunctor.obj (B.point.chain.discOn Set.univ)) ⟶
        (B.point.chain.torsor ((ChainPoint.endNode B.isHecke).around Set.univ)).tot)
      (hs' : s' ≫ (B.point.chain.torsor ((ChainPoint.endNode B.isHecke).around Set.univ)).proj =
        𝟙 _),
      IsMove B.startNode_le_offNode ((ChainPoint.endNode B.isHecke).around_le_offPoints _)
        B.frame_proj hs' (functionsTestHom X (offPush f) ≫ b) := by
  let c := f.hom.chain
  let hN := offPoints_endNode_le_lift A.isHecke B.isHecke _ f.operation_eq
  let h₀ := start_le_lift A.isHecke B.isHecke A.not_precedes c.operation
  let h₁ := endNode_le_lift f
  have hb' : IsMove (ChainNode.lift_monotone c.operation B.startNode_le_offNode)
      (ChainNode.lift_monotone c.operation
        ((ChainPoint.endNode B.isHecke).around_le_offPoints _))
      (sectionAt_proj h₀ A.frame A.frame_proj) (sectionAt_proj h₁ s hs) (discMap hN ≫ b) := by
    have h := hb.restrict hN
    have e₀ := sectionAt_trans h₀
      (ChainNode.lift_monotone c.operation B.startNode_le_offNode) A.frame A.frame_proj
    have e₁ := sectionAt_trans h₁ (ChainNode.lift_monotone c.operation
      ((ChainPoint.endNode B.isHecke).around_le_offPoints _)) s hs
    unfold IsMove at h ⊢
    rw [← e₀, ← e₁]
    exact h
  have hframe : pushSection c (sectionAt_proj h₀ A.frame A.frame_proj) = B.frame := by
    apply (RootedGrassmannianPoint.startMap f.hom).isPullback.hom_ext
    · refine Eq.trans ?_ f.frame_eq.symm
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pushSection_torsor c _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sectionAt_restrict h₀ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.frame) ?_)
      exact ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)
    · exact (pushSection_proj c _).trans B.frame_proj.symm
  let s' := pushSection c (n := (ChainPoint.endNode B.isHecke).around Set.univ)
    (sectionAt_proj h₁ s hs)
  have hs' := pushSection_proj c (n := (ChainPoint.endNode B.isHecke).around Set.univ)
    (sectionAt_proj h₁ s hs)
  refine ⟨s', hs', ?_⟩
  have e : pushMap c B.offNode ≫ discMap hN = functionsTestHom X (offPush f) :=
    ChainPoint.functionsTestHom_comp _ _ _ rfl
  rw [← e, Category.assoc]
  exact isMove_of_eq hframe (hb'.push c) B.frame_proj

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

variable (A P l) in
/-- Some section of the second bundle has off the points the move `a · l(ϖ)`, for a point `a` of
the group on the disc and a generator `ϖ` of the ideals of the points.  At rational points of one
label these are the positions, and the shape makes sense over every algebra. -/
def HasPositionShape : Prop :=
  ∃ (s : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).tot)
    (hs : s ≫ (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ)).proj = 𝟙 _)
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      hopfGroup k H)
    (ϖ : discRing A.offDisc.tuple)
    (v : (PuncturedDiscData.functionsFunctor.obj A.offDisc : Type u)ˣ),
    (∀ i, pointDiscIdeal A.offDisc.tuple i = Ideal.span {ϖ}) ∧
      v.val = (toPuncturedAt A.offDisc.tuple A.offDisc.puncturedLabels).hom ϖ ∧
      IsMove A.startNode_le_offNode ((ChainPoint.endNode A.isHecke).around_le_offPoints _)
        A.frame_proj hs
        ((functionsTestHom X A.offHom ≫ a) * GrassmannianPoint.cocharacterPoint P l v)

omit [IsAlgClosed k] in
/-- A one-label point of the Grassmannian has one point. -/
theorem card_points_eq_one (A : RootedGrassmannianPoint k H X 0) :
    (A.point.chain.discOn Set.univ).points.card = 1 := by
  have h : Subsingleton (FactorisationOperation.Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  refine Finset.card_eq_one.2 ⟨A.point.chain.points 0, Finset.ext fun q => ?_⟩
  rw [ChainNode.mem_pointsAt, Finset.mem_singleton]
  exact ⟨fun ⟨i, _, hi⟩ => hi.symm.trans (congrArg _ (Subsingleton.elim i 0)),
    fun hq => ⟨0, trivial, hq.symm⟩⟩

omit [IsAlgClosed k] in
/-- The disc around all points has none punctured. -/
theorem punctured_discOn (A : RootedGrassmannianPoint k H X 0) :
    (A.point.chain.discOn Set.univ).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim

omit [IsAlgClosed k] in
/-- A function on the disc, read off the point. -/
theorem toPuncturedAt_offHom {A : RootedGrassmannianPoint k H X 0}
    (ω : discRing A.offDisc.tuple) :
    (PuncturedDiscData.functionsFunctor.map A.offHom).hom
        ((toPuncturedAt (A.point.chain.discOn Set.univ).tuple
          (A.point.chain.discOn Set.univ).puncturedLabels).hom ω) =
      (toPuncturedAt A.offDisc.tuple A.offDisc.puncturedLabels).hom ω := by
  have h : toPuncturedAt (A.point.chain.discOn Set.univ).tuple
      (A.point.chain.discOn Set.univ).puncturedLabels ≫ PuncturedDiscData.functionsMap A.offHom =
        (PuncturedDiscData.isSubtuple A.offHom).discMap ≫
          toPuncturedAt A.offDisc.tuple A.offDisc.puncturedLabels :=
    ΓSpecIso_inv_appLE _ (PuncturedDiscData.puncturedAt_le A.offHom)
  rw [(PuncturedDiscData.isSubtuple A.offHom).discMap_id (PuncturedDiscData.testHom_id _)] at h
  exact congrArg (fun φ => φ.hom ω) h

/-- The position of the second bundle is the shape of the point, over a field. -/
theorem hasPositionOn_modification_iff {A : RootedGrassmannianPoint k H X 0}
    (hk : IsField A.point.chain.algebra) :
    HasPositionOn P l A.offHom A.modification ↔ HasPositionShape A P l := by
  let h₁ := (ChainPoint.endNode A.isHecke).around_le_offPoints
    (Set.univ : Set (Label A.point.chain.operation))
  let h₀ := A.startNode_le_offNode
  have hmax {ω : discRing A.offDisc.tuple} := PuncturedDiscData.isMaximal_span_iff
    (punctured_discOn A) (card_points_eq_one A) hk (ϖ := ω)
  let F := sectionAt h₀ A.frame A.frame_proj
  let T := A.point.chain.torsor A.lastNode
  have hact (b : Disc A.point.chain A.offNode ⟶ hopfGroup k H) :
      (lift F b ≫ (A.point.chain.torsor A.offNode).act) ≫ (A.point.chain.restrict h₁).hom =
        lift A.modification.triv b ≫ T.act := by
    rw [Category.assoc, (A.point.chain.restrict h₁).act_hom, comp_lift_assoc, lift_snd,
      lift_fst_assoc]
    rfl
  constructor
  · rintro ⟨s, a, ϖ, v, hs, hϖ, hv, he⟩
    obtain ⟨ω, rfl⟩ := (LanglandsSpectral.bijective_toPuncturedAt (punctured_discOn A)).2 ϖ
    refine ⟨s, hs, a, ω, v, hmax.1 hϖ, hv.trans (toPuncturedAt_offHom ω), ?_⟩
    refine eq_sectionAt h₁ s hs (act_proj_eq_id _ (sectionAt_proj h₀ _ _) _) ((hact _).trans ?_)
    exact (T.action.act_mul _ _ _).trans he.symm
  · rintro ⟨s, hs, a, ω, v, hω, hv, hb⟩
    refine ⟨s, a, _, v, hs, hmax.2 hω, hv.trans (toPuncturedAt_offHom ω).symm, ?_⟩
    refine ((sectionAt_restrict h₁ s hs).symm.trans
      (congrArg (· ≫ (A.point.chain.restrict h₁).hom) (Eq.symm hb))).trans ?_
    exact (hact _).trans (T.action.act_mul _ _ _)

/-- **The positions of a point are its shapes, at rational points.** -/
theorem hasPosition_iff_shape {A : RootedGrassmannianPoint k H X 0} :
    A.HasPosition P l ↔
      Nonempty (A.point.chain.algebra ≅ CommAlgCat.of k k) ∧ HasPositionShape A P l := by
  have h (e : A.point.chain.algebra ≅ CommAlgCat.of k k) :=
    (RootedGrassmannianPoint.hasPosition_map_iff (P := P) (l := l) e).trans
      (hasPositionOn_modification_iff (MulEquiv.isField (Field.toIsField k)
        (CommAlgCat.algEquivOfIso e).toMulEquiv))
  exact ⟨fun ⟨e, he⟩ => ⟨⟨e⟩, (h e).1 he⟩, fun ⟨⟨e⟩, he⟩ => ⟨e, (h e).2 he⟩⟩

end LanglandsTheory

end
