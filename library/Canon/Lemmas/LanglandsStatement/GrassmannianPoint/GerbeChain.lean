import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Zigzag
import Canon.Lemmas.LanglandsTheory.Grassmannian.Roots
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.LabelledPoint

/-!
# Points of the gerbe of roots over a point of the Grassmannian

A point of the Grassmannian is a bundle on the disc with a trivialisation off the points.  With the
trivial bundle before it, it is a chain over the identity operation; over a local algebra the chain
has a root of its determinant.

## Main results

* `LanglandsStatement.RootedGrassmannianPoint.exists_toGrassmannianPoint`: over a local algebra
  every point of the Grassmannian comes from a point of the gerbe.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsStatement.RootedGrassmannianPoint

open FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)

section Nodes

variable {ρ : FactorisationOperation.{u + 1}} (h : (colour ρ).isHecke = true)

/-- Over an operation with one input the nodes come from the two bundles around all points. -/
def nodeZigzag : SchemeTorsor.Zigzag (ChainNode ρ) 1 where
  stage := ![(ChainPoint.startNode h).around Set.univ, (ChainPoint.endNode h).around Set.univ]
  mid _ := (ChainPoint.endNode h).offPoints Set.univ
  before_le
    | 0 => ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩
  after_le
    | 0 => (ChainPoint.endNode h).around_le_offPoints Set.univ
  mid_le {i n} h₀ h₁ := by
    obtain rfl := Subsingleton.elim i 0
    refine ⟨Set.subset_univ _, fun j _ hj => ?_, h₁.2.2⟩
    obtain ⟨a, ha, l, hk, hl⟩ := ρ.hom.exists_eq_label _ h j
    by_cases hn : a ∈ n.inputs
    · exact h₀.2.2 a (fun h => (h.2 hn).elim) j ⟨ha, l, hl⟩ hj
    · exact h₁.2.2 a (fun h => hn (h.1 ⟨hk, ha⟩)) j ⟨ha, l, hl⟩ hj
  stage_le {j l j' n} hj hj' h₀ h₁ := by
    rcases eq_or_ne l j with rfl | hl
    · exact h₀
    · obtain rfl : l = j' := by omega
      exact h₁

/-- Every node is a restriction of the bundle before or of that after the modification. -/
theorem exists_nodeZigzag_stage_le (hρ : Subsingleton (Fin ρ.src.index.card)) (n : ChainNode ρ) :
    ∃ j, (nodeZigzag h).stage j ≤ n := by
  rcases n.inputs.eq_empty_or_nonempty with hn | ⟨a, ha⟩
  · exact ⟨0, Set.subset_univ _, fun _ hj => hj.elim,
      fun b hb => absurd (iff_of_false (fun h' => h'.elim) (hn ▸ fun h' => h'.elim)) hb⟩
  · exact ⟨1, Set.subset_univ _, fun _ hj => hj.elim, fun b hb => absurd
      (iff_of_true (n.inputs_subset (hρ.elim a b ▸ ha)) (hρ.elim a b ▸ ha)) hb⟩

end Nodes

section Chain

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GrpObj G] {ρ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k}

/-- The discs of the nodes at a tuple of points. -/
def nodeDiscs {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x) :
    SchemeTorsor.BaseSystem (Spec (CommRingCat.of k)) (ChainNode ρ) where
  obj n := testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))
  res h := functionsTestHom X (ChainNode.discHom hx h)
  res_refl n := by
    refine (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  res_res h h' := ChainPoint.functionsTestHom_comp (ChainNode.discHom hx h)
    (ChainNode.discHom hx h') (ChainNode.discHom hx (h.trans h')) (Category.id_comp _)

/-- The two bundles generate, every base being one piece. -/
def nodeGenerates {x : Label ρ → (testScheme R ⟶ X)} (hx : IsClusterDisjoint X (colour ρ) x)
    (h : (colour ρ).isHecke = true) (hρ : Subsingleton (Fin ρ.src.index.card)) :
    (nodeZigzag h).Generates (nodeDiscs hx) Unit where
  part _ n := n
  le_part _ n := le_rfl
  part_mono := @fun _ _ _ h => h
  isPieces n := by
    have e : (nodeDiscs hx).res (le_refl n) = 𝟙 _ := (nodeDiscs hx).res_refl n
    exact
      { isOpenImmersion := fun _ => by
          rw [e]
          exact inferInstanceAs (IsOpenImmersion (𝟙 _))
        covers := fun y => ⟨(), y, by
          rw [e]
          rfl⟩
        eq_of_apply_eq := fun _ => rfl }
  exists_stage_le _ := exists_nodeZigzag_stage_le h hρ

/-- The chain of a family of bundles on the discs of the nodes. -/
abbrev chainOfFamily {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
    (T : SchemeTorsor.Family (nodeDiscs hx) G) : ChainPoint.{u, u + 1} X G :=
  ⟨ρ, R, x, hx, T.torsor, T.restrict, T.restrict_refl, T.restrict_trans⟩

/-- Trivialised bundles with a map between them over the identity have the same class. -/
private theorem toClass_eq_of_mapOver {Y Y' : Over (Spec (CommRingCat.of k))} {p : Y' ⟶ Y}
    {a b : TrivialisedTorsor G p} {g : Y ⟶ Y} {g' : Y' ⟶ Y'} (hg : g = 𝟙 Y) (hg' : g' = 𝟙 Y')
    (m : MapOver g b.torsor a.torsor) (hm : b.triv ≫ m.hom = g' ≫ a.triv) :
    b.toClass = a.toClass := by
  subst hg hg'
  have w : 𝟙 Y' ≫ p = p ≫ 𝟙 Y := (Category.id_comp p).trans (Category.comp_id p).symm
  have e₁ := TrivialisedTorsor.toClass_eq_pullback (a := a) (b := b)
    (by first | exact w | exact w.symm) m.hom m.isPullback m.act_hom hm
  let i : MapOver (𝟙 Y) a.torsor a.torsor := MapOver.idMap a.torsor rfl
  have hi : a.triv ≫ i.hom = 𝟙 Y' ≫ a.triv :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have e₂ := TrivialisedTorsor.toClass_eq_pullback (a := a) (b := a)
    (by first | exact w | exact w.symm) i.hom i.isPullback i.act_hom hi
  exact e₁.trans e₂.symm

/-- A point of the Grassmannian with its labels renumbered along an equality. -/
private theorem cast_mk_eq {c d : ℕ} (h : c = d) {x : Fin c → (testScheme R ⟶ X)}
    {y : Fin d → (testScheme R ⟶ X)} (hy : y = x ∘ finCongr h.symm)
    (hG : GrassmannianPoint X G (Fin c) R = GrassmannianPoint X G (Fin d) R)
    {T : TrivialisedTorsor G (tuplePuncture x)} {E : TrivialisedTorsor G (tuplePuncture y)}
    {φ : tupleDisc x ∅ ⟶ tupleDisc y ∅} {φ' : tupleDisc x Set.univ ⟶ tupleDisc y Set.univ}
    (hφ : φ.map = 𝟙 R) (hφ' : φ'.map = 𝟙 R)
    (m : MapOver (functionsTestHom X φ) E.torsor T.torsor)
    (hm : E.triv ≫ m.hom = functionsTestHom X φ' ≫ T.triv) :
    cast hG ⟨x, T.toClass⟩ = ⟨y, E.toClass⟩ := by
  have e : ∀ {c : ℕ} (z : Fin c → (testScheme R ⟶ X)) (s : Set (Fin c))
      (ψ : tupleDisc z s ⟶ tupleDisc z s), ψ.map = 𝟙 R → functionsTestHom X ψ = 𝟙 _ := by
    intro c z s ψ hψ
    have h₁ : functionsTestHom X ψ = functionsTestHom X (𝟙 (tupleDisc z s)) :=
      ChainPoint.functionsTestHom_congr hψ
    refine h₁.trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id]
    exact PuncturedDiscData.testHom_id _
  subst h
  obtain rfl : y = x := hy
  exact (cast_eq _ _).trans (congrArg (GrassmannianPoint.mk _)
    (toClass_eq_of_mapOver (e _ _ φ hφ) (e _ _ φ' hφ') m hm).symm)

variable {x : Label ρ → (testScheme R ⟶ X)} {I : Type} [Finite I] {l : I → Label ρ} {s : Set I}

/-- The disc around a tuple of points is that of a node with these points. -/
def discOfTuple {N : ChainNode ρ} (h : Set.range l = N.support) (hs : l '' s = N.punctured) :
    tupleDisc (x ∘ l) s ⟶ N.disc x where
  map := 𝟙 R
  exists_eq q hq := by
    obtain ⟨_, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := h.ge hj
    exact ⟨x (l i), (Set.Finite.mem_toFinset _).2 ⟨i, trivial, rfl⟩,
      (congrArg (· ≫ x (l i)) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨l i, hs.le ⟨i, hi, rfl⟩,
      ((congrArg (· ≫ x (l i)) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)).symm⟩)

/-- The maps from the discs of nodes commute with the restriction to the punctured disc. -/
theorem discOfTuple_puncture (hx : IsClusterDisjoint X (colour ρ) x) {N N' : ChainNode ρ}
    (h : N ≤ N') (hN : Set.range l = N.support)
    (hN₀ : l '' ∅ = N.punctured) (hN' : Set.range l = N'.support)
    (hN₁ : l '' Set.univ = N'.punctured) :
    functionsTestHom X (discOfTuple (x := x) hN' hN₁) ≫ tuplePuncture (x ∘ l) =
      functionsTestHom X (ChainNode.discHom hx h) ≫
        functionsTestHom X (discOfTuple (x := x) hN hN₀) := by
  refine (ChainPoint.functionsTestHom_comp _ _ (discOfTuple (x := x) hN hN₀ ≫
    ChainNode.discHom hx h) ?_).trans (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm
  rfl

/-- The map from the disc of a node is inverse to that to it. -/
theorem tupleHom_discOfTuple (A : ChainPoint.{u, u + 1} X G) {l : I → Label A.operation}
    {N : ChainNode A.operation} (h : Set.range l = N.support) (hs : l '' s = N.punctured) :
    functionsTestHom X (A.tupleHom h hs) ≫ functionsTestHom X (discOfTuple (x := A.points) h hs) =
      𝟙 _ := by
  refine (ChainPoint.functionsTestHom_comp _ _ (𝟙 (tupleDisc (A.points ∘ l) s))
    (Category.comp_id _)).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

/-- The maps to the discs of nodes commute with the restriction to the punctured disc. -/
theorem puncture_tupleHom (A : ChainPoint.{u, u + 1} X G) {l : I → Label A.operation}
    {N N' : ChainNode A.operation} (h : N ≤ N') (hN : Set.range l = N.support)
    (hN₀ : l '' ∅ = N.punctured) (hN' : Set.range l = N'.support)
    (hN₁ : l '' Set.univ = N'.punctured) :
    tuplePuncture (A.points ∘ l) ≫ functionsTestHom X (A.tupleHom hN hN₀) =
      functionsTestHom X (A.tupleHom hN' hN₁) ≫
        functionsTestHom X (ChainNode.discHom A.disjoint h) :=
  (ChainPoint.functionsTestHom_comp (A.tupleHom hN hN₀) (tupleDiscHom _ _ (Set.subset_univ ∅))
    (A.tupleHom hN hN₀ ≫ tupleDiscHom _ _ (Set.subset_univ ∅)) rfl).trans
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint h) (A.tupleHom hN' hN₁) _
        rfl).symm

end Chain

section Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- The labels of an identity operation are numbered. -/
abbrev identityLabels {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ = identity (FactorisationColour.whole n true)) : Fin (n + 1) ≃ Label ρ :=
  finCongr (congrArg (fun ρ : FactorisationOperation.{u + 1} => (colour ρ).size + 1) hρ).symm

set_option maxHeartbeats 800000 in
/-- A chain over an identity operation and a local algebra, with a trivialisation of its first
bundle, is a point of the gerbe over the class of the second bundle. -/
theorem exists_toGrassmannianPoint_eq (hH : HopfAlgebra.IsReductive k H)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hC : C.operation = identity (FactorisationColour.whole n true)) [IsLocalRing C.algebra]
    (hCh : (colour C.operation).isHecke = true)
    {F : testScheme (PuncturedDiscData.functionsFunctor.obj (C.discOn Set.univ)) ⟶
      (C.torsor ((ChainPoint.startNode hCh).around Set.univ)).tot}
    (hF : F ≫ (C.torsor _).proj = 𝟙 _)
    {F' : testScheme (PuncturedDiscData.functionsFunctor.obj
      (((ChainPoint.endNode hCh).offPoints Set.univ).disc C.points)) ⟶ (C.torsor _).tot}
    (hF' : F' ≫ (C.torsor _).proj = 𝟙 _)
    (h₀ : (ChainPoint.startNode hCh).around Set.univ ≤
      (ChainPoint.endNode hCh).offPoints Set.univ)
    (hFF' : F' ≫ (C.restrict h₀).hom = functionsTestHom X (ChainNode.discHom C.disjoint h₀) ≫ F)
    (E : TrivialisedTorsor (hopfGroup k H) (tuplePuncture (C.points ∘ identityLabels hC)))
    (m : MapOver (functionsTestHom X (C.tupleHom
      (N := (ChainPoint.endNode hCh).around Set.univ) (identityLabels hC).range_eq_univ
        (Set.image_empty _))) E.torsor (C.torsor _))
    (hm : E.triv ≫ m.hom = functionsTestHom X (C.tupleHom
      (N := (ChainPoint.endNode hCh).offPoints Set.univ) (identityLabels hC).range_eq_univ
        (Set.image_univ.trans (identityLabels hC).range_eq_univ)) ≫ F' ≫
          (C.restrict ((ChainPoint.endNode hCh).around_le_offPoints Set.univ)).hom) :
    ∃ (A : RootedGrassmannianPoint k H X n) (e : A.point.chain.algebra ≅ C.algebra),
      A.toGrassmannianPoint.map e.hom = ⟨C.points ∘ identityLabels hC, E.toClass⟩ := by
  obtain ⟨P, rfl⟩ := LanglandsTheory.Grassmannian.exists_rootedChainPoint hH C hC
  let A : RootedGrassmannianPoint k H X n := ⟨P, hC, F, hF⟩
  refine ⟨A, Iso.refl _, (GrassmannianPoint.map_id _).trans ?_⟩
  have hoff : A.offFrame = F' := by
    refine (P.chain.restrict A.startNode_le_offNode).isPullback.hom_ext ?_ ?_
    · exact (IsPullback.lift_fst _ _ _ _).trans hFF'.symm
    · exact (IsPullback.lift_snd _ _ _ _).trans hF'.symm
  have hN : (colour P.chain.operation).size + 1 = n + 1 :=
    congrArg (fun ρ : FactorisationOperation.{u + 1} => (colour ρ).size + 1) hC
  have e := cast_mk_eq (G := hopfGroup k H) (R := P.chain.algebra) hN (x := P.chain.points)
    (y := P.chain.points ∘ identityLabels hC) rfl
    (congrArg (fun c => GrassmannianPoint X (hopfGroup k H) (Fin c) P.chain.algebra) hN)
    (T := A.modification) (E := E)
    (φ := P.chain.tupleHom (N := (ChainPoint.endNode hCh).around Set.univ)
      (identityLabels hC).range_eq_univ (Set.image_empty _))
    (φ' := P.chain.tupleHom (N := (ChainPoint.endNode hCh).offPoints Set.univ)
      (identityLabels hC).range_eq_univ
      (Set.image_univ.trans (identityLabels hC).range_eq_univ)) rfl rfl m
    (hm.trans (by
      rw [← hoff]
      rfl))
  unfold toGrassmannianPoint
  exact e

/-- **Over every point of the Grassmannian with values in a local algebra** there is a point of the
gerbe. -/
theorem exists_toGrassmannianPoint (hH : HopfAlgebra.IsReductive k H) {R : CommAlgCat.{u} k}
    [IsLocalRing R] (B : GrassmannianPoint X (hopfGroup k H) (Fin (n + 1)) R) :
    ∃ (A : RootedGrassmannianPoint k H X n) (e : A.point.chain.algebra ≅ R),
      A.toGrassmannianPoint.map e.hom = B := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨x, c⟩ := B
  induction c using Quotient.inductionOn with | _ E
  let ρ : FactorisationOperation.{u + 1} := identity (FactorisationColour.whole n true)
  have hx : IsClusterDisjoint X (colour ρ) x := fun i j h => absurd trivial h
  let hρ : Subsingleton (Fin ρ.src.index.card) := inferInstanceAs (Subsingleton (Fin 1))
  let h : (colour ρ).isHecke = true := rfl
  let l : Fin (n + 1) ≃ Label ρ := identityLabels rfl
  let D := nodeDiscs hx
  let N₀ := (ChainPoint.startNode h).around Set.univ
  let N₁ := (ChainPoint.endNode h).around Set.univ
  let N := (ChainPoint.endNode h).offPoints Set.univ
  let G := hopfGroup k H
  let Z := nodeZigzag h
  let Q := nodeGenerates hx h hρ
  -- the maps between the discs of the nodes and those around the tuple
  let g : D.obj N₁ ⟶ tupleDiscScheme x ∅ := functionsTestHom X
    (discOfTuple (x := x) (l := l) (N := N₁) l.range_eq_univ (Set.image_empty _))
  let g' : D.obj N ⟶ tupleDiscScheme x Set.univ := functionsTestHom X
    (discOfTuple (x := x) (l := l) (N := N) l.range_eq_univ
      (Set.image_univ.trans l.range_eq_univ))
  have hg : g' ≫ tuplePuncture x = D.res (Z.after_le 0) ≫ g :=
    discOfTuple_puncture hx (Z.after_le 0) l.range_eq_univ (Set.image_empty _) l.range_eq_univ
      (Set.image_univ.trans l.range_eq_univ)
  let T₁ : SchemeTorsor G (D.obj N₁) := E.torsor.pullback g
  let s₁ : D.obj N ⟶ T₁.tot := (E.torsor.isPullback_pullbackFst g).lift (g' ≫ E.triv)
    (D.res (Z.after_le 0))
    ((Category.assoc _ _ _).trans ((congrArg (g' ≫ ·) E.triv_proj).trans hg))
  let u (Y : Over (Spec (CommRingCat.of k))) : Y ⟶ (SchemeTorsor.trivial G Y).tot := lift (𝟙 Y) 1
  obtain ⟨b₀, hb₀⟩ := LanglandsTheory.exists_mapOver_of_section
    (P := SchemeTorsor.trivial G (D.obj N₀)) (f := D.res (Z.before_le 0)) (u (D.obj N))
    (lift_fst _ _) (D.res (Z.before_le 0) ≫ u (D.obj N₀))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans (Category.comp_id _)))
  obtain ⟨b₁, hb₁⟩ := LanglandsTheory.exists_mapOver_of_section
    (P := T₁) (f := D.res (Z.after_le 0)) (u (D.obj N)) (lift_fst _ _) s₁
    (IsPullback.lift_snd _ _ _ _)
  let W : SchemeTorsor.ZigzagFamily Z D G :=
    { bundle := fun
        | 0 => SchemeTorsor.trivial G (D.obj N₀)
        | 1 => T₁
      common := fun _ => SchemeTorsor.trivial G (D.obj N)
      before := fun | 0 => b₀
      after := fun | 0 => b₁ }
  obtain ⟨f, hf₀, hf₁⟩ := W.exists_midIso Q 0
  let C : ChainPoint.{u, u + 1} X G := chainOfFamily (W.family Q)
  have : IsLocalRing C.algebra := ‹IsLocalRing R›
  let d : tupleDiscScheme x ∅ ⟶ D.obj N₁ := functionsTestHom X (C.tupleHom
      (l := l) (N := N₁) l.range_eq_univ (Set.image_empty _))
  have hd : d ≫ g = 𝟙 _ := tupleHom_discOfTuple C l.range_eq_univ (Set.image_empty _)
  let m₁ : MapOver d E.torsor T₁ := (MapOver.ofPullback E.torsor g).lift
    (MapOver.idMap E.torsor rfl) d hd
  have inv {Y Y' : Over (Spec (CommRingCat.of k))} {Q P : SchemeTorsor G Y}
      {Q' P' : SchemeTorsor G Y'} {a : Q'.tot ⟶ Q.tot} {b : P'.tot ⟶ P.tot}
      {i : Q ≅ P} {i' : Q' ≅ P'} (hi : i'.hom.hom ≫ b = a ≫ i.hom.hom) :
      i'.inv.hom ≫ a = b ≫ i.inv.hom := by
    have e : i.hom.hom ≫ i.inv.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom i.hom_inv_id
    have e' : i'.inv.hom ≫ i'.hom.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom i'.inv_hom_id
    rw [← Category.comp_id a, ← e, ← Category.assoc a, ← hi, Category.assoc, reassoc_of% e']
  refine exists_toGrassmannianPoint_eq hH C rfl h
    (F := u (D.obj N₀) ≫ (W.stageIso Q 0).inv.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (W.stageIso Q 0).inv.hom_proj).trans
      (lift_fst _ _)))
    (F' := u (D.obj N) ≫ f.inv.hom)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) f.inv.hom_proj).trans (lift_fst _ _)))
    (Z.before_le 0) ?_ E
    (m₁.compOver (MapOver.ofIso (W.stageIso Q 1).symm) (Category.comp_id _)) ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (inv hf₀)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb₀).trans (Category.assoc _ _ _))
  · let d' : tupleDiscScheme x Set.univ ⟶ D.obj N := functionsTestHom X (C.tupleHom (l := l)
      (N := N) l.range_eq_univ (Set.image_univ.trans l.range_eq_univ))
    have hd' : d' ≫ g' = 𝟙 _ := tupleHom_discOfTuple C l.range_eq_univ
      (Set.image_univ.trans l.range_eq_univ)
    have hdd' : tuplePuncture x ≫ d = d' ≫ D.res (Z.after_le 0) := puncture_tupleHom C
      (Z.after_le 0) l.range_eq_univ (Set.image_empty _) l.range_eq_univ
        (Set.image_univ.trans l.range_eq_univ)
    have e : E.triv ≫ m₁.hom = d' ≫ s₁ := by
      refine (E.torsor.isPullback_pullbackFst g).hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (E.triv ≫ ·)
          (MapOver.lift_hom_fst _ _ _ hd)).trans ((Category.comp_id _).trans ?_))
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg (d' ≫ ·) (IsPullback.lift_fst _ _ _ _)).symm
        exact (Category.id_comp _).symm.trans ((congrArg (· ≫ E.triv) hd').symm.trans
          (Category.assoc _ _ _))
      · refine (Category.assoc _ _ _).trans ((congrArg (E.triv ≫ ·) m₁.isPullback.w).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) E.triv_proj).trans
          (hdd'.trans ?_))
        exact ((Category.assoc _ _ _).trans (congrArg (d' ≫ ·) (IsPullback.lift_snd _ _ _ _))).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (u (D.obj N) ≫ ·) (inv hf₁)).symm
    exact (congrArg (· ≫ _) hb₁).symm.trans (Category.assoc _ _ _)

end Point

end LanglandsStatement.RootedGrassmannianPoint
