import Canon.Lemmas.LanglandsTheory.Spherical.GeneratorUnit
import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames

/-!
# Points of one position have isomorphic chains

Two one-label points of the affine Grassmannian of a curve over one algebra, at one point of the
curve and of one position, have isomorphic chains of bundles: the trivialisation of the first
moves by the quotient of the arc points and the section of the second by the value of the
cocharacter at the quotient of the two generators, a unit of the disc.

## Main results

* `LanglandsTheory.exists_chainHom_of_hasPositionShape`: the morphism of chains, over any algebras.
* `LanglandsTheory.exists_chainHom_of_hasPosition`: the morphism of chains at rational points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands InfinityCat LanglandsStatement
open scoped MonObj

namespace LanglandsTheory

open LanglandsStatement.FactorisationOperation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

omit [IsProper X.hom] in
/-- A map of torsors takes a moved point to the moved image. -/
private theorem lift_act_comp_hom {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y' T : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y'} {Q₀ : SchemeTorsor G Y}
    {f : Y' ⟶ Y} (m : SchemeTorsor.MapOver f Q Q₀) (x : T ⟶ Q.tot) (g : T ⟶ G) :
    (lift x g ≫ Q.act) ≫ m.hom = lift (x ≫ m.hom) g ≫ Q₀.act := by
  rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]

/-- The start restricts to every node without modifications, the end to every one with all. -/
private theorem startNode_or_endNode_le (A : RootedGrassmannianPoint k H X 0)
    (n : ChainNode A.point.chain.operation) :
    (ChainPoint.startNode A.isHecke).around Set.univ ≤ n ∨
      (ChainPoint.endNode A.isHecke).around Set.univ ≤ n := by
  have : Subsingleton (Fin A.point.chain.operation.src.index.card) := by
    rw [A.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  rcases n.inputs.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl ⟨Set.subset_univ _, fun _ hj => hj.elim,
      fun b hb => absurd (iff_of_false (fun h' => h'.elim) (h ▸ fun h' => h'.elim)) hb⟩
  · exact Or.inr ⟨Set.subset_univ _, fun _ hj => hj.elim, fun b hb => absurd
      (iff_of_true (n.inputs_subset (Subsingleton.elim a b ▸ ha)) (Subsingleton.elim a b ▸ ha)) hb⟩

/-- A node to which the start and the end restrict is punctured wherever it looks. -/
private theorem offPoints_le_of_le (A : RootedGrassmannianPoint k H X 0)
    (n : ChainNode A.point.chain.operation)
    (h₀ : (ChainPoint.startNode A.isHecke).around Set.univ ≤ n)
    (h₁ : (ChainPoint.endNode A.isHecke).around Set.univ ≤ n) :
    (ChainPoint.endNode A.isHecke).offPoints Set.univ ≤ n := by
  refine ⟨Set.subset_univ _, fun j _ hj => ?_, h₁.2.2⟩
  obtain ⟨a, ha, l, hk, hl⟩ := A.point.chain.operation.hom.exists_eq_label _ A.isHecke j
  have hr : Reaches A.point.chain.operation a j := ⟨ha, l, hl⟩
  by_cases hn : a ∈ n.inputs
  · exact h₀.2.2 a (fun h => (h.2 hn).elim) j hr hj
  · exact h₁.2.2 a (fun h => hn (h.1 ⟨hk, ha⟩)) j hr hj

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The values of a cocharacter at two generators of the ideals differ by its value at a unit of
the disc. -/
private theorem exists_cocharacterPoint_eq (P : HopfAlgebra.BorelTorus k H Λ)
    (l : Λ →+ ℤ) {A B : RootedGrassmannianPoint k H X 0}
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    {ϖ : discRing (((ChainPoint.endNode A.isHecke).offPoints Set.univ).disc
      A.point.chain.points).tuple}
    {v : (PuncturedDiscData.functionsFunctor.obj
      (((ChainPoint.endNode A.isHecke).offPoints Set.univ).disc A.point.chain.points) : Type u)ˣ}
    {ϖ' : discRing (((ChainPoint.endNode B.isHecke).offPoints Set.univ).disc
      B.point.chain.points).tuple}
    {v' : (PuncturedDiscData.functionsFunctor.obj
      (((ChainPoint.endNode B.isHecke).offPoints Set.univ).disc B.point.chain.points) : Type u)ˣ}
    (hϖ : ∀ i, pointDiscIdeal (((ChainPoint.endNode A.isHecke).offPoints Set.univ).disc
      A.point.chain.points).tuple i = Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt _ (((ChainPoint.endNode A.isHecke).offPoints Set.univ).disc
      A.point.chain.points).puncturedLabels).hom ϖ)
    (hϖ' : ∀ i, pointDiscIdeal (((ChainPoint.endNode B.isHecke).offPoints Set.univ).disc
      B.point.chain.points).tuple i = Ideal.span {ϖ'})
    (hv' : v'.val = (toPuncturedAt _ (((ChainPoint.endNode B.isHecke).offPoints Set.univ).disc
      B.point.chain.points).puncturedLabels).hom ϖ') :
    ∃ w : testScheme (PuncturedDiscData.functionsFunctor.obj (B.point.chain.discOn Set.univ)) ⟶
        hopfGroup k H,
      GrassmannianPoint.cocharacterPoint P l v' =
        (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
            (lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm) rfl A.isHecke
              B.isHecke).2.2.ge ≫ ChainPoint.liftDiscHom _ g hp _) ≫
          GrassmannianPoint.cocharacterPoint P l v) *
        (functionsTestHom X (ChainNode.discHom B.point.chain.disjoint
            ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)) ≫ w) := by
  let C := A.point.chain
  let C' := B.point.chain
  let M := (ChainPoint.endNode A.isHecke).offPoints Set.univ
  let N := (ChainPoint.endNode B.isHecke).offPoints Set.univ
  let d : M.disc C.points ⟶ N.disc C'.points :=
    ChainNode.discHom C.disjoint (lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm)
      rfl A.isHecke B.isHecke).2.2.ge ≫ ChainPoint.liftDiscHom _ g hp N
  let i₁' := ChainNode.discHom C'.disjoint
    ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)
  obtain ⟨c, hc⟩ : ∃ c : (discRing (N.disc C'.points).tuple)ˣ,
      (PuncturedDiscData.isSubtuple d).discMap.hom ϖ * c = ϖ' := by
    obtain ⟨i₀⟩ : Nonempty (Label C'.operation) :=
      inferInstanceAs (Nonempty (Fin ((colour C'.operation).size + 1)))
    let i : {p // p ∈ (N.disc C'.points).points} :=
      ⟨C'.points i₀, (ChainNode.mem_pointsAt _).2 ⟨i₀, trivial, rfl⟩⟩
    obtain ⟨p, hp', hpi⟩ := d.exists_eq i.1 i.2
    refine exists_units_mul_eq _ i ?_ (hϖ' i)
    refine ((PuncturedDiscData.isSubtuple d).map_pointDiscIdeal (i := ⟨p, hp'⟩) (j := i)
      hpi).symm.trans ?_
    rw [hϖ, Ideal.map_span, Set.image_singleton]
    rfl
  let τ := Units.map (toPuncturedAt (C'.discOn Set.univ).tuple
    (C'.discOn Set.univ).puncturedLabels).hom.toMonoidHom
  let u₁ : (PuncturedDiscData.functionsFunctor.obj (C'.discOn Set.univ) : Type u)ˣ := τ c
  let ν := Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom
  let ν₁ := Units.map (PuncturedDiscData.functionsFunctor.map i₁').hom.toRingHom.toMonoidHom
  have hv'' : v' = ν v * ν₁ u₁ := by
    refine Units.ext ?_
    rw [Units.val_mul, hv', ← hc, map_mul]
    congr 1
    · refine Eq.symm ((congrArg (fun w => (PuncturedDiscData.functionsFunctor.map d).hom w)
        hv).trans ?_)
      exact congrArg (fun g => g.hom ϖ)
        (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple d).discMap
          (PuncturedDiscData.puncturedAt_le d))
    · refine Eq.symm ((congrArg (fun g => g.hom (c : discRing (N.disc C'.points).tuple))
        (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple i₁').discMap
          (PuncturedDiscData.puncturedAt_le i₁'))).trans ?_)
      change (toPuncturedAt _ _).hom ((PuncturedDiscData.isSubtuple i₁').discMap.hom c) = _
      rw [(PuncturedDiscData.isSubtuple i₁').discMap_id (PuncturedDiscData.testHom_id _)]
      rfl
  refine ⟨GrassmannianPoint.cocharacterPoint P l u₁, ?_⟩
  rw [hv'', cocharacterPoint_mul]
  exact congrArg₂ (· * ·) (cocharacterPoint_comp l v _).symm (cocharacterPoint_comp l u₁ _).symm

/-- The sections of a shape of a position at the node off the points. -/
private theorem exists_data_of_hasPositionShape {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
    {A : RootedGrassmannianPoint k H X 0} (h : HasPositionShape A P l) :
    let C := A.point.chain
    let N₀ := (ChainPoint.startNode A.isHecke).around Set.univ
    let N₁ := (ChainPoint.endNode A.isHecke).around Set.univ
    let N := (ChainPoint.endNode A.isHecke).offPoints Set.univ
    let D := N.disc C.points
    let j := functionsTestHom X (ChainNode.discHom C.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ))
    ∃ (h₀ : N₀ ≤ N) (s : testScheme (PuncturedDiscData.functionsFunctor.obj (C.discOn Set.univ)) ⟶
          (C.torsor N₁).tot)
      (F E : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ (C.torsor N).tot)
      (a : testScheme (PuncturedDiscData.functionsFunctor.obj (C.discOn Set.univ)) ⟶ hopfGroup k H)
      (ϖ : discRing D.tuple) (v : (PuncturedDiscData.functionsFunctor.obj D : Type u)ˣ),
      s ≫ (C.torsor N₁).proj = 𝟙 _ ∧
        (F ≫ (C.torsor N).proj = 𝟙 _ ∧ F ≫ (C.restrict h₀).hom = j ≫ A.frame) ∧
        (E ≫ (C.torsor N).proj = 𝟙 _ ∧
          E ≫ (C.restrict ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)).hom =
            j ≫ s) ∧
        (∀ i, pointDiscIdeal D.tuple i = Ideal.span {ϖ}) ∧
        v.val = (toPuncturedAt D.tuple D.puncturedLabels).hom ϖ ∧
        lift (lift F (j ≫ a) ≫ (C.torsor N).act) (GrassmannianPoint.cocharacterPoint P l v) ≫
          (C.torsor N).act = E := by
  obtain ⟨s, hs, a, ϖ, v, hϖ, hv, hb⟩ := h
  let h₀ := A.startNode_le_offNode
  let h₁ := (ChainPoint.endNode A.isHecke).around_le_offPoints
    (Set.univ : Set (Label A.point.chain.operation))
  exact ⟨h₀, s, ChainMoves.sectionAt h₀ A.frame A.frame_proj, ChainMoves.sectionAt h₁ s hs, a, ϖ, v,
    hs, ⟨ChainMoves.sectionAt_proj h₀ A.frame A.frame_proj,
      (ChainMoves.sectionAt_restrict h₀ A.frame A.frame_proj).trans
        (congrArg (· ≫ A.frame) (discMap_start A))⟩,
    ⟨ChainMoves.sectionAt_proj h₁ s hs, ChainMoves.sectionAt_restrict h₁ s hs⟩, hϖ, hv,
    ((A.point.chain.torsor A.offNode).action.act_mul _ _ _).symm.trans hb⟩

/-- **Points of the shape of one position at one point have isomorphic chains**, over any
algebras. -/
theorem exists_chainHom_of_hasPositionShape (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
    {A B : RootedGrassmannianPoint k H X 0}
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : HasPositionShape A P l) (hB : HasPositionShape B P l) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain,
      f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧ f.map = g := by
  let o := eqToHom (A.operation_eq.trans B.operation_eq.symm)
  let C := A.point.chain
  let C' := B.point.chain
  let M₀ := (ChainPoint.startNode A.isHecke).around Set.univ
  let M₁ := (ChainPoint.endNode A.isHecke).around Set.univ
  let M := (ChainPoint.endNode A.isHecke).offPoints Set.univ
  let N₀ := (ChainPoint.startNode B.isHecke).around Set.univ
  let N₁ := (ChainPoint.endNode B.isHecke).around Set.univ
  let N := (ChainPoint.endNode B.isHecke).offPoints Set.univ
  obtain ⟨e₀, e₁, e⟩ := lift_nodes_of_eqToHom (f := o)
    (A.operation_eq.trans B.operation_eq.symm) rfl A.isHecke B.isHecke
  obtain ⟨hM₀, s, F, E, a, ϖ, v, hs, ⟨hF, hF'⟩, ⟨hE, hE'⟩, hϖ, hv, he⟩ :=
    exists_data_of_hasPositionShape hA
  obtain ⟨hN₀, s', F', E', a', ϖ', v', hs', ⟨hF₂, hF₂'⟩, ⟨hE₂, hE₂'⟩, hϖ', hv', he'⟩ :=
    exists_data_of_hasPositionShape hB
  have hM₁ : M₁ ≤ M := (ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ
  have hN₁ : N₁ ≤ N := (ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ
  -- the maps of discs
  let d₀ : M₀.disc C.points ⟶ N₀.disc C'.points :=
    ChainNode.discHom C.disjoint e₀.ge ≫ ChainPoint.liftDiscHom o g hp N₀
  let d₁ : M₁.disc C.points ⟶ N₁.disc C'.points :=
    ChainNode.discHom C.disjoint e₁.ge ≫ ChainPoint.liftDiscHom o g hp N₁
  let d : M.disc C.points ⟶ N.disc C'.points :=
    ChainNode.discHom C.disjoint e.ge ≫ ChainPoint.liftDiscHom o g hp N
  let i₁ := ChainNode.discHom C.disjoint hM₁
  let i₁' := ChainNode.discHom C'.disjoint hN₁
  let β := functionsTestHom X d
  let β₁ := functionsTestHom X d₁
  let j := functionsTestHom X i₁
  let j' := functionsTestHom X i₁'
  have hj : β ≫ j = j' ≫ β₁ :=
    (ChainPoint.functionsTestHom_comp i₁ d (i₁ ≫ d) rfl).trans
      (ChainPoint.functionsTestHom_comp d₁ i₁' (i₁ ≫ d) (by
        change (𝟙 _ ≫ g) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ g
        simp)).symm
  obtain ⟨w, hl⟩ := exists_cocharacterPoint_eq P l g hp hϖ hv hϖ' hv'
  let γ₀ := (β₁ ≫ a) * a'⁻¹
  -- the maps at the three nodes
  have hproj : ∀ {m : ChainNode C.operation} {m' : ChainNode C'.operation}
      (h : m'.lift o = m) (t : testScheme (PuncturedDiscData.functionsFunctor.obj
        (m'.disc C'.points)) ⟶ (C.torsor m).tot),
      t ≫ (C.torsor m).proj = functionsTestHom X
          (ChainNode.discHom C.disjoint h.ge ≫ ChainPoint.liftDiscHom o g hp m') →
        (t ≫ (C.restrict h.le).hom) ≫ (C.torsor (m'.lift o)).proj =
          functionsTestHom X (ChainPoint.liftDiscHom o g hp m') := by
    intro m m' h t ht
    rw [Category.assoc, (C.restrict h.le).isPullback.w, ← Category.assoc, ht]
    refine ChainPoint.functionsTestHom_comp _ _ _ ?_
    change 𝟙 _ ≫ 𝟙 _ ≫ g = g
    simp
  obtain ⟨θ₀, hθ₀⟩ := exists_mapOver_of_section B.frame B.frame_proj
    ((lift (β₁ ≫ A.frame) γ₀ ≫ (C.torsor M₀).act) ≫ (C.restrict e₀.le).hom) (hproj e₀ _ (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (C.torsor M₀).act_proj).trans ?_)
      rw [lift_fst_assoc, Category.assoc]
      exact ((congrArg (β₁ ≫ ·) A.frame_proj).trans (Category.comp_id _)).trans
        (ChainPoint.functionsTestHom_congr rfl)))
  obtain ⟨θ₁, hθ₁⟩ := exists_mapOver_of_section s' hs'
    ((lift (β₁ ≫ s) w ≫ (C.torsor M₁).act) ≫ (C.restrict e₁.le).hom) (hproj e₁ _ (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (C.torsor M₁).act_proj).trans ?_)
      rw [lift_fst_assoc, Category.assoc]
      exact (congrArg (β₁ ≫ ·) hs).trans (Category.comp_id _)))
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section E' hE₂
    ((lift (β ≫ E) (j' ≫ w) ≫ (C.torsor M).act) ≫ (C.restrict e.le).hom) (hproj e _ (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (C.torsor M).act_proj).trans ?_)
      rw [lift_fst_assoc, Category.assoc]
      exact (congrArg (β ≫ ·) hE).trans (Category.comp_id _)))
  suffices h : _ ∧ _ by
    obtain ⟨f, hf, ho, -⟩ := exists_chainHom_of_nodes hN₀ hN₁ (startNode_or_endNode_le B)
      (offPoints_le_of_le B) θ₀ θ₁ θ h.1 h.2
    exact ⟨f, ho, hf⟩
  refine ⟨?_, ?_⟩
  · have hr : (C.restrict e.le).hom ≫ (C.restrict (ChainNode.lift_monotone o hN₀)).hom =
        (C.restrict hM₀).hom ≫ (C.restrict e₀.le).hom := by
      rw [C.restrict_trans, C.restrict_trans]
    have := mapOver_ext_of_section
      (m := θ.compOver (C.restrict (ChainNode.lift_monotone o hN₀)) rfl)
      (m' := (C'.restrict hN₀).compOver θ₀ (functionsTestHom_lift_square hN₀).symm) E' hE₂ ?_
    · exact congrArg SchemeTorsor.MapOver.hom this
    change E' ≫ θ.hom ≫ _ = E' ≫ (C'.restrict hN₀).hom ≫ θ₀.hom
    rw [← Category.assoc E' θ.hom, hθ, Category.assoc, hr]
    have hR : E' ≫ (C'.restrict hN₀).hom =
        lift (j' ≫ B.frame) ((j' ≫ a') * GrassmannianPoint.cocharacterPoint P l v') ≫
          (C'.torsor N₀).act := by
      rw [← he', SchemeTorsor.act, ← (C'.torsor N).action.act_mul, Category.assoc,
        (C'.restrict hN₀).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hF₂']
    have hL : (lift (β ≫ E) (j' ≫ w) ≫ (C.torsor M).act) ≫ (C.restrict hM₀).hom =
        lift (j' ≫ β₁ ≫ A.frame) ((j' ≫ γ₀) * ((j' ≫ a') *
          GrassmannianPoint.cocharacterPoint P l v')) ≫ (C.torsor M₀).act := by
      rw [← he, SchemeTorsor.act, ← (C.torsor M).action.act_mul, comp_lift_assoc,
        ← (C.torsor M).action.act_mul, Category.assoc, (C.restrict hM₀).act_hom, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc, hF', ← Category.assoc β j, hj, Category.assoc]
      refine congrArg (fun z => lift _ z ≫ _) ?_
      simp only [hl, γ₀, MonObj.comp_mul, GrpObj.comp_inv, ← mul_assoc, inv_mul_cancel_right]
      rw [← Category.assoc β j a, hj, Category.assoc]
    rw [← Category.assoc, hL, ← Category.assoc E' _ θ₀.hom, hR]
    refine (lift_act_comp_hom (C.restrict e₀.le) _ _).trans ?_
    refine Eq.trans ?_ (lift_act_comp_hom θ₀ _ _).symm
    refine ((C.torsor _).action.act_mul _ _ _).trans (congrArg (fun z => lift z _ ≫ _) ?_)
    refine (lift_act_comp_hom (C.restrict e₀.le) _ _).symm.trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (j' ≫ ·) hθ₀)).symm)
    exact (congrArg (fun t => (t ≫ _) ≫ _) (comp_lift j' (β₁ ≫ A.frame) γ₀).symm).trans
      ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _))
  · have hr : (C.restrict e.le).hom ≫ (C.restrict (ChainNode.lift_monotone o hN₁)).hom =
        (C.restrict hM₁).hom ≫ (C.restrict e₁.le).hom := by
      rw [C.restrict_trans, C.restrict_trans]
    have := mapOver_ext_of_section
      (m := θ.compOver (C.restrict (ChainNode.lift_monotone o hN₁)) rfl)
      (m' := (C'.restrict hN₁).compOver θ₁ (functionsTestHom_lift_square hN₁).symm) E' hE₂ ?_
    · exact congrArg SchemeTorsor.MapOver.hom this
    change E' ≫ θ.hom ≫ _ = E' ≫ (C'.restrict hN₁).hom ≫ θ₁.hom
    rw [← Category.assoc E' θ.hom, hθ, Category.assoc, hr]
    have hL : (lift (β ≫ E) (j' ≫ w) ≫ (C.torsor M).act) ≫ (C.restrict hM₁).hom =
        j' ≫ lift (β₁ ≫ s) w ≫ (C.torsor M₁).act := by
      rw [Category.assoc, (C.restrict hM₁).act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
        Category.assoc, hE', ← Category.assoc β j, hj, Category.assoc, comp_lift_assoc]
    rw [← Category.assoc, hL, ← Category.assoc E' _ θ₁.hom, hE₂', Category.assoc]
    exact (congrArg (j' ≫ ·) hθ₁).symm.trans (Category.assoc _ _ _).symm

/-- **Points of one position at one point have isomorphic chains.** -/
theorem exists_chainHom_of_hasPosition (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
    {A B : RootedGrassmannianPoint k H X 0}
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : A.HasPosition P l) (hB : B.HasPosition P l) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain,
      f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧ f.map = g :=
  exists_chainHom_of_hasPositionShape P l g hp (hasPosition_iff_shape.1 hA).2
    (hasPosition_iff_shape.1 hB).2

end LanglandsTheory

end
