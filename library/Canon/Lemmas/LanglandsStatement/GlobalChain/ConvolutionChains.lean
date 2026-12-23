import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.Lemmas.LanglandsStatement.GlobalChain.HeckeChains
import Canon.Lemmas.LanglandsStatement.GlobalChain.IteratedChains

/-!
# Convolution composes modifications

A chain over convolution followed by the Hecke map is a modification of a bundle at some points and
one of the result at other points.  Its restriction along the convolution forgets the bundle in
between: it is the chain of the composite modification, at all points.

## Main definitions

* `LanglandsStatement.ConvolutionChains.convolution`: the operation with the part by which the
  convolved colour acts.
* `LanglandsStatement.ConvolutionChains.compose`: the composite of two modifications.

## Main results

* `LanglandsStatement.ConvolutionChains.exists_convolution`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
open InfinityCat
open LanglandsStatement.HeckeActionOperad
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains
open LanglandsTheory.ColourChains (nodeι liftDomain_nodeι)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.ConvolutionChains

section Operations

variable (n m : ℕ)

/-- Convolution followed by the Hecke map: two Hecke colours act in turn. -/
abbrev inTurn : ModuleOperation.{w} :=
  ⟨pairObject n m, moduleObject (n + m + 1 + 1), convolveMap n m ≫ heckeMap (n + m + 1)⟩

/-- The Hecke map for the labels of both colours. -/
abbrev atOnce : ModuleOperation.{w} :=
  ⟨heckeObject (n + m + 1), moduleObject (n + m + 1 + 1), heckeMap (n + m + 1)⟩

/-- The second operation is a part of the first, which convolution precedes. -/
def convolution : inTurn.{w} n m ⟶ atOnce n m :=
  show Operation.Hom _ _ from
    { pre := convolveMap n m
      post := 𝟙 _
      fac := congrArg (convolveMap n m ≫ ·) (Category.comp_id _)
      map_root := congrFun (positionMap_id _ _) _ }

/-- Each colour of the pair acts at its own labels. -/
theorem act_inTurn (a : Fin 2) :
    (convolveMap.{w} n m ≫ heckeMap (n + m + 1)).act a = some (unionLabel n m a) :=
  compAct_of_index (convolveMap n m) (heckeMap _) (b := (0 : Fin 1)) rfl

theorem isSteps_atOnce : IsSteps (ρ := atOnce.{w} n m) fun _ : Fin 1 => (0 : Fin 1) :=
  HeckeChains.isSteps (Set.eq_singleton_iff_unique_mem.2
    ⟨⟨rfl, rfl⟩, fun a _ => Subsingleton.elim (α := Fin 1) a 0⟩)

theorem isSteps_inTurn : IsSteps (ρ := inTurn.{w} n m) ![(0 : Fin 2), (1 : Fin 2)] := by
  have h (a : Fin 2) : a ∈ ModuleOperation.actingInputs (inTurn.{w} n m) :=
    ⟨Option.isSome_iff_exists.2 ⟨_, act_inTurn n m a⟩, isHecke_pair n m a⟩
  refine IteratedChains.isSteps ⟨h 0, h 1, Or.inr (Or.inr ⟨(0 : Fin 1), (0 : Fin 1), rfl, rfl,
    Or.inr ⟨rfl, (0 : Fin (n + m + 1 + 1)), ⟨(0 : Fin (n + 1)), trivial⟩,
      ⟨(0 : Fin (m + 1)), trivial⟩, Nat.zero_lt_one⟩⟩)⟩ ?_
  exact (Set.eq_univ_of_forall h).trans
    (Set.eq_univ_of_forall (Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩)).symm

/-- The labels of the two colours, among those of the module. -/
abbrev pairLabel (a : Fin 2) (i : ULift.{u} ((pairObject.{w} n m).points.colour a).Label) :
    Fin (inTurn.{w} n m).tgt.size :=
  unionLabel.{w} n m a i.down

theorem hasLabels_inTurn :
    HasLabels (ρ := inTurn.{w} n m) (pairLabel.{u, w} n m) ![(0 : Fin 2), (1 : Fin 2)] := by
  have h (a : Fin 2) : Set.range (pairLabel.{u, w} n m a) =
      {j | ModuleOperation.Reaches (inTurn.{w} n m) a j} := Set.ext fun j =>
    ⟨fun ⟨i, hi⟩ => ⟨_, act_inTurn n m a, i.down, hi⟩, fun ⟨l, hl, i, hi⟩ =>
      ⟨⟨i⟩, (congrFun (Option.some_injective _ ((act_inTurn n m a).symm.trans hl)) i).trans hi⟩⟩
  exact Fin.forall_fin_two.2 ⟨h 0, h 1⟩

theorem isSplit_pairLabel : IteratedChains.IsSplit (pairLabel.{u, w} n m) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun j => ?_, ?_⟩
  · obtain ⟨a, i, rfl⟩ := exists_unionLabel_eq n m j
    match a, i with
    | 0, i => exact ⟨Sum.inl ⟨i⟩, rfl⟩
    | 1, i => exact ⟨Sum.inr ⟨i⟩, rfl⟩
  · rw [Fintype.card_sum, Fintype.card_ulift, Fintype.card_ulift]
    change Fintype.card (Fin (n + 1)) + Fintype.card (Fin (m + 1)) =
      Fintype.card (Fin (n + m + 1 + 1))
    simp only [Fintype.card_fin]
    omega

/-- The bundles before and after both modifications. -/
abbrev ends : Fin 2 → Fin 3 :=
  ![0, 2]

theorem castSucc_lt_ends_iff (i a : Fin 2) : (0 : Fin 1).castSucc < i ↔ a.castSucc < ends i := by
  decide +revert

/-- They are those before and after the modification at all points. -/
theorem lift_cut (i : Fin 2) :
    ((isSteps_atOnce.{w} n m).cut i).lift (convolution n m) =
      (isSteps_inTurn.{w} n m).cut (ends i) := by
  refine GlobalNode.ext (Set.ext fun (a : Fin 2) => ?_) (Set.image_empty _)
  have ha : a ∈ ModuleOperation.actingInputs (inTurn.{w} n m) :=
    ⟨Option.isSome_iff_exists.2 ⟨_, act_inTurn n m a⟩, isHecke_pair n m a⟩
  have h : a ∈ (((isSteps_atOnce.{w} n m).cut i).lift (convolution n m)).inputs ↔
      (0 : Fin 1) ∈ ((isSteps_atOnce.{w} n m).cut i).inputs :=
    ⟨fun h => h.2.elim (fun h => nomatch h) fun ⟨a', _, h⟩ =>
      Subsingleton.elim (α := Fin 1) a' 0 ▸ h, fun h => ⟨ha, Or.inr ⟨_, rfl, h⟩⟩⟩
  refine h.trans (((isSteps_atOnce.{w} n m).mem_cut (j := 0)).trans ?_)
  match a with
  | 0 => exact (castSucc_lt_ends_iff i 0).trans ((isSteps_inTurn.{w} n m).mem_cut (j := 0)).symm
  | 1 => exact (castSucc_lt_ends_iff i 1).trans ((isSteps_inTurn.{w} n m).mem_cut (j := 1)).symm

theorem cut_ends_le {i : Fin 2} {N : GlobalNode (atOnce.{w} n m)}
    (h : (isSteps_atOnce n m).cut i ≤ N) :
    (isSteps_inTurn n m).cut (ends i) ≤ N.lift (convolution n m) :=
  lift_cut n m i ▸ GlobalNode.lift_monotone (convolution n m) h

end Operations

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Modifications

variable [IsSeparated X.hom] {s : ℕ} {R : CommAlgCat.{u} k} (x : Fin s → (testScheme R ⟶ X))
  {P Q W : SchemeTorsor G (X ⊗ testScheme R)}

section

variable {ι : Type u} [Fintype ι] (l : ι → Fin s)

/-- The part of the curve off all points, in the part off some of them. -/
abbrev offAll : graphsComplement (fun t : ULift.{u} (Fin s) => x t.down) ⟶
    graphsComplement fun t => x (l t) :=
  graphsComplementRelabel (fun t => ULift.up (l t)) fun t : ULift.{u} (Fin s) => x t.down

theorem offAll_ι : offAll x l ≫ graphsComplementι (fun t => x (l t)) =
    graphsComplementι (fun t : ULift.{u} (Fin s) => x t.down) ≫ 𝟙 _ :=
  (graphsComplementRelabel_ι _ _).trans (Category.comp_id _).symm

/-- A modification at some points is one at all of them. -/
def atAll (β : P.pullback (graphsComplementι fun t => x (l t)) ≅
      Q.pullback (graphsComplementι fun t => x (l t))) :
    P.pullback (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down) ≅
      Q.pullback (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down) :=
  (MapOver.idMap P rfl).pullIso (MapOver.idMap Q rfl) (offAll x l) (offAll_ι x l) β

/-- Maps that agree along the modification at all points agree along it. -/
theorem agree_of_atAll {β : P.pullback (graphsComplementι fun t => x (l t)) ≅
      Q.pullback (graphsComplementι fun t => x (l t))} {T : Over (Spec (CommRingCat.of k))}
    {a : T ⟶ P.tot} {b : T ⟶ Q.tot}
    (h : Agree (P.pullbackFst (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down))
      ((atAll x l β).hom.hom ≫ Q.pullbackFst _) a b) :
    Agree (P.pullbackFst (graphsComplementι fun t => x (l t)))
      (β.hom.hom ≫ Q.pullbackFst _) a b := by
  obtain ⟨u, rfl, rfl⟩ := h
  have h := MapOver.pullIso_hom_fst (MapOver.idMap P rfl) (MapOver.idMap Q rfl) (offAll x l)
    (offAll_ι x l) β
  refine ⟨u ≫ ((MapOver.idMap P rfl).restrict (offAll x l) (offAll_ι x l)).hom, ?_, ?_⟩
  · rw [Category.assoc, MapOver.restrict_hom_fst, MapOver.idMap_hom, Category.comp_id]
  · rw [Category.assoc, ← h, MapOver.idMap_hom, Category.comp_id]
    rfl

end

variable {ι : Fin 2 → Type u} [∀ i, Fintype (ι i)] (l : ∀ i, ι i → Fin s)

/-- **The composite of two modifications**, at the points of both. -/
def compose (β : P.pullback (graphsComplementι fun t => x (l 0 t)) ≅
      Q.pullback (graphsComplementι fun t => x (l 0 t)))
    (γ : Q.pullback (graphsComplementι fun t => x (l 1 t)) ≅
      W.pullback (graphsComplementι fun t => x (l 1 t))) :
    P.pullback (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down) ≅
      W.pullback (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down) :=
  atAll x (l 0) β ≪≫ atAll x (l 1) γ

/-- Maps that agree along the composite agree along both modifications, with a map in between. -/
theorem exists_agree_of_compose {β : P.pullback (graphsComplementι fun t => x (l 0 t)) ≅
      Q.pullback (graphsComplementι fun t => x (l 0 t))}
    {γ : Q.pullback (graphsComplementι fun t => x (l 1 t)) ≅
      W.pullback (graphsComplementι fun t => x (l 1 t))} {T : Over (Spec (CommRingCat.of k))}
    {a : T ⟶ P.tot} {b : T ⟶ W.tot}
    (h : Agree (P.pullbackFst (graphsComplementι fun t : ULift.{u} (Fin s) => x t.down))
      ((compose x l β γ).hom.hom ≫ W.pullbackFst _) a b) :
    ∃ q : T ⟶ Q.tot,
      Agree (P.pullbackFst (graphsComplementι fun t => x (l 0 t)))
        (β.hom.hom ≫ Q.pullbackFst _) a q ∧
      Agree (Q.pullbackFst (graphsComplementι fun t => x (l 1 t)))
        (γ.hom.hom ≫ W.pullbackFst _) q b := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ≫ (atAll x (l 0) β).hom.hom ≫ Q.pullbackFst _, agree_of_atAll x (l 0) ⟨u, rfl, rfl⟩,
    agree_of_atAll x (l 1) ⟨u ≫ (atAll x (l 0) β).hom.hom, Category.assoc _ _ _,
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (Category.assoc _ _ _).symm)⟩⟩

variable {l}

/-- The tower of the composite of two modifications. -/
abbrev total (T : BundleTower X G l) : HeckeChains.OneStep X G s where
  algebra := T.algebra
  points := T.points
  bundle i := T.bundle (ends i)
  modification := fun | 0 => compose T.points l (T.modification 0) (T.modification 1)

end Modifications

/-- Maps that agree along a span are determined by each other. -/
theorem agree_unique {C : Type*} [Category C] {M P Q T T' : C} {p : M ⟶ P} {q : M ⟶ Q} [Mono p]
    {a : T ⟶ P} {b : T ⟶ Q} (h : Agree p q a b) {a' : T' ⟶ P} {b' : T' ⟶ Q}
    (h' : Agree p q a' b') {f : T' ⟶ T} (hf : f ≫ a = a') : f ≫ b = b' := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨u', rfl, rfl⟩ := h'
  rw [← Category.assoc, (cancel_mono p).1 ((Category.assoc _ _ _).trans hf)]

section Chains

variable [IsProper X.hom] {n m : ℕ} {T : BundleTower X G (pairLabel.{u, w} n m)}
  (E : ∀ N, Frame (isSteps_inTurn n m) T N) (E' : ∀ N, Frame (isSteps_atOnce n m) (total T) N)

theorem points_eq (i : Fin (atOnce.{w} n m).tgt.size) : (chain E').points i =
    testHom (𝟙 T.algebra) ≫ (chain E).points (ModuleOperation.labelMap (convolution n m) i) := by
  simp [testHom]
  rfl

/-- The part of the curve of a node, in that of its lift. -/
abbrev liftMap (N : GlobalNode (atOnce.{w} n m)) :=
  GlobalChain.liftDomain (A := chain E) (B := chain E') (convolution n m) (𝟙 T.algebra)
    (points_eq E E') N

/-- The bundles of the composite modification are those before and after both modifications. -/
theorem exists_torsorMap (N : GlobalNode (atOnce.{w} n m)) :
    ∃ t : MapOver (liftMap E E' N) (E' N).torsor (E (N.lift (convolution n m))).torsor, ∀ i hi,
      t.hom ≫ ((E _).bundle (ends i) (cut_ends_le n m hi)).hom = ((E' N).bundle i hi).hom := by
  obtain ⟨p, hp⟩ := (isSteps_atOnce n m).exists_cut_le N
  have hg := liftDomain_nodeι (A := chain E) (B := chain E') (convolution n m) (𝟙 T.algebra)
    (points_eq E E') N
  let t := ((E _).bundle (ends p) (cut_ends_le n m hp)).lift (((E' N).bundle p hp).compOver
    (MapOver.idMap (T.bundle (ends p)) (f := X ◁ testHom (𝟙 T.algebra)) (by simp [testHom])) rfl)
    (liftMap E E' N) hg
  have ht : t.hom ≫ ((E _).bundle (ends p) (cut_ends_le n m hp)).hom = ((E' N).bundle p hp).hom :=
    (MapOver.lift_hom_fst _ _ _ _).trans (Category.comp_id _)
  refine ⟨t, fun i hi => (isSteps_atOnce n m).forall_of_step hp (C := fun i => ∀ hi, t.hom ≫
    ((E _).bundle (ends i) (cut_ends_le n m hi)).hom = ((E' N).bundle i hi).hom) (fun _ => ht)
    (fun | 0 => fun h₀ h₁ => ?_) i hi hi⟩
  obtain ⟨q, hq, hq'⟩ := exists_agree_of_compose T.points (pairLabel n m) ((E' N).agree 0 h₀ h₁)
  have h := (isSteps_inTurn n m).cut_le_of_le (j := 1) (cut_ends_le n m h₀) (cut_ends_le n m h₁)
    (by decide) (by decide)
  have e₀ := (E _).agree 0 (cut_ends_le n m h₀) h
  have e₁ := (E _).agree 1 h (cut_ends_le n m h₁)
  have := mono_toSource (T.step 0)
  have := mono_toTarget (T.step 0)
  have := mono_toSource (T.step 1)
  have := mono_toTarget (T.step 1)
  exact ⟨fun H _ => agree_unique e₁ hq' (agree_unique e₀ hq (H h₀)),
    fun H _ => agree_unique e₀.symm hq.symm (agree_unique e₁.symm hq'.symm (H h₁))⟩

/-- **The restriction along convolution** of the chain of two modifications, to that of the
composite. -/
def composeMap : chain E ⟶ chain E' where
  operation := convolution n m
  map := 𝟙 T.algebra
  points_eq := points_eq E E'
  torsor N := (exists_torsorMap E E' N).choose
  naturality {N N'} h := by
    obtain ⟨p, hp⟩ := (isSteps_atOnce n m).exists_cut_le N
    have := mono_hom ((E (N.lift (convolution n m))).bundle (ends p) (cut_ends_le n m hp))
    refine (cancel_mono ((E (N.lift (convolution n m))).bundle (ends p) (cut_ends_le n m hp)).hom).1
      ?_
    have h₁ := (exists_torsorMap E E' N).choose_spec p hp
    have h₂ := (exists_torsorMap E E' N').choose_spec p (hp.trans h)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (restrict_bundle E' h p hp).trans (h₂.symm.trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrict_bundle E
      (GlobalNode.lift_monotone (convolution n m) h) _ _))).symm

end Chains

variable [IsProper X.hom] {ρ : ModuleOperation.{w}}

/-- The bundles of the chains after `i` modifications are those given by `B`. -/
def HasBundle {P : Type*} [Category P] (e : P ≌ (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ)
    (i : ℕ) (B : P → BunPoint (k := CommRingCat.of k) X G) : Prop :=
  ∀ (p : P) (N : GlobalNode (e.functor.obj p).1.operation) (hN : N.punctured = ∅),
    N.inputs.ncard = i → Nonempty ((e.functor.obj p).1.cutBundle N hN ≅ B p)

/-- Morphisms of chains over a map of operations carry over to isomorphic chains. -/
theorem exists_hom_of_iso {ρ' : ModuleOperation.{w}} {c : ρ ⟶ ρ'}
    {A A' : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ}
    {B B' : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ'} (α : A' ≅ A) (β : B ≅ B')
    (f : A.1 ⟶ B.1) (hf : GlobalChain.toOperation.IsHomLift c f)
    (hi : IsIso (GlobalChain.toAlgebra.map f)) :
    ∃ g : A'.1 ⟶ B'.1, GlobalChain.toOperation.IsHomLift c g ∧
      IsIso (GlobalChain.toAlgebra.map g) := by
  have hα := α.hom.2
  have hβ := β.hom.2
  have : IsIso α.hom.1 := (Functor.Fiber.fiberInclusion.mapIso α).isIso_hom
  have : IsIso β.hom.1 := (Functor.Fiber.fiberInclusion.mapIso β).isIso_hom
  refine ⟨α.hom.1 ≫ f ≫ β.hom.1, inferInstance, ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

variable (X G) in
/-- Two modifications in turn. -/
abbrev pairs (n m : ℕ) :=
  ClassicalPrestack.fiberProduct
    (heckeModified (k := CommRingCat.of k) X G (ULift.{u} (Fin (n + 1))))
    (heckeSource X G (ULift.{u} (Fin (m + 1))))

/-- **Convolution composes modifications.** The chains over convolution followed by the Hecke map
are the pairs of modifications of which the second starts where the first ends, those over the Hecke
map are the modifications at the points of both, and the restriction of chains along convolution
takes a pair to its composite. -/
theorem exists_convolution (n m : ℕ) :
    ∃ (e : (pairs X G n m).obj ≌ (GlobalChain.toOperation (X := X) (G := G)).Fiber (inTurn.{w} n m))
      (e' : HeckePoint (k := CommRingCat.of k) X G (ULift.{u} (Fin (n + m + 1 + 1))) ≌
        (GlobalChain.toOperation (X := X) (G := G)).Fiber (atOnce.{w} n m)),
      (HasBundle e 0 (fun p => (heckeSource X G _).obj p.fst) ∧
        HasBundle e 1 (fun p => (heckeModified X G _).obj p.fst) ∧
        HasBundle e 2 fun p => (heckeModified X G _).obj p.snd) ∧
      (HasBundle e' 0 (heckeSource X G _).obj ∧ HasBundle e' 1 (heckeModified X G _).obj) ∧
      ∀ {R : CommAlgCat.{u} k} (x : Fin (n + m + 1 + 1) → (testScheme R ⟶ X))
        {P Q W : SchemeTorsor G (X ⊗ testScheme R)}
        (β : P.pullback (graphsComplementι fun i : ULift.{u} (Fin (n + 1)) =>
          x (leftLabel n m i.down)) ≅ Q.pullback (graphsComplementι _))
        (γ : Q.pullback (graphsComplementι fun i : ULift.{u} (Fin (m + 1)) =>
          x (rightLabel n m i.down)) ≅ W.pullback (graphsComplementι _)),
        ∃ f : (e.functor.obj ⟨⟨R, _, P, Q, β⟩, ⟨R, _, Q, W, γ⟩, Iso.refl _, IsHomLift.id rfl⟩).1 ⟶
            (e'.functor.obj ⟨R, _, P, W, compose x (pairLabel.{u, w} n m) β γ⟩).1,
          GlobalChain.toOperation.IsHomLift (convolution n m) f ∧
            IsIso (GlobalChain.toAlgebra.map f) := by
  have := IteratedChains.full_toPair (X := X) (G := G) (isSplit_pairLabel.{u, w} n m)
  have := IteratedChains.essSurj_toPair (X := X) (G := G) (isSplit_pairLabel.{u, w} n m)
  let F := IteratedChains.toPair X G (pairLabel.{u, w} n m)
  have : F.IsEquivalence := { }
  let F' := HeckeChains.toHecke X G (atOnce.{w} n m).tgt.size
  have hl := hasLabels_inTurn.{u, w} n m
  have hl' := HeckeChains.hasLabels.{u, w} (ρ := atOnce n m) (a := (0 : Fin 1))
    fun j => ⟨_, rfl, j, rfl⟩
  let e := equivalence (isSteps_inTurn n m) hl F
  let e' := equivalence (isSteps_atOnce n m) hl' F'
  refine ⟨e, e', ⟨fun p N hN h => ?_, fun p N hN h => ?_, fun p N hN h => ?_⟩,
    ⟨fun p N hN h => ?_, fun p N hN h => ?_⟩, fun {R} x {P Q W} β γ => ?_⟩
  · obtain ⟨T, ⟨t⟩, hT⟩ := exists_tower (isSteps_inTurn n m) hl F p
    exact (hT 0 N hN h).map fun e => e ≪≫ (heckeSource X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductFst _ _).toFunctor.mapIso t)
  · obtain ⟨T, ⟨t⟩, hT⟩ := exists_tower (isSteps_inTurn n m) hl F p
    exact (hT 1 N hN h).map fun e => e ≪≫ (heckeModified X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductFst _ _).toFunctor.mapIso t)
  · obtain ⟨T, ⟨t⟩, hT⟩ := exists_tower (isSteps_inTurn n m) hl F p
    exact (hT 2 N hN h).map fun e => e ≪≫ (heckeModified X G _).toFunctor.mapIso
      ((ClassicalPrestack.fiberProductSnd _ _).toFunctor.mapIso t)
  · obtain ⟨T, ⟨t⟩, hT⟩ := exists_tower (isSteps_atOnce n m) hl' F' p
    exact (hT 0 N hN h).map fun e => e ≪≫ (heckeSource X G _).toFunctor.mapIso t
  · obtain ⟨T, ⟨t⟩, hT⟩ := exists_tower (isSteps_atOnce n m) hl' F' p
    exact (hT 1 N hN h).map fun e => e ≪≫ (heckeModified X G _).toFunctor.mapIso t
  · let T : BundleTower X G (pairLabel.{u, w} n m) :=
      ⟨R, x, fun | 0 => P | 1 => Q | 2 => W, fun | 0 => β | 1 => γ⟩
    let α := (toFibre X G (isSteps_inTurn n m) hl).mapIso (F.asEquivalence.unitIso.app T)
    let α' := (toFibre X G (isSteps_atOnce n m) hl').mapIso (F'.asEquivalence.unitIso.app (total T))
    let f := composeMap (frame (isSteps_inTurn n m) hl T) (frame (isSteps_atOnce n m) hl' (total T))
    exact exists_hom_of_iso α.symm α' f (IsHomLift.map GlobalChain.toOperation f)
      (inferInstanceAs (IsIso (𝟙 R)))

end LanglandsStatement.ConvolutionChains

end
