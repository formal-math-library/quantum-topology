import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SingleBundle
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.HeckeKernel.StepObjects
import Canon.Lemmas.SatakeTheory.ModuleFibre.CurveFunctors

/-!
# The chains by which one Hecke colour acts are the Hecke stack

Over an operation with the module as output by which one Hecke colour acts, at some labels of the
module, a chain on the curve is a tuple of points, the bundle before the modification, the modified
one and an isomorphism of the two off the points at these labels: a point of the Hecke stack, with
further points at the other labels.

## Main definitions

* `LanglandsStatement.HeckeStackChains.modification`: the modification between two cuts.

## Main results

* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_heckeStack`
* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_prod`
* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_bundles`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.HeckeStackChains

/-- All labels of the module. -/
abbrev allLabels (ρ : ModuleOperation.{u + 1}) : ULift.{u} (Fin ρ.tgt.size) → Fin ρ.tgt.size :=
  ULift.down

/-- Tuples of points at complementary labels are parts of one tuple. -/
theorem exists_joined_tuple {ι ι' κ Y : Type*} {l : ι → κ} {l' : ι' → κ}
    (hl : Function.Bijective (Sum.elim l l')) (x : ι → Y) (y : ι' → Y) :
    ∃ z : κ → Y, (fun i => z (l i)) = x ∧ (fun i => z (l' i)) = y :=
  have e := (Equiv.ofBijective _ hl).symm_apply_apply
  ⟨fun j => Sum.elim x y ((Equiv.ofBijective _ hl).symm j),
    funext fun i => congrArg (Sum.elim x y) (e (Sum.inl i)),
    funext fun i => congrArg (Sum.elim x y) (e (Sum.inr i))⟩

section Operations

variable {σ ρ : ModuleOperation.{u + 1}} {ι : Type u} {l : ι → Fin ρ.tgt.size}

/-- The end lifts to the end along an identification. -/
theorem finish_lift (e : σ = ρ) : (finish ρ).lift (eqToHom e) = finish σ := by
  subst e
  exact lift_id _

/-- The node off some labels lifts to that off their images. -/
theorem offNode_lift (e : σ = ρ) : (offNode l).lift (eqToHom e) =
    offNode fun i => ModuleOperation.labelMap (eqToHom e) (l i) := by
  subst e
  exact (offNode l).lift_id

/-- One colour acts at the same labels over an identified operation. -/
theorem isStep_of_eq (e : σ = ρ) (h : IsStep l) :
    IsStep fun i => ModuleOperation.labelMap (eqToHom e) (l i) := by
  subst e
  exact h

/-- The labels of the module that come from a colour that acts. -/
theorem reaches_iff {a : Fin ρ.src.points.index.card}
    {l : (ρ.src.points.colour a).Label → Fin ρ.tgt.size} (h : ρ.hom.act a = some l)
    (j : Fin ρ.tgt.size) : ModuleOperation.Reaches ρ a j ↔
      j ∈ Set.range fun i : ULift.{u} (ρ.src.points.colour a).Label => l i.down := by
  constructor
  · rintro ⟨l', h', i, rfl⟩
    obtain rfl := Option.some_injective _ (h.symm.trans h')
    exact ⟨⟨i⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨l, h, i.down, rfl⟩

end Operations

section Modification

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{u + 1}} {ι : Type u}
  {d c : GlobalCut ρ} {N : GlobalNode ρ} {l : ι → Fin ρ.tgt.size}

/-- The node of a chain over an operation at a node of the operation. -/
abbrev nodeAt (a : (curveFibre X G ρ).obj) (N : GlobalNode ρ) : GlobalNode a.1.operation :=
  N.lift (eqToHom (operation_eq a))

/-- Morphisms over an operation keep nodes. -/
theorem nodeAt_lift {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (N : GlobalNode ρ) :
    nodeAt a N = (nodeAt b N).lift (GlobalChain.Hom.operation φ.1) := by
  rw [← GlobalNode.lift_comp, hom_operation φ, eqToHom_trans]

/-- The punctured labels of a node of a chain. -/
theorem nodeAt_punctured_subset (hl : N.punctured ⊆ Set.range l) (a : (curveFibre X G ρ).obj) :
    (nodeAt a N).punctured ⊆ Set.range fun i => labelAt a (l i) := by
  rintro _ ⟨_, hj, rfl⟩
  obtain ⟨i, rfl⟩ := hl hj
  exact ⟨i, rfl⟩

/-- Every label of a chain is at one of the operation. -/
theorem labelAt_surjective (a : (curveFibre X G ρ).obj) : Function.Surjective (labelAt a) :=
  fun i => ⟨ModuleOperation.labelMap (eqToHom (operation_eq a).symm) i,
    congrArg (fun f => ModuleOperation.labelMap f i)
      ((eqToHom_trans (operation_eq a) (operation_eq a).symm).trans (eqToHom_refl _ _))⟩

variable [Fintype ι]

variable (X G) in
/-- **The modification between two cuts** of a chain: the bundles at the cuts and their isomorphism
off the punctured labels of a node to which both restrict. -/
def modification (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l) :
    (curveFibre X G ρ).toBasedCategory ⥤ᵇ (heckeStack X G ι).toBasedCategory where
  obj a := chainPoint (d := cutAt a d) (c := cutAt a c) (N := nodeAt a N)
    (GlobalNode.lift_monotone _ hd) (GlobalNode.lift_monotone _ hc) (nodeAt_punctured_subset hl a)
  map {a b} φ := chainPointMap φ.1 (GlobalNode.lift_monotone _ hd) (GlobalNode.lift_monotone _ hc)
    (nodeAt_punctured_subset hl a) (GlobalNode.lift_monotone _ hd) (GlobalNode.lift_monotone _ hc)
    (nodeAt_punctured_subset hl b) (congrArg Subtype.val (cutAt_lift φ d)).le
    (congrArg Subtype.val (cutAt_lift φ c)).le (nodeAt_lift φ N).le fun i => labelAt_eq φ (l i)
  map_id _ := chainPointMap_id _ _ _ _ _ _ _
  map_comp φ ψ := chainPointMap_comp φ.1 ψ.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  w := rfl

end Modification

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Chains

variable {ι : Type u} [Fintype ι] {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {l : ι → Fin B.operation.tgt.size} {l' : ι → Fin A.operation.tgt.size}
  {D E : GlobalCut A.operation} {M : GlobalNode A.operation} {d e : GlobalCut B.operation}
  {N : GlobalNode B.operation}

/-- A morphism of the points of the Hecke stack of two chains by which one colour acts at all labels
is that of a morphism of chains. -/
theorem exists_chainHom_of_pointHom (h : IsStep l) (o : A.operation ⟶ B.operation)
    (hd : d = GlobalCut.start B.operation) (he : e = finish B.operation) (hN : N = offNode l)
    (hD : D = d.lift o) (hE : E = e.lift o) (hM : M = N.lift o)
    {hDM : D.1 ≤ M} {hEM : E.1 ≤ M} {hlM : M.punctured ⊆ Set.range l'} {hdN : d.1 ≤ N}
    {heN : e.1 ≤ N} {hlN : N.punctured ⊆ Set.range l}
    (m : chainPoint hDM hEM hlM ⟶ chainPoint hdN heN hlN)
    (hp : ∀ i, B.points i =
      testHom (HeckePoint.Hom.map m) ≫ A.points (ModuleOperation.labelMap o i)) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧
      ∀ (ed : D.1 ≤ d.1.lift f.operation) (ee : E.1 ≤ e.1.lift f.operation)
        (eN : M ≤ N.lift f.operation)
        (el : ∀ i, l' i = ModuleOperation.labelMap f.operation (l i)),
        chainPointMap f hDM hEM hlM hdN heN hlN ed ee eN el = m := by
  subst hd he hN hD hE hM
  obtain rfl : hdN = start_le_offNode l := rfl
  obtain rfl : heN = h.finish_le_offNode := rfl
  obtain rfl : hDM = GlobalNode.lift_monotone o (start_le_offNode l) := rfl
  obtain rfl : hEM = GlobalNode.lift_monotone o h.finish_le_offNode := rfl
  have := isIso_complementToNode B.points hlN subset_rfl
  obtain ⟨φ, p, q, -, hcomm, hφ, hm⟩ := exists_of_pointHom m
  have hp' : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i) := fun i =>
    (hp i).trans (congrArg (fun z => testHom z ≫ A.points (ModuleOperation.labelMap o i)) hφ)
  have w : GlobalChain.liftDomain o φ hp' (offNode l) ≫ nodeι A.points ((offNode l).lift o) =
      nodeι B.points (offNode l) ≫ X ◁ testHom φ :=
    GlobalNode.domainHom_ι _ _ _ _ _
  let t := nodeToCut (d := (GlobalCut.start B.operation).lift o)
    (GlobalNode.lift_monotone o (start_le_offNode l))
  let r := (nodeToCut (start_le_offNode l)).compOver p rfl
  have hr : r.hom = (nodeToCut (start_le_offNode l)).hom ≫ p.hom := rfl
  let n := t.lift r (GlobalChain.liftDomain o φ hp' (offNode l)) w
  have hs : (nodeToCut (start_le_offNode l)).hom ≫ p.hom = n.hom ≫ t.hom :=
    hr.symm.trans (MapOver.lift_hom_fst t r (GlobalChain.liftDomain o φ hp' (offNode l)) w).symm
  obtain ⟨f, ho, hf, hf'⟩ := exists_chainHom_of_step h o hp' p q n hs (hcomm n w hs)
  exact ⟨f, ho, fun h₀ h₁ _ _ => hm hf (hf' h₀ h₁).1 (hf' h₀ h₁).2⟩

omit [IsAlgClosed k] in
/-- A morphism to the point of a chain at equal cuts. -/
theorem exists_hom_chainPoint_of_eq {l m : ι → Fin A.operation.tgt.size}
    {d c d' c' : GlobalCut A.operation} {N N' : GlobalNode A.operation} (ed : d' = d) (ec : c' = c)
    (eN : N' = N) (el : m = l) {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l}
    (hd' : d'.1 ≤ N') (hc' : c'.1 ≤ N') (hl' : N'.punctured ⊆ Set.range m)
    {P : HeckePoint X (hopfGroup k H) ι} {φ : P.algebra ⟶ A.algebra}
    (h : ∃ g : P ⟶ chainPoint hd hc hl, HeckePoint.Hom.map g = φ) :
    ∃ g : P ⟶ chainPoint hd' hc' hl', HeckePoint.Hom.map g = φ := by
  subst ed ec eN el
  exact h

end Chains

section Equivalence

variable {ρ : ModuleOperation.{u + 1}} {ι ι' : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}

/-- A morphism of chains is determined by that of a modification. -/
theorem faithful_modification {d c : GlobalCut ρ} {N : GlobalNode ρ} (hd : d.1 ≤ N) (hc : c.1 ≤ N)
    (hl : N.punctured ⊆ Set.range l) :
    (modification X (hopfGroup k H) hd hc hl).toFunctor.Faithful where
  map_injective {_ _ φ ψ} e :=
    Subtype.ext (chainHom_ext_cut ((hom_operation φ).trans (hom_operation ψ).symm)
      (congrArg Subtype.val (cutAt_lift φ d)).le (congrArg Subtype.val (cutAt_lift ψ d)).le
      (congrArg (fun m => (heckeSource X (hopfGroup k H) ι).map m) e))

variable (h : IsStep l)

variable (X H) in
/-- The modification of a chain by which one colour acts. -/
abbrev stepModification : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
    (heckeStack X (hopfGroup k H) ι).toBasedCategory :=
  modification X (hopfGroup k H) (start_le_offNode l) h.finish_le_offNode subset_rfl

/-- Every morphism of modifications that is compatible with all points is that of one of chains. -/
theorem exists_map_stepModification_eq {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    (m : (stepModification X H h).obj a ⟶ (stepModification X H h).obj b)
    (hp : ∀ j, b.1.points (labelAt b j) =
      testHom (HeckePoint.Hom.map m) ≫ a.1.points (labelAt a j)) :
    ∃ φ : a ⟶ b, (stepModification X H h).map φ = m := by
  have hop : a.1.operation = b.1.operation := (operation_eq a).trans (operation_eq b).symm
  have hp' : ∀ i, b.1.points i = testHom (HeckePoint.Hom.map m) ≫
      a.1.points (ModuleOperation.labelMap (eqToHom hop) i) := fun i => by
    obtain ⟨j, rfl⟩ := labelAt_surjective b i
    exact (hp j).trans (congrArg (fun n => _ ≫ a.1.points n)
      (congrArg (fun f => ModuleOperation.labelMap f j) (eqToHom_trans hop (operation_eq b)).symm))
  have key : ∀ c : GlobalCut ρ, cutAt a c = (cutAt b c).lift (eqToHom hop) := fun c => by
    rw [cutAt, cutAt, lift_lift, eqToHom_trans]
  have key' : ∀ N : GlobalNode ρ, nodeAt a N = (nodeAt b N).lift (eqToHom hop) := fun N => by
    rw [← GlobalNode.lift_comp, eqToHom_trans]
  obtain ⟨f, hf, hf'⟩ := exists_chainHom_of_pointHom (isStep_of_eq (operation_eq b) h) (eqToHom hop)
    (start_lift_eqToHom (operation_eq b)) (finish_lift (operation_eq b))
    (offNode_lift (operation_eq b)) (key _) (key _) (key' _) m hp'
  let φ : a ⟶ b := ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 (hf.trans (by simp; rfl))⟩
  exact ⟨φ, hf' (congrArg Subtype.val (cutAt_lift φ _)).le
    (congrArg Subtype.val (cutAt_lift φ _)).le (nodeAt_lift φ _).le fun i => labelAt_eq φ (l i)⟩

/-- Every modification, with points at all labels, is that of a chain. -/
theorem exists_hom_stepModification {R : CommAlgCat.{u} k} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x)) :
    ∃ (a : (curveFibre X (hopfGroup k H) ρ).obj)
      (g : (show (heckeStack X (hopfGroup k H) ι).obj from ⟨R, fun i => x (l i), S, Q, β⟩) ⟶
        (stepModification X H h).obj a),
      (heckeStack X (hopfGroup k H) ι).p.IsHomLift (𝟙 R) g ∧
        (tupleFunctor X (hopfGroup k H) ρ).obj a = ⟨R, fun i => x i.down⟩ := by
  obtain ⟨T, r, hr, g, hg⟩ := exists_chain_of_modification (x := x) β h
  let a : (curveFibre X (hopfGroup k H) ρ).obj := ⟨T.chainOf @r hr, rfl⟩
  obtain ⟨g', hg'⟩ := exists_hom_chainPoint_of_eq (A := T.chainOf @r hr)
    (start_lift_eqToHom (operation_eq a)) (finish_lift (operation_eq a))
    (offNode_lift (operation_eq a)) rfl
    (GlobalNode.lift_monotone (eqToHom (operation_eq a)) (start_le_offNode l))
    (GlobalNode.lift_monotone _ h.finish_le_offNode) (nodeAt_punctured_subset subset_rfl a)
    ⟨g, hg⟩
  exact ⟨a, g', IsHomLift.of_fac' _ _ _ rfl rfl (hg'.trans (by simp; rfl)), rfl⟩

/-- **The chains by which one Hecke colour acts at all labels are the Hecke stack**: the bundle at
the start is the one before the modification, that at the end is the modified one, and the points
are the same. -/
theorem exists_isEquivalence_heckeStack (h : IsStep (allLabels ρ)) :
    ∃ F : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
        (heckeStack X (hopfGroup k H) (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (heckeSource X (hopfGroup k H) _) = cutFunctor (GlobalCut.start ρ) ∧
        F.comp (heckeModified X (hopfGroup k H) _) = cutFunctor (finish ρ) ∧
        F.comp (heckePoints X (hopfGroup k H) _) = tupleFunctor X (hopfGroup k H) ρ :=
  ⟨stepModification X H h,
    { faithful := faithful_modification _ _ _
      full := ⟨fun m => exists_map_stepModification_eq h m fun j => HeckePoint.Hom.points_eq m ⟨j⟩⟩
      essSurj := ⟨fun ⟨R, x, S, Q, β⟩ => by
        obtain ⟨a, g, hg, -⟩ := exists_hom_stepModification h (fun i => x ⟨i⟩) β
        have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ g (R := R)
        exact ⟨a, ⟨(asIso g).symm⟩⟩⟩ }, rfl, rfl, rfl⟩

/-- **The chains by which one Hecke colour acts at some labels are the Hecke stack with further
points**, which are those at the other labels. -/
theorem exists_isEquivalence_prod {l' : ι' → Fin ρ.tgt.size} (h : IsStep l)
    (hl : Function.Bijective (Sum.elim l' l)) :
    ∃ F : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
        ((heckeStack X (hopfGroup k H) ι).prod (pointsStack X ι')).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((ClassicalPrestack.fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) ι)) =
          cutFunctor (GlobalCut.start ρ) ∧
        F.comp ((ClassicalPrestack.fiberProductFst _ _).comp (heckeModified X (hopfGroup k H) ι)) =
          cutFunctor (finish ρ) ∧
        F.comp ((ClassicalPrestack.fiberProductFst _ _).comp (heckePoints X (hopfGroup k H) ι)) =
          (tupleFunctor X (hopfGroup k H) ρ).comp (pointsStackMap X fun i => ⟨l i⟩) ∧
        F.comp (ClassicalPrestack.fiberProductSnd _ _) =
          (tupleFunctor X (hopfGroup k H) ρ).comp (pointsStackMap X fun i => ⟨l' i⟩) := by
  let p : (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).toBasedCategory ⥤ᵇ
      (pointsStack X ι').toBasedCategory := pointsStackMap X fun i => ⟨l' i⟩
  let t := (tupleFunctor X (hopfGroup k H) ρ).comp p
  refine ⟨ClassicalPrestack.prodLift (stepModification X H h) t,
    { faithful := ⟨fun e => (faithful_modification (start_le_offNode l) h.finish_le_offNode
        subset_rfl).map_injective (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e)⟩
      full := ⟨fun {a b} μ => ?_⟩
      essSurj := ⟨?_⟩ }, rfl, rfl, rfl, rfl⟩
  · have hμ : HeckePoint.Hom.map μ.fst = μ.snd.val :=
      (Category.comp_id _).symm.trans (μ.w.trans (Category.id_comp _))
    obtain ⟨φ, hφ⟩ := exists_map_stepModification_eq h μ.fst fun j => by
      obtain ⟨i | i, rfl⟩ := hl.2 j
      · exact hμ ▸ (congrFun μ.snd.2 i).symm
      · exact HeckePoint.Hom.points_eq μ.fst i
    exact ⟨φ, ClassicalPrestack.FiberProductPoint.Hom.ext hφ (CategoryOfElements.ext _ _ _
      ((congrArg HeckePoint.Hom.map hφ).trans hμ))⟩
  · let Y := (heckeStack X (hopfGroup k H) ι).prod (pointsStack X ι')
    rintro ⟨⟨R, x, S, Q, β⟩, ⟨R', y⟩, iso, hiso⟩
    obtain rfl : R' = R := ClassicalPrestack.FiberProductPoint.base_eq
      (⟨⟨R, x, S, Q, β⟩, ⟨R', y⟩, iso, hiso⟩ : Y.obj)
    obtain ⟨z, rfl, rfl⟩ := exists_joined_tuple hl y x
    obtain ⟨a, g, hg, ha⟩ := exists_hom_stepModification h z β
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (show (pointsStack X ι').obj from ⟨R', fun i => z (l' i)⟩) ⟶ t.obj a,
        (pointsStack X ι').p.IsHomLift (𝟙 R') ψ := by
      rw [show t.obj a = ⟨R', fun i => z (l' i)⟩ from congrArg p.obj ha]
      exact ⟨𝟙 _, IsHomLift.id rfl⟩
    obtain ⟨μ, hμ, -, -⟩ := LanglandsTheory.BunPicard.exists_prod_hom
      (P := (⟨⟨R', _, S, Q, β⟩, ⟨R', fun i => z (l' i)⟩, iso, hiso⟩ : Y.obj))
      (Q := (ClassicalPrestack.prodLift (stepModification X H h) t).obj a) (R := R') g ψ
      (hφ := hg) (hψ := hψ)
    have : IsIso μ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id Y μ (R := R')
    exact ⟨a, ⟨(asIso μ).symm⟩⟩

end Equivalence

section Idle

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{u + 1}}

/-- The bundle at the start and the points of a chain. -/
abbrev toBundles (X G : Over (Spec (CommRingCat.of k))) [IsProper X.hom] [GrpObj G]
    (ρ : ModuleOperation.{u + 1}) : (curveFibre X G ρ).toBasedCategory ⥤ᵇ
      ((bunStack X G).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory :=
  ClassicalPrestack.prodLift (cutFunctor (GlobalCut.start ρ)) (tupleFunctor X G ρ)

/-- Every bundle with a tuple of points is that of a chain. -/
theorem essSurj_toBundles : (toBundles X G ρ).toFunctor.EssSurj where
  mem_essImage := by
    let Y := (bunStack X G).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))
    rintro ⟨P, ⟨R, x⟩, iso, hl⟩
    obtain rfl : R = P.algebra :=
      ClassicalPrestack.FiberProductPoint.base_eq (⟨P, ⟨R, x⟩, iso, hl⟩ : Y.obj)
    let a : (curveFibre X G ρ).obj :=
      ⟨LanglandsTheory.SingleBundle.constantBundle (ρ := ρ) (fun i => x ⟨i⟩) P.torsor, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : P ⟶ ((toBundles X G ρ).obj a).fst, t.map = 𝟙 P.algebra :=
      LanglandsTheory.SingleBundle.exists_toCut _ P.torsor (cutAt a (GlobalCut.start ρ)).1
        (cutAt a (GlobalCut.start ρ)).2
    have : (bunStack X G).p.IsHomLift (𝟙 P.algebra) t :=
      IsHomLift.of_fac' _ _ _ rfl rfl (ht.trans (by simp; rfl))
    have : IsIso t := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ t (R := P.algebra)
    obtain ⟨μ, hμ, -, -⟩ := LanglandsTheory.BunPicard.exists_prod_hom
      (P := (toBundles X G ρ).obj a) (Q := ⟨P, ⟨P.algebra, x⟩, iso, hl⟩) (R := P.algebra) (inv t)
      (𝟙 ((toBundles X G ρ).obj a).snd)
      (hφ := IsHomLift.lift_id_inv_isIso (bunStack X G).p P.algebra t) (hψ := IsHomLift.id rfl)
    have : IsIso μ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id Y μ (R := P.algebra)
    exact ⟨a, ⟨asIso μ⟩⟩

variable (h : ModuleOperation.actingInputs ρ = ∅)
include h

/-- When no Hecke colour acts, the start restricts to every node of a chain. -/
theorem cutAt_start_le (a : (curveFibre X G ρ).obj) (n : GlobalNode a.1.operation) :
    (cutAt a (GlobalCut.start ρ)).1 ≤ n := by
  have e : ModuleOperation.actingInputs a.1.operation = ∅ := (operation_eq a).symm ▸ h
  rw [cutAt, start_lift_eqToHom]
  exact start_le_of_inputs_eq_empty (Set.subset_empty_iff.1 (n.inputs_subset.trans e.le))

/-- A morphism of chains is determined by that of the bundles. -/
theorem faithful_toBundles : (toBundles X G ρ).toFunctor.Faithful where
  map_injective {_ b φ ψ} e :=
    Subtype.ext (chainHom_ext (cutAt_start_le h b) ((hom_operation φ).trans (hom_operation ψ).symm)
      _ _ (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e))

/-- Every morphism of bundles with tuples of points is that of one of chains. -/
theorem full_toBundles : (toBundles X G ρ).toFunctor.Full where
  map_surjective {a b} μ := by
    let m : (cutFunctor (GlobalCut.start ρ)).obj a ⟶ (cutFunctor (GlobalCut.start ρ)).obj b := μ.fst
    have hop : a.1.operation = b.1.operation := (operation_eq a).trans (operation_eq b).symm
    have hm : m.map = μ.snd.val :=
      (Category.comp_id _).symm.trans (μ.w.trans (Category.id_comp _))
    have hp : ∀ i, b.1.points i =
        testHom m.map ≫ a.1.points (ModuleOperation.labelMap (eqToHom hop) i) := by
      intro i
      obtain ⟨j, rfl⟩ := labelAt_surjective b i
      refine (congrFun μ.snd.2 ⟨j⟩).symm.trans ?_
      rw [hm]
      exact congrArg (fun l => _ ≫ a.1.points l) (congrArg (fun f => ModuleOperation.labelMap f j)
        (eqToHom_trans hop (operation_eq b)).symm)
    obtain ⟨f, hf, hf'⟩ := exists_chainHom (cutAt_start_le h b) (eqToHom hop)
      (D := cutAt a (GlobalCut.start ρ)) (by rw [cutAt, cutAt, lift_lift, eqToHom_trans]) m hp
    let φ : a ⟶ b := ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 (hf.trans (by simp; rfl))⟩
    have hφ : (cutFunctor (GlobalCut.start ρ)).map φ = m := hf' _
    exact ⟨φ, ClassicalPrestack.FiberProductPoint.Hom.ext hφ
      (CategoryOfElements.ext _ _ _ ((congrArg BunPoint.Hom.map hφ).trans hm))⟩

/-- **When no Hecke colour acts, the chains are bundles with a tuple of points.** -/
theorem exists_isEquivalence_bundles :
    ∃ F : (curveFibre X G ρ).toBasedCategory ⥤ᵇ
        ((bunStack X G).prod (pointsStack X (ULift.{u} (Fin ρ.tgt.size)))).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp (ClassicalPrestack.fiberProductFst _ _) = cutFunctor (GlobalCut.start ρ) ∧
        F.comp (ClassicalPrestack.fiberProductSnd _ _) = tupleFunctor X G ρ :=
  ⟨toBundles X G ρ,
    { faithful := faithful_toBundles h
      full := full_toBundles h
      essSurj := essSurj_toBundles }, rfl, rfl⟩

end Idle

end LanglandsStatement.HeckeStackChains

end
