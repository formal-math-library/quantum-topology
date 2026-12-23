import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.PlainChainHom

/-!
# The chain of one bundle with a root

A bundle on the curve with a root of the line gives a chain with roots over the identity of the
module without labels, whose bundle with root at the cut is isomorphic to the given one.

## Main definitions

* `LanglandsTheory.SingleBundle.functor`: the chains of the bundles with roots, as a functor.
* `LanglandsTheory.SingleBundle.toStart`: the comparison with the bundle with root at the cut.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace LanglandsTheory.SingleBundle

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- The identity operation of the module without labels. -/
def operation : ModuleOperation.{w} :=
  ⟨moduleObject 0, moduleObject 0, 𝟙 _⟩

/-- It is plain. -/
theorem isPlain_operation : PlainChain.IsPlain operation.{w} :=
  ⟨rfl, rfl⟩

/-- It has no labels, so no points. -/
def points (R : CommAlgCat.{u} k) (i : Fin operation.{w}.tgt.size) : testScheme R ⟶ X :=
  Fin.elim0 i

section Lift

variable {B : Scheme.{u}} {H : Over B} [GrpObj H] {Y U U' U'' : Over B}
  {P : SchemeTorsor H Y} {Q : SchemeTorsor H U} {Q' : SchemeTorsor H U'}
  {Q'' : SchemeTorsor H U''} {j : U ⟶ Y} {j' : U' ⟶ Y} {j'' : U'' ⟶ Y}
  (e : SchemeTorsor.MapOver j Q P) (e' : SchemeTorsor.MapOver j' Q' P)
  (e'' : SchemeTorsor.MapOver j'' Q'' P)

/-- A torsor over another lifts to itself along the identity by the identity. -/
theorem lift_self (r : U ⟶ U) (w : r ≫ j = j) (hr : r = 𝟙 U) : (e.lift e r w).hom = 𝟙 _ := by
  refine e.isPullback.hom_ext
    ((SchemeTorsor.MapOver.lift_hom_fst e e r w).trans (Category.id_comp _).symm) ?_
  rw [(e.lift e r w).isPullback.w, hr, Category.comp_id, Category.id_comp]

/-- Lifts compose. -/
theorem lift_trans (r' : U'' ⟶ U') (r : U' ⟶ U) (r'' : U'' ⟶ U) (w' : r' ≫ j' = j'')
    (w : r ≫ j = j') (w'' : r'' ≫ j = j'') (h : r' ≫ r = r'') :
    (e'.lift e'' r' w').hom ≫ (e.lift e' r w).hom = (e.lift e'' r'' w'').hom := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, SchemeTorsor.MapOver.lift_hom_fst, SchemeTorsor.MapOver.lift_hom_fst,
      SchemeTorsor.MapOver.lift_hom_fst]
  · rw [Category.assoc, (e.lift e' r w).isPullback.w, ← Category.assoc,
      (e'.lift e'' r' w').isPullback.w, Category.assoc, (e.lift e'' r'' w'').isPullback.w, h]

end Lift

section Constant

variable {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
  (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (P : SchemeTorsor G (X ⊗ testScheme R))

/-- The inclusion of the part of the curve of a node. -/
abbrev nodeι (n : GlobalNode ρ) : n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι fun p : {p // p ∈ n.puncturedPoints x} => p.1

/-- Restriction of nodes keeps the inclusions. -/
theorem restrictDomain_nodeι {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ nodeι x n = nodeι x n' :=
  (GlobalNode.domainHom_ι _ _ _ _ _).trans (by simp [testHom])

/-- Restrictions of nodes compose. -/
theorem restrictDomain_trans {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
      GlobalNode.restrictDomain x (h.trans h') :=
  graphsComplement.hom_ext ((Category.assoc _ _ _).trans
    (((congrArg (GlobalNode.restrictDomain x h' ≫ ·) (restrictDomain_nodeι x h)).trans
      (restrictDomain_nodeι x h')).trans (restrictDomain_nodeι x (h.trans h')).symm))

omit [IsProper X.hom] in
/-- At every node the torsor has an inverse image. -/
theorem exists_nodeTorsors : ∃ T : ∀ n : GlobalNode ρ, SchemeTorsor G (n.domain x),
    ∀ n, Nonempty (SchemeTorsor.MapOver (nodeι x n) (T n) P) :=
  ⟨fun n => P.pullback (nodeι x n), fun _ => ⟨SchemeTorsor.MapOver.ofPullback P _⟩⟩

/-- The inverse image at a node. -/
def nodeTorsor (n : GlobalNode ρ) : SchemeTorsor G (n.domain x) :=
  (exists_nodeTorsors x P).choose n

/-- Its map to the torsor. -/
def nodeProj (n : GlobalNode ρ) : SchemeTorsor.MapOver (nodeι x n) (nodeTorsor x P n) P :=
  ((exists_nodeTorsors x P).choose_spec n).some

/-- A chain from torsors at the nodes with their restrictions. -/
def ofRestrictions (T : ∀ n : GlobalNode ρ, SchemeTorsor G (n.domain x))
    (res : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      SchemeTorsor.MapOver (GlobalNode.restrictDomain x h) (T n') (T n))
    (hrefl : ∀ n, (res (le_refl n)).hom = 𝟙 _)
    (htrans : ∀ {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n''),
      (res h').hom ≫ (res h).hom = (res (h.trans h')).hom) : GlobalChain.{u, w} X G :=
  ⟨ρ, R, x, T, res, hrefl, htrans⟩

/-- The chain that has the restrictions of one torsor on the curve at all nodes. -/
def constantBundle : GlobalChain.{u, w} X G :=
  ofRestrictions x (nodeTorsor x P)
    (fun h => (nodeProj x P _).lift (nodeProj x P _) (GlobalNode.restrictDomain x h)
      (restrictDomain_nodeι x h))
    (fun n => lift_self (nodeProj x P n) (GlobalNode.restrictDomain x (le_refl n))
      (restrictDomain_nodeι x (le_refl n)) (graphsComplement.hom_ext
        ((restrictDomain_nodeι x (le_refl n)).trans (Category.id_comp _).symm)))
    (fun {_ _ _} h h' => lift_trans (nodeProj x P _) (nodeProj x P _) (nodeProj x P _)
      (GlobalNode.restrictDomain x h') (GlobalNode.restrictDomain x h)
      (GlobalNode.restrictDomain x (h.trans h')) (restrictDomain_nodeι x h')
      (restrictDomain_nodeι x h) (restrictDomain_nodeι x (h.trans h'))
      (restrictDomain_trans x h h'))

omit [IsProper X.hom] in
/-- A bundle maps to an inverse image of itself along maps composing to the identity. -/
theorem exists_toWhole {R : CommAlgCat.{u} k} {P : SchemeTorsor G (X ⊗ testScheme R)}
    {D : Over (Spec (CommRingCat.of k))} {i : D ⟶ X ⊗ testScheme R} {T : SchemeTorsor G D}
    (e : SchemeTorsor.MapOver i T P) (j : X ⊗ testScheme R ⟶ D) (h : j ≫ i = 𝟙 _) :
    ∃ t : (⟨R, P⟩ : BunPoint X G) ⟶ ⟨R, T.pullback j⟩, t.map = 𝟙 R :=
  ⟨{ map := 𝟙 R
     torsor := (SchemeTorsor.MapOver.ofPullback T j).compOver e (h.trans (by simp)) }, rfl⟩

/-- The torsor to that of the chain at a cut, over the identity. -/
theorem exists_toCut (n : GlobalNode ρ) (hn : n.punctured = ∅) :
    ∃ t : (⟨R, P⟩ : BunPoint X G) ⟶ ⟨R, (nodeTorsor x P n).pullback (n.wholeCurve x hn)⟩,
      t.map = 𝟙 R :=
  exists_toWhole (nodeProj x P n) (n.wholeCurve x hn) (GlobalNode.wholeCurve_ι x n hn)

end Constant

section Bundle

variable (P : BunPoint X G)

/-- The chain of a bundle. -/
abbrev chain : GlobalChain.{u, u + 1} X G :=
  constantBundle (points P.algebra) P.torsor

/-- The only cut of the chain of a bundle. -/
abbrev cut : GlobalCut (chain P).operation :=
  GlobalCut.start operation.{u + 1}

/-- The bundle to that of the chain at a cut, over the identity. -/
def toCut (c : GlobalCut (chain P).operation) : P ⟶ (chain P).cutBundle c.1 c.2 :=
  (exists_toCut (points P.algebra) P.torsor c.1 c.2).choose

/-- It lies over the identity. -/
theorem map_toCut (c : GlobalCut (chain P).operation) :
    (bunStack X G).p.map (toCut P c) = 𝟙 P.algebra :=
  (exists_toCut (points P.algebra) P.torsor c.1 c.2).choose_spec

end Bundle

section Root

variable (P : SquareRootPoint L)

/-- The root at a cut of the chain: the root of the bundle, over the same algebra. -/
def rootModule (c : GlobalCut (chain P.point).operation) :
    ModuleCat.{u} ((bunStack X G).p.obj ((chain P.point).cutBundle c.1 c.2)) :=
  P.root

/-- The line along the comparison is linear. -/
theorem map_toCut_smul (c : GlobalCut (chain P.point).operation)
    (r : (bunStack X G).p.obj P.point) (x : L.module P.point) :
    L.map (toCut P.point c) (r • x) =
      (show (bunStack X G).p.obj ((chain P.point).cutBundle c.1 c.2) from r) •
        L.map (toCut P.point c) x :=
  (L.map_smul _ r x).trans (congrArg (fun g : P.point.algebra ⟶ P.point.algebra =>
    (show (bunStack X G).p.obj ((chain P.point).cutBundle c.1 c.2) from g.hom r) •
      L.map (toCut P.point c) x) (map_toCut P.point c))

/-- The pairing at a cut. -/
def rootSquare (c : GlobalCut (chain P.point).operation) :
    rootModule P c →ₗ[(bunStack X G).p.obj ((chain P.point).cutBundle c.1 c.2)]
      rootModule P c →ₗ[(bunStack X G).p.obj ((chain P.point).cutBundle c.1 c.2)]
        L.module ((chain P.point).cutBundle c.1 c.2) :=
  LinearMap.mk₂ _ (fun (x y : P.root) => L.map (toCut P.point c) (P.square x y))
    (fun (x₁ x₂ y : P.root) => (congrArg (L.map (toCut P.point c))
      (P.square.map_add₂ x₁ x₂ y)).trans (map_add _ _ _))
    (fun r (x y : P.root) => (congrArg (L.map (toCut P.point c))
      (P.square.map_smul₂ (show (bunStack X G).p.obj P.point from r) x y)).trans
        (map_toCut_smul P c r _))
    (fun (x y₁ y₂ : P.root) => (congrArg (L.map (toCut P.point c))
      (map_add (P.square x) y₁ y₂)).trans (map_add _ _ _))
    (fun r (x y : P.root) => (congrArg (L.map (toCut P.point c))
      (map_smul (P.square x) (show (bunStack X G).p.obj P.point from r) y)).trans
        (map_toCut_smul P c r _))

/-- The pairing at a cut is surjective on tensors. -/
theorem rootSquare_surjective (c : GlobalCut (chain P.point).operation) :
    Function.Surjective (TensorProduct.lift (rootSquare P c)) := by
  refine LinearMap.range_eq_top.1 (top_unique ?_)
  rw [← L.span_range_map (toCut P.point c), Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  obtain ⟨v, rfl⟩ := P.square_surjective z
  induction v using TensorProduct.induction_on with
  | zero => exact (map_zero (L.map (toCut P.point c))).symm ▸ Submodule.zero_mem _
  | tmul x y => exact ⟨(show rootModule P c from x) ⊗ₜ (show rootModule P c from y), rfl⟩
  | add v v' hv hv' =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hv hv'

/-- The chain with roots of a bundle with a root. -/
def rootedChain : RootedGlobalChain.{u, u + 1} L :=
  ⟨chain P.point, rootModule P, fun _ => P.invertible, rootSquare P, rootSquare_surjective P⟩

/-- The bundle with root to that of the chain at the cut. -/
def toStart : P ⟶ (rootedChain P).rootPoint (cut P.point) where
  point := toCut P.point (cut P.point)
  root := AddMonoidHom.id P.root
  root_smul r x := (congrArg (fun g : P.point.algebra ⟶ P.point.algebra =>
    (show (bunStack X G).p.obj P.point from g.hom r) • x) (map_toCut P.point (cut P.point))).symm
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square _ _ := rfl

/-- It is an isomorphism. -/
instance isIso_toStart : IsIso (toStart P) :=
  have := SquareRootPoint.isStronglyCocartesian (toStart P)
  have h : (SquareRootPoint.base L).map (toStart P) = 𝟙 P.point.algebra :=
    map_toCut P.point (cut P.point)
  have : IsIso ((SquareRootPoint.base L).map (toStart P)) := by
    rw [h]
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
    ((SquareRootPoint.base L).map (toStart P)) (toStart P)

end Root

/-- The chain is over the identity of the module without labels. -/
theorem isPlain_rootedChain (P : SquareRootPoint L) :
    PlainChain.IsPlain (rootedChain P).chain.operation :=
  isPlain_operation

/-- The morphism of chains of a map of bundles with roots. -/
theorem exists_map {P Q : SquareRootPoint L} (f : P ⟶ Q) :
    ∃ (g : rootedChain P ⟶ rootedChain Q)
      (h : cut P.point = (cut Q.point).lift g.chain.operation),
      g.root h = inv (toStart P) ≫ f ≫ toStart Q :=
  PlainChain.exists_hom (isPlain_rootedChain P) (isPlain_rootedChain Q) _ _ _

/-- **The chains of bundles with roots.** -/
def functor : SquareRootPoint L ⥤ RootedGlobalChain.{u, u + 1} L where
  obj P := rootedChain P
  map f := (exists_map f).choose
  map_id P := by
    obtain ⟨h, e⟩ := (exists_map (𝟙 P)).choose_spec
    refine PlainChain.hom_ext (isPlain_rootedChain P) (isPlain_rootedChain P) h
      (Subtype.ext (cut P.point).1.lift_id.symm) ?_
    rw [e, Category.id_comp, IsIso.inv_hom_id]
    rfl
  map_comp {P Q R} f g := by
    obtain ⟨h, e⟩ := (exists_map (f ≫ g)).choose_spec
    obtain ⟨h₁, e₁⟩ := (exists_map f).choose_spec
    obtain ⟨h₂, e₂⟩ := (exists_map g).choose_spec
    have hfg : cut P.point = (cut R.point).lift
        (RootedGlobalChain.Hom.comp (exists_map f).choose
          (exists_map g).choose).chain.operation :=
      PlainChain.cut_eq (isPlain_rootedChain P) _ _
    refine PlainChain.hom_ext (isPlain_rootedChain P) (isPlain_rootedChain R) h hfg ?_
    refine e.trans (Eq.trans ?_ (RootedGlobalChain.Hom.comp_root _ _ hfg h₁ h₂).symm)
    rw [e₁, e₂]
    simp

/-- Its map of roots. -/
theorem root_map {P Q : SquareRootPoint L} (f : P ⟶ Q)
    (h : cut P.point = (cut Q.point).lift (functor.map f).chain.operation) :
    (functor.map f).root h = inv (toStart P) ≫ f ≫ toStart Q :=
  (exists_map f).choose_spec.2

end LanglandsTheory.SingleBundle

end
