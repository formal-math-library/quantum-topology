import Canon.LanglandsStatement.GlobalChain
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# Morphisms of the chains of one bundle

A bundle on the curve times a test scheme gives the chain of its restrictions at every tuple.  A
map of operations and a map of algebras that take the points to one another, with a map of the
bundles over it, give a morphism of these chains; identities give the identity and composites
give composites.  Chains of one label over the base at different points have no morphism.

## Main definitions and results

* `LanglandsTheory.ColourChains.constantChain`, `constantFst`: the chain of a bundle.
* `LanglandsTheory.ColourChains.bundleHom`, `bundleHom_id`, `bundleHom_comp`: the morphisms of such
  chains, identities and composites.
* `LanglandsTheory.ColourChains.heckeStep`: the operation of one acting colour.
* `LanglandsTheory.ColourChains.isEmpty_hom`: different points give no morphism.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsTheory.ColourChains

section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' U'' : Over B}
  {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {Q : SchemeTorsor G U} {Q' : SchemeTorsor G U'}
  {Q'' : SchemeTorsor G U''}

/-- Over one torsor a map over the identity is the identity. -/
theorem mapOver_self {j : U ⟶ Y} (e : MapOver j Q P) {r : U ⟶ U} (m : MapOver r Q Q)
    (hm : m.hom ≫ e.hom = e.hom) (hr : r = 𝟙 U) : m.hom = 𝟙 _ :=
  e.isPullback.hom_ext (hm.trans (Category.id_comp _).symm)
    (m.isPullback.w.trans (by subst hr; simp))

/-- Over one torsor maps compose. -/
theorem mapOver_comp {j : U ⟶ Y} {j' : U' ⟶ Y} {j'' : U'' ⟶ Y} (e : MapOver j Q P)
    (e' : MapOver j' Q' P) (e'' : MapOver j'' Q'' P) {r : U' ⟶ U} {r' : U'' ⟶ U'} {r'' : U'' ⟶ U}
    (m : MapOver r Q' Q) (m' : MapOver r' Q'' Q') (m'' : MapOver r'' Q'' Q)
    (hm : m.hom ≫ e.hom = e'.hom) (hm' : m'.hom ≫ e'.hom = e''.hom)
    (hm'' : m''.hom ≫ e.hom = e''.hom) (hr : r' ≫ r = r'') : m'.hom ≫ m.hom = m''.hom := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hm, hm', hm'']
  · rw [Category.assoc, m.isPullback.w, ← Category.assoc, m'.isPullback.w, Category.assoc, hr,
      m''.isPullback.w]

/-- Maps of torsors over a square commute with restriction. -/
theorem mapOver_square {f : Y' ⟶ Y} (eP : MapOver f P' P) {V V' : Over B} {R : SchemeTorsor G V}
    {R' : SchemeTorsor G V'} {j : U ⟶ Y} {l : V ⟶ Y} {j' : U' ⟶ Y'} {l' : V' ⟶ Y'}
    (eQ : MapOver j Q P) (eR : MapOver l R P) (eQ' : MapOver j' Q' P') (eR' : MapOver l' R' P')
    {fU : U' ⟶ U} {fV : V' ⟶ V} {a : V ⟶ U} {c : V' ⟶ U'}
    (mU : MapOver fU Q' Q) (mV : MapOver fV R' R) (ma : MapOver a R Q) (mc : MapOver c R' Q')
    (hU : mU.hom ≫ eQ.hom = eQ'.hom ≫ eP.hom) (hV : mV.hom ≫ eR.hom = eR'.hom ≫ eP.hom)
    (ha : ma.hom ≫ eQ.hom = eR.hom) (hc : mc.hom ≫ eQ'.hom = eR'.hom)
    (h : c ≫ fU = fV ≫ a) : mc.hom ≫ mU.hom = mV.hom ≫ ma.hom := by
  refine eQ.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hU, ← Category.assoc, hc, Category.assoc, ha, hV]
  · rw [Category.assoc, mU.isPullback.w, ← Category.assoc, mc.isPullback.w, Category.assoc, h,
      Category.assoc, ma.isPullback.w, ← Category.assoc mV.hom, mV.isPullback.w, Category.assoc]

end

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section

variable {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}

/-- The inclusion in the curve of the part of a node. -/
abbrev nodeι {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (n : GlobalNode ρ) : n.domain x ⟶ X ⊗ testScheme R :=
  graphsComplementι _

/-- Restriction of nodes is over the identity of the curve. -/
theorem restrictDomain_nodeι {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ nodeι x n = nodeι x n' := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  simp [testHom]

/-- Restriction from a node to itself is the identity. -/
theorem restrictDomain_self {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    (n : GlobalNode ρ) (h : n ≤ n) : GlobalNode.restrictDomain x h = 𝟙 _ := by
  apply graphsComplement.hom_ext
  rw [restrictDomain_nodeι x h, Category.id_comp]

/-- Restrictions of nodes compose. -/
theorem restrictDomain_trans {ρ : ModuleOperation.{w}} (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
      GlobalNode.restrictDomain x (h.trans h') := by
  apply graphsComplement.hom_ext
  rw [Category.assoc, restrictDomain_nodeι x h, restrictDomain_nodeι x h',
    restrictDomain_nodeι x (h.trans h')]

section

variable (P : SchemeTorsor G (X ⊗ testScheme R))

/-- The bundle of a node: the restriction to its part of the curve. -/
def nodeTorsor (n : GlobalNode ρ) : SchemeTorsor G (n.domain x) :=
  P.pullback (nodeι x n)

/-- It maps to the bundle. -/
def nodeFst (n : GlobalNode ρ) : MapOver (nodeι x n) (nodeTorsor (x := x) P n) P :=
  MapOver.ofPullback P (nodeι x n)

/-- The restriction of the bundles of nodes. -/
def nodeRestrict {n n' : GlobalNode ρ} (h : n ≤ n') :
    MapOver (GlobalNode.restrictDomain x h) (nodeTorsor (x := x) P n') (nodeTorsor (x := x) P n) :=
  (nodeFst (x := x) P n).lift (nodeFst (x := x) P n') _ (restrictDomain_nodeι x h)

/-- It is over the bundle. -/
theorem nodeRestrict_fst {n n' : GlobalNode ρ} (h : n ≤ n') :
    (nodeRestrict (x := x) P h).hom ≫ (nodeFst (x := x) P n).hom = (nodeFst (x := x) P n').hom :=
  MapOver.lift_hom_fst (nodeFst (x := x) P n) (nodeFst (x := x) P n') _
    (restrictDomain_nodeι x h)

/-- From a node to itself it is the identity. -/
theorem nodeRestrict_refl (n : GlobalNode ρ) :
    (nodeRestrict (x := x) P (le_refl n)).hom = 𝟙 _ :=
  mapOver_self (nodeFst (x := x) P n) (nodeRestrict (x := x) P (le_refl n))
    (nodeRestrict_fst P (le_refl n)) (restrictDomain_self x n (le_refl n))

/-- They compose. -/
theorem nodeRestrict_trans {n n' n'' : GlobalNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (nodeRestrict (x := x) P h').hom ≫ (nodeRestrict (x := x) P h).hom =
      (nodeRestrict (x := x) P (h.trans h')).hom :=
  mapOver_comp (nodeFst (x := x) P n) (nodeFst (x := x) P n') (nodeFst (x := x) P n'')
    (nodeRestrict (x := x) P h) (nodeRestrict (x := x) P h')
    (nodeRestrict (x := x) P (h.trans h'))
    (nodeRestrict_fst P h) (nodeRestrict_fst P h') (nodeRestrict_fst P (h.trans h'))
    (restrictDomain_trans x h h')

end

variable (ρ x) in
/-- The chain of the restrictions of one bundle. -/
def constantChain (P : SchemeTorsor G (X ⊗ testScheme R)) : GlobalChain.{u, w} X G where
  operation := ρ
  algebra := R
  points := x
  torsor := nodeTorsor P
  restrict := @nodeRestrict k _ X _ G _ ρ R x P
  restrict_refl := nodeRestrict_refl P
  restrict_trans := nodeRestrict_trans P

/-- The bundle at a node of its chain maps to the bundle. -/
def constantFst (P : SchemeTorsor G (X ⊗ testScheme R)) (n : GlobalNode ρ) :
    MapOver (nodeι x n) ((constantChain ρ x P).torsor n) P :=
  nodeFst P n

/-- Restriction in its chain is over the bundle. -/
theorem constantFst_restrict (P : SchemeTorsor G (X ⊗ testScheme R)) {n n' : GlobalNode ρ}
    (h : n ≤ n') : ((constantChain ρ x P).restrict h).compOver (constantFst (x := x) P n)
      (restrictDomain_nodeι x h) = constantFst (x := x) P n' :=
  (MapOver.ext (nodeRestrict_fst P h) :
    (nodeRestrict (x := x) P h).compOver (nodeFst (x := x) P n) (restrictDomain_nodeι x h) =
      nodeFst (x := x) P n')

end

section

variable {A B C : GlobalChain.{u, w} X G} {P : SchemeTorsor G (X ⊗ testScheme A.algebra)}
  {Q : SchemeTorsor G (X ⊗ testScheme B.algebra)} {R : SchemeTorsor G (X ⊗ testScheme C.algebra)}
  (eA : ∀ n : GlobalNode A.operation, MapOver (nodeι A.points n) (A.torsor n) P)
  (hA : ∀ {n n' : GlobalNode A.operation} (h : n ≤ n'), (A.restrict h).compOver (eA n)
    (restrictDomain_nodeι A.points h) = eA n')
  (eB : ∀ n : GlobalNode B.operation, MapOver (nodeι B.points n) (B.torsor n) Q)
  (hB : ∀ {n n' : GlobalNode B.operation} (h : n ≤ n'), (B.restrict h).compOver (eB n)
    (restrictDomain_nodeι B.points h) = eB n')
  (eC : ∀ n : GlobalNode C.operation, MapOver (nodeι C.points n) (C.torsor n) R)
  (hC : ∀ {n n' : GlobalNode C.operation} (h : n ≤ n'), (C.restrict h).compOver (eC n)
    (restrictDomain_nodeι C.points h) = eC n')
  (f : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
  (hx : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap f i))
  (e : MapOver (X ◁ testHom φ) Q P)

/-- The map of the parts of the curve lies over the change of algebras. -/
theorem liftDomain_nodeι (n : GlobalNode B.operation) :
    GlobalChain.liftDomain f φ hx n ≫ nodeι A.points (n.lift f) =
      nodeι B.points n ≫ X ◁ testHom φ :=
  GlobalNode.domainHom_ι _ _ _ _ _

/-- It commutes with restriction of nodes. -/
theorem restrictDomain_liftDomain {n n' : GlobalNode B.operation} (h : n ≤ n') :
    GlobalNode.restrictDomain B.points h ≫ GlobalChain.liftDomain f φ hx n =
      GlobalChain.liftDomain f φ hx n' ≫
        GlobalNode.restrictDomain A.points (GlobalNode.lift_monotone f h) := by
  apply graphsComplement.hom_ext
  rw [Category.assoc, Category.assoc, liftDomain_nodeι f φ hx n,
    restrictDomain_nodeι A.points (GlobalNode.lift_monotone f h), liftDomain_nodeι f φ hx n',
    ← Category.assoc, restrictDomain_nodeι B.points h]

/-- The map of the bundles at a node of two chains of one bundle each. -/
def bundleMap (n : GlobalNode B.operation) :
    MapOver (GlobalChain.liftDomain f φ hx n) (B.torsor n) (A.torsor (n.lift f)) :=
  (eA (n.lift f)).lift ((eB n).compOver e rfl) _ (liftDomain_nodeι f φ hx n)

/-- It is over the map of bundles. -/
theorem bundleMap_fst (n : GlobalNode B.operation) :
    (bundleMap eA eB f φ hx e n).hom ≫ (eA (n.lift f)).hom = (eB n).hom ≫ e.hom :=
  MapOver.lift_hom_fst _ _ _ _

include hA hB in
/-- The morphism of two chains of one bundle each given by a map of the bundles. -/
theorem bundleMap_naturality {n n' : GlobalNode B.operation} (h : n ≤ n') :
    (B.restrict h).hom ≫ (bundleMap eA eB f φ hx e n).hom =
      (bundleMap eA eB f φ hx e n').hom ≫
        (A.restrict (GlobalNode.lift_monotone f h)).hom :=
  mapOver_square e (eA (n.lift f)) (eA (n'.lift f)) (eB n) (eB n') _ _ _ _
    (bundleMap_fst eA eB f φ hx e n) (bundleMap_fst eA eB f φ hx e n')
    (congrArg MapOver.hom (hA (GlobalNode.lift_monotone f h))) (congrArg MapOver.hom (hB h))
    (restrictDomain_liftDomain f φ hx h)

/-- The morphism of two chains of one bundle each given by a map of the bundles. -/
def bundleHom : A ⟶ B where
  operation := f
  map := φ
  points_eq := hx
  torsor := bundleMap eA eB f φ hx e
  naturality := bundleMap_naturality eA hA eB hB f φ hx e

/-- Morphisms to a chain of one bundle with equal operations, maps of algebras and maps to the
bundle at every node are equal. -/
theorem hom_ext_of_fst {m m' : A ⟶ B}
    (ho : GlobalChain.Hom.operation m = GlobalChain.Hom.operation m')
    (hm : GlobalChain.Hom.map m = GlobalChain.Hom.map m')
    (ht : ∀ n, (GlobalChain.Hom.torsor m n).hom ≫ (eA _).hom =
      (GlobalChain.Hom.torsor m' n).hom ≫ (eA _).hom) : m = m' := by
  obtain ⟨o, φ, hp, t, hn⟩ := m
  obtain ⟨o', φ', hp', t', hn'⟩ := m'
  dsimp only at ho hm ht
  subst ho hm
  obtain rfl : t = t' := funext fun n => (eA (n.lift o)).hom_ext_of_comp (ht n)
  rfl

/-- The identity of a bundle gives the identity of its chain. -/
theorem bundleHom_id :
    bundleHom eA hA eA hA (𝟙 A.operation) (𝟙 A.algebra)
      (fun i => ((congrArg (· ≫ A.points i) (PuncturedDiscData.testHom_id A.algebra)).trans
        (Category.id_comp _)).symm)
      (MapOver.idMap P (by simp [testHom])) = 𝟙 A :=
  hom_ext_of_fst eA rfl rfl fun n => (bundleMap_fst _ _ _ _ _ _ n).trans
    ((Category.comp_id _).trans (congrArg MapOver.hom (hA _)).symm)

/-- A composite of maps of bundles gives the composite of the morphisms. -/
theorem bundleHom_comp (f' : B.operation ⟶ C.operation) (φ' : B.algebra ⟶ C.algebra)
    (hx' : ∀ i, C.points i = testHom φ' ≫ B.points (ModuleOperation.labelMap f' i))
    (e' : MapOver (X ◁ testHom φ') R Q)
    (hxx : ∀ i, C.points i = testHom (φ ≫ φ') ≫ A.points (ModuleOperation.labelMap (f ≫ f') i)) :
    bundleHom eA hA eB hB f φ hx e ≫ bundleHom eB hB eC hC f' φ' hx' e' =
      bundleHom eA hA eC hC (f ≫ f') (φ ≫ φ') hxx
        (e'.compOver e (by rw [← MonoidalCategory.whiskerLeft_comp,
          ← PuncturedDiscData.testHom_comp])) := by
  refine hom_ext_of_fst eA rfl rfl fun n => ?_
  refine Eq.trans ?_ (bundleMap_fst eA eC _ _ _ _ n).symm
  change (((bundleMap eB eC f' φ' hx' e' n).hom ≫
    (bundleMap eA eB f φ hx e (n.lift f')).hom) ≫ (A.restrict _).hom) ≫ (eA _).hom = _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg MapOver.hom (hA _))).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (bundleMap_fst eA eB f φ hx e _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.hom) (bundleMap_fst eB eC f' φ' hx' e' n)).trans (Category.assoc _ _ _))

/-- An involution of a bundle over one of the algebra gives an involution of its chain. -/
theorem bundleHom_involution (g : A.operation ⟶ A.operation) (ψ : A.algebra ⟶ A.algebra)
    (hg : ∀ i, A.points i = testHom ψ ≫ A.points (ModuleOperation.labelMap g i))
    (d : MapOver (X ◁ testHom ψ) P P) (hgg : g ≫ g = 𝟙 _) (hψ : ψ ≫ ψ = 𝟙 _)
    (hd : d.hom ≫ d.hom = 𝟙 _) :
    bundleHom eA hA eA hA g ψ hg d ≫ bundleHom eA hA eA hA g ψ hg d = 𝟙 A := by
  refine hom_ext_of_fst eA hgg hψ fun n => ?_
  change (((bundleMap eA eA g ψ hg d n).hom ≫ (bundleMap eA eA g ψ hg d (n.lift g)).hom) ≫
    (A.restrict _).hom) ≫ (eA _).hom = (A.restrict _).hom ≫ (eA _).hom
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg MapOver.hom (hA _))).trans ?_)
  refine Eq.trans ?_ (congrArg MapOver.hom (hA _)).symm
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (bundleMap_fst eA eA g ψ hg d _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ d.hom) (bundleMap_fst eA eA g ψ hg d n)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hd).trans (Category.comp_id _))

end

/-- An involution of the algebra that fixes the points, with one of the bundle over it, gives an
endomorphism of the chain of the bundle over it with square the identity. -/
theorem exists_constant_involution {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (P : SchemeTorsor G (X ⊗ testScheme R)) (ψ : R ⟶ R)
    (hx : ∀ i, x i = testHom ψ ≫ x i) (d : MapOver (X ◁ testHom ψ) P P) (hψ : ψ ≫ ψ = 𝟙 R)
    (hd : d.hom ≫ d.hom = 𝟙 _) :
    ∃ s : constantChain ρ x P ⟶ constantChain ρ x P,
      GlobalChain.Hom.map s = ψ ∧ s ≫ s = 𝟙 _ :=
  ⟨bundleHom (A := constantChain ρ x P) (B := constantChain ρ x P) (constantFst (x := x) P)
      (constantFst_restrict P) (constantFst (x := x) P) (constantFst_restrict P) (𝟙 ρ) ψ hx d,
    rfl,
    bundleHom_involution (A := constantChain ρ x P) (constantFst (x := x) P)
      (constantFst_restrict P) (𝟙 ρ) ψ hx d (Category.comp_id _) hψ hd⟩

/-- The operation of one colour with one label that acts. -/
abbrev heckeStep : ModuleOperation.{w} :=
  ⟨HeckeExamples.obj 1 true 0 0, HeckeExamples.obj 0 true 0 1, HeckeExamples.hecke⟩

/-- Over the base, chains of one label at different points have no morphism. -/
theorem isEmpty_hom {A B : GlobalChain.{u, w} X G} (hA : A.operation.tgt.size = 1)
    [Subsingleton (A.algebra ⟶ B.algebra)] (φ : A.algebra ⟶ B.algebra)
    (i : Fin B.operation.tgt.size) (j : Fin A.operation.tgt.size)
    (h : B.points i ≠ testHom φ ≫ A.points j) : IsEmpty (A ⟶ B) := by
  refine ⟨fun m => h ?_⟩
  have : Subsingleton (Fin A.operation.tgt.size) := hA ▸ inferInstance
  rw [Subsingleton.elim φ (GlobalChain.Hom.map m),
    Subsingleton.elim j (ModuleOperation.labelMap (GlobalChain.Hom.operation m) i)]
  exact GlobalChain.Hom.points_eq m i

end LanglandsTheory.ColourChains

end
