import Canon.Lemmas.LanglandsTheory.Translations.Cocharacters
import Canon.Lemmas.LanglandsTheory.Translations.Coordinates

/-!
# Chains glued by cocharacters at units that differ by a unit of the disc

A morphism of chains glued by loops may translate the bundle at each node by a point on its disc,
when these carry the transitions to each other.  So the chains glued by cocharacters at two units
on the punctured disc that differ by a unit of the whole disc are isomorphic: the translation at a
node is the value of the sum of the steps made there at that unit.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main definitions

* `LanglandsTheory.Translations.loopsTwistHom`: the morphism by translations at the nodes.
* `LanglandsTheory.Translations.cocharacterTwistHom`: that of cocharacters.

## Main results

* `LanglandsTheory.Translations.cocharacterPoint_mul_comm`: values of cocharacters commute.
* `LanglandsTheory.Translations.loopsChainHom_comp_loopsTwistHom`: translations commute with trivial
  maps.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace LanglandsTheory.Translations

section Twist

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
  (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
  (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
  (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
  (a : ∀ n : ChainNode ρ',
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G)

/-- The translations at the nodes carry the transitions of one family of loops to those of the
other. -/
abbrev CarriesLoops : Prop :=
  ∀ {n n' : ChainNode ρ'} (h : n ≤ n'),
    (functionsTestHom X (nodeDiscHom f φ hy n') ≫ transition g (n.lift f) (n'.lift f)) * a n' =
      (functionsTestHom X (ChainNode.discHom (disjoint_point y) h) ≫ a n) * transition g' n n'

/-- The translation at a node. -/
def twistedNodeMap (n : ChainNode ρ') :
    SchemeTorsor.MapOver (functionsTestHom X (nodeDiscHom f φ hy n))
      (SchemeTorsor.trivial G _) (SchemeTorsor.trivial G _) :=
  SatakeTheory.translateMap (functionsTestHom X (nodeDiscHom f φ hy n)) (a n)

variable {g g' a}

/-- The translations commute with restriction. -/
theorem twistedNodeMap_comm (ha : CarriesLoops f φ hy g g' a) {n n' : ChainNode ρ'} (h : n ≤ n') :
    (loopMap g' h).hom ≫ (twistedNodeMap f φ hy a n).hom =
      (twistedNodeMap f φ hy a n').hom ≫ (loopMap g (ChainNode.lift_monotone f h)).hom := by
  have e := ChainPoint.functionsTestHom_comp (X := X) (nodeDiscHom f φ hy n)
    (ChainNode.discHom (disjoint_point y) h)
    (nodeDiscHom f φ hy n ≫ ChainNode.discHom (disjoint_point y) h) rfl
  have e' := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom (disjoint_point x) (ChainNode.lift_monotone f h)) (nodeDiscHom f φ hy n')
    (nodeDiscHom f φ hy n ≫ ChainNode.discHom (disjoint_point y) h)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₁ := SatakeTheory.translateMap_comp e (a n) (transition g' n n')
  have h₂ := SatakeTheory.translateMap_comp e' (transition g (n.lift f) (n'.lift f)) (a n')
  rw [ha h] at h₂
  unfold loopMap twistedNodeMap
  with_reducible exact h₁.trans h₂.symm

/-- **The morphism of chains glued by loops that translates at the nodes.** -/
def loopsTwistHom (ha : CarriesLoops f φ hy g g' a) :
    ChainPoint.Hom (loopsChain hρ x g) (loopsChain hρ' y g') where
  operation := f
  map := φ
  points_eq _ := hy
  torsor n := twistedNodeMap f φ hy a n
  naturality {n n' : ChainNode ρ'} h := by
    dsimp only [loopsChain]
    with_reducible exact twistedNodeMap_comm f φ hy ha h

end Twist

section Comp

/-- Three translations of trivial bundles compose to one. -/
theorem translateMap_comp₃ {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {Y₀ Y₁ Y₂ Y₃ : Over (Spec (CommRingCat.of k))} {f₁ : Y₀ ⟶ Y₁} {f₂ : Y₁ ⟶ Y₂} {f₃ : Y₂ ⟶ Y₃}
    {h : Y₀ ⟶ Y₃} (e : f₁ ≫ f₂ ≫ f₃ = h) (a : Y₀ ⟶ G) (b : Y₁ ⟶ G) {c : Y₂ ⟶ G} (hc : c = 1) :
    ((SatakeTheory.translateMap f₁ a).hom ≫ (SatakeTheory.translateMap f₂ b).hom) ≫
        (SatakeTheory.translateMap f₃ c).hom =
      (SatakeTheory.translateMap h ((f₁ ≫ b) * a)).hom := by
  subst e hc
  change (lift (fst Y₀ G ≫ f₁) ((fst Y₀ G ≫ a) * snd Y₀ G) ≫
      lift (fst Y₁ G ≫ f₂) ((fst Y₁ G ≫ b) * snd Y₁ G)) ≫
        lift (fst Y₂ G ≫ f₃) ((fst Y₂ G ≫ 1) * snd Y₂ G) =
    lift (fst Y₀ G ≫ f₁ ≫ f₂ ≫ f₃) ((fst Y₀ G ≫ ((f₁ ≫ b) * a)) * snd Y₀ G)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.comp_one, mul_assoc]

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
  {f : ρ ⟶ ρ'} {φ : R ⟶ S} {hy : y = testHom φ ≫ x}
  {g₁ : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x}
  {g₂ : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' x}
  {g₁' : Set (Fin ρ.src.index.card) → Loop (G := G) hρ y}
  {g₂' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y}

/-- Two composites of three translations of trivial bundles agree when their maps and their
elements do. -/
theorem translateMap_comp₃_congr {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))}
    [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    {Y₀ Y₁ Y₂ Y₃ Z₁ Z₂ : Over (Spec (CommRingCat.of k))} {f₁ : Y₀ ⟶ Y₁} {f₂ : Y₁ ⟶ Y₂}
    {f₃ : Y₂ ⟶ Y₃} {g₁ : Y₀ ⟶ Z₁} {g₂ : Z₁ ⟶ Z₂} {g₃ : Z₂ ⟶ Y₃}
    (e : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂ ≫ g₃) {a a' : Y₀ ⟶ G} {b : Y₁ ⟶ G} {b' : Z₁ ⟶ G}
    {c : Y₂ ⟶ G} {c' : Z₂ ⟶ G} (hc : c = 1) (hc' : c' = 1)
    (h : (f₁ ≫ b) * a = (g₁ ≫ b') * a') :
    ((SatakeTheory.translateMap f₁ a).hom ≫ (SatakeTheory.translateMap f₂ b).hom) ≫
        (SatakeTheory.translateMap f₃ c).hom =
      ((SatakeTheory.translateMap g₁ a').hom ≫ (SatakeTheory.translateMap g₂ b').hom) ≫
        (SatakeTheory.translateMap g₃ c').hom :=
  (translateMap_comp₃ e a b hc).trans (h ▸ (translateMap_comp₃ rfl a' b' hc').symm)

/-- The bundle maps of a morphism by translations. -/
theorem hom_torsor_loopsTwistHom {g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x}
    {g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y}
    {a : ∀ n : ChainNode ρ',
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G}
    (ha : CarriesLoops f φ hy g g' a) (n : ChainNode ρ') :
    ((loopsTwistHom f φ hy ha).torsor n).hom = (twistedNodeMap f φ hy a n).hom :=
  rfl

/-- The bundle maps of a morphism by trivial maps. -/
theorem hom_torsor_loopsChainHom {g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x}
    {g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y}
    (hg : ∀ n : ChainNode ρ',
      g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs)
    (n : ChainNode ρ') :
    ((loopsChainHom f φ hy g g' hg).torsor n).hom = (nodeMap (G := G) f φ hy n).hom :=
  rfl

omit [Subsingleton (Label ρ')] in
/-- At a node the two composites of a trivial map and a translation agree, up to restriction
between nodes with the same steps. -/
theorem nodeMap_comp_twistedNodeMap {hx : x = testHom (𝟙 R) ≫ x} {hy₀ : y = testHom (𝟙 S) ≫ y}
    {a : ∀ n : ChainNode ρ',
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G}
    {a' : ∀ n : ChainNode ρ,
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G}
    {N : ChainNode ρ} (n : ChainNode ρ')
    (e : functionsTestHom X (nodeDiscHom f (𝟙 S) hy₀ n) ≫ a' (n.lift f) = a n)
    (h₁ : N ≤ (n.lift (𝟙 ρ')).lift f) (h₂ : N ≤ (n.lift f).lift (𝟙 ρ))
    (hN : N.inputs = (n.lift f).inputs) :
    ((twistedNodeMap (𝟙 ρ') φ hy a n).hom ≫ (nodeMap f (𝟙 R) hx (n.lift (𝟙 ρ'))).hom) ≫
        (loopMap g₁ h₁).hom =
      ((nodeMap f (𝟙 S) hy₀ n).hom ≫ (twistedNodeMap (𝟙 ρ) φ hy a' (n.lift f)).hom) ≫
        (loopMap g₁ h₂).hom := by
  have ht : ∀ N' : ChainNode ρ, N.inputs = N'.inputs → transition g₁ N N' = 1 := fun N' h => by
    rw [transition, h, inv_mul_cancel]
  have c : ∀ {A B C D : PuncturedDiscData X} (a₁ : A ⟶ B) (a₂ : B ⟶ C) (a₃ : C ⟶ D) (h : A ⟶ D),
      a₁ ≫ a₂ ≫ a₃ = h → functionsTestHom X a₃ ≫ functionsTestHom X a₂ ≫ functionsTestHom X a₁ =
        functionsTestHom X h := fun a₁ a₂ a₃ h hh => by
    rw [ChainPoint.functionsTestHom_comp a₁ a₂ (a₁ ≫ a₂) rfl]
    refine ChainPoint.functionsTestHom_comp _ a₃ h ?_
    exact (Category.assoc a₁.map a₂.map a₃.map).trans (congrArg PuncturedDiscData.Hom.map hh)
  unfold twistedNodeMap nodeMap loopMap
  refine translateMap_comp₃_congr ((c _ _ _ _ rfl).trans (Eq.trans ?_ (c _ _ _ _ rfl).symm))
    (ht _ ?_) (ht _ ?_) ?_
  · refine congrArg (functionsTestHom X) (PuncturedDiscData.Hom.ext ?_)
    change 𝟙 R ≫ 𝟙 R ≫ φ = 𝟙 R ≫ φ ≫ 𝟙 S
    simp
  · rw [hN, ChainNode.lift_id]
  · rw [hN, ChainNode.lift_id]
  · rw [MonObj.comp_one, one_mul, mul_one]
    exact e.symm

/-- **Morphisms by translations commute with morphisms by trivial maps** when the translation at a
node is that at the lifted node, restricted. -/
theorem loopsChainHom_comp_loopsTwistHom {hx : x = testHom (𝟙 R) ≫ x}
    {hy₀ : y = testHom (𝟙 S) ≫ y}
    (hg : ∀ n : ChainNode ρ',
      g₂ n.inputs = functionsTestHom X (offHom hρ hρ' (𝟙 R) hx) ≫ g₁ (n.lift f).inputs)
    (hg' : ∀ n : ChainNode ρ',
      g₂' n.inputs = functionsTestHom X (offHom hρ hρ' (𝟙 S) hy₀) ≫ g₁' (n.lift f).inputs)
    {a : ∀ n : ChainNode ρ',
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G}
    {a' : ∀ n : ChainNode ρ,
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ G}
    (ha : CarriesLoops (𝟙 ρ') φ hy g₂ g₂' a) (ha' : CarriesLoops (𝟙 ρ) φ hy g₁ g₁' a')
    (e : ∀ n : ChainNode ρ', functionsTestHom X (nodeDiscHom f (𝟙 S) hy₀ n) ≫ a' (n.lift f) = a n) :
    ChainPoint.Hom.comp (loopsChainHom f (𝟙 R) hx g₁ g₂ hg) (loopsTwistHom (𝟙 ρ') φ hy ha) =
      ChainPoint.Hom.comp (loopsTwistHom (𝟙 ρ) φ hy ha')
        (loopsChainHom f (𝟙 S) hy₀ g₁' g₂' hg') := by
  refine ChainPoint.Hom.ext'
    (show f ≫ 𝟙 ρ' = 𝟙 ρ ≫ f from (Category.comp_id f).trans (Category.id_comp f).symm)
    ((Category.id_comp φ).trans (Category.comp_id φ).symm) fun (n : ChainNode ρ') => ?_
  refine (ChainPoint.comp_restrict _ _ _).trans ?_
  dsimp only [ChainPoint.Hom.comp, SchemeTorsor.MapOver.compOver]
  have hr : ∀ {N N' : ChainNode ρ} (h : N ≤ N'),
      ((loopsChain hρ x g₁).restrict (n := N) (n' := N') h).hom = (loopMap g₁ h).hom :=
    fun h => congrArg (fun z => SchemeTorsor.MapOver.hom z) (restrict_loopsChain g₁ h)
  refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (hom_torsor_loopsTwistHom ha n)
    (hom_torsor_loopsChainHom hg _)) (hr _)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (congrArg₂ (· ≫ ·) (hom_torsor_loopsChainHom hg' n) (hom_torsor_loopsTwistHom ha' _))
      (hr _)).symm)
  dsimp only [loopsTwistHom, loopsChainHom]
  have hN : (ChainNode.lift (𝟙 ρ ≫ f) n).inputs = (ChainNode.lift f n).inputs :=
    congrArg (fun f' => (ChainNode.lift f' n).inputs) (Category.id_comp f)
  dsimp only [loopsChain]
  exact nodeMap_comp_twistedNodeMap (φ := φ) (hy := hy) (hx := hx) (g₁ := g₁) n
    (e n) _ _ hN

end Comp

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- **Values of cocharacters commute.** -/
theorem cocharacterPoint_mul_comm {R : CommAlgCat.{u} k} (a b : Λ →+ ℤ) (v w : (R : Type u)ˣ) :
    GrassmannianPoint.cocharacterPoint P a w * GrassmannianPoint.cocharacterPoint P b v =
      GrassmannianPoint.cocharacterPoint P b v * GrassmannianPoint.cocharacterPoint P a w := by
  have e₁ := cocharacterPoint_mul (P := P) (a + b) v w
  have e₂ := cocharacterPoint_add (P := P) a b (v * w)
  rw [cocharacterPoint_mul (P := P) a, cocharacterPoint_mul (P := P) b] at e₂
  rw [e₁, cocharacterPoint_add, cocharacterPoint_add, mul_assoc, mul_assoc] at e₂
  have e₃ := mul_left_cancel e₂
  rw [← mul_assoc, ← mul_assoc] at e₃
  exact (mul_right_cancel e₃).symm

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}

variable (y) in
/-- Every node's disc is under the disc around the point. -/
def aroundHom {ρ'' : FactorisationOperation.{w}} (m : ChainNode ρ') :
    pointDisc (ρ := ρ'') y ⟶ m.disc fun _ => y where
  map := 𝟙 S
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨y, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩,
      (congrArg (· ≫ y) (PuncturedDiscData.testHom_id S)).trans (Category.id_comp y)⟩
  mem_punctured p hp := absurd hp (Finset.notMem_empty p)

omit [IsAlgClosed k] [Subsingleton (Label ρ')] in
/-- Restricting a function on the whole disc to a node and then to another is restricting it. -/
theorem map_aroundHom {ρ'' ρ₁ ρ₂ : FactorisationOperation.{w}} {m : ChainNode ρ₁}
    {m' : ChainNode ρ₂}
    (f : (m.disc fun _ => y) ⟶ m'.disc fun _ => y) (hf : f.map = 𝟙 S)
    (u : (PuncturedDiscData.functionsFunctor.obj (pointDisc (ρ := ρ'') y) : Type u)ˣ) :
    Units.map (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom.toMonoidHom
        (Units.map (PuncturedDiscData.functionsFunctor.map
          (aroundHom y (ρ'' := ρ'') m)).hom.toRingHom.toMonoidHom u) =
      Units.map (PuncturedDiscData.functionsFunctor.map
        (aroundHom y (ρ'' := ρ'') m')).hom.toRingHom.toMonoidHom u := by
  refine Units.ext ?_
  have e : aroundHom y (ρ'' := ρ'') m ≫ f = aroundHom y (ρ'' := ρ'') m' :=
    PuncturedDiscData.Hom.ext ((congrArg (𝟙 S ≫ ·) hf).trans (Category.id_comp _))
  rw [← e, Functor.map_comp]
  rfl

variable {φ : R ⟶ S} {hy : y = testHom φ ≫ x} {f : ρ ⟶ ρ'}
  {l : Fin ρ.src.index.card → (Λ →+ ℤ)} {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)}
  {v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ}
  {v' : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ').disc fun _ => y) : Type u)ˣ}
  {ρ'' : FactorisationOperation.{w}}
  (u : (PuncturedDiscData.functionsFunctor.obj (pointDisc (ρ := ρ'') y) : Type u)ˣ)

/-- The translation at a node: the value of the sum of its steps at the unit of the disc. -/
def cocharacterTwist (l' : Fin ρ'.src.index.card → (Λ →+ ℤ)) (n : ChainNode ρ') :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => y)) ⟶ hopfGroup k H :=
  GrassmannianPoint.cocharacterPoint P (stepsSum l' n.inputs)
    (Units.map (PuncturedDiscData.functionsFunctor.map
      (aroundHom y (ρ'' := ρ'') n)).hom.toRingHom.toMonoidHom u)

/-- The translations by values at a unit carry the loops of the first unit to those of its product
with that one. -/
theorem carriesLoops_cocharacterTwist
    (hv : Units.map (PuncturedDiscData.functionsFunctor.map
        (offHom hρ hρ' φ hy)).hom.toRingHom.toMonoidHom v *
      Units.map (PuncturedDiscData.functionsFunctor.map
        (aroundHom y (ρ'' := ρ'') (offNode hρ'))).hom.toRingHom.toMonoidHom u = v')
    (hl : ∀ n : ChainNode ρ', stepsSum l (n.lift f).inputs = stepsSum l' n.inputs) :
    CarriesLoops f φ hy (cocharacterLoops P l v) (cocharacterLoops P l' v')
      (cocharacterTwist P u l') := by
  intro n n' h
  rw [comp_transition_lift f φ hy (cocharacterLoops P l v)
    (cocharacterLoops P l' (Units.map (PuncturedDiscData.functionsFunctor.map
      (offHom hρ hρ' φ hy)).hom.toRingHom.toMonoidHom v))
    (comp_cocharacterLoops P rfl hl) n n']
  have hres : functionsTestHom X (ChainNode.discHom (disjoint_point y) h) ≫
      cocharacterTwist P u l' n = GrassmannianPoint.cocharacterPoint P (stepsSum l' n.inputs)
        (Units.map (PuncturedDiscData.functionsFunctor.map
          (aroundHom y (ρ'' := ρ'') n')).hom.toRingHom.toMonoidHom u) := by
    rw [← map_aroundHom (ChainNode.discHom (disjoint_point y) h) rfl u]
    exact cocharacterPoint_comp _ _ _
  rw [hres]
  by_cases hn' : n'.support ⊆ n'.punctured
  · rw [transition, transition, frameAt_cocharacterLoops P _ hn', frameAt_cocharacterLoops P _ hn',
      frameAt_cocharacterLoops P _ hn', frameAt_cocharacterLoops P _ hn', inv_cocharacterPoint_mul,
      inv_cocharacterPoint_mul, ← hv, map_mul,
      map_aroundHom (ChainNode.discHom (disjoint_point y) (offNode_le hρ' hn')) rfl u,
      cocharacterPoint_mul, cocharacterTwist, ← mul_assoc, cocharacterPoint_mul_comm P
        (stepsSum l' n.inputs), mul_assoc, ← cocharacterPoint_add, add_sub_cancel]
  · rw [transition, transition, frameAt_eq_one _ hn', frameAt_eq_one _ hn', frameAt_eq_one _ hn',
      frameAt_eq_one _ hn', cocharacterTwist, inputs_eq_of_le h hn']
    simp

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The morphism of chains glued by cocharacters at units that differ by a unit of the disc.** -/
def cocharacterTwistHom
    (hv : Units.map (PuncturedDiscData.functionsFunctor.map
        (offHom hρ hρ' φ hy)).hom.toRingHom.toMonoidHom v *
      Units.map (PuncturedDiscData.functionsFunctor.map
        (aroundHom y (ρ'' := ρ'') (offNode hρ'))).hom.toRingHom.toMonoidHom u = v')
    (hl : ∀ n : ChainNode ρ', stepsSum l (n.lift f).inputs = stepsSum l' n.inputs) :
    ChainPoint.Hom (loopsChain hρ x (cocharacterLoops P l v))
      (loopsChain hρ' y (cocharacterLoops P l' v')) :=
  loopsTwistHom f φ hy (carriesLoops_cocharacterTwist P u hv hl)

end LanglandsTheory.Translations

end
