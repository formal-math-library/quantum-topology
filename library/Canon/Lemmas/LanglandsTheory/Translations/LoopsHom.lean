import Canon.Lemmas.LanglandsTheory.Translations.LoopsChain

/-!
# Morphisms of chains glued by loops

Along a map of one-label operations and a map of algebras the chain glued by loops goes to the
chain glued by the loops of the lifted sets of steps, with the trivial maps of bundles.  This is
both the base change of such chains and their restriction to parts of the operation.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Translations.loopsChainHom`: the morphism.

## Main results

* `LanglandsTheory.Translations.lift_comp_loopsChainHom`: unit sections go to unit sections.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
  (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)

variable (hρ hρ') in
/-- The punctured disc of the point of `y` in that of `x`, whatever the two operations. -/
def offHom : (offNode hρ).disc (fun _ => x) ⟶ (offNode hρ').disc (fun _ => y) where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨0, trivial, rfl⟩, hy.symm⟩
  mem_punctured p hp := by
    obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨0, trivial, hy⟩)

variable (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)
  (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
  (hg : ∀ n : ChainNode ρ',
    g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs)

/-- The map from the disc of a lifted node to that of the node. -/
abbrev nodeDiscHom (n : ChainNode ρ') :
    (n.lift f).disc (fun _ : Label ρ => x) ⟶ n.disc (fun _ : Label ρ' => y) where
  map := φ
  exists_eq q hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, hy.symm⟩
  mem_punctured p hp := by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hi, hy⟩)

omit [IsProper X.hom] [Subsingleton (Label ρ)] in
/-- A node is punctured at the point exactly if its lift is. -/
theorem lift_support_subset_iff {n : ChainNode ρ'} :
    (n.lift f).support ⊆ (n.lift f).punctured ↔ n.support ⊆ n.punctured := by
  refine ⟨fun h j hj => ?_, Set.image_mono⟩
  obtain ⟨i, hi, -⟩ := h ⟨j, hj, rfl⟩
  exact Subsingleton.elim i j ▸ hi

include hg in
/-- The frames correspond. -/
theorem comp_frameAt_lift (n m : ChainNode ρ') :
    functionsTestHom X (nodeDiscHom f φ hy m) ≫ frameAt g (n.lift f).inputs (m.lift f) =
      frameAt g' n.inputs m := by
  by_cases hm : m.support ⊆ m.punctured
  · rw [frameAt, frameAt, dif_pos hm, dif_pos ((lift_support_subset_iff f).2 hm), hg n,
      ← Category.assoc, ← Category.assoc]
    congr 1
    refine (ChainPoint.functionsTestHom_comp _ _ (⟨φ, ?_, ?_⟩ :
      (offNode hρ).disc (fun _ : Label ρ => x) ⟶ m.disc fun _ : Label ρ' => y)
      (Category.id_comp _)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _)).symm
    · intro q hq
      obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact ⟨x, (ChainNode.mem_pointsAt _).2 ⟨labelMap f i, trivial, rfl⟩, hy.symm⟩
    · intro p hp
      obtain ⟨-, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
      by_cases hne : m.support.Nonempty
      · obtain ⟨i, hi⟩ := hne
        exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, hm hi, hy⟩)
      · refine Or.inr fun t q => ?_
        obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 q.2
        exact absurd ⟨j, hj⟩ hne
  · rw [frameAt_eq_one g' hm, frameAt_eq_one g (fun h => hm ((lift_support_subset_iff f).1 h)),
      MonObj.comp_one]

include hg in
/-- The transitions correspond. -/
theorem comp_transition_lift (n n' : ChainNode ρ') :
    functionsTestHom X (nodeDiscHom f φ hy n') ≫ transition g (n.lift f) (n'.lift f) =
      transition g' n n' := by
  rw [transition, transition, MonObj.comp_mul, GrpObj.comp_inv,
    comp_frameAt_lift f φ hy g g' hg n n', comp_frameAt_lift f φ hy g g' hg n' n']

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The trivial map of bundles at a node. -/
def nodeMap (n : ChainNode ρ') :
    SchemeTorsor.MapOver (functionsTestHom X (nodeDiscHom f φ hy n))
      (SchemeTorsor.trivial G _) (SchemeTorsor.trivial G _) :=
  SatakeTheory.translateMap (functionsTestHom X (nodeDiscHom f φ hy n)) 1

include hg in
/-- The trivial maps commute with restriction. -/
theorem nodeMap_comm {n n' : ChainNode ρ'} (h : n ≤ n') :
    (loopMap g' h).hom ≫ (nodeMap (G := G) f φ hy n).hom =
      (nodeMap (G := G) f φ hy n').hom ≫ (loopMap g (ChainNode.lift_monotone f h)).hom := by
  have e := ChainPoint.functionsTestHom_comp (X := X) (nodeDiscHom f φ hy n)
    (ChainNode.discHom (disjoint_point y) h)
    (nodeDiscHom f φ hy n ≫ ChainNode.discHom (disjoint_point y) h) rfl
  have e' := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom (disjoint_point x) (ChainNode.lift_monotone f h)) (nodeDiscHom f φ hy n')
    (nodeDiscHom f φ hy n ≫ ChainNode.discHom (disjoint_point y) h)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₁ := SatakeTheory.translateMap_comp e (1 : _ ⟶ G) (transition g' n n')
  have h₂ := SatakeTheory.translateMap_comp e' (transition g (n.lift f) (n'.lift f)) (1 : _ ⟶ G)
  rw [MonObj.comp_one, one_mul] at h₁
  rw [mul_one, comp_transition_lift f φ hy g g' hg n n'] at h₂
  unfold loopMap nodeMap
  with_reducible exact h₁.trans h₂.symm

/-- **The morphism of chains glued by corresponding loops.** -/
def loopsChainHom (hg : ∀ n : ChainNode ρ',
      g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs) :
    ChainPoint.Hom (loopsChain hρ x g) (loopsChain hρ' y g') where
  operation := f
  map := φ
  points_eq _ := hy
  torsor n := nodeMap f φ hy n
  naturality {n n' : ChainNode ρ'} h := by
    dsimp only [loopsChain]
    with_reducible exact nodeMap_comm f φ hy g g' hg h

omit [Subsingleton (Label ρ)] [Subsingleton (Label ρ')] in
/-- **Unit sections go to unit sections.** -/
theorem lift_comp_loopsChainHom (n : ChainNode ρ') :
    lift (𝟙 _) (1 : _ ⟶ G) ≫ (nodeMap f φ hy n).hom =
      functionsTestHom X (nodeDiscHom f φ hy n) ≫ lift (𝟙 _) 1 :=
  lift_comp_translate (by rw [mul_one, MonObj.comp_one])

end LanglandsTheory.Translations

end
