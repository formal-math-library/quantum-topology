import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial

/-!
# Chains of trivial bundles glued by loops

For an operation with one label, an element of the group over the disc punctured at the point for
each set of steps glues trivial bundles at all nodes: where a node is punctured at the point, the
bundle after a set of steps is carried to the first one by the element of that set.  For one step
this is the chain of one modification by a loop, for cocharacters at a coordinate the translation
chains.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main definitions

* `LanglandsTheory.Translations.loopsChain x g`: the chain glued by the loops `g`.

## Main results

* `LanglandsTheory.Translations.lift_comp_loopMap`: the restriction of a section of a bundle.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation

open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {ρ : FactorisationOperation.{w}} (hρ : (colour ρ).isHecke = true)
  {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X)

/-- The node that looks at the point, punctured there, before all steps. -/
def offNode : ChainNode ρ where
  support := Set.univ
  punctured := Set.univ
  inputs := ∅
  isHecke := hρ
  punctured_subset := subset_rfl
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ h := h.elim

variable [Subsingleton (Label ρ)]

/-- The one point is disjoint from those of other clusters. -/
theorem disjoint_point : IsClusterDisjoint X (colour ρ) (fun _ : Label ρ => x) := fun i j h =>
  absurd (Subsingleton.elim i j ▸ (colour ρ).cluster.refl i) h

/-- A node restricts from the punctured one when all its labels are punctured. -/
theorem offNode_le {n : ChainNode ρ} (h : n.support ⊆ n.punctured) : offNode hρ ≤ n :=
  ⟨Set.subset_univ _, fun j _ ⟨i, hi, _⟩ => Subsingleton.elim i j ▸ h hi,
    fun _ _ j _ ⟨i, hi, _⟩ => Subsingleton.elim i j ▸ h hi⟩

omit [Subsingleton (Label ρ)] in
/-- Restriction keeps all labels punctured. -/
theorem support_subset_of_le {n n' : ChainNode ρ} (hn : n ≤ n')
    (h : n.support ⊆ n.punctured) : n'.support ⊆ n'.punctured :=
  fun j hj => hn.2.1 j (h (hn.1 hj)) ⟨j, hj, (colour ρ).cluster.refl _⟩

/-- The same steps are made at two nodes unless the smaller disc is punctured at the point. -/
theorem inputs_eq_of_le {n n' : ChainNode ρ} (hn : n ≤ n')
    (h : ¬ n'.support ⊆ n'.punctured) : n.inputs = n'.inputs := by
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.1 h
  refine Set.ext fun a => ?_
  by_contra ha
  have hk : a ∈ heckeInputs ρ := by
    by_cases h₁ : a ∈ n.inputs
    · exact n.inputs_subset h₁
    · exact n'.inputs_subset (by tauto)
  exact hj' (hn.2.2 a ha j ⟨hk.2, 0, Subsingleton.elim _ _⟩
    ⟨j, hj, (colour ρ).cluster.refl _⟩)

variable [IsProper X.hom]

/-- The loops at the point: the elements over its punctured disc. -/
abbrev Loop : Type u :=
  testScheme (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x)) ⟶ G

variable {hρ x} (g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x)

open Classical in
/-- At the disc of `m`, the loop of the steps `U` where it is defined, and the unit elsewhere. -/
def frameAt (U : Set (Fin ρ.src.index.card)) (m : ChainNode ρ) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc fun _ => x)) ⟶ G :=
  if h : m.support ⊆ m.punctured then
    functionsTestHom X (ChainNode.discHom (disjoint_point x) (offNode_le hρ h)) ≫ g U
  else 1

/-- Where the point is not punctured nothing is translated. -/
theorem frameAt_eq_one {m : ChainNode ρ} (hm : ¬ m.support ⊆ m.punctured)
    (U : Set (Fin ρ.src.index.card)) : frameAt g U m = 1 :=
  dif_neg hm

/-- Restriction takes frames to frames. -/
theorem comp_frameAt (U : Set (Fin ρ.src.index.card)) {m m' : ChainNode ρ} (h : m ≤ m')
    (hm : m.support ⊆ m.punctured) :
    functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ frameAt g U m =
      frameAt g U m' := by
  rw [frameAt, frameAt, dif_pos hm, dif_pos (support_subset_of_le h hm), ← Category.assoc,
    ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint_point x) (offNode_le hρ hm))
      (ChainNode.discHom (disjoint_point x) h)
      (ChainNode.discHom (disjoint_point x) (offNode_le hρ (support_subset_of_le h hm)))
      (Category.id_comp _)]

/-- The element by which the bundle at `n'` is translated into that at `n`. -/
def transition (n n' : ChainNode ρ) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc fun _ => x)) ⟶ G :=
  (frameAt g n.inputs n')⁻¹ * frameAt g n'.inputs n'

/-- The transitions are a cocycle. -/
theorem transition_mul {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (functionsTestHom X (ChainNode.discHom (disjoint_point x) h') ≫ transition g n n') *
      transition g n' n'' = transition g n n'' := by
  by_cases hp : n'.support ⊆ n'.punctured
  · rw [transition, transition, transition, MonObj.comp_mul, GrpObj.comp_inv,
      comp_frameAt g _ h' hp, comp_frameAt g _ h' hp]
    group
  · rw [transition, transition, transition, inputs_eq_of_le h hp, inv_mul_cancel, MonObj.comp_one,
      one_mul]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The restriction of trivial bundles along nodes, translated by the loops. -/
def loopMap {n n' : ChainNode ρ} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom (disjoint_point x) h))
      (SchemeTorsor.trivial G _) (SchemeTorsor.trivial G _) :=
  SatakeTheory.translateMap (functionsTestHom X (ChainNode.discHom (disjoint_point x) h))
    (transition g n n')

/-- Restriction to the same node is the identity. -/
theorem loopMap_refl (n : ChainNode ρ) : (loopMap g (le_refl n)).hom = 𝟙 _ := by
  unfold loopMap
  rw [show transition g n n = 1 by rw [transition, inv_mul_cancel]]
  exact SatakeTheory.translateMap_self (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)

/-- Successive restrictions compose. -/
theorem loopMap_comp {n n' n'' : ChainNode ρ} (h : n ≤ n') (h' : n' ≤ n'') :
    (loopMap g h').hom ≫ (loopMap g h).hom = (loopMap g (h.trans h')).hom := by
  have hj := ChainPoint.functionsTestHom_comp (X := X)
    (ChainNode.discHom (disjoint_point x) h) (ChainNode.discHom (disjoint_point x) h')
    (ChainNode.discHom (disjoint_point x) (h.trans h')) (Category.id_comp _)
  have hm := SatakeTheory.translateMap_comp hj (transition g n n') (transition g n' n'')
  rw [transition_mul g h h'] at hm
  unfold loopMap
  with_reducible exact hm

variable (hρ x) in
/-- **The chain glued by loops**: trivial bundles, carried to each other off the point by left
translation by the loops of their sets of steps. -/
def loopsChain : ChainPoint.{u, w} X G where
  operation := ρ
  algebra := R
  points _ := x
  disjoint := disjoint_point x
  torsor n := SchemeTorsor.trivial G
    (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)))
  restrict h := loopMap g h
  restrict_refl n := loopMap_refl g n
  restrict_trans {n n' n''} h h' := by
    with_reducible exact loopMap_comp g (n := n) (n' := n') (n'' := n'') h h'

/-- A section of a trivial bundle moved by a translation. -/
theorem lift_comp_translate {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {a c : Y' ⟶ G} {d : Y ⟶ G} (e : a * c = f ≫ d) :
    lift (𝟙 Y') c ≫ (SatakeTheory.translateMap f a).hom = f ≫ lift (𝟙 Y) d := by
  change lift (𝟙 Y') c ≫ lift (fst Y' G ≫ f) ((fst Y' G ≫ a) * snd Y' G) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, e]

/-- **Restriction of a section**: the section `c` of the bundle at `n'` restricts to the section
`d` of that at `n` when their loops correspond. -/
theorem lift_comp_loopMap {n n' : ChainNode ρ} (h : n ≤ n')
    {c : testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc fun _ => x)) ⟶ G}
    {d : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G}
    (e : transition g n n' * c =
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ d) :
    lift (𝟙 _) c ≫ (loopMap g h).hom =
      functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ lift (𝟙 _) d := by
  have hm := lift_comp_translate e
  unfold loopMap
  with_reducible exact hm

/-- The restrictions of the chain glued by loops. -/
theorem restrict_loopsChain {n n' : ChainNode ρ} (h : n ≤ n') :
    (loopsChain hρ x g).restrict (n := n) (n' := n') h = loopMap g h :=
  rfl

end LanglandsTheory.Translations

end
