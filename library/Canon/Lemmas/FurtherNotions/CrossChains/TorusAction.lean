import Canon.Lemmas.LanglandsTheory.RunDetExamples.SpecialLinearChain
import Canon.Lemmas.LanglandsTheory.Tori.DiscParameters
import Canon.Lemmas.SatakeTheory.Chains.CosetMorphisms

/-!
# Diagonal matrices acting on a chain of one modification

The constant matrices `diag(c, c⁻¹)` commute with the loop `diag(u, u⁻¹)`, so they act on the chain
of trivial `SL₂`-bundles glued by it.  On the adjoint sections `e, h, f` at each node this action
is multiplication by `c⁻², 1, c²`.

## Main definitions

* `FurtherNotions.CrossChains.torusHom`: this automorphism of the chain.

## Main results

* `FurtherNotions.CrossChains.torusHom_comp`: the automorphisms multiply.
* `FurtherNotions.CrossChains.pushSections_torusHom`: their action on adjoint sections.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra InfinityCat
open ClassicalLanglands hiding associatedBundle
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FurtherNotions.CrossChains

open LanglandsStatement FactorisationOperation SatakeTheory LanglandsTheory
open LanglandsTheory.DiscSections LanglandsTheory.RunDetExamples
open LanglandsStatement.DiscSections (globalHom)
open LanglandsTheory.SpecialLinearWeight (diagonalPoint pointInverse_diagonal convMul_entry)

section Restriction

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- A translation followed by a restriction. -/
theorem translateMap_restrict {Y₀ Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {p : Y₂ ⟶ Y₁}
    {q : Y₁ ⟶ Y₀} {s : Y₂ ⟶ Y₀} (e : p ≫ q = s) {o : Y₁ ⟶ G} (ho : o = 1) (c : Y₂ ⟶ G) :
    (translateMap p c).hom ≫ (translateMap q o).hom = (translateMap s c).hom := by
  rw [translateMap_comp e, ho, MonObj.comp_one, one_mul]

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {R : CommAlgCat.{u} k}
  {x : testScheme R ⟶ X} {g g' : Loop.{u, w} (G := G) x}

/-- The restrictions of the chain of one modification are translations by the transitions. -/
theorem restrict_loopPoint (g : Loop.{u, w} (G := G) x) {n n' : ChainNode oneStep.{w}}
    (h : n ≤ n') : ((loopPoint x g).restrict h).hom = (translateMap
      (functionsTestHom X (ChainNode.discHom (disjoint_point x) h)) (transition g n n')).hom :=
  rfl

/-- A translation at a node followed by a restriction between nodes with the same inputs is a
translation by the same element. -/
theorem nodeMap_restrict {hp : ∀ i, (loopPoint x g').points i =
      testHom (𝟙 R) ≫ (loopPoint x g).points (labelMap (𝟙 oneStep.{w}) i)}
    {m n : ChainNode oneStep.{w}}
    (a : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ G)
    (h : m ≤ n.lift (𝟙 oneStep)) (hi : m.inputs = n.inputs)
    (l : m.disc (loopPoint x g).points ⟶ n.disc (loopPoint x g').points) (hl : l.map = 𝟙 R) :
    (nodeMap g g' hp n a).hom ≫ ((loopPoint x g).restrict h).hom =
      (translateMap (functionsTestHom X l) a).hom := by
  have key := translateMap_restrict (G := G)
    (ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint_point x) h)
      (ChainPoint.liftDiscHom (A := loopPoint x g) (B := loopPoint x g') (𝟙 _) (𝟙 R) hp n) l
      ((Category.id_comp (𝟙 R)).trans hl.symm))
    (transition_eq_one g (hi.trans (congrArg ChainNode.inputs (ChainNode.lift_id n).symm))) a
  rw [restrict_loopPoint]
  dsimp only [nodeMap, loopPoint, Label] at key ⊢
  exact key

end Restriction

variable {k : Type} [Field k]

/-- The points `diag(v, v⁻¹)` of `SL₂` with values in a scheme, for its global units `v`. -/
def torusPoint (Y : Over (Spec (CommRingCat.of k))) (v : (globalFunctions Y : Type)ˣ) :
    Y ⟶ hopfGroup k (SpecialLinearFunctions k 2) :=
  globalPointsEquiv Y (toConv (diagonalPoint (v : globalFunctions Y) ↑v⁻¹ v.mul_inv))

/-- They multiply. -/
theorem torusPoint_mul (Y : Over (Spec (CommRingCat.of k))) (v v' : (globalFunctions Y : Type)ˣ) :
    torusPoint Y v * torusPoint Y v' = torusPoint Y (v * v') := by
  refine (map_mul (globalPointsEquiv Y) _ _).symm.trans (congrArg _ (ofConv_injective
    (SpecialLinearFunctions.algHom_ext fun i j => ?_)))
  rw [convMul_entry]
  simp only [diagonalPoint, SpecialLinearFunctions.lift_entry, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- They pull back. -/
theorem comp_torusPoint {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y)
    (v : (globalFunctions Y : Type)ˣ) :
    f ≫ torusPoint Y v = torusPoint Y' (Units.map (globalMap f : _ →* _) v) := by
  refine (comp_globalPointsEquiv f _).trans (congrArg _ (ofConv_injective
    (SpecialLinearFunctions.algHom_ext fun i j => ?_)))
  simp only [AlgHom.comp_apply, diagonalPoint, SpecialLinearFunctions.lift_entry]
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse of `diag(v, v⁻¹)` multiplies `e, h, f` by `v⁻², 1, v²`. -/
theorem coefficientTwist_torusPoint {Y : Over (Spec (CommRingCat.of k))}
    (v : (globalFunctions Y : Type)ˣ) (i : Fin 3) :
    coefficientTwist (adjointComodule k (SpecialLinearFunctions k 2))
        (pointInverse (toConv (diagonalPoint (v : globalFunctions Y) ↑v⁻¹ v.mul_inv)))
        (1 ⊗ₜ[k] sl2Basis k i) =
      (![(↑v⁻¹ : globalFunctions Y) ^ 2, 1, (v : globalFunctions Y) ^ 2] i) ⊗ₜ[k] sl2Basis k i := by
  rw [pointInverse_diagonal]
  refine (coefficientTwist_diagonal (s := (↑v⁻¹ : globalFunctions Y)) (t := v)
    (toConv (diagonalPoint _ _ v.inv_mul)) (Matrix.ext fun a b => ?_) v.inv_mul i).trans ?_
  · exact SpecialLinearFunctions.lift_entry (k := k)
      !![(↑v⁻¹ : globalFunctions Y), 0; 0, (v : globalFunctions Y)]
      (by simp [Matrix.det_fin_two]) a b
  · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A constant as a global unit. -/
abbrev constantUnit (Y : Over (Spec (CommRingCat.of k))) (c : kˣ) : (globalFunctions Y : Type)ˣ :=
  Units.map (algebraMap k (globalFunctions Y) : _ →* _) c

/-- The constant point `diag(c, c⁻¹)` of `SL₂`. -/
def constantPoint (Y : Over (Spec (CommRingCat.of k))) (c : kˣ) :
    Y ⟶ hopfGroup k (SpecialLinearFunctions k 2) :=
  torusPoint Y (constantUnit Y c)

/-- It pulls back to the constant point. -/
theorem comp_constantPoint {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) (c : kˣ) :
    f ≫ constantPoint Y c = constantPoint Y' c :=
  (comp_torusPoint _ _).trans (congrArg _ (Units.ext ((globalMap f).commutes (c : k))))

/-- Constant points multiply. -/
theorem constantPoint_mul (Y : Over (Spec (CommRingCat.of k))) (c d : kˣ) :
    constantPoint Y c * constantPoint Y d = constantPoint Y (c * d) :=
  (torusPoint_mul _ _ _).trans (congrArg _ (map_mul _ c d).symm)

section Chain

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ)

/-- The constant diagonal matrices commute with the loop `diag(u, u⁻¹)`. -/
theorem arcLoop_constantPoint_comm (c : kˣ) :
    arcLoop (constantPoint _ c) * sl2Loop u = sl2Loop u * arcLoop (constantPoint _ c) := by
  rw [arcLoop, comp_constantPoint]
  exact (torusPoint_mul _ _ (globalUnit u)).trans ((congrArg _ (mul_comm _ _)).trans
    (torusPoint_mul _ (globalUnit u) _).symm)

variable [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]

/-- **The automorphism `diag(c, c⁻¹)` of the chain glued by `diag(u, u⁻¹)`.** -/
def torusHom (c : kˣ) : ChainPoint.Hom (sl2Chain u) (sl2Chain u) :=
  cosetHom (arcLoop_constantPoint_comm u c)

/-- These automorphisms multiply. -/
theorem torusHom_comp (c d : kˣ) :
    ChainPoint.Hom.comp (torusHom u c) (torusHom u d) = torusHom u (c * d) := by
  have key : ∀ b (_ : constantPoint _ c * constantPoint _ d = b)
      (h : arcLoop b * sl2Loop u = sl2Loop u * arcLoop b),
      ChainPoint.Hom.comp (torusHom u c) (torusHom u d) = cosetHom h := by
    rintro _ rfl h
    exact cosetHom_comp _ _ h
  exact key _ (constantPoint_mul _ c d) _

end Chain

section Sections

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Constants as functions on a disc. -/
theorem algebraMap_eq_globalHom (D : PuncturedDiscData X) (r : k) :
    algebraMap k (globalFunctions (testScheme (PuncturedDiscData.functionsFunctor.obj D))) r =
      globalHom D (algebraMap k (PuncturedDiscData.functionsFunctor.obj D) r) := by
  let F := PuncturedDiscData.functionsFunctor.obj D
  have e : CommRingCat.ofHom (algebraMap k (globalFunctions (testScheme F))) =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (testScheme F).hom.appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact congrArg (fun φ => φ.hom r) (e.trans
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k F))).symm)

variable {x : testScheme (CommAlgCat.of k k) ⟶ X}
  [Flat (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  [LocallyOfFinitePresentation (hopfGroup k (SpecialLinearFunctions k 2)).hom]
  (u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ)

/-- **The automorphism `diag(c, c⁻¹)` multiplies the sections `e, h, f` by `c⁻², 1, c²`.** -/
theorem pushSections_torusHom (c : kˣ) {L L' : Set (Label oneStep.{w})}
    {n n' : ChainNode oneStep.{w}} (hL : L'.Nonempty)
    (h : n.around L ≤ (n'.around L').lift (𝟙 oneStep)) (i : Fin 3) :
    ChainPoint.pushSections (torusHom u c) (L := L) (L' := L') (n := n) (n' := n') h
        (stepBasis u L n i) =
      PuncturedDiscData.baseHom ((sl2Chain u).discOn L') (![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i) •
        stepBasis u L' n' i := by
  let D := (sl2Chain u).discOn L
  let D' := (sl2Chain u).discOn L'
  let Y := testScheme (PuncturedDiscData.functionsFunctor.obj D')
  let f : D ⟶ D' := ChainPoint.pushDiscHom (torusHom u c) (L := L) (L' := L') h.1
  let e : SchemeTorsor.MapOver (functionsTestHom X f) ((sl2Chain u).torsor (n'.around L'))
      ((sl2Chain u).torsor (n.around L)) :=
    ChainPoint.pushTorsor (torusHom u c) (L := L) (L' := L') (n := n) (n' := n') h
  have hi : (n.around L).inputs = (n'.around L').inputs := by
    rw [ChainNode.lift_id] at h
    exact inputs_eq_of_le h fun h' => hL.ne_empty (Set.subset_empty_iff.1 h')
  have e₁ : e.hom = (translateMap (functionsTestHom X f)
      (intertwiner (constantPoint _ c) (constantPoint _ c) (n'.around L'))).hom :=
    nodeMap_restrict (g := sl2Loop u) (g' := sl2Loop u) (m := n.around L) (n := n'.around L') _ h hi
      f rfl
  have e₂ : intertwiner (constantPoint _ c) (constantPoint _ c) (n'.around L') =
      torusPoint Y (constantUnit Y c) :=
    (ite_self _).trans (comp_constantPoint _ c)
  have he : e.hom ≫ snd _ _ = (fst _ _ ≫ torusPoint Y (constantUnit Y c)) * snd _ _ :=
    (congrArg (· ≫ snd _ _) e₁).trans ((lift_snd _ _).trans (congrArg (fun a : Y ⟶
      hopfGroup k (SpecialLinearFunctions k 2) => (fst Y _ ≫ a) * snd Y _) e₂))
  have hc : ∀ r : k, algebraMap k (globalFunctions Y) r =
      globalHom D' (PuncturedDiscData.baseHom D' r) := fun r =>
    (algebraMap_eq_globalHom D' r).trans (congrArg _ (baseHom_algebraMap (D := D') r).symm)
  have hr : ![(↑(constantUnit Y c)⁻¹ : globalFunctions Y) ^ 2, 1,
        (constantUnit Y c : globalFunctions Y) ^ 2] i =
      globalHom D' (PuncturedDiscData.baseHom D' (![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i)) := by
    rw [← hc]
    fin_cases i
    exacts [(map_pow _ _ 2).symm, (map_one _).symm, (map_pow _ _ 2).symm]
  refine (congrArg (ChainPoint.pushSections (torusHom u c) (L := L) (L' := L') (n := n)
    (n' := n') h) (frameBasis_apply (D := D) (P := (sl2Chain u).torsor (n.around L)) (snd _ _)
      act_snd_trivialTorsor _ i)).trans ?_
  refine (pullback_frameSection_translate (D := D) (D' := D')
    (P := (sl2Chain u).torsor (n.around L)) (P' := (sl2Chain u).torsor (n'.around L')) (snd _ _)
    act_snd_trivialTorsor e act_snd_trivialTorsor _ he _
    (PuncturedDiscData.baseHom D' (![(↑c⁻¹ : k) ^ 2, 1, (c : k) ^ 2] i))
    ((coefficientTwist_torusPoint _ i).trans (congrArg (· ⊗ₜ[k] _) hr))).trans ?_
  exact congrArg (_ • ·) (frameBasis_apply (D := D') (P := (sl2Chain u).torsor (n'.around L'))
    (snd _ _) act_snd_trivialTorsor _ i).symm

end Sections

end FurtherNotions.CrossChains

end
