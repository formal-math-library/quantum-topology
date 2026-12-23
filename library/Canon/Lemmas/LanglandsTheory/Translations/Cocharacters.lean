import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.LanglandsTheory.Translations.LoopMoves
import Canon.Lemmas.LanglandsTheory.Translations.LoopsHom
import Canon.Lemmas.LanglandsTheory.UnitLocus.Position

/-!
# Chains glued by cocharacters at a unit

At a function invertible on the disc punctured at the point, cocharacters given at the steps glue
trivial bundles: after a set of steps the bundle is moved by the value of the sum of their
cocharacters.  These are the translation chains; moves of unit sections are values of differences,
and the loops of one operation go to those of another when the sums agree.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main definitions

* `LanglandsTheory.Translations.cocharacterLoops P l u`: the loops.

## Main results

* `LanglandsTheory.Translations.isMove_cocharacterLoops`: the moves.
* `LanglandsTheory.Translations.comp_cocharacterLoops`: the loops correspond.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation
open LanglandsTheory.ChainMoves

open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- The quotient of two values is the value of the difference. -/
theorem inv_cocharacterPoint_mul {R : CommAlgCat.{u} k} (a b : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    (GrassmannianPoint.cocharacterPoint P a v)⁻¹ * GrassmannianPoint.cocharacterPoint P b v =
      GrassmannianPoint.cocharacterPoint P (b - a) v := by
  rw [inv_mul_eq_iff_eq_mul, ← cocharacterPoint_add, add_sub_cancel]

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true}
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}

open scoped Classical in
/-- The sum of the cocharacters of a set of steps. -/
def stepsSum {n : ℕ} (l : Fin n → (Λ →+ ℤ)) (U : Set (Fin n)) : Λ →+ ℤ :=
  ∑ a, if a ∈ U then l a else 0

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- No step sums to zero. -/
theorem stepsSum_empty {n : ℕ} (l : Fin n → (Λ →+ ℤ)) : stepsSum l ∅ = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg (Set.notMem_empty a)

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- All steps sum to the sum. -/
theorem stepsSum_univ {n : ℕ} (l : Fin n → (Λ →+ ℤ)) : stepsSum l Set.univ = ∑ a, l a :=
  Finset.sum_congr rfl fun a _ => if_pos (Set.mem_univ a)

variable [Subsingleton (Label ρ)]

/-- **The loops of cocharacters at a unit**: the value of the sum over the steps. -/
def cocharacterLoops (l : Fin ρ.src.index.card → (Λ →+ ℤ))
    (v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ)
    (U : Set (Fin ρ.src.index.card)) : Loop (G := hopfGroup k H) hρ x :=
  GrassmannianPoint.cocharacterPoint P (stepsSum l U) v

variable {l : Fin ρ.src.index.card → (Λ →+ ℤ)}
  {v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ}

/-- The frames are the values at the restricted unit. -/
theorem frameAt_cocharacterLoops (U : Set (Fin ρ.src.index.card)) {m : ChainNode ρ}
    (hm : m.support ⊆ m.punctured) :
    frameAt (cocharacterLoops P l v) U m = GrassmannianPoint.cocharacterPoint P (stepsSum l U)
      (Units.map (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom (disjoint_point x)
        (offNode_le hρ hm))).hom.toRingHom.toMonoidHom v) := by
  rw [frameAt, dif_pos hm]
  exact cocharacterPoint_comp _ _ _

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The move between unit sections** is the value of the difference of the sums. -/
theorem isMove_cocharacterLoops {n m N : ChainNode ρ} (hn : n ≤ N) (hm : m ≤ N)
    (hN : N.support ⊆ N.punctured)
    (hs : unitSectionAt (G := hopfGroup k H) (x := x) n ≫
      ((loopsChain hρ x (cocharacterLoops P l v)).torsor n).proj = 𝟙 _)
    (ht : unitSectionAt (G := hopfGroup k H) (x := x) m ≫
      ((loopsChain hρ x (cocharacterLoops P l v)).torsor m).proj = 𝟙 _) :
    IsMove (C := loopsChain hρ x (cocharacterLoops P l v)) hn hm hs ht
      (GrassmannianPoint.cocharacterPoint P (stepsSum l m.inputs - stepsSum l n.inputs)
        (Units.map (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom (disjoint_point x)
          (offNode_le hρ hN))).hom.toRingHom.toMonoidHom v)) := by
  have h := isMove_loopsChain hn hm hs ht
  rw [frameAt_cocharacterLoops P _ hN, frameAt_cocharacterLoops P _ hN,
    inv_cocharacterPoint_mul] at h
  exact h

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

variable {φ : R ⟶ S} {hy : y = testHom φ ≫ x}
  {f : ρ ⟶ ρ'} {l' : Fin ρ'.src.index.card → (Λ →+ ℤ)}
  {v' : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ').disc fun _ => y) : Type u)ˣ}

omit [Subsingleton (Label ρ)] in
/-- **The loops correspond** when the units do and the sums over lifted steps agree. -/
theorem comp_cocharacterLoops
    (hv : Units.map (PuncturedDiscData.functionsFunctor.map
      (offHom hρ hρ' φ hy)).hom.toRingHom.toMonoidHom v = v')
    (hl : ∀ n : ChainNode ρ', stepsSum l (n.lift f).inputs = stepsSum l' n.inputs)
    (n : ChainNode ρ') :
    cocharacterLoops P l' v' n.inputs =
      functionsTestHom X (offHom hρ hρ' φ hy) ≫ cocharacterLoops P l v (n.lift f).inputs := by
  rw [cocharacterLoops, cocharacterLoops, hl n, ← hv]
  exact (cocharacterPoint_comp _ _ _).symm

end LanglandsTheory.Translations

end
