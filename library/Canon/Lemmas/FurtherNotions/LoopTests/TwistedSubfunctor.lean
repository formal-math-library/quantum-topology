import Canon.ClassicalLanglands.TwistedProduct
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent

/-!
# The twisted product of two stable loci in the affine Grassmannian

For subsheaves `A` and `B` of the affine Grassmannian, `B` stable under the arc group, the point
`[g, x]` lies in `A ×̃ B` exactly when `g` lies over `A` and `x` over `B`, whatever loops represent
it.

## Main results

* `FurtherNotions.twistedSquarePoint_mem_iff`: the points of `A ×̃ B`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry HopfAlgebra

namespace FurtherNotions

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- **The points of the twisted product of two stable loci.** -/
theorem twistedSquarePoint_mem_iff {A B : Subfunctor (loopQuotient k H)}
    (hA : ∀ (R : CommAlgCat.{u} k) (S : Sieve (op R)), S ∈ affineFppfTopology (.of k) (op R) →
      ∀ y, (∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → (loopQuotient k H).map φ y ∈ A.obj T) →
        y ∈ A.obj R)
    (hB : ∀ (R : CommAlgCat.{u} k) (S : Sieve (op R)), S ∈ affineFppfTopology (.of k) (op R) →
      ∀ y, (∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op → (loopQuotient k H).map φ y ∈ B.obj T) →
        y ∈ B.obj R)
    (hBa : ∀ (R : CommAlgCat.{u} k) (a : ArcGroup k H R) (x : LoopGroup k H R),
      loopQuotientPoint k H R x ∈ B.obj R →
        loopQuotientPoint k H R (ArcGroup.toLoopGroup k H R a * x) ∈ B.obj R)
    (R : CommAlgCat.{u} k) (g x : LoopGroup k H R) :
    twistedSquarePoint k H R g x ∈ (twistedSubfunctor A B).obj R ↔
      loopQuotientPoint k H R g ∈ A.obj R ∧ loopQuotientPoint k H R x ∈ B.obj R := by
  refine ⟨fun h => ?_, fun h => Subfunctor.le_sheafify _ _ _ ⟨g, x, h.1, h.2, rfl⟩⟩
  have key (T : CommAlgCat.{u} k) (φ : R ⟶ T)
      (hφ : ((twistedImage A B).sieveOfSection (twistedSquarePoint k H R g x)) φ.op) :
      (loopQuotient k H).map φ (loopQuotientPoint k H R g) ∈ A.obj T ∧
        (loopQuotient k H).map φ (loopQuotientPoint k H R x) ∈ B.obj T := by
    obtain ⟨g', x', hg, hx, h⟩ := hφ
    let gT : LoopGroup k H T := (loopGroupPresheaf k H).map φ g
    let xT : LoopGroup k H T := (loopGroupPresheaf k H).map φ x
    have h : twistedSquarePoint k H T gT xT = twistedSquarePoint k H T g' x' :=
      (twistedSquarePoint_map φ g x).symm.trans h
    have h₁ : loopQuotientPoint k H T gT = loopQuotientPoint k H T g' :=
      (twistedFst_point k H T _ _).symm.trans ((congrArg _ h).trans (twistedFst_point k H T _ _))
    have h₂ : loopQuotientPoint k H T (gT * xT) = loopQuotientPoint k H T (g' * x') :=
      (convolutionMul_point k H T _ _).symm.trans
        ((congrArg _ h).trans (convolutionMul_point k H T _ _))
    obtain ⟨a, ha⟩ := (loopQuotientPoint_eq_iff k H T _ _).1 h₁
    have h₃ : loopQuotientPoint k H T xT =
        loopQuotientPoint k H T (ArcGroup.toLoopGroup k H T a * x') := by
      rw [loopQuotientPoint_eq_iff] at h₂ ⊢
      rw [ha]
      convert h₂ using 1
      group
    exact ⟨((loopQuotientPoint_map φ g).trans h₁) ▸ hg,
      ((loopQuotientPoint_map φ x).trans h₃) ▸ hBa T a x' hx⟩
  exact ⟨hA R _ h _ fun T φ hφ => (key T φ hφ).1, hB R _ h _ fun T φ hφ => (key T φ hφ).2⟩

end FurtherNotions
