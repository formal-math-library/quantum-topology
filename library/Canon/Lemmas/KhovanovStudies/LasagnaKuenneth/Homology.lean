/-
The Künneth theorem for foam homology of diagrams side by side.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Bigraded
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Chains
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Kuenneth
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Grading
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct

/-!
# The Künneth theorem for diagrams side by side

The product of homology classes of two diagrams side by side is injective on the tensor product
over a principal ideal domain with free chains, and over a field it makes the homology of the
whole the tensor product of the homologies of the two.

## Main definitions

* `KhovanovStudies.LasagnaKuenneth.homologyClasses`: homology as classes of the total chains.

## Main results

* `KhovanovStudies.LasagnaKuenneth.kuenneth_mul`: the product is injective over a principal ideal
  domain, and bijective when one factor is flat.
* `KhovanovStudies.LasagnaKuenneth.bijective_lift_splitMul`: **it is bijective over a field.**
-/

open GlFoam FoamCat FurtherProofs.SplitProduct
open scoped TensorProduct DirectSum

noncomputable section

namespace KhovanovStudies.LasagnaKuenneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

attribute [local instance 2000] chainGroup chainMonoid chainModule

variable {D D' D'' : DrawnDiagram} (N : ℕ) (k : Type) [CommRing k]

/-- The homology of a diagram, as classes of its total chains. -/
def homologyClasses (D : DrawnDiagram) :
    KhR N k D →ₗ[k] KunnethPID.classes (totalDifferential N k D) :=
  KhR.lift fun i j => bidegreeToTotal (D.specialDifferential N ℤ k) (D.specialPart N ℤ k) (i, j)

/-- Homology is the classes of the total chains. -/
theorem bijective_homologyClasses (D : DrawnDiagram) :
    Function.Bijective (homologyClasses N k D) :=
  bijective_toTotalClasses (d := D.specialDifferential N ℤ k)
    (P := fun i j => D.specialPart N ℤ k i (j + KhR.shift N D))
    (fun i j => specialProjection D N k i (j + KhR.shift N D))
    (fun i j => specialProjection_mem D N k i (j + KhR.shift N D))
    (fun i j e x hx => (specialProjection_of_mem D N k hx).trans (by simp only [add_left_inj]))
    (fun i => (Function.Surjective.iSup_comp (fun j => ⟨j - KhR.shift N D, sub_add_cancel j _⟩)
      (D.specialPart N ℤ k i)).trans (iSup_specialPart D N k i))
    (fun i j => specialDifferential_specialProjection D N k i (j + KhR.shift N D))

/-- The class in the total chains of a cycle. -/
theorem homologyClasses_classOf {i j : ℤ} (c : cycles k D N i j) :
    homologyClasses N k D (classOf k c) = Submodule.Quotient.mk
      (cycleInTotal (D.specialDifferential N ℤ k) (D.specialPart N ℤ k) (i, j) c) :=
  KhR.lift_of _ i j _

variable (B : Beside D D' D'')

/-- Classes of cycles of one bidegree span. -/
theorem span_classOf (D : DrawnDiagram) :
    Submodule.span k
      {x : KhR N k D | ∃ (p : ℤ × ℤ) (c : cycles k D N p.1 p.2), classOf k c = x} = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x using KhR.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of i j y =>
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact Submodule.subset_span ⟨(i, j), c, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The product of classes of cycles is the class of their product among the total chains. -/
theorem exists_cycles_mul (x : KhR N k D) (y : KhR N k D')
    (hx : ∃ (p : ℤ × ℤ) (c : cycles k D N p.1 p.2), classOf k c = x)
    (hy : ∃ (q : ℤ × ℤ) (c : cycles k D' N q.1 q.2), classOf k c = y) :
    ∃ (z : LinearMap.ker (totalDifferential N k D))
      (z' : LinearMap.ker (totalDifferential N k D'))
      (w : LinearMap.ker (totalDifferential N k D'')),
      homologyClasses N k D x = Submodule.Quotient.mk z ∧
        homologyClasses N k D' y = Submodule.Quotient.mk z' ∧
        homologyClasses N k D'' (B.mul N k x y) = Submodule.Quotient.mk w ∧
        (w : TotalChain N k D'') = totalMul B N k z.1 z'.1 := by
  obtain ⟨p, cx, rfl⟩ := hx
  obtain ⟨q, cy, rfl⟩ := hy
  refine ⟨_, _, cycleInTotal (D''.specialDifferential N ℤ k) (D''.specialPart N ℤ k)
    (p.1 + q.1, p.2 + q.2) (B.cycleMul N k p.1 p.2 q.1 q.2 cx cy),
    homologyClasses_classOf N k cx, homologyClasses_classOf N k cy, ?_, ?_⟩
  · rw [B.mul_classOf k cx cy, homologyClasses_classOf]
  · exact (familyMul_lof (fun _ _ => B.specialMul N k rfl) cx.1 cy.1).symm

set_option maxHeartbeats 1000000 in
/-- The Künneth data of diagrams side by side. -/
theorem kuenneth_mul [IsDomain k] [IsPrincipalIdealRing k]
    [Module.Free k (TotalChain N k D)] [Module.Free k (TotalChain N k D')] :
    Function.Injective (TensorProduct.lift (B.mul N k)) ∧
      (Module.Flat k (KunnethPID.classes (totalDifferential N k D)) ∨
          Module.Flat k (KunnethPID.classes (totalDifferential N k D')) →
        Function.Bijective (TensorProduct.lift (B.mul N k))) :=
  kuenneth (totalDifferential_comp N k D) (totalDifferential_comp N k D')
    indexSign_comp_indexSign (totalMap_comp_indexSign _) (totalMul B N k)
    (bijective_lift_totalMul B N k) (totalDifferential_comp_lift_totalMul B N k)
    (bijective_homologyClasses N k D) (bijective_homologyClasses N k D')
    (bijective_homologyClasses N k D'') (B.mul N k) (span_classOf N k D) (span_classOf N k D')
    fun x hx y hy => exists_cycles_mul N k B x y hx hy

set_option maxHeartbeats 1000000 in
/-- **The Künneth theorem for diagrams side by side**: over a field the product of their classes
makes the homology of the whole the tensor product. -/
theorem bijective_lift_mul {K : Type} [Field K] :
    Function.Bijective (TensorProduct.lift (B.mul N K)) :=
  (kuenneth_mul N K B).2 (Or.inl inferInstance)

omit B

/-- **The Künneth theorem for uncoloured diagrams side by side.** -/
theorem bijective_lift_splitMul {K : Type} [Field K] (hs : IsSideBySide D D' D'')
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) :
    Function.Bijective (TensorProduct.lift (splitMul N K hs)) := by
  obtain ⟨B, e⟩ := exists_splitMul_eq N K hs hD hD' hD''
  rw [e]
  exact bijective_lift_mul N B

end KhovanovStudies.LasagnaKuenneth
