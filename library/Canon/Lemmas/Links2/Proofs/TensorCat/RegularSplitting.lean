/-
The Galois points of the regular algebra and the splitting of its tensor square.
-/
import Canon.Lemmas.TensorCat.Gauging.RegularAlgebra
import Canon.Published2.RegularAlgebra.Splitting

/-!
# The Galois points come from the splitting of the tensor square

Let `A` be the algebra of functions on a finite group `G`.  `TensorCat.Gauging.regularSplitting`
describes the splitting of `A ⊗ A` into copies of `A` by invariant elements of `A ⊗ A`, one for each
element of the group.  `Published2.RegularAlgebra.splitting` describes it by the projections and
inclusions of the copies.  Each description gives the other one: the element of `g` is the image of
the unit of `A` under the inclusion of the copy of `g`, and the part of `v` in this copy is the
product of the element and `v`.

## Main results

* `Published2.Links.RegularSplitting.point_eq_one_comp_ι`: the elements from the inclusions.
* `Published2.Links.RegularSplitting.ι_apply`: the inclusions from the elements.
* `Published2.Links.RegularSplitting.ι_π_apply`: the parts of `v` are its products with the
  elements.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace Published2.Links.RegularSplitting

variable (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G]

/-- The inclusion of the copy of `g` is the product with the element of `g`: it sends `a` to the
product of this element and `a ⊗ 1`. -/
theorem ι_apply (g : G) (a : G → k) :
    ((Published2.RegularAlgebra.splitting k G).bicone.ι g).hom a =
      TensorCat.Gauging.galoisVec k G g * (a ⊗ₜ[k] (1 : G → k)) := by
  classical
  have h : ((Published2.RegularAlgebra.splitting k G).bicone.ι g).hom.toLinearMap =
      (LinearMap.mulLeft k (TensorCat.Gauging.galoisVec k G g)) ∘ₗ
        (TensorProduct.mk k (G → k) (G → k)).flip 1 := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    change (Published2.RegularAlgebra.extend k G g).hom (Pi.single x 1) =
      TensorCat.Gauging.galoisVec k G g * (Pi.single x (1 : k) ⊗ₜ[k] (1 : G → k))
    rw [Published2.RegularAlgebra.extend_single, TensorCat.Gauging.galoisVec, Finset.sum_mul]
    rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, ← Pi.single_mul, mul_one, mul_one]
    · have h0 : (Pi.single y (1 : k) : G → k) * Pi.single x 1 = 0 := by
        ext z
        by_cases hz : z = y <;> simp_all
      rw [Algebra.TensorProduct.tmul_mul_tmul, h0, zero_tmul]
  exact LinearMap.congr_fun h a

/-- The invariant element of `g` is the image of the unit under the inclusion of the copy of `g`. -/
theorem point_eq_one_comp_ι [DecidableEq G] (g : G) :
    ((TensorCat.Gauging.regularSplitting k G).e g).hom =
      MonObj.one (X := (Rep.regularAlgebra k G).X) ≫
        (Published2.RegularAlgebra.splitting k G).bicone.ι g := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring ?_))
  refine (TensorCat.Gauging.galoisPoint_hom_apply g).trans ?_
  refine Eq.trans ?_ (ι_apply k G g 1).symm
  exact (mul_one (TensorCat.Gauging.galoisVec k G g)).symm

/-- The part of `v` in the copy of `g` is the product of the element of `g` and `v`. -/
theorem ι_π_apply (g : G) (v : (G → k) ⊗[k] (G → k)) :
    ((Published2.RegularAlgebra.splitting k G).bicone.π g ≫
      (Published2.RegularAlgebra.splitting k G).bicone.ι g).hom v =
      TensorCat.Gauging.galoisVec k G g * v := by
  have h : (((Published2.RegularAlgebra.splitting k G).bicone.π g ≫
      (Published2.RegularAlgebra.splitting k G).bicone.ι g).hom.toLinearMap :
        (G → k) ⊗[k] (G → k) →ₗ[k] (G → k) ⊗[k] (G → k)) =
      LinearMap.mulLeft k (TensorCat.Gauging.galoisVec k G g) := by
    refine TensorProduct.ext' fun a b => (ι_apply k G g (a * fun x => b (x * g))).trans ?_
    have ha (c : G → k) : (a * c) ⊗ₜ[k] (1 : G → k) = (c ⊗ₜ 1) * (a ⊗ₜ 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm a]
    rw [ha, ← mul_assoc, ← TensorCat.Gauging.galoisVec_mul_one_tmul, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  exact LinearMap.congr_fun h v

end Published2.Links.RegularSplitting
