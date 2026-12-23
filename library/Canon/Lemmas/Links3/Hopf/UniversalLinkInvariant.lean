/-
The universal invariant of links from the products of the elements on the components.
-/
import Canon.Lemmas.Links3.Hopf.StrandProducts
import Canon.Published3.Hopf.UniversalLinkInvariant

/-!
# The universal invariant of links

* `Published3.Links.BeadDecoration.universalLinkInvariant_eq`: the universal invariant of a link
  comes from the tensor of the products of the elements on its components.
-/

open TensorProduct Diagram Hopf

namespace Published3.Links.BeadDecoration

/-- The universal invariant of a link comes from the tensor of the products of the elements on its
components, by the universal quantum trace of `κ⁻¹ x` in every factor. -/
theorem universalLinkInvariant_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
    (R : A ⊗[k] A) (v : A) (w : List (List Elementary)) {n : ℕ} (g : Fin n → ℕ × Bool × ℕ) :
    universalLinkInvariant k R v w g = PiTensorProduct.map (fun _ => universalQuantumTrace k A ∘ₗ
      LinearMap.mulLeft k (Ring.inverse (balancingElement k R v)))
      (strandProducts k R v w g) := by
  rw [universalLinkInvariant, universalTangleInvariant_circles, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearEquiv.coe_coe, PiTensorProduct.isEmptyEquiv_apply_tprod, one_smul,
    LinearMap.id_apply]

end Published3.Links.BeadDecoration
