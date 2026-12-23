import Canon.Lemmas.KLR.Positivity.Frame
import Canon.Lemmas.KLR.Positivity.RedStrandQuotient

/-!
# Positivity for Webster's tensor product algebras of a quiver

A positive frame of the Khovanov–Lauda–Rouquier algebra of the quiver with the red strands as
further vertices gives one of `T^λ` (`KLR.TensorProductAlgebra.hasPositiveFrame`).
-/

universe u v

namespace KLR.TensorProductAlgebra

open KLRAlgebra (orientedDatum)
open StendhalTriple (allLabels)

/-- A positive frame of the algebra of the larger quiver descends to the tensor product algebra
of the quiver. -/
theorem hasPositiveFrame {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Γ : Quiver.{0} I)
    {c : I → I → ℤ} (hc : ∀ i, c i i = 2) (lam : Fin l → I → ℕ) (ν : Multiset I)
    (h : Submodule.HasPositiveFrame (KLRAlgebra.grading (redStrandForm c lam)
      (orientedDatum (k := k) (redStrandQuiver Γ lam)) (allLabels l ν))) :
    Submodule.HasPositiveFrame (grading c 1 (orientedDatum (k := k) Γ) lam ν) :=
  h.map (ofRedStrands (isRedStrandDatum_orientedDatum Γ lam))
    (map_grading_ofRedStrands (isRedStrandDatum_orientedDatum Γ lam) hc)

end KLR.TensorProductAlgebra
