import Canon.Lemmas.KLR.Positivity.QuiverFrame
import Canon.Lemmas.KLR.Positivity.RedStrandFrame

/-!
# Positive frames of the tensor product algebras of an acyclic quiver

Over a field of characteristic zero Webster's algebra `T^λ` of a finite quiver without oriented
cycles has a positive frame for every list of weights
(`KLR.TensorProductAlgebra.hasPositiveFrame_orientedDatum`): it is a quotient of the algebra of
the quiver with the red strands as further vertices, which has no oriented cycles either.
-/

universe u v

namespace KLR.TensorProductAlgebra

open KLRAlgebra (orientedDatum)

/-- **`T^λ` of a finite quiver without oriented cycles has a positive frame** over every field of
characteristic zero. -/
theorem hasPositiveFrame_orientedDatum {I : Type u} [Finite I] (Γ : Quiver.{0} I) (r : I → ℕ)
    (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j) (c : I → I → ℤ)
    (hc : ∀ i, c i i = 2) (hc' : ∀ i j, i ≠ j →
      c i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    (k : Type v) [Field k] [CharZero k] {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Submodule.HasPositiveFrame (grading c 1 (orientedDatum (k := k) Γ) lam ν) :=
  hasPositiveFrame Γ hc lam ν
    (KLRAlgebra.hasPositiveFrame_orientedDatum (redStrandQuiver Γ lam) _
      (redStrandQuiver_rank Γ lam hr) _ (redStrandForm_self lam hc)
      (fun _ _ hxy => redStrandForm_eq Γ lam hc' hxy) k _)

end KLR.TensorProductAlgebra
