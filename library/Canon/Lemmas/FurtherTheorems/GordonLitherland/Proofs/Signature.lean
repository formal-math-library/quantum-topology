/-
The signature formula for a spanning surface that need not be connected.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.Form
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.Formula

/-!
# The signature formula

The Gordon–Litherland form of a spanning surface, connected or not, is symmetric, and its signature
with half the oriented Euler number of the surface is the signature of the link.

## Main results

* `FurtherTheorems.GordonLitherland.isSymm_of_isGordonLitherlandForm`.
* `FurtherTheorems.GordonLitherland.two_mul_signature_eq`.
-/

open scoped Manifold
open Knot Knot.GordonLitherland SingularHomology

noncomputable section

namespace FurtherTheorems.GordonLitherland

/-- The signature of a symmetric integral form does not depend on the basis. -/
theorem signature_toMatrix_eq {V ι κ : Type*} [AddCommGroup V] [i : Module ℤ V] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (v : Module.Basis ι ℤ V) (w : Module.Basis κ ℤ V)
    {B : LinearMap.BilinForm ℤ V} (hB : B.IsSymm) :
    ((LinearMap.BilinForm.toMatrix v B).map (Int.cast : ℤ → ℝ)).signature =
      ((LinearMap.BilinForm.toMatrix w B).map (Int.cast : ℤ → ℝ)).signature := by
  obtain rfl : i = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact LinearMap.BilinForm.signature_map_toMatrix_eq v w hB

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {G : LinearMap.BilinForm ℤ (integralH1 F)}

/-- The Gordon–Litherland form of a spanning surface is symmetric. -/
theorem isSymm_of_isGordonLitherlandForm (hn : 0 < n) (hF : L.IsSpanningSurface F)
    (hG : IsGordonLitherlandForm F G) : G.IsSymm := by
  obtain ⟨r, v, a, ha, -, hv⟩ := exists_loop_basis hF
  obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
  exact isSymm_of_toMatrix v (isSymm_and_four_mul_signature_eq hn L F hF m hm _ _
    (isWindingSpanning_of_basis ha hv) _ (isTransferMatrix_toMatrix hG ha hv)).1

/-- **The signature formula.**  The signature of a link is that of the Gordon–Litherland form of a
spanning surface plus half the oriented Euler number of the surface. -/
theorem two_mul_signature_eq (hn : 0 < n) (hF : L.IsSpanningSurface F)
    (hG : IsGordonLitherlandForm F G) {e σ : ℤ} (he : L.IsBoundaryEulerNumber F e)
    (hσ : IsSignature L σ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℤ (integralH1 F)) :
    2 * σ = 2 * ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature + e := by
  obtain ⟨r, w, a, ha, -, hw⟩ := exists_loop_basis hF
  obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
  have h1 := (isSymm_and_four_mul_signature_eq hn L F hF m hm _ _
    (isWindingSpanning_of_basis ha hw) _ (isTransferMatrix_toMatrix hG ha hw)).2 σ hσ
  have h2 := two_mul_boundaryEulerNumber hF hm he
  rw [Finset.sum_comm, ← signature_toMatrix_eq v w
    (isSymm_of_isGordonLitherlandForm hn hF hG)] at h1
  linarith

end FurtherTheorems.GordonLitherland
