/-
The signature formula for every link, the link without components included.
-/
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.EmptyLink
import Canon.Lemmas.FurtherTheorems.GordonLitherland.Proofs.Signature

/-!
# The signature formula for links with any number of components

The only spanning surface of the link without components is the empty surface, whose first homology
is zero.  So the signature formula holds for this link too.

## Main results

* `FurtherTheorems.GordonLitherland.exists_signature`: every link has a signature.
* `FurtherTheorems.GordonLitherland.isSymm_form`: the Gordon–Litherland form is symmetric.
* `FurtherTheorems.GordonLitherland.two_mul_signature`: the signature formula.
-/

open scoped Manifold
open Knot SingularHomology AlgebraicTopology

noncomputable section

namespace FurtherTheorems.GordonLitherland

variable {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The link without components has no spanning surface but the empty one. -/
theorem eq_empty_of_isSpanningSurface {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    (hF : L.IsSpanningSurface F) : F = ∅ :=
  Set.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨q, -, hq⟩ := hF.2.1 p hp
    simp [Link.carrier] at hq

/-- The empty surface has no first homology. -/
instance : Subsingleton (integralH1 (∅ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
    one_ne_zero (∅ : Set (EuclideanSpace ℝ (Fin 3)))

/-- Every link has a signature. -/
theorem exists_signature (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ σ, IsSignature L σ := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨0, (isSignature_iff_of_empty L).2 rfl⟩
  · exact Knot.GordonLitherland.exists_isSignature hn L

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {G : LinearMap.BilinForm ℤ (integralH1 F)}

/-- The Gordon–Litherland form of a spanning surface is symmetric. -/
theorem isSymm_form (hF : L.IsSpanningSurface F) (hG : IsGordonLitherlandForm F G) :
    G.IsSymm := by
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain rfl := eq_empty_of_isSpanningSurface hF
    exact ⟨fun x y => by rw [Subsingleton.elim x y]⟩
  · exact isSymm_of_isGordonLitherlandForm hn hF hG

/-- **The signature formula.**  The signature of a link is that of the Gordon–Litherland form of a
spanning surface plus half the oriented Euler number of the surface. -/
theorem two_mul_signature (hF : L.IsSpanningSurface F) (hG : IsGordonLitherlandForm F G)
    {e σ : ℤ} (he : L.IsBoundaryEulerNumber F e) (hσ : IsSignature L σ) {r : ℕ}
    (v : Module.Basis (Fin r) ℤ (integralH1 F)) :
    2 * σ = 2 * ((LinearMap.BilinForm.toMatrix v G).map (Int.cast : ℤ → ℝ)).signature + e := by
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨m, hm, -⟩ := hF.exists_transferLinkingNumber
    have h := Knot.GordonLitherland.two_mul_boundaryEulerNumber hF hm he
    obtain rfl := eq_empty_of_isSpanningSurface hF
    have : IsEmpty (Fin r) := not_nonempty_iff.1 fun ⟨i⟩ => v.ne_zero i (Subsingleton.elim _ _)
    obtain rfl := (isSignature_iff_of_empty L).1 hσ
    obtain rfl : e = 0 := by simpa using h
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly]
  · exact two_mul_signature_eq hn hF hG he hσ v

end FurtherTheorems.GordonLitherland
