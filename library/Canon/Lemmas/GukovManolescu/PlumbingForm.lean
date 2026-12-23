/-
The intersection form of a plumbing.
-/
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Presentation
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.Kirby.HandlebodyForm

/-!
# The intersection form of a plumbing

The 4-manifold `W(Γ)` of a plumbing tree `Γ` is the 4-ball with 2-handles attached along the
components of the chained link `L(Γ)`, framed by the weights.  Its intersection form is the linking
matrix of `Γ`, so `Γ` is negative definite exactly when this form is.

## Main results

* `Plumbing.Graph.exists_isChainedLink_linkingMatrix_eq`: the linking matrix of `L(Γ)`.
* `Plumbing.Graph.exists_linearEquiv_isIntersectionNumber`: the intersection form of `W(Γ)`.
* `Plumbing.Graph.isNegativeDefinite_iff_forall_isIntersectionNumber`.
-/

open Metric MixedLemmas MixedLemmas.HalfSolvable
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Plumbing.Graph

variable {s : ℕ} {Γ : Graph s} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {μ : TopManifold.Orientation (2 + 2) W}

/-- The linking matrix of a weighted tree is that of the chained link of unknots along the tree,
framed by the weights. -/
theorem exists_isChainedLink_linkingMatrix_eq (hΓ : Γ.graph.IsTree) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s,
      IsChainedLink Γ.graph L ∧ L.linkingMatrix Γ.weight = Γ.linkingMatrix := by
  classical
  obtain ⟨L, hL, h⟩ := FurtherTheory.exists_isChainedLink hΓ
  exact ⟨L, hL, Matrix.ext fun i j => ite_congr rfl (fun _ => rfl) (h i j)⟩

/-- **The intersection form of a plumbing.**  The second homology of the 4-ball with 2-handles
attached along the chained link of `Γ`, framed by the weights, has one generator for each vertex,
and the intersection numbers are the values of the linking matrix of `Γ`. -/
theorem exists_linearEquiv_isIntersectionNumber (hL : L.linkingMatrix Γ.weight = Γ.linkingMatrix)
    (hW : Kirby.IsTwoHandlebody ⟨L, Γ.weight⟩ W o) (hμ : Published3.IsTopologicalOrientation o μ) :
    ∃ e : H₂ W ≃ₗ[ℤ] (Fin s → ℤ), ∀ x y,
      IsIntersectionNumber μ x y (e x ⬝ᵥ Γ.linkingMatrix *ᵥ e y) :=
  hL ▸ hW.exists_linearEquiv_isIntersectionNumber hμ

/-- A plumbing graph is negative definite exactly when its linking matrix is negative at the integer
vectors other than `0`. -/
theorem isNegativeDefinite_iff_forall_int :
    Γ.IsNegativeDefinite ↔ ∀ x : Fin s → ℤ, x ≠ 0 → x ⬝ᵥ Γ.linkingMatrix *ᵥ x < 0 := by
  have key (x : Fin s → ℤ) : (fun i => (x i : ℚ)) ⬝ᵥ
      (-(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))) *ᵥ (fun i => (x i : ℚ)) =
        ((-(x ⬝ᵥ Γ.linkingMatrix *ᵥ x) : ℤ) : ℚ) := by
    simp [dotProduct, Matrix.mulVec]
  refine ⟨fun h x hx => neg_pos.1 ?_, fun h => .of_dotProduct_mulVec_pos
    (Γ.linkingMatrix_isSymm.map _).neg fun y hy => ?_⟩
  · have := h.dotProduct_mulVec_pos (x := fun i => (x i : ℚ)) fun h0 =>
      hx (funext fun i => by simpa using congrFun h0 i)
    rw [star_trivial, key] at this
    exact_mod_cast this
  · obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
    choose x hx using hN
    have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero N)
    have e : (fun i => (x i : ℚ)) = ((N : ℤ) : ℚ) • y := funext fun i => by simpa using hx i
    have h1 := key x
    rw [e, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul] at h1
    rw [star_trivial]
    refine (pos_iff_pos_of_mul_pos (a := ((N : ℤ) : ℚ) * (N : ℤ)) (h1 ▸ ?_)).1 (mul_self_pos.2 hN0)
    have := h x fun h0 => hy (by simpa [hN0, h0, funext_iff] using e.symm)
    exact_mod_cast neg_pos.2 this

/-- **Negative definite plumbings.**  A plumbing graph is negative definite exactly when every class
other than `0` of the second homology of its plumbing has negative self-intersection. -/
theorem isNegativeDefinite_iff_forall_isIntersectionNumber
    (hL : L.linkingMatrix Γ.weight = Γ.linkingMatrix)
    (hW : Kirby.IsTwoHandlebody ⟨L, Γ.weight⟩ W o) (hμ : Published3.IsTopologicalOrientation o μ) :
    Γ.IsNegativeDefinite ↔ ∀ (x : H₂ W) (m : ℤ), x ≠ 0 → IsIntersectionNumber μ x x m → m < 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_isIntersectionNumber hL hW hμ
  rw [isNegativeDefinite_iff_forall_int]
  refine ⟨fun h x m hx hm => ?_, fun h x hx => ?_⟩
  · rw [IsIntersectionNumber.eq hW.isTopologicalManifold two_pos hm (he x x)]
    exact h _ (e.map_ne_zero_iff.2 hx)
  · simpa using h (e.symm x) _ (e.symm.map_ne_zero_iff.2 hx) (he _ _)

end Plumbing.Graph

end
