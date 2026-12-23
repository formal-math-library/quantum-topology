/-
The reduced and the pointed odd Khovanov groups, as homology of kernels of the two operators.
-/
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Independence
import Canon.FurtherTheorems.ReducedOdd

/-!
# Reduced odd Khovanov homology and the contraction

The chains with components in the subalgebras `FurtherTheorems.ReducedOdd.reducedExterior` are those
that the contraction with the sum of the circles kills, and the multiples of the circle through a
point are the chains that the product with this circle kills.  So the reduced groups and the pointed
ones are both the homology of the kernel of the contraction.

## Main results

* `FurtherTheorems.ReducedOdd.nonempty_reducedHomology_equiv`: the reduced groups.
* `FurtherTheorems.ReducedOdd.nonempty_pointedHomology_equiv`: the groups of a marked point.
-/

noncomputable section

namespace FurtherTheorems.ReducedOdd

open Diagram OddKhovanov

variable {D : PD} (o : D.Orientation) (a : Arrows D) (ε : Edge D → ℤˣ)

/-- The homology of a subcomplex, given by the submodule of its chains. -/
theorem nonempty_subcomplexHomology_equiv
    {S : ∀ s : D.State, Submodule ℤ (CircleExterior ℤ D s)} {T : Submodule ℤ (ChainGroup ℤ D)}
    (h : ∀ x : ChainGroup ℤ D, x ∈ T ↔ ∀ s, x s ∈ S s) (i j : ℤ) :
    Nonempty (subcomplexHomology ℤ D o a ε S i j ≃ₗ[ℤ]
      Subquotient (differential ℤ a ε) (chainPiece ℤ D o (i - 1) j ⊓ T)
        (chainPiece ℤ D o i j ⊓ T)) := by
  obtain rfl : T = Submodule.pi Set.univ S := by
    ext x
    rw [h]
    simp [Submodule.mem_pi]
  exact ⟨LinearEquiv.refl ℤ _⟩

/-- **The reduced groups** of a diagram with a point are the homology of the kernel of the
contraction. -/
theorem nonempty_reducedHomology_equiv (p : D.Dart ⊕ Fin D.loops) (i j : ℤ) :
    Nonempty (reducedHomology ℤ D o a ε i j ≃ₗ[ℤ] KernelHomology D o a ε i (j + 1)) :=
  nonempty_subcomplexHomology_equiv o a ε (mem_ker_chainContraction_iff p) i (j + 1)

/-- An arc of a diagram has a point. -/
theorem exists_pointCircle_eq (p : D.Edge) :
    ∃ q : D.Dart ⊕ Fin D.loops, ∀ s, pointCircle q s = D.circleOf s p := by
  rcases p with c | l
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep c
    exact ⟨Sum.inl d, fun _ => rfl⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- **The groups of a marked point** are the homology of the kernel of the contraction. -/
theorem nonempty_pointedHomology_equiv (p : D.Edge) (i j : ℤ) :
    Nonempty (pointedHomology ℤ D o a ε p i j ≃ₗ[ℤ] KernelHomology D o a ε i (j + 1)) := by
  obtain ⟨q, hq⟩ := exists_pointCircle_eq p
  have hker : ∀ x : ChainGroup ℤ D, x ∈ LinearMap.ker (pointProduct ℤ q) ↔
      ∀ s, x s ∈ LinearMap.range (LinearMap.mulLeft ℤ
        (ExteriorAlgebra.ι ℤ (Finsupp.single (D.circleOf s p) (1 : ℤ)))) := by
    intro x
    rw [LinearMap.mem_ker, funext_iff]
    refine forall_congr' fun s => ?_
    rw [pointProduct, signedEnd_apply, Pi.zero_apply, LinearMap.mulLeft_apply, hq]
    constructor
    · intro h
      have h' := congrArg (vertexSign ℤ D s • ·) h
      simp only [smul_smul, vertexSign_mul_self, one_smul, smul_zero] at h'
      exact ⟨_, ExteriorAlgebra.mul_contractLeft_of_mul_eq_zero
        (circleSum_single ℤ (D.circleOf s p) 1) h'⟩
    · rintro ⟨y, hy⟩
      rw [← hy, LinearMap.mulLeft_apply, ExteriorAlgebra.ι_mul_ι_mul_self, smul_zero]
  obtain ⟨e⟩ := nonempty_subcomplexHomology_equiv o a ε hker i (j - 1)
  obtain ⟨e'⟩ := nonempty_subquotient_equiv (P₀ := chainPiece ℤ D o (i - 1) (j - 1))
    (P := chainPiece ℤ D o i (j - 1)) (Q₀ := chainPiece ℤ D o (i - 1) (j + 1))
    (Q := chainPiece ℤ D o i (j + 1)) chainContraction_chainContraction
    (pointProduct_pointProduct q) (chainContraction_pointProduct_add q)
    (chainContraction_differential a ε) (pointProduct_differential q a ε)
    (fun _ => chainContraction_mem o (by ring)) (fun _ => pointProduct_mem q o (by ring))
    (fun _ => chainContraction_mem o (by ring)) (fun _ => pointProduct_mem q o (by ring))
  exact ⟨e.trans e'⟩

end FurtherTheorems.ReducedOdd
