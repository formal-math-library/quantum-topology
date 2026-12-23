/-
The logarithm of a group-like series of diagrams on strands is connected.
-/
import Canon.Lemmas.FurtherTheory.LogTreeChange
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# Group-like series of diagrams on strands

A series of diagrams on `m` strands is group-like when splitting the components of its diagrams in
two gives the product of its two copies.  The terms of its logarithm for stacking are then
primitive: splitting gives the sum of their two copies.  The symmetrization map commutes with
splitting, so the corresponding diagrams with coloured legs are doubled by splitting and
multiplying, and are combinations of connected diagrams.

## Main results

* `FurtherTheory.StringLinkIntegral.splitTensor_component_log`: the logarithm is primitive.
* `FurtherTheory.StringLinkIntegral.splitDouble_symmEquiv_symm`: splitting doubles what
  corresponds to a primitive element.
* `FurtherTheory.StringLinkIntegral.exists_connected_symmEquiv_eq`: it comes from connected
  diagrams.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open GradedCompletion Jacobi Jacobi.TangleSpace Jacobi.Strands LogTree
open SkeinStructure.LoopExpansion

variable {m : ℕ}

/-- **The logarithm of a group-like series is primitive.** -/
theorem splitTensor_component_log {K : Type*} [CommRing K] [Algebra ℚ K] {S : Type}
    {G : GradedCompletion (degreePart K (fun _ : S => SiteKind.interval))}
    (hG : G ∈ groupLikeSeries K S) (h0 : component _ 0 G = 1) (n : ℕ) :
    splitTensor K S (component _ n (log G)) =
      component _ n (log G) ⊗ₜ 1 + 1 ⊗ₜ component _ n (log G) := by
  let ℬ : ℕ → Submodule K (StrandSpace K S ⊗[K] StrandSpace K S) := fun _ => ⊤
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := Submodule.mem_top
      mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top }
  let f : ∀ φ : StrandSpace K S →ₐ[K] StrandSpace K S ⊗[K] StrandSpace K S,
      GradedCompletion (degreePart K (fun _ : S => SiteKind.interval)) →ₐ[K]
        GradedCompletion ℬ := fun φ => GradedCompletion.map φ fun _ _ _ => Submodule.mem_top
  have hsq : f (splitHom K S) G = f (leftCopy K S) G * f (rightCopy K S) G := Subtype.ext hG
  have h1 : ∀ φ, component ℬ 0 (f φ G) = 1 := fun φ => by
    rw [component_map, h0, map_one]
  have hc : Commute (f (leftCopy K S) G) (f (rightCopy K S) G) := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [component_map, component_map, component_map, component_map]
    simp
  have h := congrArg (component ℬ n) (log_mul (h1 _) (h1 _) hc)
  rw [← hsq] at h
  simp only [f, ← map_log, map_add, component_map] at h
  exact h

/-- Splitting doubles the diagrams with coloured legs that correspond to a primitive element: the
sum of the products of the two parts is twice the element. -/
theorem splitDouble_symmEquiv_symm [Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s =
      SiteKind.interval ∨ (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk)]
    {y : StrandSpace ℂ (Fin m)} (hy : splitTensor ℂ (Fin m) y = y ⊗ₜ 1 + 1 ⊗ₜ y) :
    ColouredPrimitive.splitDouble ℂ (fun _ : Fin m => SiteKind.asterisk) ((symmEquiv m).symm y) =
      (2 : ℂ) • (symmEquiv m).symm y := by
  have hno : ∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s ≠ SiteKind.circledAsterisk :=
    fun _ e => by cases e
  have hno' : ∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s ≠ SiteKind.circledAsterisk :=
    fun _ e => by cases e
  let χ := (symmEquiv m).toLinearMap
  let χ' := (symmEquiv m).symm.toLinearMap
  let μ := LinearMap.mul ℂ (TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk))
  have hβ : (μ.compl₁₂ χ' χ').compl₁₂ χ χ = μ := LinearMap.ext₂ fun a b =>
    congrArg₂ (fun a b => μ a b) ((symmEquiv m).symm_apply_apply a)
      ((symmEquiv m).symm_apply_apply b)
  have hs : splitMap hno' (μ.compl₁₂ χ' χ') (χ (χ' y)) = splitMap hno μ (χ' y) := by
    have h := splitMap_symmetrizationAlong (k := ℂ) (List.finRange m) (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) hno hno'
      (μ.compl₁₂ χ' χ') (χ' y)
    rw [← symmetrization_eq_symmetrizationAlong] at h
    exact h.trans (congrArg (fun γ => splitMap hno γ (χ' y)) hβ)
  have hχ : χ (χ' y) = y := (symmEquiv m).apply_symm_apply y
  have hlift : splitMap hno' (μ.compl₁₂ χ' χ') y =
      TensorProduct.lift (μ.compl₁₂ χ' χ') (splitTensor ℂ (Fin m) y) :=
    (map_splitMap hno' (TensorProduct.mk ℂ _ _) (TensorProduct.lift (μ.compl₁₂ χ' χ')) y).symm
  have hχ1 : χ' 1 = 1 := symmEquiv_symm_one
  have h1 : μ (χ' y) (χ' 1) = χ' y := (congrArg (μ (χ' y)) hχ1).trans (mul_one (χ' y))
  have h2 : μ (χ' 1) (χ' y) = χ' y :=
    (congrArg (fun a => μ a (χ' y)) hχ1).trans (one_mul (χ' y))
  refine hs.symm.trans ?_
  rw [hχ, hlift, hy, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, two_smul]
  exact congrArg₂ (· + ·) h1 h2

/-- **The logarithm of a group-like series comes from connected diagrams**: every term is the
image of a combination of connected diagrams with coloured legs. -/
theorem exists_connected_symmEquiv_eq
    {G : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.interval))}
    (hG : G ∈ groupLikeSeries ℂ (Fin m)) (h0 : component _ 0 G = 1) (n : ℕ) :
    ∃ b ∈ Submodule.span ℂ {x | ∃ D : TangleDiagram (Fin m), D.graph.Connected ∧ D.degree = n ∧
      x = of ℂ (fun _ : Fin m => SiteKind.asterisk) D}, symmEquiv m b = component _ n (log G) := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
    (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  exact ⟨(symmEquiv m).symm (component _ n (log G)),
    ColouredPrimitive.mem_connectedSpan_of_splitDouble (fun _ => rfl)
      (symmEquiv_symm_mem_degreePart n _ (component_mem n _))
      (splitDouble_symmEquiv_symm (splitTensor_component_log hG h0 n)),
    LinearEquiv.apply_symm_apply _ _⟩

end FurtherTheory.StringLinkIntegral

end
