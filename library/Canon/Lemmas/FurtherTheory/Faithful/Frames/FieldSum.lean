/-
Operators of first order given by vector fields, and their joint kernels in smooth families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.FirstOrder
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Divergence

/-!
# Systems of operators of first order given by vector fields

Smooth vector fields `W a` and functions `c a`, `b` on a manifold give the operator
`s ↦ ∑ a, c a * ds(W a) + b * s` on the smooth functions.

## Main definition

* `FurtherTheory.Faithful.fieldSum`

## Main results

* `FurtherTheory.Faithful.isPrincipalSymbol_fieldSum`: the principal symbol.
* `FurtherTheory.Faithful.isSmoothOperatorFamily_fieldSum`: smooth families.
-/

open Bundle Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} [Fintype κ]
  {W : κ → Π x : M, TangentSpace (𝓡 n) x}
  (hW : ∀ a, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W a x⟩ : TangentBundle (𝓡 n) M))

/-- The operator `s ↦ ∑ a, c a * ds(W a) + b * s` on the smooth functions. -/
def fieldSum (c : κ → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
    (b : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) :=
  ∑ a, mulOperator (c a) ∘ₗ fieldOperator 𝕜 (hW a) + mulOperator b

variable (c : κ → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
  (b : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))

theorem fieldSum_apply (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (x : M) :
    (fieldSum hW c b s).1 x =
      ∑ a, ((c a).1 x * (fieldOperator 𝕜 (hW a) s).1 x : 𝕜) + b.1 x * s.1 x := by
  show ((∑ a, mulOperator (c a) ∘ₗ fieldOperator 𝕜 (hW a)) s).1 x + b.1 x * s.1 x = _
  rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

theorem isDifferentialOperator_fieldSum : IsDifferentialOperator 1 (fieldSum hW c b) := by
  have h0 : ∀ c : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      IsDifferentialOperator 0 (mulOperator c) := fun c =>
    isDifferentialOperator_of_pointwise (fun x => LinearMap.mulLeft 𝕜 (c.1 x : 𝕜)) fun _ _ => rfl
  exact (IsDifferentialOperator.sum _ fun a _ =>
    (zero_add 1 ▸ (h0 (c a)).comp (isDifferentialOperator_fieldOperator 𝕜 (hW a)))).add
      ((h0 b).mono zero_le_one)

/-- The principal symbol of an operator of first order given by vector fields. -/
theorem isPrincipalSymbol_fieldSum : IsPrincipalSymbol 1 (fieldSum hW c b) fun x ξ =>
    (∑ a, (c a).1 x * (ξ (W a x) : 𝕜)) • LinearMap.id := by
  intro x f hf s
  have h : ∀ a, (fieldOperator 𝕜 (hW a) (contMDiffSections.smulFun (f ^ 1) s)).1 x =
      ((mvfderiv (𝓡 n) f x (W a x) : 𝕜) * s.1 x : 𝕜) := fun a => by
    rw [pow_one, fieldOperator_smulFun, hf, RCLike.ofReal_zero, zero_smul, zero_add]
    rfl
  have h0 : ((contMDiffSections.smulFun (f ^ 1) s).1 x : 𝕜) = 0 := by
    rw [pow_one, contMDiffSections.smulFun_apply, hf, RCLike.ofReal_zero, zero_smul]
  rw [fieldSum_apply, h0]
  simp only [h]
  show _ = ((1 : ℕ) : 𝕜) • ((∑ a, (c a).1 x * (mvfderiv (𝓡 n) f x (W a x) : 𝕜)) * s.1 x : 𝕜)
  rw [Nat.cast_one, one_smul, Finset.sum_mul, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O : Set Y}

/-- Smooth families of coefficients give smooth families of operators. -/
theorem isSmoothOperatorFamily_fieldSum
    {c : κ → Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    {b : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hc : ∀ a, IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (c a y).1)
    (hb : IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (b y).1) :
    IsSmoothOperatorFamily 1 O fun y => fieldSum hW (fun a => c a y) (b y) := by
  have hs : ∀ s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜),
      IsSmoothFamily (M := M) (W := 𝕜) n O fun _ : Y => s.1 := fun s =>
    ((mem_contMDiffSections_trivial_iff.1 s.2).comp contMDiff_snd).contMDiffOn
  exact ⟨fun y _ => isDifferentialOperator_fieldSum hW _ _, fun s =>
    ((contMDiffOn_finsetSum (t := Finset.univ) fun a _ =>
      (hc a).mul (hs (fieldOperator 𝕜 (hW a) s))).add (hb.mul (hs s))).congr fun q _ =>
        fieldSum_apply hW _ _ s q.2⟩

end FurtherTheory.Faithful

end
