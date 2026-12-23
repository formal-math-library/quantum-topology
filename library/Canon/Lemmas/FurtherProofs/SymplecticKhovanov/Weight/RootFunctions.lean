/-
The values of the first row at the roots as functions of the target.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowZeros

/-!
# Root functions

A holomorphic function of the first row is a holomorphic function of the target of the strips with
poles.  So are the values of the first row at the roots of the determinant.  Where the resultant of
the first row has a double zero on the fibre, two of these root functions are zero and have
independent derivatives.

## Main results

* `SymplecticKhovanov.IsFirstRow.isHolomorphicFunction`: functions of the first row.
* `SymplecticKhovanov.IsFirstRow.exists_rootFunctions`: the root functions.
-/

open EmbeddedKahler Filter Function HeegaardFloer Polynomial FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov.IsFirstRow

section Holomorphic

variable {n : ℕ} {M N X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X}
  {r : X → Fin 2 → Fin n → ℂ}

/-- A holomorphic function of the first row is a holomorphic function of the target. -/
theorem isHolomorphicFunction (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {F : (Fin 2 → Fin n → ℂ) → ℂ} (hF : ContDiff ℂ ω F) :
    IsHolomorphicFunction (complexStructurePath (d := 2 * n) X) univ fun x => F (r x) where
  isOpen := isOpen_univ
  contMDiffOn := (((hF.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)).contMDiff.comp
    hr.contMDiff).contMDiffOn
  holomorphic s hs x _ v := by
    have h1 : ∀ u : TangentSpace 𝓘(ℝ, Fin (2 * n) → ℂ) x,
        derivAt (fun x => F (r x)) x u = fderiv ℂ F (r x) (derivAt r x u) := fun u =>
      congrArg (fun L => L u) (((hF.differentiable (by simp) (r x)).hasFDerivAt.restrictScalars
        ℝ).hasMFDerivAt.comp x (hr.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1, h1, hr.derivAt_complexStructurePath h hι hκ hs, map_smul, smul_eq_mul]

end Holomorphic

variable {m : ℕ} {M N X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [TopologicalSpace N]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) N] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] {ι : M → Slice (m + 1)} {κ : N → Slice (m + 1)}
  {j : M → X} {i : N → X} {r : X → Fin 2 → Fin (m + 1) → ℂ}

/-- **Root functions of the target.**  Where the resultant of the first row and its derivative are
zero on the fibre, two of finitely many holomorphic functions of the target are zero, with
independent derivatives. -/
theorem exists_rootFunctions (hr : IsFirstRow ι κ j i r) (h : IsPoleTarget ι κ j i)
    (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι) (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ)
    {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Function.Injective μ) (hY : range ι = fibre (m + 1) μ) :
    ∃ e : Fin (2 * (m + 1)) × Fin 2 → X → ℂ,
      (∀ a, IsHolomorphicFunction (complexStructurePath (d := 2 * (m + 1)) X) univ (e a)) ∧
      ∀ x ∈ range j, coeffResultant (r x) = 0 →
        derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => coeffResultant (r x)) x = 0 →
          ∃ a b, e a x = 0 ∧ e b x = 0 ∧ ∀ c c' : ℂ, ∃ v,
            derivAt (E := Fin (2 * (m + 1)) → ℂ) (e a) x v = c ∧
            derivAt (E := Fin (2 * (m + 1)) → ℂ) (e b) x v = c' := by
  let F (a : Fin (2 * (m + 1)) × Fin 2) (w : Fin 2 → Fin (m + 1) → ℂ) : ℂ :=
    (rowPolynomial w a.2).eval (centred μ a.1)
  have hF : ∀ a, ContDiff ℂ ω (F a) := fun a => by
    have h1 : F a = fun w =>
        (Matrix.scalar (Fin 2) (Polynomial.X ^ (m + 1)) 0 a.2).eval (centred μ a.1) -
          (leval (centred μ a.1) ∘ₗ rowTail a.2) w := funext fun w => eval_sub _ _ _
    rw [h1]
    exact contDiff_const.sub (LinearMap.toContinuousLinearMap _).contDiff
  have he := fun a => hr.isHolomorphicFunction h hι hκ (hF a)
  refine ⟨fun a x => F a (r x), he, ?_⟩
  rintro _ ⟨x, rfl⟩ h0 hd
  have h1 : ∀ a x, F a (r (j x)) = rootValue μ (ι x) a.1 0 a.2 := fun a x => by
    rw [hr.apply_left]
    exact congrArg (Polynomial.eval _) (rowPolynomial_rowCoeff (ι x) a.2)
  have h2 : ∀ a (v : Fin (2 * (m + 1)) → ℂ), derivAt (fun x => F a (r x)) (j x) v =
      valueEntry (centred μ a.1) 0 a.2 (differentialAt (d := 2 * (m + 1)) ι x v) := fun a v =>
    h.derivAt_left hι (((he a).contMDiffOn.contMDiffAt univ_mem).mdifferentiableAt (by simp))
      ((valueEntry (centred μ a.1) 0 a.2).hasFDerivAt.const_add (rootValue μ 0 a.1 0 a.2))
        (fun x => (h1 a x).trans (eval_blockPolynomial_centred μ (ι x) a.1 0 a.2)) v
  have h3 : (fun x => rowResultant (ι x)) = (fun x => coeffResultant (r x)) ∘ j :=
    funext fun x => by rw [comp_apply, hr.apply_left, coeffResultant_rowCoeff]
  obtain ⟨k, l, a, b, hk, hl, hv⟩ := exists_rootValue_eq_zero hι hμ hY (x := x)
    (by rwa [hr.apply_left, coeffResultant_rowCoeff] at h0) (by
      rw [h3]
      exact (h.isChartExtension.mfderiv_comp (((hr.isHolomorphicFunction h hι hκ
        contDiff_coeffResultant).contMDiffOn.contMDiffAt univ_mem).mdifferentiableAt
          (by simp))).trans hd)
  refine ⟨(k, a), (l, b), (h1 _ x).trans hk, (h1 _ x).trans hl, fun c c' => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hv c c'
  exact ⟨v, (h2 (k, a) v).trans hv, (h2 (l, b) v).trans hv'⟩

end SymplecticKhovanov.IsFirstRow
