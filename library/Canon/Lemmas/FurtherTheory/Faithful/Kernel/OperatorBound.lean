/-
Integrals of a second order operator applied to a non-negative function.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Divergence
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative

/-!
# A bound for second order operators

On a closed manifold let `D` be a second order operator without zero order term whose coefficients
depend smoothly on a parameter.  Two integrations by parts bound the integral of `D ρ` against a
smooth function by the integral of `ρ`, for every non-negative `ρ` and uniformly in the parameter.

## Main results

* `FurtherTheory.Faithful.exists_integral_fieldOperators_le`: the bound.
-/

open Bundle MeasureTheory Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : X => TangentSpace (𝓡 n) x))

/-- Integration by parts along a field, for a product. -/
theorem exists_integral_mul_fieldDeriv {W : Π x : X, TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) X)) :
    ∃ δ : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ δ ∧ ∀ f h : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h →
      ∫ x, f x * fieldDeriv W h x ∂Riemannian.volumeMeasure g =
        ∫ x, (δ x * f x - fieldDeriv W f x) * h x ∂Riemannian.volumeMeasure g := by
  obtain ⟨δ, hδ, e⟩ := exists_divergence g hW
  refine ⟨δ, hδ, fun f h hf hh => ?_⟩
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  have hint : ∀ {k : X → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k →
      Integrable k (Riemannian.volumeMeasure g) := fun hk =>
    hk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 : Integrable (fun x => f x * fieldDeriv W h x) (Riemannian.volumeMeasure g) :=
    hint (hf.mul (contMDiff_mfderiv_apply hh hW))
  have i2 : Integrable (fun x => fieldDeriv W f x * h x) (Riemannian.volumeMeasure g) :=
    hint ((contMDiff_mfderiv_apply hf hW).mul hh)
  have i3 : Integrable (fun x => δ x * (f x * h x)) (Riemannian.volumeMeasure g) :=
    hint (hδ.mul (hf.mul hh))
  have h1 := e _ (hf.mul hh)
  have h2 : ∀ x, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y * h y) x (W x) : ℝ) =
      f x * fieldDeriv W h x + fieldDeriv W f x * h x := fun x =>
    fieldDeriv_mul W (hf.mdifferentiableAt (by simp)) (hh.mdifferentiableAt (by simp))
  have h3 : ∫ x, (f x * fieldDeriv W h x + fieldDeriv W f x * h x) ∂Riemannian.volumeMeasure g =
      ∫ x, δ x * (f x * h x) ∂Riemannian.volumeMeasure g :=
    (integral_congr_ae (.of_forall fun x => (h2 x).symm)).trans h1
  rw [integral_add i1 i2] at h3
  rw [eq_sub_of_add_eq h3, ← integral_sub i3 i2]
  exact integral_congr_ae (.of_forall fun x => by ring)

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The second order operator `∑ W_i (A_ij W_j) + ∑ B_i W_i`, with coefficients depending on a
parameter. -/
def fieldOperators {ι : Type*} [Fintype ι] (W : ι → Π x : X, TangentSpace (𝓡 n) x)
    (A : ι → ι → ℝ × X → ℝ) (B : ι → ℝ × X → ℝ) (t : ℝ) (ρ : X → ℝ) (x : X) : ℝ :=
  ∑ i, fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) ρ y) x +
    ∑ i, B i (t, x) * fieldDeriv (W i) ρ x

/-- **Two integrations by parts**: against a smooth family of functions the integral of a second
order operator without zero order term, applied to a non-negative function, is bounded by a
multiple of the integral of that function, uniformly for parameters in a compact set. -/
theorem exists_integral_fieldOperators_le {ι : Type*} [Fintype ι]
    {W : ι → Π x : X, TangentSpace (𝓡 n) x}
    (hW : ∀ i, ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W i x⟩ : TangentBundle (𝓡 n) X))
    {A : ι → ι → ℝ × X → ℝ} (hA : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (A i j))
    {B : ι → ℝ × X → ℝ} (hB : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (B i))
    {φ : ℝ × X → ℝ} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ φ) {K : Set ℝ}
    (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ K, ∀ ρ : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ → (∀ x, 0 ≤ ρ x) →
      |∫ x, φ (t, x) * fieldOperators W A B t ρ x ∂Riemannian.volumeMeasure g| ≤
        C * ∫ x, ρ x ∂Riemannian.volumeMeasure g := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  choose δ hδ e using fun i => exists_integral_mul_fieldDeriv g (hW i)
  let T : ι → (ℝ × X → ℝ) → ℝ × X → ℝ := fun i ψ q =>
    δ i q.2 * ψ q - fieldDeriv (W i) (fun x => ψ (q.1, x)) q.2
  have hT : ∀ i {ψ : ℝ × X → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ψ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (T i ψ) := fun i ψ hψ =>
    (((hδ i).comp contMDiff_snd).mul hψ).sub (contMDiff_fieldDeriv_family hψ (hW i))
  have hslice : ∀ {ψ : ℝ × X → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ψ → ∀ t,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ψ (t, x) := fun hψ t =>
    hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hint : ∀ {k : X → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k →
      Integrable k (Riemannian.volumeMeasure g) := fun hk =>
    hk.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Ψ : ℝ × X → ℝ := fun q =>
    ∑ i, ∑ j, T j (fun r => T i φ r * A i j r) q + ∑ i, T i (fun r => φ r * B i r) q
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ Ψ :=
    (ContMDiff.sum fun i _ => ContMDiff.sum fun j _ => hT j ((hT i hφ).mul (hA i j))).add
      (ContMDiff.sum fun i _ => hT i (hφ.mul (hB i)))
  obtain ⟨C, hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
    hΨ.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht ρ hρ hρ0 => ?_⟩
  have hWρ : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fieldDeriv (W j) ρ) := fun j =>
    contMDiff_mfderiv_apply hρ (hW j)
  have key : ∫ x, φ (t, x) * fieldOperators W A B t ρ x ∂Riemannian.volumeMeasure g =
      ∫ x, Ψ (t, x) * ρ x ∂Riemannian.volumeMeasure g := by
    have hh : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞
        fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) ρ y := fun i =>
      ContMDiff.sum fun j _ => (hslice (hA i j) t).mul (hWρ j)
    have eT : ∀ i {ψ : ℝ × X → ℝ} {h : X → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ψ →
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h →
        ∫ x, ψ (t, x) * fieldDeriv (W i) h x ∂Riemannian.volumeMeasure g =
          ∫ x, T i ψ (t, x) * h x ∂Riemannian.volumeMeasure g := fun i _ _ hψ hk =>
      e i _ _ (hslice hψ t) hk
    have e1 : ∀ i, ∫ x, φ (t, x) *
        fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) ρ y) x
          ∂Riemannian.volumeMeasure g =
        ∑ j, ∫ x, T j (fun r => T i φ r * A i j r) (t, x) * ρ x ∂Riemannian.volumeMeasure g :=
      fun i => by
        have h1 : ∀ j, ∫ x, T i φ (t, x) * A i j (t, x) * fieldDeriv (W j) ρ x
            ∂Riemannian.volumeMeasure g =
            ∫ x, T j (fun r => T i φ r * A i j r) (t, x) * ρ x ∂Riemannian.volumeMeasure g :=
          fun j => eT j ((hT i hφ).mul (hA i j)) hρ
        have h2 : ∀ j, Integrable (fun x => T i φ (t, x) * A i j (t, x) * fieldDeriv (W j) ρ x)
            (Riemannian.volumeMeasure g) := fun j =>
          hint ((hslice ((hT i hφ).mul (hA i j)) t).mul (hWρ j))
        rw [eT i hφ (hh i), ← Finset.sum_congr rfl fun j _ => h1 j,
          ← integral_finsetSum _ fun j _ => h2 j]
        exact integral_congr_ae (.of_forall fun x => by simp only [Finset.mul_sum, mul_assoc])
    have e2 : ∀ i, ∫ x, φ (t, x) * (B i (t, x) * fieldDeriv (W i) ρ x)
          ∂Riemannian.volumeMeasure g =
        ∫ x, T i (fun r => φ r * B i r) (t, x) * ρ x ∂Riemannian.volumeMeasure g := fun i =>
      (integral_congr_ae (.of_forall fun x => (mul_assoc _ _ _).symm)).trans
        (eT i (hφ.mul (hB i)) hρ)
    have i1 : ∀ i, Integrable (fun x => φ (t, x) *
        fieldDeriv (W i) (fun y => ∑ j, A i j (t, y) * fieldDeriv (W j) ρ y) x)
          (Riemannian.volumeMeasure g) := fun i =>
      hint ((hslice hφ t).mul (contMDiff_mfderiv_apply (hh i) (hW i)))
    have i2 : ∀ i, Integrable (fun x => φ (t, x) * (B i (t, x) * fieldDeriv (W i) ρ x))
        (Riemannian.volumeMeasure g) := fun i =>
      hint ((hslice hφ t).mul ((hslice (hB i) t).mul (hWρ i)))
    have i3 : ∀ i j, Integrable (fun x => T j (fun r => T i φ r * A i j r) (t, x) * ρ x)
        (Riemannian.volumeMeasure g) := fun i j =>
      hint ((hslice (hT j ((hT i hφ).mul (hA i j))) t).mul hρ)
    have i4 : ∀ i, Integrable (fun x => T i (fun r => φ r * B i r) (t, x) * ρ x)
        (Riemannian.volumeMeasure g) := fun i =>
      hint ((hslice (hT i (hφ.mul (hB i))) t).mul hρ)
    simp only [fieldOperators, mul_add, Finset.mul_sum, Ψ, add_mul, Finset.sum_mul]
    rw [integral_add (integrable_finsetSum _ fun i _ => i1 i)
      (integrable_finsetSum _ fun i _ => i2 i), integral_finsetSum _ fun i _ => i1 i,
      integral_finsetSum _ fun i _ => i2 i, integral_add (integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => i3 i j) (integrable_finsetSum _ fun i _ => i4 i),
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i3 i j,
      integral_finsetSum _ fun i _ => i4 i]
    congr 1
    · exact Finset.sum_congr rfl fun i _ =>
        (e1 i).trans (integral_finsetSum _ fun j _ => i3 i j).symm
    · exact Finset.sum_congr rfl fun i _ => e2 i
  rw [key, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (hint ((hslice hΨ t).mul hρ)).abs ((hint hρ).const_mul _) fun x => ?_)
  simp only [abs_mul, abs_of_nonneg (hρ0 x)]
  exact mul_le_mul_of_nonneg_right ((hC (t, x) ⟨ht, mem_univ x⟩).trans (le_max_left _ _)) (hρ0 x)

end FurtherTheory.Faithful

end
