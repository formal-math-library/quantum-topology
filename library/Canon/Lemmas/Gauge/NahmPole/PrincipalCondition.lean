/-
The Nahm pole boundary condition for a principal embedding of su(2).
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.GaugeChange

/-!
# The Nahm pole condition for a principal embedding

For a homomorphism `ϱ : su(2) → 𝔤` the Nahm pole condition `KapustinWitten.IsNahmPole` has three
parts: the bounds `A = O(y^{ε-1})` and `Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`, the bound `ε > 1/2` if spin
`1/2` occurs in the Lie algebra, and a limit for the parts in the centraliser of `ϱ`.  If `ϱ` is
principal, no spin `1/2` occurs and the centraliser is zero, so the first part is all.

## Main results

* `KapustinWitten.isNahmPole_iff_of_isPrincipalTriple`: for a principal embedding the condition is
  `A = O(y^{ε-1})` and `Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})` near each boundary point.
-/

open Set Filter Matrix
open scoped ComplexOrder Manifold ContDiff Bundle Topology Matrix.Norms.Frobenius

noncomputable section

namespace KapustinWitten

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- A functional on the Lie algebra that vanishes on the commutators with a principal triple is
zero. -/
theorem eq_zero_of_forall_commutator (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) {ℓ : Matrix n n ℂ →ₗ[ℝ] ℝ}
    (hℓ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0)
    {Y : Matrix n n ℂ} (hY : Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) : ℓ Y = 0 := by
  set V := Submodule.span ℝ (Gauge.lieAlgebra G) with hV
  have hbr : ∀ a, ∀ X ∈ V, t a * X - X * t a ∈ V := fun a X hX =>
    (Gauge.mem_span_lieAlgebra_iff hG.isClosed).2 (Gauge.commutator_mem_lieAlgebra hG.isClosed
      (ht.1 a) ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX))
  let β : Fin 3 → V →ₗ[ℝ] V := fun a =>
    ((LinearMap.mulLeft ℝ (t a) - LinearMap.mulRight ℝ (t a)).restrict (hbr a))
  have hβ : ∀ a (X : V), (β a X : Matrix n n ℂ) = t a * X - X * t a := fun _ _ => rfl
  let C : V →ₗ[ℝ] V := ∑ a, β a ∘ₗ β a
  have hC : ∀ X : V, C X = ∑ a, β a (β a X) := fun X => by simp [C]
  have hinj : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h1 := Gauge.two_mul_re_trace_le_casimir hG ht X.2
    have h2 : ∑ a, ((X : Matrix n n ℂ)ᴴ * (t a * (t a * X - X * t a) -
        (t a * X - X * t a) * t a)).trace.re = 0 := by
      have h3 : ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) =
          (0 : Matrix n n ℂ) := by
        have := congrArg Subtype.val ((hC X).symm.trans hX)
        simpa [hβ] using this
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, h3, mul_zero, trace_zero,
        Complex.zero_re]
    obtain ⟨h3, h4⟩ := Complex.nonneg_iff.1
      (posSemidef_conjTranspose_mul_self (X : Matrix n n ℂ)).trace_nonneg
    rw [h2, neg_zero] at h1
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.1
      (Complex.ext (by rw [Complex.zero_re]; linarith) h4.symm))
  obtain ⟨X, hX⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨Y, hY⟩
  have : Y = ∑ a, (β a (β a X) : Matrix n n ℂ) := by
    have := congrArg Subtype.val (hX.symm.trans (hC X))
    simpa using this
  rw [this, map_sum]
  exact Finset.sum_eq_zero fun a _ => hℓ a _ (β a X).2

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- **The Nahm pole condition of a principal embedding.**  For a principal embedding of `su(2)` in
the Lie algebra of a compact simple group the fields `(A, Φ)` satisfy the Nahm pole boundary
condition if and only if there is `ε > 0` such that near each boundary point, in a smooth gauge and
an oriented orthonormal coframe `e` of the boundary, `A = O(y^{ε-1})` and
`Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`. -/
theorem isNahmPole_iff_of_isPrincipalTriple (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P) :
    IsNahmPole g o t F ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ (𝓡∂ 4).boundary W,
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
        (u v : Coord → Matrix n n ℂ) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
        (x ∈ φ.source ∧ IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
        (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
          ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
        ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
          ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
            (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
        ∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
          ‖v z * F.connectionIn φ i z μ * u z +
              v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε - 1) ∧
          ‖v z * F.higgsIn φ i z μ * u z -
              (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 :
                Fin 4 → Matrix n n ℂ) μ‖ ≤ C * z 3 ^ (ε - 1) := by
  refine ⟨fun ⟨_, ε, hε, _, h⟩ => ⟨ε, hε, fun x hx => ?_⟩, fun ⟨ε, hε, h⟩ =>
    ⟨⟨fun a => Submodule.subset_span (ht.1 a), ht.2.1⟩, ε, hε, ?_, fun x hx => ?_⟩⟩
  · obtain ⟨φ, i, u, v, e, C, h1, h2, h3, h4, -⟩ := h x hx
    exact ⟨φ, i, u, v, e, C, h1, h2, h3, h4⟩
  · rintro ⟨X, hX, hne, hsum⟩
    have h1 := Gauge.two_mul_re_trace_le_casimir hG ht hX
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum, mul_smul_comm, trace_smul,
      Complex.smul_re, smul_eq_mul] at h1
    obtain ⟨h2, h3⟩ := Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self X).trace_nonneg
    exact absurd (trace_conjTranspose_mul_self_eq_zero_iff.1
      (Complex.ext (by rw [Complex.zero_re]; linarith) h3.symm)) hne
  · obtain ⟨φ, i, u, v, e, C, h1, h2, h3, h4⟩ := h x hx
    refine ⟨φ, i, u, v, e, C, h1, h2, h3, h4, fun ℓ hℓ z₀ _ _ => ?_⟩
    have hPo : IsOpen (domain φ ∩ {z | 0 < z 3}) := isOpen_domain_inter_pos φ
    have hmem : ∀ z ∈ domain φ ∩ {z | 0 < z 3}, ∀ μ,
        ℓ (v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)) = 0 ∧
          ℓ (v z * F.higgsIn φ i z μ * u z) = 0 := fun z hz μ => by
      obtain ⟨huG, hvG, huv, hvu⟩ := h2.2.2 z hz.1
      obtain ⟨hA, hΦ⟩ := connectionIn_higgsIn_mem F φ i z μ
      have hc : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
          v z * X * u z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX =>
        Gauge.units_conj_mem_span_lieAlgebra ⟨v z, u z, hvu, huv⟩ hvG huG hX
      have hu : DifferentiableAt ℝ u z :=
        ((h2.1.mono inter_subset_left).contDiffAt (hPo.mem_nhds hz)).differentiableAt (by simp)
      exact ⟨eq_zero_of_forall_commutator hG ht (ℓ := ℓ.toLinearMap) hℓ (add_mem (hc _ hA)
          (StatementNotions.mul_fderiv_mem_span_lieAlgebra hG hPo (fun w hw => (h2.2.2 w hw.1).1)
            hz hu hvG hvu _)),
        eq_zero_of_forall_commutator hG ht (ℓ := ℓ.toLinearMap) hℓ (hc _ hΦ)⟩
    exact ⟨fun a => tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz =>
        (hmem z hz _).1.symm),
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz =>
        (hmem z hz _).2.symm)⟩

end KapustinWitten

end
