/-
The class of the coefficients of the linearisation at the boundary.
-/
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Coframe
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir

/-!
# The class of the coefficients is that of the fields

The coefficient of order zero of `y L`, the linearisation at fields `(A, Φ)` times `y`, is made of
`y A`, `y Φ` and terms smooth up to `y = 0`, and the gauge condition gives `y A` and `y Φ` back.  So
`y L` is elliptic uniformly degenerate with coefficients of class `C^k` up to `y = 0` exactly when
`y A` and `y Φ` are of this class there.

## Main results

* `KapustinWitten.isEllipticUniformlyDegenerate_iff_contDiffOn`: this equivalence.
-/

open Set ComparisonTheorems.IteratedEdge
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

/-- In a space of elements without centre a function is of class `C^k` when its commutators with
constants are. -/
theorem exists_contDiffOn_of_commutator {V : Submodule ℝ 𝔸}
    (hV : ∀ X ∈ V, (∀ Y ∈ V, X * Y - Y * X = 0) → X = 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S S' : Set E} {k : ℕ∞ω} {f : E → 𝔸} (hf : ∀ x, f x ∈ V)
    (h : ∀ Y ∈ V, ∃ B : E → 𝔸, ContDiffOn ℝ k B S ∧ ∀ x ∈ S', B x = f x * Y - Y * f x) :
    ∃ B : E → 𝔸, ContDiffOn ℝ k B S ∧ ∀ x ∈ S', B x = f x := by
  let e := Module.finBasis ℝ V
  let ad : V →ₗ[ℝ] Fin (Module.finrank ℝ V) → 𝔸 :=
    { toFun := fun X j => (X : 𝔸) * e j - e j * X
      map_add' := fun X Y => funext fun j => by
        simp only [V.coe_add, add_mul, mul_add, Pi.add_apply]
        abel
      map_smul' := fun r X => funext fun j => by simp [smul_sub] }
  have had : LinearMap.ker ad = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun X hX => Subtype.ext (hV X X.2 fun Y hY => ?_)
    have h1 : (LinearMap.mulLeft ℝ (X : 𝔸) - LinearMap.mulRight ℝ (X : 𝔸)).comp V.subtype = 0 :=
      e.ext fun j => congrFun hX j
    exact LinearMap.congr_fun h1 ⟨Y, hY⟩
  obtain ⟨R, hR⟩ := ad.exists_leftInverse_of_injective had
  choose B hB hBf using fun j => h (e j) (e j).2
  refine ⟨fun x => V.subtype (R fun j => B j x), ?_, fun x hx => ?_⟩
  · exact (LinearMap.toContinuousLinearMap (V.subtype.comp R)).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 hB)
  · have e' : (fun j => B j x) = ad ⟨f x, hf x⟩ := funext fun j => hBf j x hx
    exact congrArg Subtype.val ((congrArg R e').trans (LinearMap.congr_fun hR ⟨f x, hf x⟩))

end Algebra

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {k : ℕ∞ω}

/-- **The fields are as regular as the coefficients.**  Where `y L` is elliptic uniformly degenerate
with coefficients of class `C^k`, in one chart, `y A` and `y Φ` extend to `y = 0` with this
class. -/
theorem hasExtension_of_isEllipticUniformlyDegenerateOn (hk : k ≤ ∞)
    (hV : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      (∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * Y - Y * X = 0) → X = 0)
    (hφ : IsOrientedChart o φ) {L : (Coord → fieldValues G) → Coord → equationValues G}
    (hL : IsEllipticUniformlyDegenerateOn φ L k)
    (hLF : ∀ u : Coord → fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      (L u z : Target 𝔸) = scaledLinearization g F φ i u z) :
    HasExtension F φ i k id (domain φ) := by
  obtain ⟨-, a, b, -, hb, -, heq, -⟩ := hL
  set V := Submodule.span ℝ (Gauge.lieAlgebra G)
  -- the gauge condition of a constant pair
  have hval : ∀ v : fieldValues G, ∀ z ∈ domain φ, 0 < z 3 → -(b z v : Target 𝔸).2.2 =
      z 3 • (∑ ν, divCoeff (gram g φ) (domain φ) z ν • v.1.1 ν +
        ∑ μ, ∑ ν, (gram g φ z)⁻¹ μ ν •
          (F.connectionIn φ i z μ * v.1.1 ν - v.1.1 ν * F.connectionIn φ i z μ) +
        ∑ μ, ∑ ν, (gram g φ z)⁻¹ μ ν •
          (F.higgsIn φ i z μ * v.1.2 ν - v.1.2 ν * F.higgsIn φ i z μ)) := by
    intro v z hz hy
    have h1 := heq (fun _ => v) z hz hy (differentiableAt_const v)
    have h2 := hLF (fun _ => v) z hz hy (differentiableAt_const v)
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, map_zero,
      Finset.sum_const_zero, zero_add] at h1
    rw [h1, scaledLinearization, if_pos hy] at h2
    rw [h2]
    simp [linearization, jetLinearization, divergence]
  let gauge : equationValues G →L[ℝ] 𝔸 := (ContinuousLinearMap.snd ℝ 𝔸 𝔸).comp
    ((ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → 𝔸) (𝔸 × 𝔸)).comp (equationValues G).subtypeL)
  have hgauge : ∀ v : fieldValues G,
      ContDiffOn ℝ k (fun z => -(b z v : Target 𝔸).2.2) (domain φ) := fun v =>
    (gauge.contDiff.comp_contDiffOn (hb.clm_apply contDiffOn_const)).neg
  have hinv : ∀ z ∈ domain φ, ∀ (Z : Fin 4 → 𝔸) (ρ : Fin 4),
      ∑ ν, gram g φ z ν ρ • ∑ μ, (gram g φ z)⁻¹ μ ν • Z μ = Z ρ := by
    intro z hz Z ρ
    have h1 := Matrix.nonsing_inv_mul (gram g φ z) (posDef_gram g hφ hz).det_pos.ne'.isUnit
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm (gram g φ z _ ρ)]
    simp only [← Matrix.mul_apply, h1, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hconn : ∀ ρ, ∃ B : Coord → 𝔸, ContDiffOn ℝ k B (domain φ) ∧
      ∀ z ∈ domain φ ∩ {z | 0 < z 3}, B z = z 3 • F.connectionIn φ i z ρ := fun ρ => by
    refine exists_contDiffOn_of_commutator hV
      (fun z => V.smul_mem _ (connectionIn_higgsIn_mem F φ i z ρ).1) fun Y hY => ?_
    let v : Fin 4 → fieldValues G := fun ν => ⟨(Pi.single ν Y, 0), fun κ => ⟨by
      by_cases h : κ = ν
      · subst h; simpa using hY
      · simp [h], zero_mem _⟩⟩
    refine ⟨fun z => ∑ ν, gram g φ z ν ρ • (-(b z (v ν) : Target 𝔸).2.2 -
      (z 3 * divCoeff (gram g φ) (domain φ) z ν) • Y), ContDiffOn.sum fun ν _ =>
        ((contDiffOn_gram g hφ.1 ν ρ).of_le hk).smul ((hgauge _).sub
          ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.mul
            (contDiffOn_divCoeff g hφ ν)).of_le hk).smul contDiffOn_const)), fun z hz => ?_⟩
    have h1 : ∀ ν, -(b z (v ν) : Target 𝔸).2.2 - (z 3 * divCoeff (gram g φ) (domain φ) z ν) • Y =
        ∑ μ, (gram g φ z)⁻¹ μ ν •
          (z 3 • F.connectionIn φ i z μ * Y - Y * z 3 • F.connectionIn φ i z μ) := fun ν => by
      rw [hval _ z hz.1 hz.2]
      have e1 : ∀ c : Fin 4 → ℝ, ∑ κ, c κ • (Pi.single ν Y : Fin 4 → 𝔸) κ = c ν • Y := fun c => by
        simp [Pi.single_apply]
      have e2 : ∀ X : 𝔸, ∀ c : Fin 4 → ℝ, ∑ κ, c κ • (X * (Pi.single ν Y : Fin 4 → 𝔸) κ -
          (Pi.single ν Y : Fin 4 → 𝔸) κ * X) = c ν • (X * Y - Y * X) := fun X c => by
        rw [Finset.sum_eq_single ν (fun κ _ h => by simp [h]) (by simp)]
        simp
      simp only [v, e1, e2, Pi.zero_apply, mul_zero, zero_mul, sub_zero, smul_zero,
        Finset.sum_const_zero, add_zero, smul_add, smul_smul, add_sub_cancel_left, Finset.smul_sum,
        smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_comm (z 3)]
    exact (Finset.sum_congr rfl fun ν _ => congrArg _ (h1 ν)).trans (hinv z hz.1
      (fun μ => z 3 • F.connectionIn φ i z μ * Y - Y * z 3 • F.connectionIn φ i z μ) ρ)
  have hhiggs : ∀ ρ, ∃ B : Coord → 𝔸, ContDiffOn ℝ k B (domain φ) ∧
      ∀ z ∈ domain φ ∩ {z | 0 < z 3}, B z = z 3 • F.higgsIn φ i z ρ := fun ρ => by
    refine exists_contDiffOn_of_commutator hV
      (fun z => V.smul_mem _ (connectionIn_higgsIn_mem F φ i z ρ).2) fun Y hY => ?_
    let v : Fin 4 → fieldValues G := fun ν => ⟨(0, Pi.single ν Y), fun κ => ⟨zero_mem _, by
      by_cases h : κ = ν
      · subst h; simpa using hY
      · simp [h]⟩⟩
    refine ⟨fun z => ∑ ν, gram g φ z ν ρ • -(b z (v ν) : Target 𝔸).2.2, ContDiffOn.sum fun ν _ =>
        ((contDiffOn_gram g hφ.1 ν ρ).of_le hk).smul (hgauge _), fun z hz => ?_⟩
    have h1 : ∀ ν, -(b z (v ν) : Target 𝔸).2.2 = ∑ μ, (gram g φ z)⁻¹ μ ν •
          (z 3 • F.higgsIn φ i z μ * Y - Y * z 3 • F.higgsIn φ i z μ) := fun ν => by
      rw [hval _ z hz.1 hz.2]
      have e2 : ∀ X : 𝔸, ∀ c : Fin 4 → ℝ, ∑ κ, c κ • (X * (Pi.single ν Y : Fin 4 → 𝔸) κ -
          (Pi.single ν Y : Fin 4 → 𝔸) κ * X) = c ν • (X * Y - Y * X) := fun X c => by
        rw [Finset.sum_eq_single ν (fun κ _ h => by simp [h]) (by simp)]
        simp
      simp only [v, e2, Pi.zero_apply, mul_zero, zero_mul, sub_zero, smul_zero,
        Finset.sum_const_zero, zero_add, smul_smul, Finset.smul_sum,
        smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_comm (z 3)]
    exact (Finset.sum_congr rfl fun ν _ => congrArg _ (h1 ν)).trans (hinv z hz.1
      (fun μ => z 3 • F.higgsIn φ i z μ * Y - Y * z 3 • F.higgsIn φ i z μ) ρ)
  choose A hA hAF using hconn
  choose Φ hΦ hΦF using hhiggs
  exact ⟨fun z ρ => A ρ z, fun z ρ => Φ ρ z, contDiffOn_pi.2 hA, contDiffOn_pi.2 hΦ,
    fun z hz hy => ⟨funext fun ρ => hAF ρ z ⟨hz, hy⟩, funext fun ρ => hΦF ρ z ⟨hz, hy⟩⟩⟩

/-- **The class of the coefficients of `y L` is that of the fields.**  For a compact simple group,
`y L` at the fields `(A, Φ)` is elliptic uniformly degenerate with coefficients of class `C^k` up to
`y = 0` exactly when `y A` and `y Φ` are of this class there, in all oriented charts that lie in a
member of the trivialising cover.  In particular its coefficients are smooth, as the source has
them, exactly when `y A` and `y Φ` are smooth up to the boundary. -/
theorem isEllipticUniformlyDegenerate_iff_contDiffOn {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P} (hk : k ≤ ∞) :
    IsEllipticUniformlyDegenerate P o (scaledLinearization g F) k ↔
      ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, φ.source ⊆ P.baseSet i →
        ∃ A Φ : Coord → Fin 4 → Matrix n n ℂ, ContDiffOn ℝ k A (domain φ) ∧
          ContDiffOn ℝ k Φ (domain φ) ∧ ∀ z ∈ domain φ, 0 < z 3 →
            A z = z 3 • F.connectionIn φ i z ∧ Φ z = z 3 • F.higgsIn φ i z := by
  have hspan := fun X => (Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)).1
  constructor
  · intro h φ hφ i hi
    obtain ⟨L, hL, hLF⟩ := h φ hφ i hi
    exact hasExtension_of_isEllipticUniformlyDegenerateOn hk (fun X hX hc =>
      Gauge.eq_zero_of_commute_lieAlgebra hG (hspan X hX) fun Y hY =>
        sub_eq_zero.1 (hc Y (Submodule.subset_span hY))) hφ hL hLF
  · intro h φ hφ i hi
    exact HasExtension.exists_uniformlyDegenerate hk (fun X hX Y hY => Submodule.subset_span
      (Gauge.commutator_mem_lieAlgebra hG.isClosed (hspan X hX) (hspan Y hY))) hφ hi (h φ hφ i hi)

end KapustinWitten
