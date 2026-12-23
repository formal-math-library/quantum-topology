/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.CrossedProduct.Corner
import Canon.Lemmas.FurtherNotions.CrossedProduct.FiniteVectors
import Canon.Lemmas.FurtherNotions.CrossedProduct.Summands

/-!
# The corners are dense in the convolution algebra

Let a compact group `G` act on a Banach algebra `A`.  A continuous function `f` from `G` to `A` is
the kernel `(t, r) ↦ α_t⁻¹(f(t r⁻¹))` at `t = 1`.  By the theorem of Peter and Weyl for `G × G` a
kernel is near a finite sum of products of functions of one variable with coefficients in `A`, and
the average of such a sum over `G` is the kernel of a fixed matrix.

## Main results

* `FurtherNotions.CrossedProduct.exists_rep_of_finite`: a function whose translates span a space of
  finite dimension is a combination of the entries of a representation.
* `FurtherNotions.CrossedProduct.exists_corner_near`: the functions of the fixed matrices are dense.
-/

open MeasureTheory KTheory KTheory.AlgAction Matrix
open scoped ComplexConjugate

noncomputable section

namespace FurtherNotions.CrossedProduct

section Translations

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

variable (Γ A) in
/-- The translations `F ↦ F(· γ)` of the continuous functions from a compact group to a normed
space. -/
def translations : Γ →* (C(Γ, A) →L[ℂ] C(Γ, A)) where
  toFun γ :=
    { toFun := fun F => F.comp ⟨fun t => t * γ, continuous_mul_const γ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := ContinuousMap.continuous_precomp _ }
  map_one' := by
    ext F t
    simp
  map_mul' γ δ := by
    ext F t
    simp [mul_assoc]

/-- The values of a translate. -/
@[simp]
theorem translations_apply (γ t : Γ) (F : C(Γ, A)) : translations Γ A γ F t = F (t * γ) := rfl

/-- The translates of a function depend continuously on the group element. -/
theorem continuous_translations (F : C(Γ, A)) : Continuous fun γ => translations Γ A γ F :=
  (ContinuousMap.curry ⟨fun q : Γ × Γ => F (q.2 * q.1), by fun_prop⟩).continuous

/-- **A function whose translates span a space of finite dimension** is a combination of the entries
of a continuous representation. -/
theorem exists_rep_of_finite {F : C(Γ, A)}
    (hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun γ => translations Γ A γ F))) :
    ∃ (n : ℕ) (θ : Γ →* Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → A), Continuous θ ∧
      ∀ γ, F γ = ∑ i, ∑ j, θ γ i j • a i j := by
  set W := Submodule.span ℂ (Set.range fun γ => translations Γ A γ F) with hW
  have hinv : ∀ γ, ∀ v ∈ W, translations Γ A γ v ∈ W := fun γ v hv => by
    have h : W ≤ W.comap (translations Γ A γ : C(Γ, A) →ₗ[ℂ] C(Γ, A)) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ?_⟩
      simp [map_mul]
    exact h hv
  let b := Module.finBasis ℂ W
  let ρ : Γ →* (W →ₗ[ℂ] W) :=
    { toFun := fun γ => (translations Γ A γ : C(Γ, A) →ₗ[ℂ] C(Γ, A)).restrict (hinv γ)
      map_one' := by
        ext v t
        simp
      map_mul' := fun γ δ => by
        ext v t
        simp [mul_assoc] }
  let θ : Γ →* Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b : (W →ₗ[ℂ] W) →* _).comp ρ
  have hθ : Continuous θ := continuous_matrix fun i j => by
    have h : Continuous fun γ => ρ γ (b j) :=
      Continuous.subtype_mk (continuous_translations (b j : C(Γ, A))) _
    exact ((b.coord i).continuous_of_finiteDimensional.comp h).congr fun γ => by
      simp [θ, LinearMap.toMatrixAlgEquiv_apply]
  have hmem : F ∈ W := Submodule.subset_span ⟨1, by simp⟩
  refine ⟨_, θ, fun i j => b.repr ⟨F, hmem⟩ j • (b i : C(Γ, A)) 1, hθ, fun γ => ?_⟩
  have hb : ∀ j, ρ γ (b j) = ∑ i, θ γ i j • b i := fun j => by
    conv_lhs => rw [← b.sum_repr (ρ γ (b j))]
    exact Finset.sum_congr rfl fun i _ => by simp [θ, LinearMap.toMatrixAlgEquiv_apply]
  have hFb : ρ γ ⟨F, hmem⟩ = ∑ j, b.repr ⟨F, hmem⟩ j • ∑ i, θ γ i j • b i := by
    conv_lhs => rw [← b.sum_repr ⟨F, hmem⟩, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hb]
  have h := congrArg (fun v : W => (v : C(Γ, A)) 1) hFb
  have h₁ : ((ρ γ ⟨F, hmem⟩ : W) : C(Γ, A)) 1 = F γ := by
    rw [show ((ρ γ ⟨F, hmem⟩ : W) : C(Γ, A)) = translations Γ A γ F from rfl, translations_apply,
      one_mul]
  rw [← h₁, Finset.sum_comm]
  refine h.trans ?_
  simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end Translations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

section Kernels

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]

/-- Near every continuous function of two variables in the group is the kernel
`(t, r) ↦ ∑ e_i(t) conj(e_j(r)) M_ij` of a matrix over the algebra for an invariant space. -/
theorem exists_kernel_near (K : C(G × G, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : InvariantSpace G) (M : Matrix (Fin V.dim) (Fin V.dim) A),
      ∀ t r, ‖sandwich (V.values t) M (V.values r)ᴴ () () - K (t, r)‖ < ε := by
  obtain ⟨F, hF, hFK⟩ := Metric.dense_iff.1
    (dense_finiteVectors (translations (G × G) A) continuous_translations) K ε hε
  obtain ⟨n, θ, a, hθ, hFa⟩ := exists_rep_of_finite hFK
  have hcont₁ : Continuous (θ.comp (MonoidHom.inl G G)) :=
    hθ.comp (continuous_id.prodMk continuous_const)
  let c : Matrix (Fin n) (Fin n) ℂ →* Matrix (Fin n) (Fin n) ℂ :=
    (RingHom.mapMatrix (starRingEnd ℂ) : Matrix (Fin n) (Fin n) ℂ →+* _)
  have hcont₂ : Continuous (c.comp (θ.comp (MonoidHom.inr G G))) :=
    continuous_matrix fun i j => Complex.continuous_conj.comp
      ((hθ.comp (continuous_const.prodMk continuous_id)).matrix_elem i j)
  obtain ⟨V₁, hV₁⟩ := InvariantSpace.exists_carries hcont₁
  obtain ⟨V₂, hV₂⟩ := InvariantSpace.exists_carries hcont₂
  obtain ⟨V, h₁, h₂⟩ := V₁.directed V₂
  have hx : ∀ i k, ∃ x : Fin V.dim → ℂ, ∀ t, θ (t, 1) i k = ∑ p, x p * V.basis p t := fun i k => by
    obtain ⟨φ, hφ, h⟩ := hV₁.mono h₁ i k
    exact ⟨_, fun t => (h t).symm.trans (V.apply_eq_sum hφ t)⟩
  have hy : ∀ k j, ∃ y : Fin V.dim → ℂ, ∀ r, θ (1, r) k j = ∑ q, conj (y q * V.basis q r) :=
    fun k j => by
      obtain ⟨φ, hφ, h⟩ := hV₂.mono h₂ k j
      refine ⟨fun q => ∫ s, conj (V.basis q s) * φ s ∂probHaar G, fun r => ?_⟩
      rw [← map_sum, ← V.apply_eq_sum hφ r, h r]
      simp [c]
  choose x hx using hx
  choose y hy using hy
  refine ⟨V, Matrix.of fun p q => ∑ i, ∑ j, ∑ k, (x i k p * conj (y k j q)) • a i j, fun t r => ?_⟩
  have hsum : sandwich (V.values t) (Matrix.of fun p q => ∑ i, ∑ j, ∑ k,
      (x i k p * conj (y k j q)) • a i j) (V.values r)ᴴ () () = F (t, r) := by
    have hmul : ∀ i j, θ (t, r) i j = ∑ k, θ (t, 1) i k * θ (1, r) k j := fun i j => by
      rw [← Matrix.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    have hcomm : ∀ g : Fin V.dim → Fin V.dim → Fin n → Fin n → Fin n → A,
        ∑ p, ∑ q, ∑ i, ∑ j, ∑ k, g p q i j k = ∑ i, ∑ j, ∑ k, ∑ p, ∑ q, g p q i j k := fun g =>
      ((Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm).trans
        (Finset.sum_congr rfl fun i _ =>
          ((Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm).trans
            (Finset.sum_congr rfl fun j _ =>
              (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm))
    rw [hFa, sandwich_apply]
    simp only [hmul, hx, hy, InvariantSpace.values, of_apply, conjTranspose_apply, Finset.smul_sum,
      Finset.sum_smul, smul_smul, Finset.sum_mul_sum, hcomm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, Complex.star_def]
    congr 1
    ring
  rw [hsum, ← ContinuousMap.sub_apply]
  exact ((F - K).norm_coe_le_norm _).trans_lt (by rwa [← dist_eq_norm])

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {α : AlgAction G A}

omit [CompleteSpace A] in
/-- The function of the average of a matrix is the average of its kernel. -/
theorem corner_average {V : InvariantSpace G} (M : Matrix (Fin V.dim) (Fin V.dim) A) (s : G) :
    corner V (α.average V.rep V.rep M) s =
      ∫ g, α.toFun g (sandwich (V.values g) M (V.values (s⁻¹ * g))ᴴ () ()) ∂probHaar G := by
  have hint : ∀ i j, Integrable (fun g => (V.values 1 () i * (V.values s⁻¹)ᴴ j ()) •
      α.twist V.rep V.rep g M i j) (probHaar G) := fun i j =>
    (integrable_twist V.continuous_rep V.continuous_rep M i j).smul _
  rw [corner_apply, sandwich_apply]
  simp only [AlgAction.average, of_apply, ← integral_smul]
  rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine integral_congr_ae (.of_forall fun g => ?_)
  have h : sandwich (V.values 1) (α.twist V.rep V.rep g M) (V.values s⁻¹)ᴴ =
      (sandwich (V.values g) M (V.values (s⁻¹ * g))ᴴ).map (α.toFun g) :=
    (sandwich_sandwich (V.values 1) (V.rep g) (M.map (α.toFun g)) (V.rep g⁻¹)
      (V.values s⁻¹)ᴴ).trans (by
        rw [map_sandwich, ← V.values_mul, one_mul, V.rep_inv, ← conjTranspose_mul, ← V.values_mul])
  exact congrFun (congrFun h ()) ()

/-- **The functions of the fixed matrices are dense** in the continuous functions from the group to
the algebra. -/
theorem exists_corner_near (hα : ∀ g a, ‖α.toFun g a‖ ≤ ‖a‖) (f : C(G, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : InvariantSpace G), ∃ T ∈ fixedMatrices α V.rep, ‖corner V T - f‖ ≤ ε := by
  let K : C(G × G, A) := ⟨fun x => α.toFun x.1⁻¹ (f (x.1 * x.2⁻¹)),
    continuous_toFun_comp α (by fun_prop) (by fun_prop)⟩
  obtain ⟨V, M, hM⟩ := exists_kernel_near K hε
  refine ⟨V, α.average V.rep V.rep M, fun g => twist_average V.continuous_rep V.continuous_rep g M,
    (ContinuousMap.norm_le _ hε.le).2 fun s => ?_⟩
  have hK : f s = ∫ g, α.toFun g (K (g, s⁻¹ * g)) ∂probHaar G := by
    have h : ∀ g, α.toFun g (K (g, s⁻¹ * g)) = f s := fun g => by
      show α.toFun g (α.toFun g⁻¹ (f (g * (s⁻¹ * g)⁻¹))) = f s
      rw [← α.map_mul, mul_inv_cancel, α.map_one, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
    simp [h]
  have h₁ : Integrable (fun g => α.toFun g (sandwich (V.values g) M (V.values (s⁻¹ * g))ᴴ () ()))
      (probHaar G) := integrable_of_continuous (continuous_toFun_comp α continuous_id (by
        simp only [sandwich_apply, InvariantSpace.values, conjTranspose_apply, of_apply]
        fun_prop))
  have h₂ : Integrable (fun g => α.toFun g (K (g, s⁻¹ * g))) (probHaar G) :=
    integrable_of_continuous (continuous_toFun_comp α continuous_id (by fun_prop))
  rw [ContinuousMap.sub_apply, corner_average, hK, ← integral_sub h₁ h₂]
  refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun g => ?_)).trans (by simp)
  rw [← map_sub]
  exact (hα g _).trans (hM g (s⁻¹ * g)).le

end Kernels

end FurtherNotions.CrossedProduct
