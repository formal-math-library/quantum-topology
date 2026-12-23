/-
Functionals on the tangent fields along a projective line.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.StandardLine

/-!
# Functionals on the fields along a line

The holomorphic tangent fields along a projective line in a complex manifold are the values of a
space of sections that span the tangent spaces.  A functional on the sections, of degree two in the
parameter of the line, that depends on the values alone takes a field that vanishes at both ends to
a linear function of the parameter.

## Main results

* `LaszloRigidity.exists_eq_sum`: fields along a map in terms of sections.
* `LaszloRigidity.exists_apply_eq_mul`: the values of the functional.
* `LaszloRigidity.exists_mem_apply_eq_smul`: fields that vanish at both ends in terms of sections.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold Matrix ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {J : M → E → E} {m m' : ℂ → M} {V : Type*} {σ σ' : V → ℂ → E} {τ τ' : ℂ → E} {b₀ : ℂ}
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x)

include hJ

/-- Near a point where the sections `σ` span the tangent space, a holomorphic field `τ` is a
combination of finitely many of them with holomorphic coefficients. -/
theorem exists_eq_sum (hm : IsHolomorphicInto I J m) (hσ : ∀ X, IsHolomorphicAlong I J m (σ X))
    (hspan : ∀ v, ∃ X, σ X b₀ = v) (hτ : IsHolomorphicAlong I J m τ) :
    ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)) (X : Fin N → V) (c : ℂ → Fin N → ℂ),
      IsHolomorphicChart I J z ∧ DifferentiableAt ℂ c b₀ ∧ (τ b₀ = 0 → c b₀ = 0) ∧
      ∀ᶠ b in 𝓝 b₀, m b ∈ z.source ∧
        vectorIn I z (m b) (τ b) = ∑ j, c b j • vectorIn I z (m b) (σ (X j) b) := by
  obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b₀))
  choose v hv using fun j : Fin N => hz.exists_dComplex_eq hb (Pi.single j 1)
  choose X hX using fun j => hspan (v j)
  have hd : ∀ {τ}, IsHolomorphicAlong I J m τ →
      DifferentiableAt ℂ (fun b => vectorIn I z (m b) (τ b)) b₀ := fun hτ =>
    differentiableAt_pi.2 fun i => hτ _ b₀ (hz.eventually hb i)
  let S : ℂ → Matrix (Fin N) (Fin N) ℂ := fun b =>
    Matrix.of fun i j => vectorIn I z (m b) (σ (X j) b) i
  have hS : DifferentiableAt ℂ S b₀ := differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
    differentiableAt_pi.1 (hd (hσ (X j))) i
  have hS0 : S b₀ = 1 := by
    ext i j
    change vectorIn I z (m b₀) (σ (X j) b₀) i = _
    rw [hX, vectorIn, hv, Pi.single_apply, Matrix.one_apply]
  have hS1 : IsUnit (S b₀) := hS0 ▸ isUnit_one
  have hSi : DifferentiableAt ℂ (fun b => Ring.inverse (S b)) b₀ := hS.inverse hS1
  refine ⟨N, z, X, fun b => Ring.inverse (S b) *ᵥ vectorIn I z (m b) (τ b), hz,
    differentiableAt_pi.2 fun i => ?_, fun h0 => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_pi.1 (differentiableAt_pi.1 hSi i) j).fun_mul
        (differentiableAt_pi.1 (hd hτ) j)
  · beta_reduce
    rw [h0, show vectorIn I z (m b₀) 0 = 0 from funext fun a => map_zero _, Matrix.mulVec_zero]
  · filter_upwards [hm.1.continuousAt.eventually (z.open_source.eventually_mem hb),
      hS.continuousAt.eventually (Units.isOpen.eventually_mem hS1)] with b hb hu
    refine ⟨hb, ?_⟩
    have h1 : S b *ᵥ (Ring.inverse (S b) *ᵥ vectorIn I z (m b) (τ b)) =
        vectorIn I z (m b) (τ b) := by
      rw [Matrix.mulVec_mulVec, Ring.mul_inverse_cancel _ hu, Matrix.one_mulVec]
    refine h1.symm.trans (funext fun i => ?_)
    simp [Matrix.mulVec, dotProduct, S, mul_comm]

/-- **Functionals on the fields along a line.**  The fields `σ X` along a line span its tangent
spaces, and the functional `κ₀ + b κ₁ + b² κ₂` depends on the value of `σ X` at the parameter `b`
alone.  At a field that vanishes at both ends of the line it is a linear function of `b`, which is
zero if `κ₂` is. -/
theorem exists_apply_eq_mul (hm : IsHolomorphicInto I J m) (hm' : IsHolomorphicInto I J m')
    (hinv : ∀ b ≠ 0, m' b⁻¹ = m b) [AddCommGroup V] [Module ℂ V]
    (hσ : ∀ X, IsLineField I J m m' (σ X) (σ' X))
    (hadd : ∀ X Y b, σ (X + Y) b = σ X b + σ Y b)
    (hsmul : ∀ (c : ℂ) X b, σ (c • X) b = complexMul J (m b) c (σ X b))
    (hspan : ∀ b v, ∃ X, σ X b = v) (hspan' : ∀ v, ∃ X, σ' X 0 = v) {κ₀ κ₁ κ₂ : V →ₗ[ℂ] ℂ}
    (hκ : ∀ b X, σ X b = 0 → κ₀ X + b * κ₁ X + b ^ 2 * κ₂ X = 0)
    (hτ : IsLineField I J m m' τ τ') (h0 : τ 0 = 0) (h0' : τ' 0 = 0) :
    ∃ c : ℂ, (κ₂ = 0 → c = 0) ∧
      ∀ b X, σ X b = τ b → κ₀ X + b * κ₁ X + b ^ 2 * κ₂ X = c * b := by
  choose X₀ hX₀ using fun b => hspan b (τ b)
  set Φ : ℂ → ℂ := fun b => κ₀ (X₀ b) + b * κ₁ (X₀ b) + b ^ 2 * κ₂ (X₀ b)
  have hΦ : ∀ b X, σ X b = τ b → κ₀ X + b * κ₁ X + b ^ 2 * κ₂ X = Φ b := fun b X hX => by
    have h1 := hadd (X - X₀ b) (X₀ b) b
    rw [sub_add_cancel, hX, hX₀, right_eq_add] at h1
    have h2 := hκ b _ h1
    simp only [map_sub] at h2
    linear_combination h2
  have hsum : ∀ {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)} (X : Fin N → V) (c : Fin N → ℂ)
      {b : ℂ}, IsHolomorphicChart I J z → m b ∈ z.source →
      vectorIn I z (m b) (τ b) = ∑ j, c j • vectorIn I z (m b) (σ (X j) b) →
        Φ b = ∑ j, c j * (κ₀ (X j) + b * κ₁ (X j) + b ^ 2 * κ₂ (X j)) := by
    intro N z X c b hz hb h1
    let ℓ : V →ₗ[ℂ] Fin N → ℂ :=
      { toFun := fun X => vectorIn I z (m b) (σ X b)
        map_add' := fun X Y => by rw [hadd, vectorIn_add]
        map_smul' := fun c X => by rw [hsmul, hz.vectorIn_complexMul hb]; rfl }
    have h2 : ℓ (∑ j, c j • X j) = vectorIn I z (m b) (τ b) := by
      rw [h1, map_sum]
      simp only [map_smul]
      rfl
    rw [← hΦ b _ (hz.vectorIn_injective hb h2)]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd : Differentiable ℂ Φ := fun b₀ => by
    obtain ⟨N, z, X, c, hz, hc, -, h1⟩ :=
      exists_eq_sum hJ hm (fun X => (hσ X).left) (hspan b₀) hτ.left
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun b =>
      ∑ j, c b j * (κ₀ (X j) + b * κ₁ (X j) + b ^ 2 * κ₂ (X j))) ?_
        (h1.mono fun b hb => hsum X (c b) hz hb.1 hb.2)
    exact DifferentiableAt.fun_sum fun j _ => (differentiableAt_pi.1 hc j).mul (by fun_prop)
  have hΦ0 : Φ 0 = 0 := by
    have h1 := hadd 0 0 0
    rw [add_zero, right_eq_add] at h1
    simpa using (hΦ 0 0 (h1.trans h0.symm)).symm
  obtain ⟨N, z, X, c, hz, hc, hc0, h1⟩ :=
    exists_eq_sum hJ hm' (fun X => (hσ X).right) hspan' hτ.right
  have hc1 := fun j => hasDerivAt_pi.1 hc.hasDerivAt j
  refine ⟨∑ j, deriv c 0 j * κ₂ (X j), fun h => by simp [h], fun b Y hY => ?_⟩
  have h2 : Tendsto (dslope Φ 0) (cocompact ℂ) (𝓝 (∑ j, deriv c 0 j * κ₂ (X j))) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h3 : ∀ j, Tendsto (fun a => a * c a j * κ₀ (X j) + c a j * κ₁ (X j) +
        a⁻¹ * c a j * κ₂ (X j)) (𝓝[≠] 0) (𝓝 (deriv c 0 j * κ₂ (X j))) := fun j => by
      have h4 := (hc1 j).tendsto_slope_zero
      have h5 := (hc1 j).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      have h6 : Tendsto (fun a : ℂ => a) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simp only [zero_add, hc0 h0', Pi.zero_apply, sub_zero, smul_eq_mul] at h4 h5
      simpa using (((h6.mul h5).mul_const (κ₀ (X j))).add (h5.mul_const (κ₁ (X j)))).add
        (h4.mul_const (κ₂ (X j)))
    refine ((tendsto_finsetSum _ fun j _ => h3 j).comp tendsto_inv₀_cobounded').congr' ?_
    filter_upwards [tendsto_inv₀_cobounded.eventually h1, Bornology.eventually_ne_cobounded 0]
      with a ha ha0
    rw [hinv a ha0, hτ.inv a ha0] at ha
    simp only [(hσ _).inv a ha0] at ha
    have h4 : dslope Φ 0 a = a⁻¹ * Φ a := by
      rw [dslope_of_ne _ ha0, slope_def_field, hΦ0, sub_zero, sub_zero, div_eq_inv_mul]
    rw [h4, hsum X (c a⁻¹) hz ha.1 ha.2, comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h3 := (differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2
    hd.differentiableOn)).apply_eq_of_tendsto_cocompact b h2
  have h4 := sub_smul_dslope Φ 0 b
  rw [h3, hΦ0, sub_zero, sub_zero, smul_eq_mul, mul_comm] at h4
  rw [hΦ b Y hY, h4]

/-- **Fields that vanish at both ends of a line**, in terms of sections.  The sections without value
at a parameter are sums of sections without values anywhere and of elements of a complement `W`
where the functional `κ₀ + b κ₁ + b² κ₂` is zero.  The fields are then values of elements of `W`
where it is `b` times a value of `κ₂`. -/
theorem exists_mem_apply_eq_smul (hm : IsHolomorphicInto I J m) (hm' : IsHolomorphicInto I J m')
    (hinv : ∀ b ≠ 0, m' b⁻¹ = m b) [AddCommGroup V] [Module ℂ V]
    (hσ : ∀ X, IsLineField I J m m' (σ X) (σ' X))
    (hadd : ∀ X Y b, σ (X + Y) b = σ X b + σ Y b)
    (hsmul : ∀ (c : ℂ) X b, σ (c • X) b = complexMul J (m b) c (σ X b))
    (hspan : ∀ b v, ∃ X, σ X b = v) (hspan' : ∀ v, ∃ X, σ' X 0 = v) {K W : Submodule ℂ V}
    (hKW : Disjoint K W) (hK : ∀ X ∈ K, ∀ b, σ X b = 0) {F : Type*} [AddCommGroup F] [Module ℂ F]
    {κ₀ κ₁ κ₂ : V →ₗ[ℂ] F} (hκ : ∀ b X, σ X b = 0 →
      ∃ P ∈ W, X - P ∈ K ∧ κ₀ P + b • κ₁ P + b ^ 2 • κ₂ P = 0)
    (hτ : IsLineField I J m m' τ τ') (h0 : τ 0 = 0) (h0' : τ' 0 = 0) :
    ∃ Y, ∀ b, ∃ P ∈ W, σ P b = τ b ∧ κ₀ P + b • κ₁ P + b ^ 2 • κ₂ P = b • κ₂ Y := by
  obtain ⟨f, hf⟩ := (K.mkQ ∘ₗ W.subtype).exists_leftInverse_of_injective (by
    refine LinearMap.ker_eq_bot'.2 fun P hP => Subtype.ext ?_
    exact Submodule.disjoint_def.1 hKW _ ((Submodule.Quotient.mk_eq_zero K).1 hP) P.2)
  set r : V →ₗ[ℂ] V := W.subtype ∘ₗ f ∘ₗ K.mkQ
  have hrW : ∀ X, r X ∈ W := fun X => (f (K.mkQ X)).2
  have hr : ∀ X P, P ∈ W → X - P ∈ K → r X = P := fun X P hP hX => by
    have h1 : K.mkQ X = K.mkQ P := (Submodule.Quotient.eq K).2 hX
    have h2 := DFunLike.congr_fun hf ⟨P, hP⟩
    change (f (K.mkQ X)).1 = P
    rw [h1]
    exact congrArg Subtype.val h2
  choose X₀ hX₀ using fun b => hspan b (τ b)
  have h1 : ∀ b, X₀ b - r (X₀ b) ∈ K := fun b => by
    refine (Submodule.Quotient.mk_eq_zero K).1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1
      fun φ => ?_)
    obtain ⟨c, hc, h2⟩ := exists_apply_eq_mul hJ hm hm' hinv hσ hadd hsmul hspan hspan'
      (κ₀ := φ ∘ₗ K.mkQ ∘ₗ (LinearMap.id - r)) (κ₁ := 0) (κ₂ := 0) (fun b X hX => by
        obtain ⟨P, hP, hXP, -⟩ := hκ b X hX
        simp [hr X P hP hXP, (Submodule.Quotient.mk_eq_zero K).2 hXP])
      hτ h0 h0'
    simpa [hc rfl] using h2 b (X₀ b) (hX₀ b)
  set v : ℂ → F := fun b => κ₀ (r (X₀ b)) + b • κ₁ (r (X₀ b)) + b ^ 2 • κ₂ (r (X₀ b))
  have h2 : ∀ φ : Dual ℂ F, ∃ c : ℂ, (φ ∘ₗ κ₂ ∘ₗ r = 0 → c = 0) ∧ ∀ b, φ (v b) = c * b := by
    intro φ
    obtain ⟨c, hc, h3⟩ := exists_apply_eq_mul hJ hm hm' hinv hσ hadd hsmul hspan hspan'
      (κ₀ := φ ∘ₗ κ₀ ∘ₗ r) (κ₁ := φ ∘ₗ κ₁ ∘ₗ r) (κ₂ := φ ∘ₗ κ₂ ∘ₗ r) (fun b X hX => by
        obtain ⟨P, hP, hXP, h4⟩ := hκ b X hX
        simpa [hr X P hP hXP] using congrArg φ h4) hτ h0 h0'
    exact ⟨c, hc, fun b => by simpa [v] using h3 b (X₀ b) (hX₀ b)⟩
  obtain ⟨Y, hY⟩ : v 1 ∈ LinearMap.range (κ₂ ∘ₗ r) := by
    by_contra hn
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨c, hc, h3⟩ := h2 φ
    refine hφ ?_
    rw [h3, hc (LinearMap.ext fun X => hφ' ⟨X, rfl⟩), zero_mul]
  refine ⟨r Y, fun b => ⟨r (X₀ b), hrW _, ?_, ?_⟩⟩
  · have h3 := hadd (X₀ b - r (X₀ b)) (r (X₀ b)) b
    rwa [sub_add_cancel, hK _ (h1 b), zero_add, hX₀, eq_comm] at h3
  · refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    obtain ⟨c, -, h3⟩ := h2 φ
    rw [show κ₂ (r Y) = v 1 from hY, map_sub, map_smul, smul_eq_mul]
    change φ (v b) - b * φ (v 1) = 0
    linear_combination h3 b - b * h3 1

end LaszloRigidity
