/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.KTheory.LoopMonodromy
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# The kernel of the representation at the identity

A multiplication of a twisting for conjugation pairs a frame over `h` and one over `h⁻¹` to a
frame over `1`, so an element that fixes the frames over `1` acts on every frame over a point it
fixes by a scalar.  Along a loop these scalars are continuous and take countably many values, so
they are constant and the monodromy is trivial on that element.  With a nondegenerate monodromy
the kernel of the representation at the identity is therefore finite.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_left_eq_smul_one`: factors of a scalar are scalars.
* `KTheory.MultiplicationIso.sum_monodromy_eq_zero`: the monodromy vanishes on the kernel.
* `KTheory.MultiplicationIso.finite_ker`: the kernel is finite.
* `KTheory.ConjugationTwisting.monodromy_nondegenerate`: a level that is nowhere zero is
  nondegenerate.
-/

open LieStrata Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace KTheory

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X₁]
  [MulAction G X₁] [ContinuousSMul G X₁] [TopologicalSpace X₂] [MulAction G X₂]
  [ContinuousSMul G X₂] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- **A tensor of operators is scalar only if its first factor is.** -/
theorem exists_left_eq_smul_one (μ : Pairing τ₁ τ₂ τ f) {u : H₁ →L[ℂ] H₁}
    {v : unitary (H₂ →L[ℂ] H₂)} {c : ℂ}
    (h : μ.left u * μ.right (v : H₂ →L[ℂ] H₂) = c • 1) : ∃ z : ℂ, u = z • 1 := by
  obtain ⟨w, hw⟩ := exists_norm_eq H₂ zero_le_one
  refine ⟨c * inner ℂ ((v : H₂ →L[ℂ] H₂) w) w,
    ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_⟩
  have h1 := congrArg (fun A : H →L[ℂ] H =>
    inner ℂ (μ.tensor y ((v : H₂ →L[ℂ] H₂) w)) (A (μ.tensor x w))) h
  simp only [mul_apply_eq_comp, μ.right_tensor, μ.left_tensor, FunLike.coe_smul, Pi.smul_apply,
    one_apply_eq_self, inner_smul_right, μ.inner_tensor] at h1
  rw [inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, hw]), mul_one] at h1
  rw [h1, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, inner_smul_right]
  ring

end CompactOperatorBundle.Pairing

namespace MultiplicationIso

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K P : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {p : P} {π : G →* unitary (K →L[ℂ] K)}

/-- **An element of the kernel moves a frame over a point that it fixes by a scalar.** -/
theorem exists_eq_smul_one (μ : MultiplicationIso τ) (hp : τ.proj p = Conjugation.mk 1)
    (hπ : ∀ g, g • p = τ.act p (π g)) {g : G} (hg : π g = 1) {p₁ : P}
    (hfix : g • τ.proj p₁ = τ.proj p₁) {u : unitary (K →L[ℂ] K)}
    (hu : g • p₁ = τ.act p₁ u) : ∃ z : ℂ, (u : K →L[ℂ] K) = z • 1 := by
  obtain ⟨p₂, hp₂⟩ := τ.surjective_proj (Conjugation.mk (τ.proj p₁).out⁻¹)
  have hfix₂ : g • τ.proj p₂ = τ.proj p₂ := by
    have h : g * (τ.proj p₁).out * g⁻¹ = (τ.proj p₁).out := congrArg Conjugation.out hfix
    rw [hp₂]
    refine congrArg Conjugation.mk ?_
    show g * (τ.proj p₁).out⁻¹ * g⁻¹ = (τ.proj p₁).out⁻¹
    conv_rhs => rw [← h]
    group
  obtain ⟨v, hv⟩ := τ.exists_act_eq p₂ (g • p₂) (by rw [τ.proj_smul, hfix₂])
  obtain ⟨w, hw⟩ := τ.exists_act_eq p (μ.frame p₁ p₂) (by
    rw [μ.proj_frame, hp, hp₂]
    exact congrArg Conjugation.mk (mul_inv_cancel (τ.proj p₁).out).symm)
  obtain ⟨U, hU, hUf⟩ := μ.frame_act_left p₁ (τ.act p₂ v) u
  obtain ⟨V, hV, hVf⟩ := μ.frame_act_right p₁ p₂ v
  have hmove : τ.act (μ.frame p₁ p₂) (V * U) = μ.frame p₁ p₂ := by
    rw [← τ.act_mul, ← hVf, ← hUf, ← hu, hv, μ.frame_smul, ← hw, τ.smul_act, hπ, hg, τ.act_one]
  obtain ⟨c, hc⟩ := (τ.act_eq_self_iff _ _).1 hmove
  rw [Submonoid.coe_mul, hU, hV, ← (μ.commute_left_right _ _).eq] at hc
  exact μ.exists_left_eq_smul_one hc

/-- **The monodromy vanishes on the kernel**: if a line of the torus acts trivially on the frames
over `1` then the monodromy along every loop is zero on it. -/
theorem sum_monodromy_eq_zero (μ : MultiplicationIso τ) (hp : τ.proj p = Conjugation.mk 1)
    (hπ : ∀ g, g • p = τ.act p (π g)) {ι : Type*} [Fintype ι] {a : (ι → ℝ) → G}
    {γ : ℝ → Conjugation G} {ℓ : ι → ℝ} (hm : τ.HasLoopMonodromy a γ ℓ) {y : ι → ℝ}
    (hy : ∀ t : ℝ, π (a (t • y)) = 1) : ∑ i, ℓ i * y i = 0 := by
  obtain ⟨hγ, ⟨S⟩, hm⟩ := hm
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  obtain ⟨f, hf⟩ := exists_norm_eq K zero_le_one
  refine eq_zero_of_forall_circleExp_eq_one _ fun t => ?_
  -- the scalars along the loop
  have hscal : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, (S.rep s (t • y) : K →L[ℂ] K) = z • 1 ∧
      z ∈ range fun ν : ι → ℤ => (weightExp ν (t • y) : ℂ) := by
    intro s hs
    obtain ⟨z, hz⟩ := exists_eq_smul_one μ hp hπ (hy t) (p₁ := S.frame s)
      (by rw [← τ.proj_smul, S.smul_frame s hs, τ.proj_act]) (S.smul_frame s hs (t • y))
    let T : τ.TorusSplitting a :=
      { frame := S.frame s
        rep := S.rep s
        continuous_rep := fun v => (S.continuous_rep v).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
        rep_add := S.rep_add s hs
        rep_int := S.rep_int s hs
        smul_frame := S.smul_frame s hs }
    obtain ⟨ν, e, he, hν⟩ := T.exists_shift_fix
    have he0 : e ≠ 0 := fun h => by simp [h] at he
    have h := hν (t • y)
    simp only [CompactOperatorBundle.TorusSplitting.shift_rep, Submonoid.coe_mul,
      coe_weightUnitary, smul_mul_assoc, one_mul, T, hz, FunLike.coe_smul, Pi.smul_apply,
      one_apply_eq_self, smul_smul] at h
    have h1 : (weightExp (-ν) (t • y) : ℂ) * z = 1 :=
      smul_left_injective ℂ he0 (h.trans (one_smul ℂ e).symm)
    refine ⟨z, hz, ν, ?_⟩
    show (weightExp ν (t • y) : ℂ) = z
    calc (weightExp ν (t • y) : ℂ) = weightExp ν (t • y) * (weightExp (-ν) (t • y) * z) := by
          rw [h1, mul_one]
      _ = z := by
          rw [← mul_assoc, ← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
            Circle.coe_one, one_mul]
  let c : ℝ → ℂ := fun s => inner ℂ f ((S.rep s (t • y) : K →L[ℂ] K) f)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, (S.rep s (t • y) : K →L[ℂ] K) = c s • 1 ∧
      c s ∈ range fun ν : ι → ℤ => (weightExp ν (t • y) : ℂ) := fun s hs => by
    obtain ⟨z, hz, hzr⟩ := hscal s hs
    have hcz : c s = z := by
      simp only [c, hz, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one hf, mul_one]
    exact ⟨hcz ▸ hz, hcz ▸ hzr⟩
  -- they are constant
  have hcont : ContinuousOn c (Icc 0 1) :=
    continuousOn_const.inner ((S.continuous_rep f).comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, mem_univ _⟩)
  have heq : c 1 = c 0 :=
    ((countable_range _).mono (by rintro _ ⟨s, hs, rfl⟩; exact (hc s hs).2)).isTotallyDisconnected
      _ subset_rfl (isPreconnected_Icc.image c hcont) ⟨1, by simp, rfl⟩ ⟨0, by simp, rfl⟩
  have h0 : c 0 ≠ 0 := fun h0 =>
    coe_unitary_ne_zero (S.rep 0 (t • y)) (by rw [(hc 0 (by simp)).1, h0, zero_smul])
  have hmon := hm S w hw.symm (t • y)
  rw [(hc 1 (by simp)).1, (hc 0 (by simp)).1, heq, mul_smul_comm, mul_one, smul_mul_assoc,
    one_mul, smul_smul] at hmon
  have h2 := smul_left_injective ℂ (coe_unitary_ne_zero w) hmon
  have h3 : (Circle.exp (2 * Real.pi * ∑ i, ℓ i * (t • y) i) : ℂ) = 1 :=
    mul_right_cancel₀ h0 (h2.symm.trans (one_mul _).symm)
  rw [show (∑ i, ℓ i * y i) * t = ∑ i, ℓ i * (t • y) i by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring]
  exact Circle.coe_eq_one.1 h3

end MultiplicationIso

namespace MultiplicationIso

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ B θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {p : P}
  {π : G →* unitary (K →L[ℂ] K)}

open ConjugationTwisting

include hF in
/-- **The kernel of the representation at the identity is finite**, when the monodromy along the
coroot loops is nondegenerate. -/
theorem finite_ker (μ : MultiplicationIso τ) (hp : τ.proj p = Conjugation.mk 1)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) (hπ : ∀ g, g • p = τ.act p (π g))
    {ℓ : ι → ι → ℝ} (hm : ∀ x, τ.HasLoopMonodromy hF.torusElement
      (fun s => Conjugation.mk (hF.torusElement (Pi.single x s))) (ℓ x))
    (hℓ : ∀ y : ι → ℝ, (∀ x, ∑ i, ℓ x i * y i = 0) → y = 0) : (π.ker : Set G).Finite := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let f : G →* Matrix n n ℂ :=
    { toFun := toMatrix G
      map_one' := rfl
      map_mul' := toMatrix_mul }
  have hclosed : IsClosed (π.ker : Set G) := by
    rw [show (π.ker : Set G) = ⋂ v : K, {g | (π g : K →L[ℂ] K) v = v} from Set.ext fun g => by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h v => by simp [h],
        fun h => Subtype.ext (ContinuousLinearMap.ext fun v => by simpa using h v)⟩]
    exact isClosed_iInter fun v => isClosed_eq (hπc v) continuous_const
  let M : Submonoid (Matrix n n ℂ) := π.ker.toSubmonoid.map f
  have hM : IsClosed (M : Set (Matrix n n ℂ)) :=
    (hclosed.isCompact.image continuous_toMatrix).isClosed
  have hMinv : ∀ A ∈ M, ∃ A' ∈ M, A * A' = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨f g⁻¹, ⟨g⁻¹, π.ker.inv_mem hg, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  -- the Lie algebra of the kernel is zero
  have hlie : ∀ X ∈ Gauge.lieAlgebra M, X = 0 := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := (hF.mem_lieAlgebra X).1 fun t => by
      obtain ⟨g, -, hg⟩ := hX t
      exact hg ▸ toMatrix_mem_matrixSubmonoid g
    obtain ⟨k, hk, z, hz⟩ := hF.exists_conj_torusDir_of_fixed hx
    obtain ⟨k, rfl⟩ := exists_toMatrix_eq hk
    have hker : ∀ t : ℝ, π (hF.torusElement (t • z)) = 1 := fun t => by
      obtain ⟨g, hg, hgt⟩ := hX t
      have he : hF.torusElement (t • z) = k * g * k⁻¹ := toMatrix_injective <| by
        rw [hF.toMatrix_torusElement, toMatrix_mul, toMatrix_mul, ← hF.adjugate_toMatrix,
          show toMatrix G g = NormedSpace.exp (t • φ x) from hgt,
          hF.exp_conj_adjugate (toMatrix_mem_matrixSubmonoid k), torusPoint]
        congr 1
        rw [mul_smul_comm, smul_mul_assoc, hz, torusDir, torusDir, map_smul, map_smul,
          LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_comm]
      rw [he, map_mul, map_mul, MonoidHom.mem_ker.1 hg, mul_one, ← map_mul, mul_inv_cancel,
        map_one]
    have hz0 : z = 0 := hℓ z fun x => sum_monodromy_eq_zero μ hp hπ (hm x) hker
    subst hz0
    rw [show torusDir B φ (0 : ι → ℝ) = 0 by simp [torusDir]] at hz
    have h := congrArg (fun Y => (toMatrix G k).adjugate * Y * toMatrix G k) hz
    simpa [mul_assoc, hF.adjugate_mul hk, ← mul_assoc (toMatrix G k).adjugate (toMatrix G k)]
      using h
  obtain ⟨log, hlog, -, -, hexp, -⟩ := Gauge.exists_log hM hMinv ⊥ fun X => by
    rw [Submodule.mem_bot]
    exact ⟨fun h => h ▸ fun t => by simp [M.one_mem], hlie X⟩
  -- so it is discrete
  obtain ⟨O, hO, hOopen, hone⟩ := mem_nhds_iff.1 ((continuous_toMatrix.tendsto' (1 : G) 1 rfl)
    |>.eventually hexp)
  have hsingle : ∀ g ∈ O, g ∈ π.ker → g = 1 := fun g hgO hg => toMatrix_injective <| by
    rw [← hO hgO ⟨g, hg, rfl⟩, (Submodule.mem_bot _).1 (hlog _), NormedSpace.exp_zero]
    rfl
  refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun g hg => ?_)
  refine ⟨(g⁻¹ * ·) ⁻¹' O, hOopen.preimage (continuous_const_mul _),
    Set.ext fun g' => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · exact (inv_mul_eq_one.1 (hsingle _ h1 (mul_mem (inv_mem hg) h2))).symm
  · rintro rfl
    exact ⟨by simpa using hone, hg⟩

end MultiplicationIso

namespace ConjugationTwisting

open QuantumGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {B : LieAlgebra.Basis (Σ j, I j) H}

/-- **A level that is nowhere zero has nondegenerate monodromy.** -/
theorem monodromy_nondegenerate (hA : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
    (hA₀ : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0) {c : J → ℝ} (hc : ∀ j, c j ≠ 0)
    {ℓ : (Σ j, I j) → (Σ j, I j) → ℝ}
    (hsame : ∀ j i i', ℓ ⟨j, i⟩ ⟨j, i'⟩ = c j * (C j).cartan i i' / (C j).d i')
    (hother : ∀ j i j', j' ≠ j → ∀ i', ℓ ⟨j, i⟩ ⟨j', i'⟩ = 0) {y : (Σ j, I j) → ℝ}
    (hy : ∀ x, ∑ i, ℓ x i * y i = 0) : y = 0 := by
  classical
  have hd : ∀ x : Σ j, I j, ((C x.1).d x.2 : ℝ) ≠ 0 := fun x => by
    exact_mod_cast ((C x.1).d_pos x.2).ne'
  have hmul : ∀ x' : Σ j, I j, Matrix.vecMul (fun x => c x.1 * y x / (C x.1).d x.2)
      (B.A.map (Int.cast : ℤ → ℝ)) x' = 0 := fun x' => by
    rw [← hy x']
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨j, i⟩ := x'
    obtain ⟨j', i'⟩ := x
    simp only [Matrix.map_apply]
    rcases eq_or_ne j' j with rfl | hne
    · rw [hA, hsame]
      ring
    · rw [hA₀ _ _ _ _ hne, hother j i j' hne]
      simp
  have hdet : (B.A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have h : (B.A.map (Int.cast : ℤ → ℝ)).det = (B.A.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det B.A).symm
    rw [h, Int.cast_ne_zero]
    exact Matrix.nondegenerate_iff_det_ne_zero.1 B.nondegen
  have hzero := Matrix.eq_zero_of_vecMul_eq_zero hdet (funext hmul)
  funext x
  have h := congrFun hzero x
  rw [Pi.zero_apply, div_eq_zero_iff, or_iff_left (hd x), mul_eq_zero,
    or_iff_right (hc x.1)] at h
  exact h

end ConjugationTwisting

end KTheory
