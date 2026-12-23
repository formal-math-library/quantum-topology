/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.KTheory.FHT.Trivialisation.Cocycle
import Canon.Lemmas.KTheory.FHT.Trivialisation.Fell
import Canon.Lemmas.KTheory.FHT.Trivialisation.Kernel
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.RootSystem.LevelWeights

/-!
# The twisting near the identity

A twisting of a compact, simply connected group acting on itself by conjugation, with a
multiplication and a level that is nowhere zero, is equivariantly trivial near the identity: over
the exponential of a small ball of the Lie algebra it has a continuous family of frames that the
group moves by one representation.

## Main results

* `KTheory.MultiplicationIso.exists_frameSection`: the family, for a finite kernel.
* `KTheory.MultiplicationIso.exists_frameSection_of_hasLevel`: the family, for a level.
-/

open MeasureTheory Set Topology Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.MultiplicationIso

open ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {p : P} {π : G →* unitary (K →L[ℂ] K)}

/-- The exponential of zero is the identity. -/
theorem expGroup_zero : expGroup (0 : lieSubmodule G) = 1 :=
  injective_toMatrix (by rw [toMatrix_expGroup, ZeroMemClass.coe_zero, NormedSpace.exp_zero]; rfl)

omit [CompactSpace G] in
/-- The adjoint action fixes the origin. -/
theorem smul_zero_adjointSpace (g : G) : g • (0 : AdjointSpace G) = 0 := by
  have h := adjoint_smul_comm (0 : ℝ) g 0
  rwa [zero_smul, zero_smul, eq_comm] at h

omit [CompactSpace G] in
/-- Undoing a squeeze is continuous on a smaller ball. -/
theorem continuousOn_unsqueeze {δ δ' : ℝ} (h : δ' < δ) :
    ContinuousOn (fun Y : AdjointSpace G => (δ - ‖liePoint Y‖)⁻¹ • Y)
      {Y | ‖liePoint Y‖ < δ'} := by
  have hc : ContinuousOn (fun Y : lieSubmodule G => (δ - ‖Y‖)⁻¹ • Y) {Y | ‖Y‖ < δ'} :=
    ((continuousOn_const.sub continuous_norm.continuousOn).inv₀ fun Y hY =>
      (sub_pos.2 (lt_trans hY h)).ne').smul continuousOn_id
  exact hc

omit [CompactSpace G] [TopologicalSpace P] [MulAction G P] in
/-- A continuous path of scalar operators of bounded order that begins at the identity stays
there. -/
theorem eq_one_of_forall_pow_eq_one {u : ℝ → unitary (K →L[ℂ] K)}
    (hu : ∀ v, ContinuousOn (fun t => (u t : K →L[ℂ] K) v) (Icc 0 1))
    (hscal : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, (u t : K →L[ℂ] K) = z • 1) {m : ℕ} (hm : 0 < m)
    (hpow : ∀ t ∈ Icc (0 : ℝ) 1, u t ^ m = 1) (h0 : u 0 = 1) : u 1 = 1 := by
  obtain ⟨v, hv⟩ := exists_norm_eq K zero_le_one
  let z : ℝ → ℂ := fun t => inner ℂ v ((u t : K →L[ℂ] K) v)
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, (u t : K →L[ℂ] K) = z t • 1 := fun t ht => by
    obtain ⟨c, hc⟩ := hscal t ht
    have hcz : z t = c := by
      simp only [z, hc, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one hv, mul_one]
    rw [hcz, hc]
  have hroot : z '' Icc 0 1 ⊆ (Polynomial.nthRootsFinset m (1 : ℂ) : Set ℂ) := by
    rintro _ ⟨t, ht, rfl⟩
    refine (Polynomial.mem_nthRootsFinset hm 1).2 ?_
    have h := congrArg Subtype.val (hpow t ht)
    rw [SubmonoidClass.coe_pow, hz t ht, smul_pow, one_pow, OneMemClass.coe_one] at h
    exact smul_left_injective ℂ one_ne_zero (h.trans (one_smul ℂ (1 : K →L[ℂ] K)).symm)
  have h1 : z 1 = z 0 :=
    ((Finset.finite_toSet _).subset hroot).countable.isTotallyDisconnected _ subset_rfl
      (isPreconnected_Icc.image z (continuousOn_const.inner (hu v)))
      ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  refine Subtype.ext ?_
  rw [hz 1 (right_mem_Icc.2 zero_le_one), h1, ← hz 0 (left_mem_Icc.2 zero_le_one), h0]

/-- Near the identity there is a continuous family of frames over the exponential of a squeeze
that is injective on the ball. -/
theorem exists_chartFrames (hp : τ.proj p = Conjugation.mk 1) :
    ∃ δ > 0, ∃ q : AdjointSpace G → P, Continuous q ∧ q 0 = p ∧
      (∀ X, τ.proj (q X) = Conjugation.mk (expGroup (squeeze δ (liePoint X)))) ∧
      (∀ (g : G) X, τ.proj (g • q X) = τ.proj (q (g • X))) ∧
      ∀ X Y, τ.proj (q X) = τ.proj (q Y) → X = Y := by
  obtain ⟨O, hO, hO1, σ, hσc, hσ⟩ := τ.exists_section (Conjugation.mk 1)
  obtain ⟨r₁, hr₁, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  obtain ⟨r₂, hr₂, hr₂O⟩ := Metric.mem_nhds_iff.1
    ((continuous_expGroup.tendsto' (0 : lieSubmodule G) 1 expGroup_zero).eventually
      (hO.mem_nhds hO1))
  set δ := min r₁ r₂ with hδd
  have hδ : 0 < δ := lt_min hr₁ hr₂
  let e : AdjointSpace G → Conjugation G := fun X =>
    Conjugation.mk (expGroup (squeeze δ (liePoint X)))
  have hec : Continuous e := continuous_expGroup.comp
    (continuous_squeeze.comp
      (continuous_id : Continuous (liePoint : AdjointSpace G → lieSubmodule G)))
  have hball : ∀ X : AdjointSpace G, squeeze δ (liePoint X) ∈ Metric.ball (0 : lieSubmodule G) δ :=
    fun X => mem_ball_zero_iff.2 (norm_squeeze_lt hδ _)
  have heO : ∀ X, e X ∈ O := fun X => hr₂O (Metric.ball_subset_ball (min_le_right _ _) (hball X))
  have heq : ∀ g X, e (g • X) = g • e X := fun g X => by
    have h := mk_expGroup_smul g (adjointPoint (squeeze δ (liePoint X)))
    rw [← adjointPoint_squeeze_smul] at h
    exact h
  have he0 : e 0 = Conjugation.mk 1 := by
    show Conjugation.mk (expGroup (squeeze δ (0 : lieSubmodule G))) = _
    rw [squeeze, smul_zero, expGroup_zero]
  obtain ⟨w, hw⟩ := τ.exists_act_eq (σ (Conjugation.mk 1)) p (by rw [hσ _ hO1, hp])
  let q : AdjointSpace G → P := fun X => τ.act (σ (e X)) w
  have hqp : ∀ X, τ.proj (q X) = e X := fun X => by rw [τ.proj_act, hσ _ (heO X)]
  refine ⟨δ, hδ, q, continuousOn_univ.1 (τ.continuousOn_act_of_strong (isStrongOn_const w _)
    (hσc.comp_continuous hec heO).continuousOn), ?_, hqp,
    fun g X => by rw [τ.proj_smul, hqp, hqp, heq], fun X Y h => ?_⟩
  · show τ.act (σ (e 0)) w = p
    rw [he0, hw]
  · rw [hqp, hqp] at h
    exact (show liePoint X = liePoint Y from injective_squeeze hδ (hinj
      (Metric.ball_subset_ball (min_le_left _ _) (hball X))
      (Metric.ball_subset_ball (min_le_left _ _) (hball Y)) h))

/-- Frames of the multiplication along the exponential, with a continuous family of lifts that is
trivial on a finite central subgroup. -/
theorem exists_chartCocycle [SimplyConnectedSpace G] (μ : MultiplicationIso τ)
    (hp : τ.proj p = Conjugation.mk 1) (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hπ : ∀ g, g • p = τ.act p (π g)) (hker : (π.ker : Set G).Finite) :
    ∃ δ > 0, ∃ ε > 0, ∃ (q : AdjointSpace G → P) (U : G → AdjointSpace G → unitary (K →L[ℂ] K)),
      Continuous q ∧ q 0 = p ∧
      (∀ X, τ.proj (q X) = Conjugation.mk (expGroup (squeeze δ (liePoint X)))) ∧
      (∀ g X, g • q X = τ.act (q (g • X)) (U g X)) ∧
      (∀ v, ContinuousOn (fun z : G × AdjointSpace G => (U z.1 z.2 : K →L[ℂ] K) v)
        (univ ×ˢ {X | ‖liePoint X‖ < ε})) ∧
      (∀ g h X, ‖liePoint X‖ < ε → U (g * h) X = U g (h • X) * U h X) ∧
      ∀ g ∈ π.ker, ∀ X, ‖liePoint X‖ < ε → g • X = X ∧ U g X = 1 := by
  obtain ⟨δ, hδ, q, hq, hq0, hqp, hequiv, hinj⟩ := exists_chartFrames hp
  obtain ⟨S, U, hS, h0S, -, hUc, hcoc, hUq, hU0⟩ := τ.exists_cocycle hπc
    (b₀ := (0 : AdjointSpace G)) smul_zero_adjointSpace hq hequiv fun g => by rw [hq0, hπ]
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1
    (show {Y : lieSubmodule G | adjointPoint Y ∈ S} ∈ 𝓝 0 from hS.mem_nhds h0S)
  have hball : ∀ X, ‖liePoint X‖ < ε → X ∈ S := fun X hX => hεS (mem_ball_zero_iff.2 hX)
  refine ⟨δ, hδ, ε, hε, q, U, hq, hq0, hqp, hUq,
    fun v => (hUc v).mono (prod_mono subset_rfl fun X hX => hball X hX),
    fun g h X hX => hcoc g h X (hball X hX), fun g hg => ?_⟩
  -- the kernel is central
  have hcentral : ∀ k : G, k * g * k⁻¹ = g := fun k => by
    have hm : range (fun k : G => k * g * k⁻¹) ⊆ (π.ker : Set G) := by
      rintro _ ⟨k, rfl⟩
      exact (MonoidHom.normal_ker π).conj_mem g hg k
    have h := (Set.Finite.countable (Set.Finite.subset hker hm)).isTotallyDisconnected
      (range fun k : G => k * g * k⁻¹) subset_rfl
      (isPreconnected_range ((continuous_id.mul continuous_const).mul continuous_inv)) ⟨k, rfl⟩
      ⟨1, rfl⟩
    simpa using h
  have hfix : ∀ X, g • X = X := fun X => hinj _ _ <| by
    rw [← hequiv, τ.proj_smul, hqp]
    show g * expGroup (squeeze δ (liePoint X)) * g⁻¹ = expGroup (squeeze δ (liePoint X))
    have h2 := hcentral (expGroup (squeeze δ (liePoint X)))
    rw [mul_inv_eq_iff_eq_mul] at h2
    rw [← h2, mul_inv_cancel_right]
  -- its lifts are roots of unity
  have hone : ∀ X ∈ S, U 1 X = 1 := fun X hX => by
    have h := hcoc 1 1 X hX
    rw [mul_one, one_smul] at h
    exact mul_eq_left.1 h.symm
  have hpow : ∀ (k : ℕ), ∀ X ∈ S, U (g ^ k) X = U g X ^ k := fun k X hX => by
    induction k with
    | zero => rw [pow_zero, hone X hX, pow_zero]
    | succ k ih => rw [pow_succ, hcoc _ _ X hX, hfix, ih, pow_succ]
  obtain ⟨m, hm, hgm⟩ : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
    have : Finite π.ker := hker.to_subtype
    obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨g, hg⟩ : π.ker))
    exact ⟨m, hm, congrArg Subtype.val h⟩
  intro X hX
  refine ⟨hfix X, ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, t • X ∈ S := fun t ht => hball _ (by
    show ‖t • liePoint X‖ < ε
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hX)
  have hpath : Continuous fun t : ℝ => (g, t • X) := continuous_const.prodMk
    (show Continuous fun t : ℝ => t • liePoint X from continuous_id.smul continuous_const)
  have h := eq_one_of_forall_pow_eq_one (u := fun t => U g (t • X))
    (fun v => (hUc v).comp hpath.continuousOn fun t ht => ⟨mem_univ _, hseg t ht⟩)
    (fun t _ => exists_eq_smul_one μ hp hπ (MonoidHom.mem_ker.1 hg) (p₁ := q (t • X))
      (by rw [← τ.proj_smul, hequiv, hfix]) (by rw [hUq, hfix]))
    hm (fun t ht => by rw [← hpow m _ (hseg t ht), hgm, hone _ (hseg t ht)])
    (by rw [zero_smul, hU0, MonoidHom.mem_ker.1 hg])
  rwa [one_smul] at h

omit [CompactSpace G] in
/-- A change of a frame over a fixed point between two frames that the group moves by one
representation commutes with it. -/
theorem mul_comm_of_smul_eq_act (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) (hπ : ∀ g, g • p = τ.act p (π g))
    {w : unitary (K →L[ℂ] K)} (hw : ∀ g, g • τ.act p w = τ.act (τ.act p w) (π g)) (g : G) :
    π g * w = w * π g := by
  let π₂ : G →* unitary (K →L[ℂ] K) :=
    { toFun := fun g => w⁻¹ * π g * w
      map_one' := by simp
      map_mul' := fun g h => by simp [mul_assoc] }
  have h := CompactOperatorBundle.eq_of_smul_eq_act (σ := τ) hchar (p := τ.act p w) (π := π₂)
    (π' := π) (fun v => ((w⁻¹ : unitary (K →L[ℂ] K)) : K →L[ℂ] K).continuous.comp (hπc _)) hπc
    (fun g => show g • τ.act p w = τ.act (τ.act p w) (w⁻¹ * π g * w) by
      rw [τ.smul_act, hπ, τ.act_mul, τ.act_mul, mul_assoc, mul_inv_cancel_left]) hw
  have h' : w⁻¹ * π g * w = π g := DFunLike.congr_fun h g
  rwa [mul_assoc, inv_mul_eq_iff_eq_mul] at h'

omit [CompactSpace G] in
/-- A squeeze takes the point that undoes it back. -/
theorem squeeze_unsqueeze {δ : ℝ} {Y : lieSubmodule G} (hY : ‖Y‖ < δ) :
    squeeze δ ((δ - ‖Y‖)⁻¹ • Y) = Y := by
  have h0 : δ - ‖Y‖ ≠ 0 := by linarith
  have hδ : δ ≠ 0 := ((norm_nonneg Y).trans_lt hY).ne'
  rw [squeeze, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), smul_smul,
    show 1 + (δ - ‖Y‖)⁻¹ * ‖Y‖ = δ / (δ - ‖Y‖) by field_simp; ring, div_div_cancel₀ hδ,
    mul_inv_cancel₀ h0, one_smul]

/-- **The twisting is equivariantly trivial near the identity**, if the representation at the
identity has a finite kernel. -/
theorem exists_frameSection [SimplyConnectedSpace G] (μ : MultiplicationIso τ)
    (hp : τ.proj p = Conjugation.mk 1) (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hπ : ∀ g, g • p = τ.act p (π g)) (hker : (π.ker : Set G).Finite) :
    ∃ δ > 0, ∃ s : AdjointSpace G → P, ContinuousOn s {X | ‖liePoint X‖ < δ} ∧
      (∀ X, ‖liePoint X‖ < δ → τ.proj (s X) = Conjugation.mk (expGroup (liePoint X))) ∧
      s 0 = p ∧ ∀ g X, ‖liePoint X‖ < δ → g • s X = τ.act (s (g • X)) (π g) := by
  have := locallyPathConnectedSpace_group (G := G)
  have hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1 := fun _ => monoidHom_circle_eq_one
  by_cases htop : π.ker = ⊤
  · -- the group is trivial
    have : Subsingleton G := by
      refine subsingleton_of_forall_eq 1 fun g => ?_
      exact hker.countable.isTotallyDisconnected univ (fun x _ => htop ▸ Subgroup.mem_top x)
        isPreconnected_univ (mem_univ g) (mem_univ 1)
    exact ⟨1, one_pos, fun _ => p, continuousOn_const,
      fun X _ => hp.trans (congrArg Conjugation.mk (Subsingleton.elim _ _)), rfl,
      fun g X _ => by rw [Subsingleton.elim g 1, one_smul, map_one, τ.act_one]⟩
  obtain ⟨δ, hδ, ε, hε, q, U, hq, hq0, hqp, hUq, hUc, hcoc, hN⟩ :=
    exists_chartCocycle μ hp hπc hπ hker
  -- the representation of the quotient by the kernel
  have : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  have : IsClosed (π.ker : Set G) := hker.isClosed
  have : SecondCountableTopology G :=
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal).secondCountableTopology
  have : Nontrivial (G ⧸ π.ker) := QuotientGroup.nontrivial_iff.2 htop
  borelize (G ⧸ π.ker)
  let ν : Measure (G ⧸ π.ker) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν :=
    ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]⟩
  let f : G →* G ⧸ π.ker := QuotientGroup.mk' π.ker
  have hf : IsOpenQuotientMap f := QuotientGroup.isOpenQuotientMap_mk
  let π' : G ⧸ π.ker →* unitary (K →L[ℂ] K) := QuotientGroup.kerLift π
  have hπ'c : ∀ v, Continuous fun g => (π' g : K →L[ℂ] K) v := fun v =>
    hf.continuous_comp_iff.1 (hπc v)
  obtain ⟨Θ⟩ := nonempty_tensorSquare μ p hchar hπc hp hπ
  let Θ' : TensorSquare π' :=
    { tensor := Θ.tensor
      inner_tensor := Θ.inner_tensor
      map_tensor := fun g => by
        obtain ⟨g, rfl⟩ := hf.surjective g
        exact Θ.map_tensor g }
  obtain ⟨Φ, hΦ⟩ := Θ'.exists_translate_equiv hπ'c (fun χ hχ => MonoidHom.ext fun g => by
    obtain ⟨g, rfl⟩ := hf.surjective g
    exact DFunLike.congr_fun (hchar (χ.comp f) (hχ.comp hf.continuous)) g) ν
      (QuotientGroup.kerLift_injective π)
  -- the intertwiners
  set S : Set (AdjointSpace G) := {X | ‖liePoint X‖ < ε}
  have hSinv : ∀ g : G, ∀ X ∈ S, g • X ∈ S := fun g X hX =>
    show ‖liePoint (g • X)‖ < ε from (norm_liePoint_smul g X).trans_lt hX
  obtain ⟨V, hV, hVint⟩ := exists_intertwiner μ p hf hSinv hUc (fun g h X hX => hcoc g h X hX)
    (fun g hg => hN g ((QuotientGroup.ker_mk' π.ker).le hg)) Φ hΦ
  let s₀ : AdjointSpace G → P := fun X => τ.act (μ.frame (q X) p) (V X)
  have hs₀p : ∀ X, τ.proj (s₀ X) = Conjugation.mk (expGroup (squeeze δ (liePoint X))) := fun X => by
    rw [τ.proj_act, μ.proj_frame, hqp, hp]
    exact congrArg Conjugation.mk (mul_one (expGroup (squeeze δ (liePoint X))))
  have hs₀ : ∀ g X, X ∈ S → g • s₀ X = τ.act (s₀ (g • X)) (π g) := fun g X hX => by
    have h := hVint g X hX
    show g • τ.act _ _ = τ.act (τ.act _ _) _
    rw [τ.smul_act, ← μ.frame_smul, hUq, hπ, frame_act μ p, τ.act_mul, τ.act_mul]
    exact congrArg _ h
  have hs₀c : ContinuousOn s₀ S := τ.continuousOn_act_of_strong hV
    (μ.continuous_frame.comp (hq.prodMk continuous_const)).continuousOn
  obtain ⟨w, hw⟩ := τ.exists_act_eq p (s₀ 0) (by
    rw [hs₀p, hp, show squeeze δ (liePoint (0 : AdjointSpace G)) = 0 from
      (show squeeze δ (0 : lieSubmodule G) = 0 by rw [squeeze, smul_zero]),
      expGroup_zero])
  have hwπ : ∀ g, π g * w = w * π g := mul_comm_of_smul_eq_act hchar hπc hπ fun g => by
    rw [hw, hs₀ g 0 (mem_ofPred.2 (norm_zero.trans_lt hε)), smul_zero_adjointSpace]
  -- undoing the squeeze
  set δ' := ε * δ / (1 + ε) with hδ'
  have hδ'pos : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := by
    rw [hδ', div_lt_iff₀ (by linarith)]
    nlinarith
  let unsq : AdjointSpace G → AdjointSpace G := fun Y => (δ - ‖liePoint Y‖)⁻¹ • Y
  have hmem : ∀ Y, ‖liePoint Y‖ < δ' → unsq Y ∈ S := fun Y hY => by
    show ‖(δ - ‖liePoint Y‖)⁻¹ • liePoint Y‖ < ε
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)),
      inv_mul_lt_iff₀ (by linarith)]
    rw [hδ', lt_div_iff₀ (by linarith)] at hY
    nlinarith
  refine ⟨δ', hδ'pos, fun Y => τ.act (s₀ (unsq Y)) w⁻¹, ?_, fun Y hY => ?_, ?_, fun g Y hY => ?_⟩
  · exact τ.continuousOn_act_of_strong (isStrongOn_const _ _)
      (hs₀c.comp (continuousOn_unsqueeze hδ'δ) fun Y hY => hmem Y hY)
  · rw [τ.proj_act, hs₀p, show squeeze δ (liePoint (unsq Y)) = liePoint Y from
      squeeze_unsqueeze (hY.trans hδ'δ)]
  · show τ.act (s₀ (unsq 0)) w⁻¹ = p
    rw [show unsq 0 = 0 from smul_zero ((δ - ‖liePoint (0 : AdjointSpace G)‖)⁻¹),
      ← hw, τ.act_mul, mul_inv_cancel, τ.act_one]
  · show g • τ.act (s₀ (unsq Y)) w⁻¹ = τ.act (τ.act (s₀ (unsq (g • Y))) w⁻¹) (π g)
    have hu : g • unsq Y = unsq (g • Y) := by
      show g • (δ - ‖liePoint Y‖)⁻¹ • Y = (δ - ‖liePoint (g • Y)‖)⁻¹ • (g • Y)
      rw [norm_liePoint_smul, adjoint_smul_comm]
    rw [τ.smul_act, hs₀ g _ (hmem Y hY), hu, τ.act_mul (s₀ _) (π g), τ.act_mul (s₀ _) w⁻¹]
    refine congrArg _ ?_
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hwπ g, mul_assoc, mul_inv_cancel, mul_one]

open QuantumGroup LieAlgebra.IsKilling Module LieStrata in
/-- **The twisting is equivariantly trivial near the identity**, if its level is nowhere zero. -/
theorem exists_frameSection_of_hasLevel {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
    {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} (h : IsAdaptedDecomposition G φ H b C e) {k : J → ℤ}
    (hk : ∀ j, k j ≠ 0) (hlev : HasLevel φ H C e τ k) (μ : MultiplicationIso τ)
    (hp : τ.proj p = Conjugation.mk 1) (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hπ : ∀ g, g • p = τ.act p (π g)) :
    ∃ δ > 0, ∃ s : AdjointSpace G → P, ContinuousOn s {X | ‖liePoint X‖ < δ} ∧
      (∀ X, ‖liePoint X‖ < δ → τ.proj (s X) = Conjugation.mk (expGroup (liePoint X))) ∧
      s 0 = p ∧ ∀ g X, ‖liePoint X‖ < δ → g • s X = τ.act (s (g • X)) (π g) := by
  classical
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  obtain ⟨B, θ, hF, hB, hA, hA₀⟩ := h.exists_isCompactFrame hG
  obtain ⟨a, ha, -, -, hmon⟩ := hlev.exists_monodromy
  have hta : a = hF.torusElement := funext fun y => toMatrix_injective <| by
    rw [ha, hF.toMatrix_torusElement, torusPoint, torusDir, map_smul]
    congr 1
    simp [cartanVec, hB, Finset.smul_sum, smul_comm ((2 * Real.pi * Complex.I : ℂ)),
      Complex.coe_smul]
  subst hta
  choose ℓ hsame hother hℓ using hmon
  let c : J → ℝ := fun j => k j * (C j).rootNorm (C j).highestRoot / 2
  have hc : ∀ j, c j ≠ 0 := fun j => by
    have hθ := ((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).1
    exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 (hk j))
      (Int.cast_ne_zero.2 ((C j).rootNorm_pos_of_mem_roots hθ).ne')) two_ne_zero
  refine exists_frameSection μ hp hπc hπ (finite_ker hF μ hp hπc hπ (ℓ := fun x => ℓ x.1 x.2)
    (fun x => ?_) fun y hy => monodromy_nondegenerate hA hA₀ hc (fun j i i' => ?_)
      (fun j i j' hne i' => hother j i j' hne i') hy)
  · convert hℓ x.1 x.2 using 4
  · rw [hsame]
    show _ = _ / _
    ring

end KTheory.MultiplicationIso
