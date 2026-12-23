/-
Three sums of transports which do not vanish together for abelian connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Family
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Sections

/-!
# Blocks of three conditions

The transports of an abelian flat connection depend on the angles by which three maps to the circle
turn.  Three sums of transports over suitable surfaces do not vanish together for such a connection.

## Main definitions

* `FurtherProofs.PropertyP.IsAbelianOn e O c x₀ A t`: the transports are given by the angles.

## Main results

* `FurtherProofs.PropertyP.exists_blockWeights`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- Complex numbers act on the quaternions by isometries. -/
theorem norm_algHom (φ : ℂ →ₐ[ℝ] ℍ[ℝ]) (z : ℂ) : ‖φ z‖ = ‖z‖ := by
  have h1 : φ I * φ I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  have h2 := congrArg (fun x : ℍ[ℝ] => x.re) h1
  have h3 := congrArg (fun x : ℍ[ℝ] => x.imI) h1
  have h4 := congrArg (fun x : ℍ[ℝ] => x.imJ) h1
  have h5 := congrArg (fun x : ℍ[ℝ] => x.imK) h1
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] at h2 h3 h4 h5
  have h6 : (φ I).re = 0 := by
    by_contra h6
    have h7 : (φ I).imI = 0 := mul_left_cancel₀ h6 (by linarith)
    have h8 : (φ I).imJ = 0 := mul_left_cancel₀ h6 (by linarith)
    have h9 : (φ I).imK = 0 := mul_left_cancel₀ h6 (by linarith)
    rw [h7, h8, h9] at h2
    nlinarith [mul_self_nonneg (φ I).re]
  have h7 : φ z = (z.re : ℍ[ℝ]) + z.im • φ I := by
    conv_lhs => rw [← re_add_im z]
    rw [map_add, ← real_smul (x := z.im), map_smul]
    exact congrArg (· + z.im • φ I) (φ.commutes z.re)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, sq,
    ← Quaternion.normSq_eq_norm_mul_self, h7, Quaternion.normSq_def', normSq_apply]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]
  rw [h6] at h2 ⊢
  linear_combination -(z.im ^ 2) * h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace J x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M} {O : Set M}

/-- The transports of `A` along paths from `x₀` to points of `O` are given by the end of the path
and the angles by which the maps `c i` turn, times the numbers `t i`. -/
def IsAbelianOn {κ : Type*} [Fintype κ] (e : ι → (x : M) → TangentSpace J x) (O : Set M)
    (c : κ → M → ℂ) (x₀ : M) (A : ι → M → ℍ[ℝ]) (t : κ → ℝ) : Prop :=
  ∃ (v : M → ℍ[ℝ]) (φ : ℂ →ₐ[ℝ] ℍ[ℝ]), (∀ x, ‖v x‖ = 1) ∧ ∀ x ∈ O, ∀ (δ : SmoothPath e x₀ x)
    (ℓ : κ → ℝ → ℝ), HasAngles c δ.point ℓ →
      transport (δ.along A) 1 = v x * φ (exp ((∑ i, t i * ℓ i 1 : ℝ) * I))

theorem IsAbelianOn.of_hasAngles {c c' : Fin 3 → M → ℂ} {A : ι → M → ℍ[ℝ]} {t t' : Fin 3 → ℝ}
    (hA : IsAbelianOn e O c x₀ A t) (h : ∀ (p : ℝ → M) (ℓ : Fin 3 → ℝ → ℝ), HasAngles c' p ℓ →
      ∃ m, HasAngles c p m ∧ ∑ i, t i * m i 1 = ∑ i, t' i * ℓ i 1) :
    IsAbelianOn e O c' x₀ A t' := by
  obtain ⟨v, φ, hv, hφ⟩ := hA
  refine ⟨v, φ, hv, fun x hx δ ℓ hℓ => ?_⟩
  obtain ⟨m, hm, hs⟩ := h _ ℓ hℓ
  rw [hφ x hx δ m hm, hs]

/-- The first two maps may be exchanged. -/
theorem IsAbelianOn.swap {c : Fin 3 → M → ℂ} {A : ι → M → ℍ[ℝ]} {t : Fin 3 → ℝ}
    (hA : IsAbelianOn e O c x₀ A t) :
    IsAbelianOn e O ![c 1, c 0, c 2] x₀ A ![t 1, t 0, t 2] :=
  hA.of_hasAngles fun p ℓ h => ⟨![ℓ 1, ℓ 0, ℓ 2], ⟨fun i => by
      fin_cases i
      exacts [h.continuous 1, h.continuous 0, h.continuous 2], fun i => by
      fin_cases i
      exacts [h.apply_zero 1, h.apply_zero 0, h.apply_zero 2], fun i => by
      fin_cases i
      exacts [h.apply_eq 1, h.apply_eq 0, h.apply_eq 2]⟩, by
    simp [Fin.sum_univ_three]
    ring⟩

/-- The product of the first two maps in place of the second one. -/
theorem IsAbelianOn.mul {c : Fin 3 → M → ℂ} (hc0 : ∀ x, c 0 x ≠ 0) {A : ι → M → ℍ[ℝ]}
    {t : Fin 3 → ℝ} (hA : IsAbelianOn e O c x₀ A t) :
    IsAbelianOn e O ![fun x => c 0 x * c 1 x, c 0, c 2] x₀ A ![t 1, t 0 - t 1, t 2] :=
  hA.of_hasAngles fun p ℓ h => ⟨![ℓ 1, fun s => ℓ 0 s - ℓ 1 s, ℓ 2], ⟨fun i => by
      fin_cases i
      exacts [h.continuous 1, (h.continuous 0).sub (h.continuous 1), h.continuous 2], fun i => by
      fin_cases i
      exacts [h.apply_zero 1, (congrArg₂ (· - ·) (h.apply_zero 0) (h.apply_zero 1)).trans
        (sub_self 0), h.apply_zero 2], fun i s => by
      fin_cases i
      · exact h.apply_eq 1 s
      · have h1 : c 0 (p s) * c 1 (p s) = c 0 (p 0) * c 1 (p 0) * exp (ℓ 0 s * I) := h.apply_eq 0 s
        have h2 : c 0 (p s) = c 0 (p 0) * exp (ℓ 1 s * I) := h.apply_eq 1 s
        refine mul_left_cancel₀ (hc0 (p s)) (h1.trans ?_)
        show _ = c 0 (p s) * (c 1 (p 0) * exp ((ℓ 0 s - ℓ 1 s : ℝ) * I))
        rw [h2, ofReal_sub, sub_mul, exp_sub]
        field_simp
      · exact h.apply_eq 2 s⟩, by
    simp [Fin.sum_univ_three]
    ring⟩

omit [Fintype ι] in
/-- The covering of the angles of other maps. -/
theorem isPreconnected_angleCover_of {c c' : Fin 3 → M → ℂ} (h : IsPreconnected (angleCover O c x₀))
    {f g : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : Continuous f) (hgf : ∀ y, f (g y) = y)
    (h1 : ∀ y x, (y, x) ∈ angleCover O c x₀ → (f y, x) ∈ angleCover O c' x₀)
    (h2 : ∀ y x, (y, x) ∈ angleCover O c' x₀ → (g y, x) ∈ angleCover O c x₀) :
    IsPreconnected (angleCover O c' x₀) := by
  have h3 : angleCover O c' x₀ = Prod.map f id '' angleCover O c x₀ := by
    ext ⟨y, x⟩
    refine ⟨fun h => ⟨(g y, x), h2 y x h, Prod.ext (hgf y) rfl⟩, ?_⟩
    rintro ⟨⟨y', x'⟩, h, hyx⟩
    exact hyx ▸ h1 y' x' h
  exact h3 ▸ h.image _ (hf.prodMap continuous_id).continuousOn

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [BoundarylessManifold J M] [T2Space M]
  [CompactSpace M]

/-- **Sums of transports for one surface.**  They vanish for an abelian connection only if `t 1` or
`2 t 0 + t 1` is one half modulo integers. -/
theorem exists_surfaceWeights {c : Fin 3 → M → ℂ} (he : IsLocalFrameOn J E ∞ e univ)
    (ht : IsTwist e q) (hc : ∀ i, ContMDiff J 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1)
    (hx₀ : x₀ ∈ O) (hOc : IsClopen O) (hO : IsPreconnected (angleCover O c x₀)) {g : G}
    (hg : ∀ x, g • x ∈ O ↔ x ∉ O) (hcg : ∀ x, c 0 (g • x) ^ 2 = c 0 x ^ 2 ∧ c 2 (g • x) = c 2 x) :
    ∃ S : WeightedPaths e G x₀ ℂ, ∀ A t, IsAbelianOn e O c x₀ A t → ∀ z x, z ^ 4 = c 0 x ^ 2 →
      1 / 2 ≤ ‖c 2 x - 1‖ → |Real.cos (Real.pi * t 1)| * |Real.cos (Real.pi * (2 * t 0 + t 1))| ≤
        ‖S.sum q A z x‖ := by
  obtain ⟨n, γ, a, w, L, h1, h2⟩ := exists_sectionWeights he ht hc hc1 hx₀ hOc hO
  let S : WeightedPaths e G x₀ ℂ := ⟨Fin n, inferInstance, γ, w, L, fun k => (h1 k).2.1,
    fun k x hx => ((h1 k).2.2.1 hx).1, fun k => (h1 k).2.2.2.1, fun k _ => (h1 k).2.2.2.2 _⟩
  have hsum : ∀ A z x, S.sum q A z x = ∑ k : Fin n, w k (z, x) • (γ k).holonomy q A x :=
    fun _ _ _ => rfl
  have hS0 : ∀ A z, ∀ x ∉ O, S.sum q A z x = 0 := fun A z x hx => by
    rw [hsum]
    exact Finset.sum_eq_zero fun k _ => smul_eq_zero_of_left ((h1 k).2.2.2.2 (z, x) fun h =>
      hx ((h1 k).2.2.1 h).2) _
  have hS : ∀ A t, IsAbelianOn e O c x₀ A t → ∀ z, ∀ x ∈ O, z ^ 4 = c 0 x ^ 2 →
      1 / 2 ≤ ‖c 2 x - 1‖ → |Real.cos (Real.pi * t 1)| * |Real.cos (Real.pi * (2 * t 0 + t 1))| ≤
        ‖S.sum q A z x‖ := fun A t ⟨v, φ, hv, hφ⟩ z x hx hz hz2 => by
    have h3 : S.sum q A z x =
        (q 1)⁻¹ * v x * φ (∑ k, w k (z, x) • exp ((∑ i, t i * a k x i : ℝ) * I)) := by
      rw [hsum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, mul_smul_comm]
      by_cases hk : x ∈ L k
      · refine congrArg (w k (z, x) • ·) ?_
        have h4 := (h1 k).1.element_eq
        obtain ⟨ℓ, hℓ, hℓa⟩ := (h1 k).1.exists_hasAngles ((h1 k).2.2.1 hk).1
        have h5 := hφ ((γ k).element • x) (by rwa [h4, one_smul])
          ((γ k).path ((h1 k).2.2.1 hk).1) ℓ hℓ
        have h6 : v ((γ k).element • x) = v x := by rw [h4, one_smul]
        simp only [hℓa, h6] at h5
        show (q (γ k).element)⁻¹ * transport ((γ k).along A x) 1 = _
        rw [h4, mul_assoc, ← h5]
        rfl
      · rw [(h1 k).2.2.2.2 (z, x) hk, zero_smul, zero_smul]
    rw [h3, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, hv, inv_one, one_mul, one_mul,
      norm_algHom]
    exact h2 z x hx hz hz2 t
  refine ⟨S.add (S.translate ht g⁻¹), fun A t hA z x hz hz2 => ?_⟩
  rw [S.sum_add]
  have hel : ∀ k, (S.path k).element = 1 := fun k => (h1 k).1.element_eq
  by_cases hx : x ∈ O
  · have h3 : (S.translate ht g⁻¹).sum q A z x = 0 := norm_eq_zero.1 (by
      rw [S.norm_sum_translate ht _ hel, inv_inv, hS0 A z _ fun h => (hg x).1 h hx, norm_zero])
    rw [h3, add_zero]
    exact hS A t hA z x hx hz hz2
  · rw [hS0 A z x hx, zero_add, S.norm_sum_translate ht _ hel, inv_inv]
    exact hS A t hA z _ ((hg x).2 hx) (by rw [(hcg x).1, hz]) (by rwa [(hcg x).2])

/-- The three maps whose fourth roots give the surfaces of a block. -/
def blockMap (c : Fin 3 → M → ℂ) : Fin 3 → M → ℂ :=
  ![fun x => c 0 x ^ 2, fun x => c 1 x ^ 2, fun x => (c 0 x * c 1 x) ^ 2]

/-- **Blocks of three conditions.**  Three sums of transports over the surfaces of a block do not
vanish together for connections near an abelian one. -/
theorem exists_blockWeights {c : Fin 3 → M → ℂ} (he : IsLocalFrameOn J E ∞ e univ)
    (ht : IsTwist e q) (hc : ∀ i, ContMDiff J 𝓘(ℝ, ℂ) ∞ (c i)) (hc1 : ∀ i x, ‖c i x‖ = 1)
    (hx₀ : x₀ ∈ O) (hOc : IsClopen O) (hO : IsPreconnected (angleCover O c x₀)) {g : G}
    (hg : ∀ x, g • x ∈ O ↔ x ∉ O)
    (hcg : ∀ x, c 0 (g • x) = c 0 x ∧ c 1 (g • x) ^ 2 = c 1 x ^ 2 ∧ c 2 (g • x) = c 2 x) :
    ∃ (S : Fin 3 → WeightedPaths e G x₀ ℂ) (ε : ℝ), 0 < ε ∧ ∀ B t, IsConnection J q B →
      IsAbelianOn e O c x₀ B t → ∀ A : Fin 3 → ι → M → ℍ[ℝ], (∀ j, IsConnection J q (A j) ∧
        ∃ u ∈ gaugeGroup J q, ∀ i y, ‖gaugeTransform e u (A j) i y - B i y‖ ≤ ε) →
      ∀ (z : Fin 3 → ℂ) (x : Fin 3 → M), (∀ j, z j ^ 4 = blockMap c j (x j) ∧
        1 / 2 ≤ ‖c 2 (x j) - 1‖) → ∃ j, (S j).sum q (A j) (z j) (x j) ≠ 0 := by
  have hc0 : ∀ i x, c i x ≠ 0 := fun i x => norm_ne_zero_iff.1 (by simp [hc1])
  obtain ⟨S₀, h0⟩ := exists_surfaceWeights he ht hc hc1 hx₀ hOc hO hg
    fun x => ⟨by rw [(hcg x).1], (hcg x).2.2⟩
  have hs : IsPreconnected (angleCover O ![c 1, c 0, c 2] x₀) :=
    isPreconnected_angleCover_of hO (f := fun y => ![y 1, y 0, y 2])
      (g := fun y => ![y 1, y 0, y 2])
      (continuous_pi fun i => by fin_cases i <;> exact continuous_apply _)
      (fun y => by ext i; fin_cases i <;> rfl)
      (fun y x h => ⟨h.1, fun i => by fin_cases i; exacts [h.2 1, h.2 0, h.2 2]⟩)
      fun y x h => ⟨h.1, fun i => by fin_cases i; exacts [h.2 1, h.2 0, h.2 2]⟩
  have hm : IsPreconnected (angleCover O ![fun x => c 0 x * c 1 x, c 0, c 2] x₀) :=
    isPreconnected_angleCover_of hO (f := fun y => ![y 0 + y 1, y 0, y 2])
      (g := fun y => ![y 1, y 0 - y 1, y 2])
      (continuous_pi fun i => by
        fin_cases i
        exacts [(continuous_apply 0).add (continuous_apply 1), continuous_apply 0,
          continuous_apply 2])
      (fun y => by ext i; fin_cases i <;> simp)
      (fun y x h => ⟨h.1, fun i => by
        fin_cases i
        · show c 0 x * c 1 x = c 0 x₀ * c 1 x₀ * exp ((y 0 + y 1 : ℝ) * I)
          rw [h.2 0, h.2 1, ofReal_add, add_mul, exp_add]
          ring
        exacts [h.2 0, h.2 2]⟩)
      fun y x h => ⟨h.1, fun i => by
        fin_cases i
        · exact h.2 1
        · have h1 : c 0 x * c 1 x = c 0 x₀ * c 1 x₀ * exp (y 0 * I) := h.2 0
          have h2 : c 0 x = c 0 x₀ * exp (y 1 * I) := h.2 1
          refine mul_left_cancel₀ (hc0 0 x) (h1.trans ?_)
          show _ = c 0 x * (c 1 x₀ * exp ((y 0 - y 1 : ℝ) * I))
          rw [h2, ofReal_sub, sub_mul, exp_sub]
          field_simp
        · exact h.2 2⟩
  obtain ⟨S₁, h1⟩ := exists_surfaceWeights (c := ![c 1, c 0, c 2]) he ht
    (fun i => by fin_cases i; exacts [hc 1, hc 0, hc 2])
    (fun i => by fin_cases i; exacts [hc1 1, hc1 0, hc1 2]) hx₀ hOc hs hg
    fun x => ⟨(hcg x).2.1, (hcg x).2.2⟩
  obtain ⟨S₂, h2⟩ := exists_surfaceWeights (c := ![fun x => c 0 x * c 1 x, c 0, c 2]) he ht
    (fun i => by
      fin_cases i
      exacts [contDiff_mul.contMDiff.comp ((hc 0).prodMk_space (hc 1)), hc 0, hc 2])
    (fun i => by
      fin_cases i
      exacts [fun x => by simp [hc1], hc1 0, hc1 2]) hx₀ hOc hm hg
    fun x => ⟨by simp only [Matrix.cons_val_zero, mul_pow, hcg], (hcg x).2.2⟩
  obtain ⟨δ, hδ, hcos⟩ := exists_cos_bound
  let S : Fin 3 → WeightedPaths e G x₀ ℂ := ![S₀, S₁, S₂]
  choose C hC0 hC using fun j => (S j).exists_norm_sum_sub_le ht.norm_eq_one
    (isCompact_closedBall (0 : ℂ) 1)
  have hCs : 0 < ∑ j, C j + 1 := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC0 j
    positivity
  refine ⟨S, δ / (∑ j, C j + 1), div_pos hδ hCs, fun B t hB hBt A hA z x hzx => ?_⟩
  by_contra! h
  have key : ∀ j, ‖(S j).sum q B (z j) (x j)‖ < δ := fun j => by
    obtain ⟨hAj, u, hu, hAu⟩ := hA j
    have hu' := hAj.gaugeTransform ht he hu
    have h3 := hC j _ B (fun i => (hu' i).1.continuous) (fun i => (hu' i).2.1)
      (fun i => (hB i).1.continuous) (fun i => (hB i).2.1) _ (div_pos hδ hCs).le hAu (z j) (by
        have h4 : ‖blockMap c j (x j)‖ = 1 := by fin_cases j <;> simp [blockMap, hc1]
        rw [← (hzx j).1, norm_pow] at h4
        exact mem_closedBall_zero_iff.2
          ((pow_eq_one_iff_of_nonneg (norm_nonneg _) four_ne_zero).1 h4).le) (x j)
    rw [(S j).sum_gaugeTransform ht he hAj hu, h j, mul_zero, zero_mul, zero_sub, norm_neg] at h3
    refine h3.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hCs, mul_comm]
    exact mul_lt_mul_of_pos_left ((Finset.single_le_sum (fun j _ => hC0 j)
      (Finset.mem_univ j)).trans_lt (lt_add_one _)) hδ
  rcases hcos (t 0) (t 1) with h3 | h3 | h3
  · exact (h3.trans (h0 B t hBt (z 0) (x 0) (hzx 0).1 (hzx 0).2)).not_gt (key 0)
  · exact (h3.trans (h1 B _ hBt.swap (z 1) (x 1) (hzx 1).1 (hzx 1).2)).not_gt (key 1)
  · refine (h3.trans (Eq.trans_le ?_ (h2 B _ (hBt.mul (hc0 0)) (z 2) (x 2) (hzx 2).1
      (hzx 2).2))).not_gt (key 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 3
    ring

end FurtherProofs.PropertyP
