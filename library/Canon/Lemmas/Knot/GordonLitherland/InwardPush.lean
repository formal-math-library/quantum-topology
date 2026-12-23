/-
Transfer linking numbers of the components of a link on a spanning surface.
-/
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.SphereTangents
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.GordonLitherland.Transfer

/-!
# The double push-off of the edge and the push-off into the surface

Along a component `Lⱼ` of the edge of a spanning surface a field `v` that points into the surface
and is not tangent to the link determines the unit normal `Lⱼ' × v / ‖Lⱼ' × v‖`, which is
periodic.  Turning it towards `v` in the plane normal to the edge shows that both normal push-offs
link every component as the push-off along `v` does.

## Main results

* `Knot.eq_smul_cross_of_inner_eq_zero`: a vector normal to two vectors is along their product.
* `Knot.Link.IsSpanningSurface.exists_transferLinkingNumber`: the numbers `lk (Lᵢ, τ Lⱼ)`.
* `Knot.Link.IsSpanningSurface.exists_periodic_isNormalAlong`: the periodic normal along the edge.
* `Knot.Link.IsSpanningSurface.eventually_transferLinkingNumber_eq`:
  `lk (Lᵢ, τ Lⱼ) = 2 lk (Lᵢ, Lⱼ + ε v)`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

namespace Knot

/-- The cross product of two vectors, the second not a multiple of the first, is not zero. -/
theorem inner_cross_self_pos {T v : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (hv : ∀ c : ℝ, v ≠ c • T) :
    0 < ⟪cross T v, cross T v⟫_ℝ := by
  have h1 : ⟪T, normalPart T v⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_normalPart hT]
  rw [← cross_normalPart, inner_cross_cross, h1, zero_pow two_ne_zero, sub_zero]
  exact mul_pos (real_inner_self_pos.2 hT) (real_inner_self_pos.2 (normalPart_ne_zero hv))

/-- A vector normal to two vectors is a multiple of their cross product. -/
theorem eq_smul_cross_of_inner_eq_zero {T v a : EuclideanSpace ℝ (Fin 3)}
    (hne : ⟪cross T v, cross T v⟫_ℝ ≠ 0)
    (h₁ : ⟪a, T⟫_ℝ = 0) (h₂ : ⟪a, v⟫_ℝ = 0) :
    a = (⟪a, cross T v⟫_ℝ / ⟪cross T v, cross T v⟫_ℝ) • cross T v := by
  have hsq := inner_cross_sq T v a
  have h2' : ⟪v, a⟫_ℝ = 0 := by rw [real_inner_comm, h₂]
  rw [h₁, h2'] at hsq
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_sub_self, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm a (cross T v)]
  have hcc := inner_cross_cross T v
  field_simp
  linear_combination (-1 : ℝ) * hsq - ⟪a, a⟫_ℝ * (-hcc)

/-- The expansion of a vector along two vectors and their cross product. -/
theorem inner_cross_self_smul (T w v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross T w, cross T w⟫_ℝ • v = ⟪cross T w, v⟫_ℝ • cross T w +
      ((⟪w, w⟫_ℝ * ⟪v, T⟫_ℝ - ⟪T, w⟫_ℝ * ⟪v, w⟫_ℝ) • T +
        (⟪T, T⟫_ℝ * ⟪v, w⟫_ℝ - ⟪T, w⟫_ℝ * ⟪v, T⟫_ℝ) • w) := by
  ext k
  simp only [inner_eq_three]
  fin_cases k <;> simp [cross] <;> ring

namespace Link.IsSpanningSurface

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The link lies in its spanning surface. -/
theorem apply_mem (hF : L.IsSpanningSurface F) (i : Fin n) (t : ℝ) : L i t ∈ F :=
  (hF.2.2.2 _ (mem_iUnion.2 ⟨i, t, rfl⟩)).mem (mem_iUnion.2 ⟨i, t, rfl⟩)

/-- The velocity of the link is tangent to its spanning surface. -/
theorem deriv_mem_tangentConeAt (hF : L.IsSpanningSurface F) (i : Fin n) (t : ℝ) :
    deriv (L i) t ∈ tangentConeAt ℝ F (L i t) :=
  BallCurve.hasDerivAt_mem_tangentConeAt
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt fun s => hF.apply_mem i s

/-- Two components of the edge of a spanning surface have a transfer linking number. -/
theorem exists_transferLinkingNumber (hF : L.IsSpanningSurface F) :
    ∃ m : Fin n → Fin n → ℤ,
      (∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j)) ∧
      ∀ i j k, IsTransferLinkingNumber F (L i) (L j) k → k = m i j := by
  choose m hm using fun i j => exists_isTransferLinkingNumber hF.1 hF.2.2.1 hF.2.2.2
    (L.contDiff i) (L.periodic i) (hF.apply_mem i) (L.contDiff j) (L.periodic j) (hF.apply_mem j)
  exact ⟨m, hm, fun i j k hk => (hm i j).unique hF.2.2.1 hF.2.2.2 (hF.apply_mem j) hk⟩

/-- A field that points into the surface along a component of the edge makes the normal
`L' × v / ‖L' × v‖`, a periodic unit normal field along the component. -/
theorem exists_periodic_isNormalAlong (hF : L.IsSpanningSurface F) (j : Fin n) {v : ℝ →
    EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hvper : Function.Periodic v (2 * Real.pi))
    (hin : ∀ t, v t ∈ posTangentConeAt F (L j t) ∧ ∀ c : ℝ, v t ≠ c • deriv (L j) t) :
    ∃ μ, IsTransferLinkingNumber.IsNormalAlong F (L j) μ ∧ Function.Periodic μ (2 * Real.pi) ∧
      ∀ t, ⟪μ t, deriv (L j) t⟫_ℝ = 0 ∧ ⟪μ t, v t⟫_ℝ = 0 ∧
        μ t = ‖cross (deriv (L j) t) (v t)‖⁻¹ • cross (deriv (L j) t) (v t) := by
  set μ := fun t => ‖cross (deriv (L j) t) (v t)‖⁻¹ • cross (deriv (L j) t) (v t) with hμ
  have hpos : ∀ t, 0 < ⟪cross (deriv (L j) t) (v t), cross (deriv (L j) t) (v t)⟫_ℝ :=
    fun t => inner_cross_self_pos (L.deriv_ne_zero j t) (hin t).2
  have hne : ∀ t, ‖cross (deriv (L j) t) (v t)‖ ≠ 0 := fun t h => by
    simpa [real_inner_self_eq_norm_sq, h] using hpos t
  have hc : ContDiff ℝ ∞ fun t => cross (deriv (L j) t) (v t) :=
    contDiff_cross ((contDiff_infty_iff_deriv.1 (L.contDiff j)).2) hv
  have hμsm : ContDiff ℝ ∞ μ :=
    ((hc.norm ℝ fun t => norm_ne_zero_iff.1 (hne t)).inv hne).smul hc
  have hμper : Function.Periodic μ (2 * Real.pi) := fun t => by
    have hd : deriv (L j) (t + 2 * Real.pi) = deriv (L j) t := by
      rw [← deriv_comp_add_const]
      exact congrFun (congrArg deriv (funext fun s => L.periodic j s)) t
    simp only [hμ, hd, hvper t]
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hF.2.2.1 hF.2.2.2 (L.contDiff j) (hF.apply_mem j)
  have hsign : ∀ t, ν t = μ t ∨ ν t = -μ t := fun t => by
    have h := eq_smul_cross_of_inner_eq_zero (hpos t).ne'
      ((hν.2 t).2 _ (hF.deriv_mem_tangentConeAt j t))
      ((hν.2 t).2 _ (tangentConeAt_mono_field (hin t).1))
    set c := ⟪ν t, cross (deriv (L j) t) (v t)⟫_ℝ /
      ⟪cross (deriv (L j) t) (v t), cross (deriv (L j) t) (v t)⟫_ℝ
    have h1 : |c| * ‖cross (deriv (L j) t) (v t)‖ = 1 := by
      rw [← Real.norm_eq_abs, ← norm_smul, ← h, (hν.2 t).1]
    have hcn : ∀ σ : ℝ, σ * ‖cross (deriv (L j) t) (v t)‖ = 1 →
        σ = ‖cross (deriv (L j) t) (v t)‖⁻¹ := fun σ hσ => eq_inv_of_mul_eq_one_left hσ
    rcases le_total 0 c with h0 | h0
    · rw [abs_of_nonneg h0] at h1
      left
      simp only [hμ]
      rw [← hcn _ h1]
      exact h
    · rw [abs_of_nonpos h0] at h1
      right
      simp only [hμ]
      rw [← hcn _ h1, neg_smul, neg_neg]
      exact h
  have hunit : ∀ t ∈ (univ : Set ℝ), ‖μ t‖ = 1 := fun t _ => by
    simp only [hμ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne t)]
  have hall : ν = μ ∨ ν = -μ := by
    rcases hsign 0 with h0 | h0
    · exact Or.inl (funext fun t => eqOn_of_eq_or_eq_neg isPreconnected_univ
        hμsm.continuous.continuousOn hν.1.continuous.continuousOn hunit
        (fun s _ => hsign s) (mem_univ (0 : ℝ)) h0 (mem_univ t))
    · refine Or.inr (funext fun t => eqOn_of_eq_or_eq_neg (f := -μ) isPreconnected_univ
        hμsm.continuous.neg.continuousOn hν.1.continuous.continuousOn
        (fun s hs => by simp [hunit s hs]) (fun s _ => ?_) (mem_univ (0 : ℝ)) h0 (mem_univ t))
      rcases hsign s with h | h
      · exact Or.inr (by simp [h])
      · exact Or.inl h
  refine ⟨μ, ?_, hμper, fun t => ⟨?_, ?_, rfl⟩⟩
  · rcases hall with rfl | rfl
    · exact hν
    · simpa using hν.neg
  · simp only [hμ, inner_smul_left, inner_cross_left, mul_zero]
  · simp only [hμ, inner_smul_left, inner_cross_right, mul_zero]

/-- The transfer linking number of two components of the edge is twice the linking number of the
first with the push-off of the second into the surface. -/
theorem eventually_transferLinkingNumber_eq (hF : L.IsSpanningSurface F) {i j : Fin n} {m : ℤ}
    (hm : IsTransferLinkingNumber F (L i) (L j) m) {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ k, ContDiff ℝ ∞ (v k) ∧ Function.Periodic (v k) (2 * Real.pi))
    (hin : ∀ k t, v k t ∈ posTangentConeAt F (L k t) ∧ ∀ c : ℝ, v k t ≠ c • deriv (L k) t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      m = 2 * curveLinkingNumber (L i) (fun t => L j t + ε • v j t) := by
  obtain ⟨μ, hμn, hμper, hμ⟩ :=
    hF.exists_periodic_isNormalAlong j (hv j).1 (hv j).2 (hin j)
  -- turning a normal field to the inward field does not change the linking number
  have key : ∀ ν : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ ν → Function.Periodic ν (2 * Real.pi)
      →
      (∀ t, ‖ν t‖ = 1 ∧ ⟪ν t, deriv (L j) t⟫_ℝ = 0 ∧ ⟪ν t, v j t⟫_ℝ = 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber (L i) (fun t => L j (2 * t) + ε • ν (2 * t)) =
        2 * curveLinkingNumber (L i) (fun t => L j t + ε • v j t) := by
    intro ν hν hνper hνt
    set w : ℝ → Fin n → ℝ → (EuclideanSpace ℝ (Fin 3)) :=
      fun u k t => if k = j then (1 - u) • v j t + u • ν t else v k t with hw
    have hwj : ∀ u t, w u j t = (1 - u) • v j t + u • ν t := fun u t => if_pos rfl
    have hwsm : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 k p.2 := fun k => by
      simp only [hw]
      split_ifs with h
      · exact ((contDiff_const.sub contDiff_fst).smul ((hv j).1.comp contDiff_snd)).add
          (contDiff_fst.smul (hν.comp contDiff_snd))
      · exact (hv k).1.comp contDiff_snd
    obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k) (v := w)
      Real.two_pi_pos (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
      (fun k => (hwsm k).of_le ENat.LEInfty.out) (fun _ => L.periodic)
      (fun u k t => by
        simp only [hw]
        split_ifs with h
        · rw [(hv j).2 t, hνper t]
        · rw [(hv k).2 t])
      (fun _ _ _ _ _ _ h => L.injective h)
      (fun u _ k t => (LinearIndependent.pair_iff' (L.deriv_ne_zero k t)).2 fun c h => by
        by_cases hk : k = j
        · subst hk
          rw [hwj] at h
          have h0 : u = 0 := by
            have := congrArg (fun x => ⟪x, ν t⟫_ℝ) h
            simp only [inner_smul_left, inner_add_left, RCLike.conj_to_real,
              real_inner_comm (ν t) (deriv (L k) t), real_inner_comm (ν t) (v k t), (hνt t).2.1,
              (hνt t).2.2, real_inner_self_eq_norm_sq, (hνt t).1] at this
            linarith
          exact (hin k t).2 c (by simpa [h0] using h.symm)
        · exact (hin k t).2 c (by simpa [hw, hk] using h.symm))
    have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hne : ∀ u s t, L i s ≠ L j t + ε • w (Real.smoothTransition u) j t := fun u s t h => by
      have := ((hband _ (hσ u)).1 i j s t 0 ε (by simpa using hδ.le)
        (abs_le.2 ⟨by linarith [hε.1], hε.2.le⟩) (by simpa using h)).2.1
      linarith [hε.1]
    have hfam := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
      (g₂ := fun u t => L j t + ε • w (Real.smoothTransition u) j t)
      (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
      ((((L.contDiff j).comp contDiff_snd).add (((hwsm j).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).const_smul
          ε)).of_le ENat.LEInfty.out)
      (fun _ => L.periodic i) (fun u t => by
        simp only [hwj, (hv j).2 t, hνper t, L.periodic j t]) hne 0 1
    simp only [hwj, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self,
      one_smul, zero_smul, add_zero, zero_add] at hfam
    have hc : ContDiff ℝ 1 fun t => L j t + ε • ν t :=
      ((L.contDiff j).add (hν.const_smul ε)).of_le ENat.LEInfty.out
    have hper : Function.Periodic (fun t => L j t + ε • ν t) (2 * Real.pi) := fun t => by
      simp only [L.periodic j t, hνper t]
    have hne1 : ∀ s t, L i s ≠ L j t + ε • ν t := fun s t => by
      simpa [hwj] using hne 1 s t
    obtain ⟨k, hk⟩ :=
      Knot.exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out) hc (L.periodic i)
          hper hne1
    rw [Link.curveLinkingNumber_eq_of_linkingIntegral_eq (hfam.trans hk),
      Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 2 * k) ?_]
    have h2 := linkingIntegral_comp_int_mul_right ((L.contDiff i).of_le ENat.LEInfty.out) hc hper
        hne1 2
    push_cast at h2 ⊢
    rw [h2, hk]
    ring
  obtain ⟨ν, hν, hev⟩ := hm
  have hnu : ν = μ ∨ ν = -μ :=
    hμn.eq_or_eq_neg hF.2.2.1 hF.2.2.2 (hF.apply_mem j) hν
  have hνper : Function.Periodic ν (2 * Real.pi) := by
    rcases hnu with rfl | rfl
    · exact hμper
    · exact fun t => by simp [hμper t]
  have hνt : ∀ t, ⟪ν t, deriv (L j) t⟫_ℝ = 0 := fun t =>
    (hν.2 t).2 _ (hF.deriv_mem_tangentConeAt j t)
  have hνv : ∀ t, ⟪ν t, v j t⟫_ℝ = 0 := fun t =>
    (hν.2 t).2 _ (tangentConeAt_mono_field (hin j t).1)
  filter_upwards [hev, key ν hν.1 hνper (fun t => ⟨(hν.2 t).1, hνt t, hνv t⟩),
    key (-ν) hν.1.neg (fun t => by simp [hνper t])
      (fun t => ⟨by simp [(hν.2 t).1], by simp [hνt t], by simp [hνv t]⟩)] with ε h h₁ h₂
  simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg] at h₂
  rw [h₁, h₂] at h
  omega

end Link.IsSpanningSurface

end Knot
