/-
Stacked knots: the pictures of the proofs and the official relation.
-/
import Canon.Lemmas.Kontsevich.Sum.Stacked
import Canon.Published2.KontsevichIntegral.StackedSum

/-!
# Knots stacked one above the other

The official `Published2.KontsevichIntegral.IsStackedSum` says that a knot `K` is the connected sum
of the knots `K₁` and `K₂`, drawn with `K₂` above the height `h` and `K₁` below it.  The proofs read
the same position off from the pictures of the three knots, which record the edges between the
critical points of the height and no parametrisation: this is `Picture.IsSum`.  The pictures of
Morse knots in the official position are in this relation.

## Main results

* `Published2.Links.StackedSum.exists_isSum`: the pictures of stacked Morse knots.
* `Published2.Links.StackedSum.isStackedSum_iff`: the official relation in terms of
  `Kontsevich.Invariance.IsStacked`, from which the proofs get the pictures.
-/

open Set

namespace Published2.Links.StackedSum

open _root_.Kontsevich _root_.Kontsevich.Invariance Published2.KontsevichIntegral

variable {K₁ K₂ K : Knot3} {h : ℝ}

/-- Two knots with the same points on an interval of parameters have there the same heights and the
same derivatives of the height. -/
private theorem deriv_height_eq {K K' : Knot3} {a b : ℝ} (hab : a < b)
    (he : ∀ t ∈ Icc a b, K 0 t = K' 0 t) {t : ℝ} (ht : t ∈ Icc a b) :
    deriv (K.height 0) t = deriv (K'.height 0) t := by
  have hd : ∀ J : Knot3, DifferentiableAt ℝ (J.height 0) t := fun J =>
    ((J.contDiff_height 0).differentiable (by simp)) t
  rw [← (hd K).derivWithin (uniqueDiffOn_Icc hab t ht),
    ← (hd K').derivWithin (uniqueDiffOn_Icc hab t ht)]
  exact derivWithin_congr (fun x hx => height_eq_of_eq (he x hx)) (height_eq_of_eq (he t ht))

/-- **Stacked knots agree.**  The official relation between three knots holds exactly when they are
stacked in the sense of the proofs, which name the two arcs of parameters and the critical points of
the cap and of the cup. -/
theorem isStackedSum_iff :
    IsStackedSum h K₁ K₂ K ↔ ∃ α β γ₁ γ₂, IsStacked K₁ K₂ K α β γ₁ γ₂ h := by
  constructor
  · rintro ⟨a, b, hab, hba, hK₂, hK₁, hup, hlow, ⟨γ₁, ⟨hγ₁, hγ₁'⟩, huniq₁⟩, γ₂, ⟨hγ₂, hγ₂'⟩, huniq₂⟩
    have hge : ∀ J : Knot3, (∀ t ∈ Ioo a b, h < J.height 0 t) → ∀ t ∈ Icc a b, h ≤ J.height 0 t :=
      fun J hJ t ht => by
        rw [← closure_Ioo hab.ne] at ht
        exact closure_minimal (fun x hx => (hJ x hx).le)
          (isClosed_le continuous_const (J.contDiff_height 0).continuous) ht
    have hle : ∀ J : Knot3, (∀ t ∈ Ioo b (a + 2 * Real.pi), J.height 0 t < h) →
        ∀ t ∈ Icc b (a + 2 * Real.pi), J.height 0 t ≤ h := fun J hJ t ht => by
      rw [← closure_Ioo hba.ne] at ht
      exact closure_minimal (fun x hx => (hJ x hx).le)
        (isClosed_le (J.contDiff_height 0).continuous continuous_const) ht
    have hends : ∀ J : Knot3, (∀ t ∈ Ioo a b, h < J.height 0 t) →
        (∀ t ∈ Ioo b (a + 2 * Real.pi), J.height 0 t < h) →
        J.height 0 a = h ∧ J.height 0 b = h ∧ J.height 0 (a + 2 * Real.pi) = h := fun J h1 h2 => by
      have e := J.periodic_height 0 a
      have h3 := hge J h1 a (left_mem_Icc.2 hab.le)
      have h4 := hge J h1 b (right_mem_Icc.2 hab.le)
      have h5 := hle J h2 b (left_mem_Icc.2 hba.le)
      have h6 := hle J h2 (a + 2 * Real.pi) (right_mem_Icc.2 hba.le)
      exact ⟨by linarith, by linarith, by linarith⟩
    have e₁ := hends K₁ (fun t ht => (hup t ht).1) fun t ht => (hlow t ht).1
    have e₂ := hends K₂ (fun t ht => (hup t ht).2) fun t ht => (hlow t ht).2
    obtain ⟨x₁, hx₁, hx₁'⟩ := exists_deriv_eq_zero hab
      (K₁.contDiff_height 0).continuous.continuousOn (e₁.1.trans e₁.2.1.symm)
    obtain ⟨x₂, hx₂, hx₂'⟩ := exists_deriv_eq_zero hba
      (K₂.contDiff_height 0).continuous.continuousOn (e₂.2.1.trans e₂.2.2.symm)
    obtain rfl := huniq₁ x₁ ⟨Ioo_subset_Icc_self hx₁, hx₁'⟩
    obtain rfl := huniq₂ x₂ ⟨Ioo_subset_Icc_self hx₂, hx₂'⟩
    exact ⟨a, b, x₁, x₂,
      { lt := hab
        lt_period := hba
        eq_upper := hK₂
        eq_lower := hK₁
        deriv_upper := fun t ht => deriv_height_eq hab hK₂ ht
        deriv_lower := fun t ht => deriv_height_eq hba hK₁ ht
        upper_gt := fun t ht => (hup t ht).2
        upper_ge := hge K₂ fun t ht => (hup t ht).2
        upper_le := hle K₂ fun t ht => (hlow t ht).2
        lower_lt := fun t ht => (hlow t ht).1
        lower_le := hle K₁ fun t ht => (hlow t ht).1
        lower_ge := hge K₁ fun t ht => (hup t ht).1
        cup_mem := hx₂
        cup_deriv := hx₂'
        cup_crit := fun t ht ht' => huniq₂ t ⟨ht, ht'⟩
        cap_mem := hx₁
        cap_deriv := hx₁'
        cap_crit := fun t ht ht' => huniq₁ t ⟨ht, ht'⟩ }⟩
  · rintro ⟨a, b, γ₁, γ₂, hS⟩
    have hlt : ∀ t ∈ Ioo b (a + 2 * Real.pi), K₂.height 0 t < h := fun t ht => by
      refine (hS.upper_le t (Ioo_subset_Icc_self ht)).lt_of_ne fun he => ?_
      have hmax : IsLocalMax (K₂.height 0) t := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
        exact he ▸ hS.upper_le x hx
      have hb : K₂.height 0 b = h := (hS.upper_le b (left_mem_Icc.2 hS.lt_period.le)).antisymm
        (hS.upper_ge b (right_mem_Icc.2 hS.lt.le))
      obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero ht.1
        (K₂.contDiff_height 0).continuous.continuousOn (hb.trans he.symm)
      exact hx.2.ne ((hS.cup_crit x ⟨hx.1.le, (hx.2.trans ht.2).le⟩ hx').trans
        (hS.cup_crit t (Ioo_subset_Icc_self ht) hmax.deriv_eq_zero).symm)
    have hgt : ∀ t ∈ Ioo a b, h < K₁.height 0 t := fun t ht => by
      refine (hS.lower_ge t (Ioo_subset_Icc_self ht)).lt_of_ne fun he => ?_
      have hmin : IsLocalMin (K₁.height 0) t := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
        exact he ▸ hS.lower_ge x hx
      have hb : K₁.height 0 b = h := (hS.lower_le b (left_mem_Icc.2 hS.lt_period.le)).antisymm
        (hS.lower_ge b (right_mem_Icc.2 hS.lt.le))
      obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero ht.2
        (K₁.contDiff_height 0).continuous.continuousOn (he.symm.trans hb.symm)
      exact hx.1.ne' ((hS.cap_crit x ⟨(ht.1.trans hx.1).le, hx.2.le⟩ hx').trans
        (hS.cap_crit t (Ioo_subset_Icc_self ht) hmin.deriv_eq_zero).symm)
    exact ⟨a, b, hS.lt, hS.lt_period, hS.eq_upper, hS.eq_lower,
      fun t ht => ⟨hgt t ht, hS.upper_gt t ht⟩, fun t ht => ⟨hS.lower_lt t ht, hlt t ht⟩,
      ⟨γ₁, ⟨Ioo_subset_Icc_self hS.cap_mem, hS.cap_deriv⟩, fun t ht => hS.cap_crit t ht.1 ht.2⟩,
      γ₂, ⟨Ioo_subset_Icc_self hS.cup_mem, hS.cup_deriv⟩, fun t ht => hS.cup_crit t ht.1 ht.2⟩

/-- **Pictures of stacked knots.**  If the Morse knot `K` is officially the sum of the Morse knots
`K₁` and `K₂`, stacked with `K₂` above the height `h` and `K₁` below it, then the three knots have
pictures `M`, `L` and `U` such that `M` is the sum of `U` and `L` along this level in the sense of
the proofs. -/
theorem exists_isSum (hS : IsStackedSum h K₁ K₂ K) (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse)
    (hK : K.IsMorse) : ∃ (M U L : Picture) (p q : ℕ), M.Presents K ∧ U.Presents K₂ ∧
      L.Presents K₁ ∧ M.IsSum U L p q h := by
  obtain ⟨a, b, γ₁, γ₂, hS⟩ := isStackedSum_iff.1 hS
  obtain ⟨M, U, L, p, q, hM, hU, hL, -, -, -, h⟩ := hS.exists_isSum h₁ h₂ hK
  exact ⟨M, U, L, p, q, hM, hU, hL, h⟩

end Published2.Links.StackedSum
