/-
Two Morse knots presented by one picture differ by a change of parameter.
-/
import Canon.Lemmas.Kontsevich.Invariance.Unroll
import Canon.Lemmas.Analysis.MorseReparam

/-!
# Knots presented by one picture

A picture records, for each edge, the position of its point at each height.  Two Morse knots
presented by the same picture therefore have the same image, and more is true: the second is the
first one run through by an increasing diffeomorphism of the line that commutes with the period.
The change of parameter carries the arc number `j` of one knot to the arc number `j` of the
other, matching heights.  Inside an arc it is the composite of the height of one knot with the
inverse of the height of the other; at a critical point both heights are, by the Morse lemma in
one variable, the critical value plus or minus the square of a coordinate, and the change of
parameter is the composite of one coordinate with the inverse of the other.

## Main definitions

* `Kontsevich.Invariance.ArcMatch`: a parameter of one knot and a parameter of the other lie on
  closed arcs of the same number and have the same height.

## Main statements

* `Kontsevich.Invariance.Picture.PresentsBy.exists_reparam`: two Morse knots presented by one
  picture differ by a smooth change of parameter with positive derivative that commutes with
  the period.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

variable {K K' : Knot3} {M : Picture} {s s' : Fin (M.c + 1) → ℝ}

/-- The parameter `x` of the knot `K` matches the parameter `t` of the knot `K'`, the critical
parameters of the two knots being `s` and `s'`: for some `j` the parameter `t` lies on the closed
arc number `j` of `K'`, the parameter `x` on the closed arc number `j` of `K`, and the two points
have the same height. -/
def ArcMatch (K K' : Knot3) {c : ℕ} (s s' : Fin (c + 1) → ℝ) (t x : ℝ) : Prop :=
  ∃ j : ℤ, t ∈ Icc (unroll s' j) (unroll s' (j + 1)) ∧
    x ∈ Icc (unroll s j) (unroll s (j + 1)) ∧ K.height 0 x = K'.height 0 t

namespace Picture.PresentsBy

/-- Every parameter of one of two knots presented by one picture is matched by a parameter of
the other. -/
theorem exists_arcMatch (hP : M.PresentsBy K s) (hP' : M.PresentsBy K' s') (t : ℝ) :
    ∃ x, ArcMatch K K' s s' t x := by
  obtain ⟨j, hj1, hj2⟩ := exists_unroll_le_lt hP'.strictMono hP'.last hP'.c_ne_zero t
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
  have ht : t ∈ Icc (unroll s' j) (unroll s' (j + 1)) := ⟨hj1, hj2.le⟩
  obtain ⟨x, hx, hxt⟩ :=
    (hP.bijOn_height_unroll he).surjOn ((hP'.bijOn_height_unroll he).mapsTo ht)
  exact ⟨x, j, ht, hx, hxt⟩

/-- A parameter of one of two knots presented by one picture is matched by only one parameter of
the other. -/
theorem arcMatch_unique (hP : M.PresentsBy K s) (hP' : M.PresentsBy K' s') {t x₁ x₂ : ℝ}
    (h₁ : ArcMatch K K' s s' t x₁) (h₂ : ArcMatch K K' s s' t x₂) : x₁ = x₂ := by
  obtain ⟨j₁, ht₁, hx₁, e₁⟩ := h₁
  obtain ⟨j₂, ht₂, hx₂, e₂⟩ := h₂
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂ x₁ x₂
  · exact (this j₂ ht₂ hx₂ e₂ j₁ ht₁ hx₁ e₁ (le_of_not_ge hle)).symm
  have hmono := strictMono_unroll hP.strictMono hP.last hP.c_ne_zero
  have hmono' := strictMono_unroll hP'.strictMono hP'.last hP'.c_ne_zero
  rcases hle.eq_or_lt with rfl | hlt
  · obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j₁
    exact (hP.bijOn_height_unroll he).injOn hx₁ hx₂ (e₁.trans e₂.symm)
  · -- the parameter is the critical parameter between the two arcs
    have h1 : unroll s' (j₁ + 1) ≤ unroll s' j₂ := hmono'.monotone (by omega)
    have htj : t = unroll s' (j₁ + 1) := le_antisymm ht₁.2 (h1.trans ht₂.1)
    have hj : j₂ = j₁ + 1 := by
      by_contra hne
      have h2 : unroll s' (j₁ + 1) < unroll s' j₂ := hmono' (by omega)
      linarith [ht₁.2, ht₂.1]
    subst hj
    obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j₁
    obtain ⟨e', he'⟩ := exists_edge_eq_emod hP.c_ne_zero (j₁ + 1)
    have hx₁' : x₁ = unroll s (j₁ + 1) :=
      (hP.bijOn_height_unroll he).injOn hx₁ (right_mem_Icc.2 (hmono (by omega)).le)
        (by rw [e₁, htj, hP.height_unroll_eq hP'])
    have hx₂' : x₂ = unroll s (j₁ + 1) :=
      (hP.bijOn_height_unroll he').injOn hx₂ (left_mem_Icc.2 (hmono (by omega)).le)
        (by rw [e₂, htj, hP.height_unroll_eq hP'])
    rw [hx₁', hx₂']

/-- Matching parameters of two knots presented by one picture stay matching a period later. -/
theorem arcMatch_add_two_pi (hP : M.PresentsBy K s) {t x : ℝ}
    (h : ArcMatch K K' s s' t x) :
    ArcMatch K K' s s' (t + 2 * Real.pi) (x + 2 * Real.pi) := by
  obtain ⟨j, ht, hx, e⟩ := h
  have hj : j + (M.c : ℤ) + 1 = j + 1 + (M.c : ℤ) := by ring
  refine ⟨j + M.c, ?_, ?_, ?_⟩
  · rw [hj, unroll_add_natCast s' hP.c_ne_zero, unroll_add_natCast s' hP.c_ne_zero]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [hj, unroll_add_natCast s hP.c_ne_zero, unroll_add_natCast s hP.c_ne_zero]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [K.periodic_height 0, K'.periodic_height 0]
    exact e

/-- Points of two knots presented by one picture at matching parameters, the one inside an arc,
are equal. -/
theorem apply_eq_of_height_eq (hP : M.PresentsBy K s) (hP' : M.PresentsBy K' s') {j : ℤ}
    {t x : ℝ} (ht : t ∈ Ioo (unroll s' j) (unroll s' (j + 1)))
    (hx : x ∈ Icc (unroll s j) (unroll s (j + 1))) (h : K.height 0 x = K'.height 0 t) :
    K' 0 t = K 0 x := by
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
  have hab : unroll s j ≤ unroll s (j + 1) :=
    (strictMono_unroll hP.strictMono hP.last hP.c_ne_zero).monotone (by omega)
  have hab' : unroll s' j ≤ unroll s' (j + 1) :=
    (strictMono_unroll hP'.strictMono hP'.last hP'.c_ne_zero).monotone (by omega)
  have hx' : x ∈ Ioo (unroll s j) (unroll s (j + 1)) :=
    ⟨hP.lt_of_height_eq_unroll hP' (left_mem_Icc.2 hab') (Ioo_subset_Icc_self ht)
        (left_mem_Icc.2 hab) hx (hP.height_unroll_eq hP' j) h ht.1,
      hP.lt_of_height_eq_unroll hP' (Ioo_subset_Icc_self ht) (right_mem_Icc.2 hab') hx
        (right_mem_Icc.2 hab) h (hP.height_unroll_eq hP' (j + 1)) ht.2⟩
  have h1 := hP'.pos_unroll he ht
  have h2 := hP.pos_unroll he hx'
  rw [h] at h2
  have hpl : integral.planar K' 0 t = integral.planar K 0 x := h1.symm.trans h2
  ext n
  fin_cases n
  · exact congrArg Complex.re hpl
  · exact congrArg Complex.im hpl
  · exact h.symm

/-- Near every parameter of one of two Morse knots presented by one picture, the matching
parameters of the other are the values of an increasing diffeomorphism of the line. -/
theorem exists_isIncrDiffeo_arcMatch (hP : M.PresentsBy K s) (hP' : M.PresentsBy K' s')
    (hK : K.IsMorse) (hK' : K'.IsMorse) (t₀ : ℝ) :
    ∃ (ψ : ℝ → ℝ) (p q : ℝ), TangleB.IsIncrDiffeo ψ ∧ p < t₀ ∧ t₀ < q ∧
      ∀ τ ∈ Icc p q, ArcMatch K K' s s' τ (ψ τ) := by
  have hmono := strictMono_unroll hP.strictMono hP.last hP.c_ne_zero
  have hmono' := strictMono_unroll hP'.strictMono hP'.last hP'.c_ne_zero
  have hf : ContDiff ℝ ∞ (K'.height 0) := K'.contDiff_height 0
  have hg : ContDiff ℝ ∞ (K.height 0) := K.contDiff_height 0
  obtain ⟨j, hj1, hj2⟩ := exists_unroll_le_lt hP'.strictMono hP'.last hP'.c_ne_zero t₀
  obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
  have hbij := hP.bijOn_height_unroll he
  have hbij' := hP'.bijOn_height_unroll he
  have hab : unroll s j < unroll s (j + 1) := hmono (by omega)
  have hab' : unroll s' j < unroll s' (j + 1) := hmono' (by omega)
  have hA : unroll s j ∈ Icc (unroll s j) (unroll s (j + 1)) := left_mem_Icc.2 hab.le
  have hB : unroll s (j + 1) ∈ Icc (unroll s j) (unroll s (j + 1)) := right_mem_Icc.2 hab.le
  have hA' : unroll s' j ∈ Icc (unroll s' j) (unroll s' (j + 1)) := left_mem_Icc.2 hab'.le
  have hB' : unroll s' (j + 1) ∈ Icc (unroll s' j) (unroll s' (j + 1)) :=
    right_mem_Icc.2 hab'.le
  have hhA : K.height 0 (unroll s j) = K'.height 0 (unroll s' j) := hP.height_unroll_eq hP' j
  have hhB : K.height 0 (unroll s (j + 1)) = K'.height 0 (unroll s' (j + 1)) :=
    hP.height_unroll_eq hP' (j + 1)
  -- a parameter of the arc after `t₀` and the parameter that matches it
  obtain ⟨q', hq'1, hq'2⟩ : ∃ q', t₀ < q' ∧ q' < unroll s' (j + 1) :=
    ⟨(t₀ + unroll s' (j + 1)) / 2, by linarith, by linarith⟩
  have hq'I : q' ∈ Icc (unroll s' j) (unroll s' (j + 1)) := ⟨by linarith, hq'2.le⟩
  obtain ⟨q, hqI, hq⟩ := hbij.surjOn (hbij'.mapsTo hq'I)
  have hqb : q < unroll s (j + 1) :=
    hP.lt_of_height_eq_unroll hP' hq'I hB' hqI hB hq hhB hq'2
  rcases hj1.eq_or_lt with hcrit | hint
  · -- `t₀` is the critical parameter number `j`
    subst hcrit
    obtain ⟨e₁, he₁⟩ := exists_edge_eq_emod hP.c_ne_zero (j - 1)
    have hj : j - 1 + 1 = j := sub_add_cancel j 1
    have hbij₁ := hP.bijOn_height_unroll he₁
    have hbij₁' := hP'.bijOn_height_unroll he₁
    have hlt₁ := @lt_of_height_eq_unroll K M s K' s' hP hP' (j - 1)
    rw [hj] at hbij₁ hbij₁' hlt₁
    have hca : unroll s (j - 1) < unroll s j := hmono (by omega)
    have hca' : unroll s' (j - 1) < unroll s' j := hmono' (by omega)
    obtain ⟨p', hp'1, hp'2⟩ : ∃ p', unroll s' (j - 1) < p' ∧ p' < unroll s' j :=
      ⟨(unroll s' (j - 1) + unroll s' j) / 2, by linarith, by linarith⟩
    have hp'I : p' ∈ Icc (unroll s' (j - 1)) (unroll s' j) := ⟨hp'1.le, hp'2.le⟩
    obtain ⟨p, hpI, hp⟩ := hbij₁.surjOn (hbij₁'.mapsTo hp'I)
    have hpa : unroll s (j - 1) < p :=
      hlt₁ (left_mem_Icc.2 hca'.le) hp'I (left_mem_Icc.2 hca.le) hpI
        (hP.height_unroll_eq hP' (j - 1)) hp hp'1
    have hpc : p < unroll s j :=
      hlt₁ hp'I (right_mem_Icc.2 hca'.le) hpI (right_mem_Icc.2 hca.le) hp hhA hp'2
    have haq : unroll s j < q := hP.lt_of_height_eq_unroll hP' hA' hq'I hA hqI hhA hq hq'1
    have key : ∃ ψ : ℝ → ℝ, TangleB.IsIncrDiffeo ψ ∧ ψ p' = p ∧
        ψ (unroll s' j) = unroll s j ∧ ψ q' = q ∧
        ∀ τ ∈ Icc p' q', K'.height 0 τ = K.height 0 (ψ τ) := by
      rcases hP'.fold_unroll hK' he₁ he with ⟨h₁, h₂, hf2⟩ | ⟨h₁, h₂, hf2⟩
      · have hg2 : deriv (deriv (K.height 0)) (unroll s j) < 0 := by
          rcases hP.fold_unroll hK he₁ he with h | h
          · exact h.2.2
          · rw [h₁] at h
            exact absurd h.1 (by simp)
        exact MorseReparam.exists_isIncrDiffeo_comp_eq_of_max hf hg hp'2 hq'1 hpc haq
          (hP'.deriv_height_unroll j) hf2
          (fun τ hτ => hP'.deriv_height_pos_unroll he₁ h₁
            (by rw [hj]; exact ⟨lt_of_lt_of_le hp'1 hτ.1, hτ.2⟩))
          (fun τ hτ => hP'.deriv_height_neg_unroll he h₂ ⟨hτ.1, lt_of_le_of_lt hτ.2 hq'2⟩)
          (hP.deriv_height_unroll j) hg2
          (fun x hx => hP.deriv_height_pos_unroll he₁ h₁
            (by rw [hj]; exact ⟨lt_of_lt_of_le hpa hx.1, hx.2⟩))
          (fun x hx => hP.deriv_height_neg_unroll he h₂ ⟨hx.1, lt_of_le_of_lt hx.2 hqb⟩)
          hhA.symm hp.symm hq.symm
      · have hg2 : 0 < deriv (deriv (K.height 0)) (unroll s j) := by
          rcases hP.fold_unroll hK he₁ he with h | h
          · rw [h₁] at h
            exact absurd h.1 (by simp)
          · exact h.2.2
        exact MorseReparam.exists_isIncrDiffeo_comp_eq_of_min hf hg hp'2 hq'1 hpc haq
          (hP'.deriv_height_unroll j) hf2
          (fun τ hτ => hP'.deriv_height_neg_unroll he₁ h₁
            (by rw [hj]; exact ⟨lt_of_lt_of_le hp'1 hτ.1, hτ.2⟩))
          (fun τ hτ => hP'.deriv_height_pos_unroll he h₂ ⟨hτ.1, lt_of_le_of_lt hτ.2 hq'2⟩)
          (hP.deriv_height_unroll j) hg2
          (fun x hx => hP.deriv_height_neg_unroll he₁ h₁
            (by rw [hj]; exact ⟨lt_of_lt_of_le hpa hx.1, hx.2⟩))
          (fun x hx => hP.deriv_height_pos_unroll he h₂ ⟨hx.1, lt_of_le_of_lt hx.2 hqb⟩)
          hhA.symm hp.symm hq.symm
    obtain ⟨ψ, hψ, hψp, hψc, hψq, hψe⟩ := key
    have hψm := hψ.strictMono.monotone
    refine ⟨ψ, p', q', hψ, hp'2, hq'1, fun τ hτ => ?_⟩
    rcases le_total τ (unroll s' j) with h | h
    · refine ⟨j - 1, ?_, ?_, (hψe τ hτ).symm⟩
      · rw [hj]
        exact ⟨hp'1.le.trans hτ.1, h⟩
      · rw [hj]
        have h1 : p ≤ ψ τ := by
          rw [← hψp]
          exact hψm hτ.1
        have h2 : ψ τ ≤ unroll s j := by
          rw [← hψc]
          exact hψm h
        exact ⟨hpa.le.trans h1, h2⟩
    · have h1 : unroll s j ≤ ψ τ := by
        rw [← hψc]
        exact hψm h
      have h2 : ψ τ ≤ q := by
        rw [← hψq]
        exact hψm hτ.2
      exact ⟨j, ⟨h, hτ.2.trans hq'2.le⟩, ⟨h1, h2.trans hqb.le⟩, (hψe τ hτ).symm⟩
  · -- `t₀` lies inside the arc number `j`
    obtain ⟨p', hp'1, hp'2⟩ : ∃ p', unroll s' j < p' ∧ p' < t₀ :=
      ⟨(unroll s' j + t₀) / 2, by linarith, by linarith⟩
    have hp'I : p' ∈ Icc (unroll s' j) (unroll s' (j + 1)) := ⟨hp'1.le, by linarith⟩
    obtain ⟨p, hpI, hp⟩ := hbij.surjOn (hbij'.mapsTo hp'I)
    have hap : unroll s j < p := hP.lt_of_height_eq_unroll hP' hA' hp'I hA hpI hhA hp hp'1
    have hpq : p < q :=
      hP.lt_of_height_eq_unroll hP' hp'I hq'I hpI hqI hp hq (by linarith)
    have hsub : Icc p q ⊆ Ioo (unroll s j) (unroll s (j + 1)) := fun x hx =>
      ⟨lt_of_lt_of_le hap hx.1, lt_of_le_of_lt hx.2 hqb⟩
    have hsub' : Icc p' q' ⊆ Ioo (unroll s' j) (unroll s' (j + 1)) := fun x hx =>
      ⟨lt_of_lt_of_le hp'1 hx.1, lt_of_le_of_lt hx.2 hq'2⟩
    have key : ∃ ψ : ℝ → ℝ, TangleB.IsIncrDiffeo ψ ∧ ψ p' = p ∧ ψ q' = q ∧
        ∀ τ ∈ Icc p' q', K'.height 0 τ = K.height 0 (ψ τ) := by
      cases hup : M.up e
      · exact MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_neg hf hg (by linarith) hpq.le
          (fun τ hτ => hP'.deriv_height_neg_unroll he hup (hsub' hτ))
          (fun x hx => hP.deriv_height_neg_unroll he hup (hsub hx)) hp.symm hq.symm
      · exact MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos hf hg (by linarith) hpq.le
          (fun τ hτ => hP'.deriv_height_pos_unroll he hup (hsub' hτ))
          (fun x hx => hP.deriv_height_pos_unroll he hup (hsub hx)) hp.symm hq.symm
    obtain ⟨ψ, hψ, hψp, hψq, hψe⟩ := key
    have hψm := hψ.strictMono.monotone
    refine ⟨ψ, p', q', hψ, hp'2, hq'1, fun τ hτ => ?_⟩
    have h1 : p ≤ ψ τ := by
      rw [← hψp]
      exact hψm hτ.1
    have h2 : ψ τ ≤ q := by
      rw [← hψq]
      exact hψm hτ.2
    exact ⟨j, ⟨hp'1.le.trans hτ.1, hτ.2.trans hq'2.le⟩, ⟨hap.le.trans h1, h2.trans hqb.le⟩,
      (hψe τ hτ).symm⟩

/-- **Knots presented by one picture.**  Two Morse knots presented by the same picture differ by
a change of parameter: the second is the first one run through by a smooth function with
positive derivative that commutes with the period. -/
theorem exists_reparam (hP : M.PresentsBy K s) (hP' : M.PresentsBy K' s') (hK : K.IsMorse)
    (hK' : K'.IsMorse) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧ ∀ t, K' 0 t = K 0 (φ t) := by
  choose φ hφ using fun t => hP.exists_arcMatch hP' t
  have huniq : ∀ t x, ArcMatch K K' s s' t x → φ t = x := fun t x hx =>
    hP.arcMatch_unique hP' (hφ t) hx
  have hloc : ∀ t₀, ∃ ψ : ℝ → ℝ, TangleB.IsIncrDiffeo ψ ∧ φ =ᶠ[𝓝 t₀] ψ := by
    intro t₀
    obtain ⟨ψ, p, q, hψ, hp, hq, hm⟩ := hP.exists_isIncrDiffeo_arcMatch hP' hK hK' t₀
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [Icc_mem_nhds hp hq] with τ hτ using huniq τ _ (hm τ hτ)
  have hsmooth : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun t₀ => by
    obtain ⟨ψ, hψ, he⟩ := hloc t₀
    exact hψ.contDiff.contDiffAt.congr_of_eventuallyEq he
  refine ⟨φ, hsmooth, fun t₀ => ?_, fun t => huniq _ _ (hP.arcMatch_add_two_pi (hφ t)),
    fun t => ?_⟩
  · obtain ⟨ψ, hψ, he⟩ := hloc t₀
    rw [he.deriv_eq]
    exact hψ.deriv_pos t₀
  · obtain ⟨j, hj1, hj2⟩ := exists_unroll_le_lt hP'.strictMono hP'.last hP'.c_ne_zero t
    have hint : ∀ τ ∈ Ioo (unroll s' j) (unroll s' (j + 1)), K' 0 τ = K 0 (φ τ) := by
      intro τ hτ
      obtain ⟨e, he⟩ := exists_edge_eq_emod hP.c_ne_zero j
      obtain ⟨x, hx, hxτ⟩ := (hP.bijOn_height_unroll he).surjOn
        ((hP'.bijOn_height_unroll he).mapsTo (Ioo_subset_Icc_self hτ))
      rw [huniq τ x ⟨j, Ioo_subset_Icc_self hτ, hx, hxτ⟩]
      exact hP.apply_eq_of_height_eq hP' hτ hx hxτ
    rcases hj1.eq_or_lt with h | h
    · -- a critical parameter: the limit of the parameters of the arc after it
      have h1 : Tendsto (K' 0) (𝓝[>] t) (𝓝 (K' 0 t)) :=
        ((K'.contDiff 0).continuous.tendsto t).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun τ => K 0 (φ τ)) (𝓝[>] t) (𝓝 (K 0 (φ t))) :=
        (((K.contDiff 0).continuous.comp hsmooth.continuous).tendsto t).mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ τ in 𝓝[>] t, K' 0 τ = K 0 (φ τ) := by
        filter_upwards [Ioo_mem_nhdsGT hj2] with τ hτ using hint τ ⟨h ▸ hτ.1, hτ.2⟩
      exact tendsto_nhds_unique (h1.congr' hev) h2
    · exact hint t ⟨h, hj2⟩

end Picture.PresentsBy

end Invariance

end Kontsevich

end
