/-
The sum principle in the flat model.
-/
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.FlatSides
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The sum principle in the flat model

A knot `k` of `ℝ³` that meets the plane `x = 0` exactly at the parameters with `cos t = 0`, and
crosses it transversally there, is cut by the plane into two halves.  A *closing circle* of `k`
is a trivial knot `w` that meets the plane at the same parameters and agrees with `k` near them;
the *closures* of `k` along `w` are the knot that follows `k` where `cos t ≤ 0` and `w` elsewhere,
and the knot that follows `w` where `cos t ≤ 0` and `k` elsewhere.

The sum principle says that the isotopy classes of the two closures do not depend on the closing
circle, nor on the parametrisation of `k`, and that `k` is their connected sum:

* `Knot.exists_isConnectedSum_forall_closure_of_sides`: the statement for a knot whose halves lie
  in `x < 0` and `x > 0`, in this order;
* `Knot.exists_isConnectedSum_forall_closure_of_transverse`: the statement without an assumption
  on the sides.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- **The sum principle in the flat model, sided form.**  Let the knot `k` lie in `x < 0` where
`cos t < 0`, in `x > 0` where `cos t > 0` and on the plane `x = 0` where `cos t = 0`, crossing
the plane transversally.  Then `k` is a connected sum of two knots `k₁` and `k₂` such that, for
every reparametrisation `j = k ∘ φ` of `k` with the same three properties and every trivial knot
`w` that agrees with `j` near the crossings and lies on the same sides, the left half of `j`
closed by the right half of `w` is isotopic to `k₁`, and the right half of `j` closed by the left
half of `w` is isotopic to `k₂`. -/
theorem exists_isConnectedSum_forall_closure_of_sides
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hkneg : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0) (hkpos : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0)
    (hkzero : ∀ t, Real.cos t = 0 → (k 0 t) 0 = 0)
    (hktr : ∀ t, Real.cos t = 0 → deriv (fun s => (k 0 s) 0) t ≠ 0) :
    ∃ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum k₁ k₂ k ∧
      ∀ (φ : ℝ → ℝ) (j w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
        ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) → (∀ t, j 0 t = k 0 (φ t)) →
        (∀ t, Real.cos t < 0 → (j 0 t) 0 < 0) → (∀ t, 0 < Real.cos t → 0 < (j 0 t) 0) →
        (∀ t, Real.cos t = 0 → (j 0 t) 0 = 0) →
        0 < ε → (∀ t, |Real.cos t| < ε → j 0 t = w 0 t) →
        (∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) → (∀ t, 0 < Real.cos t → 0 < (w 0 t) 0) →
        w.IsotopicB unknot →
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t) →
        (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t) →
        κ₁.IsotopicB k₁ ∧ κ₂.IsotopicB k₂ := by
  obtain ⟨Λ, η, hη, hΛ, hΛb, hΛd, hΛpos, hΛzero, hΛk⟩ :=
    Link.exists_germ_normalisation k hkneg hkpos hktr
  have hΛk' : ∀ t, |Real.cos t| < η → Λ (k 0 t) = unknotCurve t := fun t ht => hΛk t ht.le
  obtain ⟨k₁, k₂, hsum, hcl⟩ := exists_isConnectedSum_forall_closure_of_flat_chart hΛ hΛb.1 hΛd
    hΛpos hΛzero hη hΛk' hkneg hkpos
  obtain ⟨w₀, hkw₀, hw₀neg, hw₀pos, hw₀u⟩ :=
    exists_closing_of_flat_chart hΛ hΛb hΛd hΛpos hΛzero hΛk'
  -- the closures of `k` along the closing circle `w₀`
  have hkle : ∀ t, Real.cos t ≤ 0 → (k 0 t) 0 ≤ 0 := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact (hkneg t h).le
    · exact (hkzero t h).le
  have hw₀le : ∀ t, Real.cos t ≤ 0 → (w₀ 0 t) 0 ≤ 0 := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact (hw₀neg t h).le
    · rw [← hkw₀ t (by rw [h, abs_zero]; exact hη)]
      exact (hkzero t h).le
  obtain ⟨c₁, hc₁⟩ := exists_link_of_halves_of_sides k w₀ hη hkw₀ hkle hw₀pos
  obtain ⟨c₂, hc₂⟩ := exists_link_of_halves_of_sides w₀ k hη (fun t ht => (hkw₀ t ht).symm)
    hw₀le hkpos
  have hc := hcl w₀ c₁ c₂ η hη hkw₀ hw₀neg hw₀pos hw₀u hc₁ hc₂
  refine ⟨k₁, k₂, hsum, ?_⟩
  intro φ j w κ₁ κ₂ ε hφ hφd hφper hj hjneg hjpos hjzero hε hjw hwneg hwpos hwu hκ₁ hκ₂
  -- the change of parameter preserves the sign of `cos`
  have hφneg : ∀ t, Real.cos t < 0 → Real.cos (φ t) < 0 := by
    intro t ht
    by_contra hnot
    have h1 := hjneg t ht
    rw [hj t] at h1
    rcases (not_lt.1 hnot).lt_or_eq with h | h
    · exact absurd (hkpos _ h) (not_lt.2 h1.le)
    · exact h1.ne (hkzero _ h.symm)
  have hφpos : ∀ t, 0 < Real.cos t → 0 < Real.cos (φ t) := by
    intro t ht
    by_contra hnot
    have h1 := hjpos t ht
    rw [hj t] at h1
    rcases (not_lt.1 hnot).lt_or_eq with h | h
    · exact absurd (hkneg _ h) (not_lt.2 h1.le)
    · exact h1.ne' (hkzero _ h)
  have hφzero : ∀ t, Real.cos t = 0 → Real.cos (φ t) = 0 := by
    intro t ht
    have h1 := hjzero t ht
    rw [hj t] at h1
    by_contra hnot
    rcases lt_or_gt_of_ne hnot with h | h
    · exact (hkneg _ h).ne h1
    · exact (hkpos _ h).ne' h1
  obtain ⟨w', c₁', c₂', ε', hε', hjw', hw'neg, hw'pos, hw'u, hc₁', hc₂', hi₁, hi₂⟩ :=
    exists_closing_of_reparam hφ hφd hφper hφneg hφzero hφpos hj hη hkw₀ hw₀neg hw₀pos hw₀u
      hc₁ hc₂
  -- the reparametrised knot is transversal to the plane as well
  have hjtr : ∀ t, Real.cos t = 0 → deriv (fun s => (j 0 s) 0) t ≠ 0 := by
    intro t ht
    have hfun : (fun s => (j 0 s) 0) = (fun s => (k 0 s) 0) ∘ φ := funext fun s => by
      show (j 0 s) 0 = (k 0 (φ s)) 0
      rw [hj s]
    rw [hfun, deriv_comp t ((contDiff_apply_zero k).differentiable (by simp) _)
      (hφ.differentiable (by simp) _)]
    exact mul_ne_zero (hktr _ (hφzero t ht)) (hφd t).ne'
  obtain ⟨Λj, ηj, hηj, hΛj, hΛjb, hΛjd, hΛjpos, hΛjzero, hΛjk⟩ :=
    Link.exists_germ_normalisation j hjneg hjpos hjtr
  obtain ⟨j₁, j₂, -, hjcl⟩ := exists_isConnectedSum_forall_closure_of_flat_chart hΛj hΛjb.1
    hΛjd hΛjpos hΛjzero hηj (fun t ht => hΛjk t ht.le) hjneg hjpos
  have h1 := hjcl w' c₁' c₂' ε' hε' hjw' hw'neg hw'pos hw'u hc₁' hc₂'
  have h2 := hjcl w κ₁ κ₂ ε hε hjw hwneg hwpos hwu hκ₁ hκ₂
  exact ⟨h2.1.trans (h1.1.symm.trans (hi₁.trans hc.1)),
    h2.2.trans (h1.2.symm.trans (hi₂.trans hc.2))⟩

/-- The sum principle in the flat model for a knot whose first coordinate decreases through the
crossing at the parameter `π / 2`. -/
theorem exists_isConnectedSum_forall_closure_of_deriv_neg
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0)
    (hktr : ∀ t, Real.cos t = 0 → deriv (fun s => (k 0 s) 0) t ≠ 0)
    (hd : deriv (fun s => (k 0 s) 0) (Real.pi / 2) < 0) :
    ∃ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum k₁ k₂ k ∧
      ∀ (φ : ℝ → ℝ) (j w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
        ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) →
        (∃ m : ℤ, φ (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi)) →
        (∀ t, j 0 t = k 0 (φ t)) → (∀ t, (j 0 t) 0 = 0 ↔ Real.cos t = 0) →
        0 < ε → (∀ t, |Real.cos t| < ε → j 0 t = w 0 t) →
        (∀ t, (w 0 t) 0 = 0 ↔ Real.cos t = 0) → w.IsotopicB unknot →
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t) →
        (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t) →
        κ₁.IsotopicB k₁ ∧ κ₂.IsotopicB k₂ := by
  have hks := forall_neg_pos_of_deriv_neg (contDiff_apply_zero k).continuous
    (periodic_apply_zero k) hk hd
  obtain ⟨k₁, k₂, hsum, hcl⟩ := exists_isConnectedSum_forall_closure_of_sides k hks.1 hks.2
    (fun t ht => (hk t).2 ht) hktr
  refine ⟨k₁, k₂, hsum, ?_⟩
  intro φ j w κ₁ κ₂ ε hφ hφd hφper hm hj hjz hε hjw hwz hwu hκ₁ hκ₂
  obtain ⟨m, hm⟩ := hm
  -- the derivative of the first coordinate of `j` at `π / 2`
  have hjd : deriv (fun s => (j 0 s) 0) (Real.pi / 2) < 0 := by
    have hfun : (fun s => (j 0 s) 0) = (fun s => (k 0 s) 0) ∘ φ := funext fun s => by
      show (j 0 s) 0 = (k 0 (φ s)) 0
      rw [hj s]
    have hshift : deriv (fun s => (k 0 s) 0) (Real.pi / 2 + m * (2 * Real.pi)) =
        deriv (fun s => (k 0 s) 0) (Real.pi / 2) := by
      rw [← deriv_comp_add_const]
      congr 1
      funext s
      exact (periodic_apply_zero k).int_mul m s
    rw [hfun, deriv_comp _ ((contDiff_apply_zero k).differentiable (by simp) _)
      (hφ.differentiable (by simp) _), hm, hshift]
    exact mul_neg_of_neg_of_pos hd (hφd _)
  have hjs := forall_neg_pos_of_deriv_neg (contDiff_apply_zero j).continuous
    (periodic_apply_zero j) hjz hjd
  have hwd : deriv (fun s => (w 0 s) 0) (Real.pi / 2) < 0 := by
    have hev : (fun s => (w 0 s) 0) =ᶠ[𝓝 (Real.pi / 2)] fun s => (j 0 s) 0 := by
      have hopen : IsOpen {s : ℝ | |Real.cos s| < ε} :=
        isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
      filter_upwards [hopen.mem_nhds (show |Real.cos (Real.pi / 2)| < ε by
        rw [Real.cos_pi_div_two, abs_zero]; exact hε)] with s hs
      rw [hjw s hs]
    rw [hev.deriv_eq]
    exact hjd
  have hws := forall_neg_pos_of_deriv_neg (contDiff_apply_zero w).continuous
    (periodic_apply_zero w) hwz hwd
  exact hcl φ j w κ₁ κ₂ ε hφ hφd hφper hj hjs.1 hjs.2 (fun t ht => (hjz t).2 ht) hε hjw hws.1
    hws.2 hwu hκ₁ hκ₂

/-- **The sum principle in the flat model.**  Let the knot `k` meet the plane `x = 0` exactly at
the parameters with `cos t = 0` and cross it transversally there.  Then `k` is a connected sum of
two knots `k₁` and `k₂` such that, for every reparametrisation `j = k ∘ φ` of `k` that meets the
plane at the same parameters, with `φ (π / 2) = π / 2` modulo `2π`, and every trivial knot `w`
that meets the plane at the same parameters and agrees with `j` near them, the left half of `j`
closed by the right half of `w` is isotopic to `k₁`, and the right half of `j` closed by the left
half of `w` is isotopic to `k₂`. -/
theorem exists_isConnectedSum_forall_closure_of_transverse
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0)
    (hktr : ∀ t, Real.cos t = 0 → deriv (fun s => (k 0 s) 0) t ≠ 0) :
    ∃ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum k₁ k₂ k ∧
      ∀ (φ : ℝ → ℝ) (j w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ),
        ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) →
        (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) →
        (∃ m : ℤ, φ (Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi)) →
        (∀ t, j 0 t = k 0 (φ t)) → (∀ t, (j 0 t) 0 = 0 ↔ Real.cos t = 0) →
        0 < ε → (∀ t, |Real.cos t| < ε → j 0 t = w 0 t) →
        (∀ t, (w 0 t) 0 = 0 ↔ Real.cos t = 0) → w.IsotopicB unknot →
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t) →
        (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t) →
        κ₁.IsotopicB k₁ ∧ κ₂.IsotopicB k₂ := by
  rcases lt_or_gt_of_ne (hktr _ Real.cos_pi_div_two) with hd | hd
  · exact exists_isConnectedSum_forall_closure_of_deriv_neg k hk hktr hd
  · -- turn the knot by half a turn about the third axis
    have hcoord : ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (fun s => ((L.rotZ Real.pi) 0 s) 0) = fun s => -(L 0 s) 0 := fun L => funext fun s => by
      rw [Link.rotZ_apply, rotZ_pi_apply_zero]
    have hzero : ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ t, (L 0 t) 0 = 0 ↔ Real.cos t = 0) →
        ∀ t, ((L.rotZ Real.pi) 0 t) 0 = 0 ↔ Real.cos t = 0 := fun L hL t => by
      rw [Link.rotZ_apply, rotZ_pi_apply_zero, neg_eq_zero]
      exact hL t
    obtain ⟨k₁, k₂, hsum, hcl⟩ := exists_isConnectedSum_forall_closure_of_deriv_neg
      (k.rotZ Real.pi) (hzero k hk)
      (fun t ht => by
        rw [hcoord k, deriv.fun_neg]
        exact neg_ne_zero.2 (hktr t ht))
      (by
        rw [hcoord k, deriv.fun_neg]
        linarith)
    refine ⟨k₁, k₂, hsum.congr (Link.IsotopicB.refl k₁) (Link.IsotopicB.refl k₂)
      (k.isotopic_rotZ Real.pi).symm, ?_⟩
    intro φ j w κ₁ κ₂ ε hφ hφd hφper hm hj hjz hε hjw hwz hwu hκ₁ hκ₂
    have h := hcl φ (j.rotZ Real.pi) (w.rotZ Real.pi) (κ₁.rotZ Real.pi) (κ₂.rotZ Real.pi) ε hφ hφd
      hφper hm (fun t => by rw [Link.rotZ_apply, Link.rotZ_apply, hj t]) (hzero j hjz) hε
      (fun t ht => by rw [Link.rotZ_apply, Link.rotZ_apply, hjw t ht]) (hzero w hwz)
      ((w.isotopic_rotZ Real.pi).symm.trans hwu)
      (fun t => by
        rw [Link.rotZ_apply, Link.rotZ_apply, Link.rotZ_apply, hκ₁ t]
        split_ifs <;> rfl)
      (fun t => by
        rw [Link.rotZ_apply, Link.rotZ_apply, Link.rotZ_apply, hκ₂ t]
        split_ifs <;> rfl)
    exact ⟨(κ₁.isotopic_rotZ Real.pi).trans h.1, (κ₂.isotopic_rotZ Real.pi).trans h.2⟩

/-- **Decomposition along the plane.**  A knot that crosses the plane `x = 0` transversally,
exactly at the parameters with `cos t = 0`, is a connected sum of its two closures along any
closing circle. -/
theorem isConnectedSum_of_transverse {k w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hk : ∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0)
    (hktr : ∀ t, Real.cos t = 0 → deriv (fun s => (k 0 s) 0) t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hkw : ∀ t, |Real.cos t| < ε → k 0 t = w 0 t) (hw : ∀ t, (w 0 t) 0 = 0 ↔ Real.cos t = 0)
    (hwu : w.IsotopicB unknot)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then k 0 t else w 0 t)
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else k 0 t) : IsConnectedSum κ₁ κ₂ k := by
  obtain ⟨k₁, k₂, hsum, hcl⟩ := exists_isConnectedSum_forall_closure_of_transverse k hk hktr
  have h := hcl id k w κ₁ κ₂ ε contDiff_id (fun t => by rw [deriv_id]; exact one_pos)
    (fun t => rfl) ⟨0, by simp⟩ (fun t => rfl) hk hε hkw hw hwu hκ₁ hκ₂
  exact hsum.congr h.1.symm h.2.symm (Link.IsotopicB.refl k)

end Knot
