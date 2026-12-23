/-
Small solutions of an equation which satisfy finitely many conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Newton
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Small solutions with conditions

Let `S x = a` be an equation with a Lipschitz derivative which together with the linear conditions
`l x + m w`, where `w` are further unknowns, is invertible at the origin.  The small solutions are
determined by the values of these conditions.  If the values `g (x, w)` of other conditions, which
need only make sense for solutions, change almost as `l x + m w` does, there is exactly one small
solution at which they vanish.

## Main results

* `FurtherProofs.PropertyP.exists_constrained_solution`: the solution.
* `FurtherProofs.PropertyP.complexSign_border_eq_of_near`: the sign of the linearised problem.
-/

open Metric Set

namespace FurtherProofs.PropertyP

/-- A map which is close to the identity has a zero. -/
theorem exists_zero_of_near_id {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {g : V → V}
    {ρ : ℝ} (hg : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖g x - g y - (x - y)‖ ≤ 1 / 2 * ‖x - y‖)
    (h0 : 2 * ‖g 0‖ ≤ ρ) : ∃ y, ‖y‖ ≤ ρ ∧ g y = 0 := by
  set T : V → V := fun y => y - g y with hT
  have hdiff : ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖T x - T y‖ ≤ 1 / 2 * ‖x - y‖ := fun x y hx hy => by
    refine le_trans (le_of_eq ?_) (hg x y hx hy)
    rw [hT, sub_sub_sub_comm, norm_sub_rev]
  have hρ : 0 ≤ ρ := (by positivity : 0 ≤ 2 * ‖g 0‖).trans h0
  have hmaps : MapsTo T (closedBall 0 ρ) (closedBall 0 ρ) := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have h1 := hdiff x 0 hx (by simpa using hρ)
    have h2 : ‖T 0‖ = ‖g 0‖ := by simp [hT]
    rw [sub_zero] at h1
    have h3 := norm_le_insert' (T x) (T 0)
    linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hdiff x y (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
  obtain ⟨x, hx, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hρ) (edist_ne_top _ _)
  exact ⟨x, mem_closedBall_zero_iff.1 hx, sub_eq_self.1 hfix.eq⟩

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Solutions with conditions.**  If the values `g z` of the conditions change almost as
`l x + m w`, there is exactly one small solution of the equation `S x = a` with values zero. -/
theorem exists_constrained_solution [CompleteSpace E] [CompleteSpace W] [CompleteSpace V]
    {S : E → F} {S' : E → E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {b c r : ℝ}
    (hS : ∀ x, HasFDerivAt S (S' x) x) (hb : 0 ≤ b) (hS' : ∀ x y, ‖S' x - S' y‖ ≤ b * ‖x - y‖)
    (hS0 : S 0 = 0) {T : (E × W) ≃L[ℝ] (F × V)} (hT : border (S' 0) l m = T) (hc : 0 < c)
    (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (hsmall : 4 * (c * b * r) ≤ 1) {a : F}
    (ha : 2 * (c * ‖a‖) ≤ r) {g : E × W → V}
    (hg : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → S z.1 = a → S z'.1 = a →
      ‖g z - g z' - (l (z.1 - z'.1) + m (z.2 - z'.2))‖ ≤
        1 / 2 * ‖l (z.1 - z'.1) + m (z.2 - z'.2)‖)
    (h0 : ∀ z, ‖z‖ ≤ 2 * (c * ‖a‖) → S z.1 = a → 4 * (c * ‖g z‖) ≤ r) :
    ∃ z : E × W, ‖z‖ ≤ r ∧ S z.1 = a ∧ g z = 0 ∧
      ∀ z' : E × W, ‖z'‖ ≤ r → S z'.1 = a → g z' = 0 → z' = z := by
  set Q : E × W → F × V := fun z => (S z.1 - S' 0 z.1, 0)
  have hTz : ∀ z, T z = (S' 0 z.1, l z.1 + m z.2) := fun z => by
    rw [← border_apply, hT, ContinuousLinearEquiv.coe_coe]
  have hQ : ∀ x y, ‖Q x - Q y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖ := fun x y => by
    have h1 := norm_remainder_sub_le hb hS hS' x.1 y.1
    have h2 : ‖Q x - Q y‖ = ‖S x.1 - S' 0 x.1 - (S y.1 - S' 0 y.1)‖ := by
      simp [Q, Prod.norm_def]
    rw [h2]
    refine h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le x)
      (norm_fst_le y)) hb) (norm_fst_le (x - y)) (norm_nonneg _) (by positivity))
  -- the solutions with given values of the linear conditions
  have key : ∀ (y : V) (z : E × W), -(a, y) + T z + Q z = 0 ↔ S z.1 = a ∧ l z.1 + m z.2 = y :=
    fun y z => by
    rw [hTz, add_assoc, neg_add_eq_zero, eq_comm, Prod.ext_iff]
    simp [Q]
  have hex : ∀ y : V, 2 * (c * ‖(a, y)‖) ≤ r → ∃ z : E × W, ‖z‖ ≤ 2 * (c * ‖(a, y)‖) ∧
      (S z.1 = a ∧ l z.1 + m z.2 = y) ∧
        ∀ z' : E × W, ‖z'‖ ≤ r → (S z'.1 = a ∧ l z'.1 + m z'.2 = y) → z' = z := fun y hy => by
    obtain ⟨z, hz, h, hu⟩ := exists_zero_of_remainder (-(a, y)) T (Q := Q) hc.le hTc hb
      (by simp [Q, hS0]) (fun x y _ _ => hQ x y) hsmall (by rwa [norm_neg])
    exact ⟨z, by rwa [norm_neg] at hz, (key y z).1 h, fun z' hz' h' => hu z' hz' ((key y z').2 h')⟩
  have hρ : ∀ y : V, ‖y‖ ≤ r / (2 * c) → 2 * (c * ‖(a, y)‖) ≤ r := fun y hy => by
    rw [Prod.norm_mk, mul_max_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ zero_le_two]
    refine max_le ha ?_
    rwa [le_div_iff₀ (by positivity), mul_comm, mul_assoc] at hy
  choose! Γ hΓ hΓS hΓu using fun y hy => hex y (hρ y hy)
  have hr : 0 ≤ r := (by positivity : 0 ≤ 2 * (c * ‖a‖)).trans ha
  have h00 : ‖(0 : V)‖ ≤ r / (2 * c) := by
    rw [norm_zero]
    positivity
  have hnear : ∀ x y, ‖x‖ ≤ r / (2 * c) → ‖y‖ ≤ r / (2 * c) →
      ‖g (Γ x) - g (Γ y) - (x - y)‖ ≤ 1 / 2 * ‖x - y‖ := fun x y hx hy => by
    have h1 := hg _ _ ((hΓ x hx).trans (hρ x hx)) ((hΓ y hy).trans (hρ y hy)) (hΓS x hx).1
      (hΓS y hy).1
    rwa [map_sub, map_sub, sub_add_sub_comm, (hΓS x hx).2, (hΓS y hy).2] at h1
  have hg0 : 2 * ‖g (Γ 0)‖ ≤ r / (2 * c) := by
    have h1 := h0 (Γ 0) (by simpa [Prod.norm_def] using hΓ 0 h00) (hΓS 0 h00).1
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨y, hy, hgy⟩ := exists_zero_of_near_id hnear hg0
  refine ⟨Γ y, (hΓ y hy).trans (hρ y hy), (hΓS y hy).1, hgy, fun z hz hza hgz => ?_⟩
  have h1 := hg z _ hz ((hΓ y hy).trans (hρ y hy)) hza (hΓS y hy).1
  rw [hgz, hgy, sub_zero, zero_sub, norm_neg, map_sub, map_sub, sub_add_sub_comm,
    (hΓS y hy).2] at h1
  exact hΓu y hy z hz ⟨hza, sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))⟩

/-- Conditions which are close to each other on the kernel of the operator. -/
theorem isInvertible_border_of_near [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]
    [FiniteDimensional ℝ V] {D : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m m' : W →L[ℝ] V}
    (h : (border D l m).IsInvertible) (hnear : ∀ x w, D x = 0 →
      ‖l' x + m' w - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖) : (border D l' m').IsInvertible := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨h1, h2, -⟩ := isInvertible_border_iff.1 h
  obtain ⟨T, hT⟩ := h
  have hinj : ∀ x w, D x = 0 → l' x + m' w = 0 → x = 0 ∧ w = 0 := fun x w hx hw => by
    have h3 := hnear x w hx
    rw [hw, zero_sub, norm_neg] at h3
    exact h2 x w hx (norm_le_zero_iff.1 (by linarith))
  have hTs : ∀ v, D (T.symm (0, v)).1 = 0 ∧ l (T.symm (0, v)).1 + m (T.symm (0, v)).2 = v :=
    fun v => by
    have h3 := T.apply_symm_apply (0, v)
    rw [← ContinuousLinearEquiv.coe_coe, hT, border_apply] at h3
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  let G : V →ₗ[ℝ] V := ((l'.coprod m') ∘L T.symm.toContinuousLinearMap ∘L .inr ℝ F V).toLinearMap
  have hG : ∀ v, G v = l' (T.symm (0, v)).1 + m' (T.symm (0, v)).2 := fun v => rfl
  have hGi : Function.Injective G := (injective_iff_map_eq_zero G).2 fun v hv => by
    obtain ⟨h3, h4⟩ := hinj _ _ (hTs v).1 ((hG v).symm.trans hv)
    rw [← (hTs v).2, h3, h4, map_zero, map_zero, add_zero]
  refine isInvertible_border_iff.2 ⟨h1, hinj, fun v => ?_⟩
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hGi) v
  exact ⟨_, _, (hTs u).1, (hG u).symm.trans hu⟩

/-- **The sign of the linearised problem** does not change if the operator changes by little and the
conditions change by little on its kernel. -/
theorem complexSign_border_eq_of_near [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : W →L[ℝ] W} {K' : V →L[ℝ] V}
    (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F) (hK : K ∘L K = -.id ℝ W)
    (hK' : K' ∘L K' = -.id ℝ V) {D D' : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m m' : W →L[ℝ] V} {c : ℝ}
    (h : (border D l m).IsInvertible) (hc : ∀ z, c * ‖z‖ ≤ ‖border D l m z‖)
    (hD : IsAlmostComplex J J' D) (hD' : IsAlmostComplex J J' D') (hDD' : ‖D' - D‖ < c)
    (hnear : ∀ x w, D' x = 0 → ‖l' x + m' w - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖) :
    (border D' l' m').IsInvertible ∧
      complexSign (J.prodMap K) (J'.prodMap K') (border D' l' m') =
        complexSign (J.prodMap K) (J'.prodMap K') (border D l m) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  have h1 : ‖border D' l m - border D l m‖ < c := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_) hDD'
    have h2 : (border D' l m - border D l m) z = ((D' - D) z.1, 0) := by simp
    rw [h2, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact ((D' - D).le_opNorm z.1).trans (by gcongr; exact norm_fst_le z)
  have h2 : (border D' l m).IsInvertible := isInvertible_of_norm_sub_lt h hc h1
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      (border D' (l + t • (l' - l)) (m + t • (m' - m))).IsInvertible := fun t ht =>
    isInvertible_border_of_near h2 fun x w hx => by
      have h4 : (l + t • (l' - l)) x + (m + t • (m' - m)) w - (l x + m w) =
          t • (l' x + m' w - (l x + m w)) := by
        simp
        module
      rw [h4, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hnear x w hx)
  have h4 : Continuous fun t : ℝ => border D' (l + t • (l' - l)) (m + t • (m' - m)) :=
    continuous_border.comp (continuous_const.prodMk ((continuous_const.add
      (continuous_id.smul continuous_const)).prodMk (continuous_const.add
        (continuous_id.smul continuous_const))))
  have h5 := complexSign_eq_of_isPreconnected (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
    isPreconnected_Icc h4.continuousOn h3 (fun t _ => hD'.border K K' _ _)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have h6 := h3 1 (right_mem_Icc.2 zero_le_one)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at h5 h6
  exact ⟨h6, h5.trans (complexSign_eq_of_norm_lt (prodMap_comp_self hJ hK)
    (prodMap_comp_self hJ' hK') h (hD.border K K' l m) (hD'.border K K' l m) hc h1)⟩

end FurtherProofs.PropertyP
