/-
Coherent signs of linear equations on a punctured surface exist.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedRegular
import Canon.Lemmas.FloerApplications.Taubes.Systems.MovedSystems

/-!
# Coherent signs on a punctured surface

Coherent signs on the cylinder give such signs on each punctured surface: the signs of linear
equations multiply if an equation on the cylinder is attached to an end.

## Main results

* `FarFloer.Taubes.SurfaceEnds.AreSigns.attach`: **the signs multiply.**
* `FarFloer.Taubes.AreLoopSigns.exists_areSurfaceSigns`: **coherent signs exist.**
-/

universe u

open EmbeddedContact Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {ℓ : CylinderSystem}

namespace CylinderSystem.IsRegular

variable (h : ℓ.IsRegular) (σ : ℤˣ)

/-- The limits of a system on the cylinder. -/
private def loop : Loop := ⟨ℓ.limit σ, h.isSymmetricLoop σ, h.isNondegeneratePotential σ⟩

/-- The operator of a system at an end of either sign. -/
private theorem corner_mem_endLoops (hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1) :
    corner ℓ.operator ∈ endLoops hσ (h.loop (-σ)) (h.loop σ) := by
  have h1 : corner ℓ.operator ∈ loopOperators (h.loop 1) (h.loop (-1)) := by
    rw [operator, corner_borderedBy]
    exact h.periodicMap_mem
  have h2 : (((-1 : ℤˣ) : ℤ) : ℝ) * (((-1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
  have h3 : corner ℓ.operator ∈ endLoops h2 (h.loop 1) (h.loop (-1)) := h1
  obtain rfl | rfl := Int.units_eq_one_or σ
  · have h4 : (((-1 : ℤˣ) : ℤ) : ℝ) = -((1 : ℤˣ) : ℤ) := by simp
    generalize (((-1 : ℤˣ) : ℤ) : ℝ) = ε at *
    subst h4
    rwa [endLoops_neg hσ h2] at h3
  · rwa [neg_neg]

/-- The sign of a system at an end of either sign. -/
private theorem endSigns_operator : endSigns ((σ : ℤ) : ℝ) (fun A B : Loop => σ₀ A.1 B.1)
    (h.loop (-σ)) (h.loop σ) ℓ.operator = ℓ.signBy σ₀ := by
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simp [endSigns, signBy, loop]
  · have h1 : ¬(((-1 : ℤˣ) : ℤ) : ℝ) = 1 := by norm_num
    simp only [endSigns, h1, if_false, signBy, loop, neg_neg]

end CylinderSystem.IsRegular

private theorem neg_one_pow_val (n : ℕ) : (-1 : ℤ) ^ (n : ZMod 2).val = (-1) ^ n := by
  rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {R : Type*} [LinearOrder R]
  {r : v.Domain → R}

/-- The sign of a change of a limit. -/
private theorem endSign_eq (d : Loop → ZMod 2) (r : v.Domain → R)
    {a : (v.punctures → Loop) → ZMod 2} {x : v.punctures → Loop} {k : v.punctures} {t : Loop}
    {n n' : ℕ} (hn : (n : ZMod 2) = a x) (hn' : (n' : ZMod 2) = d (x k) + d t)
    {D : v.Domain → ZMod 2} (hD : ∀ j : v.punctures, D j = d (x j)) :
    endSign (fun k => ((σ k.1 : ℤ) : ℝ)) (fun k => r k.1) (fun _ => d) a x k t =
      (-1) ^ (n' * ((∑ j ∈ v.punctures with σ j = σ k ∧ r j < r k, D j).val +
        if σ k = 1 then n else 0)) := by
  have h1 : ∑ᶠ (j : v.punctures) (_ : ((σ j.1 : ℤ) : ℝ) = (σ k.1 : ℤ) ∧ r j < r k), d (x j) =
      ∑ j ∈ v.punctures with σ j = σ k ∧ r j < r k, D j := by
    rw [finsum_eq_sum_of_fintype, Finset.sum_filter, ← Finset.sum_coe_sort v.punctures]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finsum_eq_if, hD]
    exact if_congr (by rw [Int.cast_inj, Units.val_inj]) rfl rfl
  have h2 (e : ZMod 2) : (-1 : ℤ) ^ ((d (x k) + d t) * e).val = (-1) ^ (n' * e.val) := by
    rw [← hn', ← neg_one_pow_val (n' * e.val), Nat.cast_mul, ZMod.natCast_zmod_val]
  have h3 : (((σ k.1 : ℤ) : ℝ) = 1) = (σ k = 1) := by
    rw [← Int.cast_one, Int.cast_inj, Units.val_eq_one]
  simp only [endSign]
  rw [h1, h2, h2, mul_add, pow_add, mul_comm, ← hn]
  simp only [h3]
  split_ifs
  · rw [← neg_one_pow_val (n' * n), ← neg_one_pow_val (n' * (n : ZMod 2).val)]
    simp
  · simp

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

namespace SurfaceEnds

variable {hY : IsSurfaceField v σ l Y} {R₀ : ℝ} {W : SurfaceEnds hY R₀}
  {τ : (v.punctures → Loop) → principalOperators hY →
    BorderFunction (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)} {c : ℤ}
  (hτ : W.AreSigns σ₀ d r τ) (hσ₀ : AreLoopSigns σ₀ d)

include hτ hσ₀

open Classical in
/-- The signs multiply if systems are attached very far out. -/
private theorem AreSigns.eventually_attach (hℓ : ℓ.IsRegular) {S : SurfaceSystem v}
    {κ κ' ρ ε : ℝ} (hS : S.IsRegular hY κ) {p : v.Domain} (hp : p ∈ v.punctures)
    (hSp : S.limit p = ℓ.limit (-σ p)) (hSε : S.IsClose σ l p ρ ε)
    (h : ∀ᶠ x in atTop, (S.attach σ l p x ℓ).IsRegular hY κ') :
    ∀ᶠ x in atTop, W.signBy τ c (S.attach σ l p x ℓ) = (-1) ^ (ℓ.border.n *
      ((∑ j ∈ v.punctures with σ j = σ p ∧ r j < r p, d (S.limit j)).val +
        if σ p = 1 then S.border.n else 0)) * (W.signBy τ c S * ℓ.signBy σ₀) := by
  obtain ⟨a, ha, hm⟩ := hτ.exists_multiplies
  let k : v.punctures := ⟨p, hp⟩
  have hk : hS.loops k = hℓ.loop (-σ p) := Subtype.ext hSp
  obtain ⟨ε', hε', e⟩ := hm hS.loops k (hℓ.loop (σ p)) hS.isEndTerm.principal _ ℓ.operator
    (W.corner_carried_mem hS) (hk ▸ hℓ.corner_mem_endLoops (σ p) (sign_mul_self k))
    (isInvertible_carried hS.isInvertible) hℓ.isInvertible
  obtain ⟨r₀, e⟩ := eventually_atTop.1 e
  obtain ⟨a₁, ha₁⟩ := exists_forall_mem_source (σ p) (hS.hasEndLoops p hp (ε' / 8) (by positivity))
  obtain ⟨R₁, hR₁⟩ := hℓ.exists_eq
  have h1 : Tendsto (fun x : ℝ => (x - (R₀ + 3)) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-(R₀ + 3)) tendsto_id).atTop_div_const two_pos
  have h2 : Tendsto (fun x : ℝ => (x - (R₀ + 3)) / 2 / 2) atTop atTop :=
    h1.atTop_div_const two_pos
  filter_upwards [h, h1.eventually_ge_atTop r₀.1, h1.eventually_ge_atTop (2 * R₁),
    h1.eventually_ge_atTop (12 * neckSlope / ε'), h2.eventually_ge_atTop (a₁ - R₀ - 3),
    h2.eventually_ge_atTop (ρ - R₀ - 3), h2.eventually hℓ.eventually_border]
    with x hx k1 k2 k3 k4 k5 k6
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, R₀ + 2 * s + 3 = x := ⟨(x - (R₀ + 3)) / 2, by ring⟩
  have h3 : (R₀ + 2 * s + 3 - (R₀ + 3)) / 2 = s := by ring
  rw [h3] at k1 k2 k3 k4 k5 k6
  have hs : 0 < s := r₀.2.trans_le k1
  -- the limits and the terms of order one
  have e1 : hx.loops = update hS.loops k (hℓ.loop (σ p)) := by
    funext j
    by_cases hj : j = k
    · subst hj
      rw [update_self]
      exact Subtype.ext (S.limit_attach_self (l := l) (R₀ + 2 * s + 3))
    · rw [update_of_ne hj]
      exact Subtype.ext (S.limit_attach_of_ne (σ := σ) (l := l) (p := p) (ℓ := ℓ)
        (fun h => hj (Subtype.ext h)) (R₀ + 2 * s + 3))
  have e2 : hx.isEndTerm.principal (hY := hY) = hS.isEndTerm.principal (hY := hY) :=
    Subtype.ext (termOperator_congr hx.isEndTerm.firstOrder.isBoundedTerm
      hS.isEndTerm.firstOrder.isBoundedTerm fun z _ => ContinuousLinearMap.ext fun q =>
        S.term_attach_apply _ z q.2)
  have e3 := W.read_mem_limitClass hx.isEndTerm (x := hx.loops) fun _ => rfl
  rw [e1, e2] at e3
  -- the new operator is glued
  have e4 := W.isSplit_attach (k := k) (r := ⟨s, hs⟩) (ε := ε' / 8) (R := R₁) hS.isBoundedTerm
    hx.isBoundedTerm (fun z hz P => hS.norm_le z P hz) hSp
    (fun z hz _ h => ha₁ z hz (by linarith)) hℓ
    (fun s t h => hR₁ _ _ _ (by rwa [Units.val_neg, Int.cast_neg, neg_mul])) (by positivity) k2
  have e5 := W.carried_operator_attach (k := k) (r := ⟨s, hs⟩) hS.isBoundedTerm hx.isBoundedTerm
    (fun z hz hzp h => (hSε z hz hzp (by linarith)).2) k6
  have e6 : corner ℓ.operator = periodicMap ℓ.term := corner_borderedBy _ _ _ _
  have e7 : 2 * (3 * (neckSlope / s) + 2 * (ε' / 8)) ≤ ε' := by
    have e7 : neckSlope / s * 12 ≤ ε' := by
      rw [div_mul_eq_mul_div, mul_comm, div_le_iff₀ hs]
      rwa [div_le_iff₀' hε'] at k3
    linarith
  have e8 := e ⟨s, hs⟩ k1 _ e3 (by
    rw [W.corner_carried_operator, e6]
    exact e4.mono e7)
  -- the signs
  have e9 : (S.border.n : ZMod 2) = a hS.loops := by
    have e9 := ha hS.loops hS.isEndTerm.principal (W.corner_carried_mem hS)
      (isInvertible_carried hS.isInvertible)
    rwa [Nat.cast_add, (ZMod.natCast_eq_zero_iff_even).2 hS.even, zero_add] at e9
  have e10 : (ℓ.border.n : ZMod 2) = d (hS.loops k).1 + d (hℓ.loop (σ p)).1 := by
    rw [hσ₀.natCast_n hℓ, hk]
    obtain h | h := Int.units_eq_one_or (σ p) <;>
      simp [h, CylinderSystem.IsRegular.loop, add_comm]
  have e11 := endSign_eq (fun A : Loop => d A.1) r (σ := σ) e9 e10 (D := fun j => d (S.limit j))
    fun _ => rfl
  have e12 := hℓ.endSigns_operator (σ₀ := σ₀) (σ p)
  have e13 := W.signBy_eq (τ := τ) (c := c) hx
  rw [e1, e2, e5] at e13
  refine e13.trans ((congrArg (c * ·) e8).trans ?_)
  rw [e11, hk, e12, (hS.even.mul_right _).neg_one_pow, W.signBy_eq hS]
  ring

/-- **The signs multiply** if systems are attached far out. -/
theorem AreSigns.attach {κ : ℝ} (hℓ : ℓ.IsRegular) (hκ : 0 < κ) : ∃ ε > 0, ∃ κ' > 0, ∃ a : ℝ,
    ∀ (S : SurfaceSystem v) (p : v.Domain) (ρ x : ℝ), S.IsRegular hY κ → p ∈ v.punctures →
      S.limit p = ℓ.limit (-σ p) → S.IsClose σ l p ρ ε → a ≤ ρ → ρ + a ≤ x →
      (S.attach σ l p x ℓ).IsRegular hY κ' ∧
        W.signBy τ c (S.attach σ l p x ℓ) = (-1) ^ (ℓ.border.n * ((∑ j ∈ v.punctures with
          σ j = σ p ∧ r j < r p, d (S.limit j)).val + if σ p = 1 then S.border.n else 0)) *
            (W.signBy τ c S * ℓ.signBy σ₀) := by
  obtain ⟨ε, hε, κ', hκ', a, h⟩ := exists_isRegular_attach hY hℓ hκ
  obtain ⟨b, hb, hℓb⟩ := ((eventually_gt_atTop 0).and hℓ.eventually_border).exists
  obtain ⟨a', h1, h2, h3⟩ : ∃ a' : ℝ, a ≤ a' ∧ 0 ≤ a' ∧ R₀ + 12 + 4 * b ≤ a' :=
    ⟨max a (max 0 (R₀ + 12 + 4 * b)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨ε, hε, κ', hκ', a', fun S p ρ x hS hp hSp hSε hρ hx => ?_⟩
  have h4 (y : ℝ) (hy : ρ + a' ≤ y) : (S.attach σ l p y ℓ).IsRegular hY κ' :=
    h S p ρ y hS hp hSp hSε (h1.trans hρ) (by linarith)
  have : PreconnectedSpace (Ici (ρ + a')) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ici
  have h5 : IsLocallyConstant fun y : Ici (ρ + a') => W.signBy τ c (S.attach σ l p y ℓ) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (hτ.eventually_attach_eq hℓ hκ' hp h4 hb hℓb (by linarith) y.2)] with z hz using hz z.2
  obtain ⟨y, hy, e⟩ := ((eventually_ge_atTop (ρ + a')).and (hτ.eventually_attach hσ₀ hℓ hS hp hSp
    hSε ((eventually_ge_atTop (ρ + a')).mono h4))).exists
  exact ⟨h4 x hx, (h5.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩).trans e⟩

end SurfaceEnds

/-- **There are coherent signs on each punctured surface**, for each order of the ends. -/
theorem AreLoopSigns.exists_areSurfaceSigns (h : AreLoopSigns σ₀ d) (hY : IsSurfaceField v σ l Y)
    (hr : ∀ p ∈ v.punctures, ∀ q ∈ v.punctures, σ p = σ q → r p = r q → p = q) :
    ∃ ν, AreSurfaceSigns σ₀ d hY r ν := by
  by_cases h0 : ∃ S κ, SurfaceSystem.IsRegular S hY κ
  · obtain ⟨S, κ, hS⟩ := h0
    obtain ⟨R₀, hR₀⟩ := exists_surfaceEnds hY
    obtain ⟨W⟩ := hR₀ R₀ le_rfl
    obtain ⟨τ, hτ⟩ := W.exists_areSigns h hr hS.isEndTerm (x₀ := hS.loops) fun _ => rfl
    obtain ⟨c, hc, hm⟩ := hτ.exists_isMultiple h hS.isEndTerm (x₀ := hS.loops) fun _ => rfl
    exact ⟨W.signBy τ c, hτ.mul_eq_sign hc, hτ.exists_of_norm_sub_le, hτ.attach h,
      fun hS hS' hb => SurfaceEnds.signBy_eq_one hm hS hS' hb⟩
  · exact ⟨0, fun h => (h0 ⟨_, _, h⟩).elim, fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ h =>
      (h0 ⟨_, _, h⟩).elim⟩, fun _ _ => ⟨1, one_pos, 1, one_pos, 0, fun _ _ _ _ h =>
        (h0 ⟨_, _, h⟩).elim⟩, fun h => (h0 ⟨_, _, h⟩).elim⟩

end FarFloer.Taubes
