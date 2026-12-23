/-
The fibre classes of discs over a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FibreClass
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.HalfPlaneTurn

/-!
# Fibre classes over a thin knot

The third classes of a disc of the quadric over a thin knot are given by its first ones and by
numbers of its chords.  Of the four kinds of half turns only one has a fibre sphere.

## Main result

* `KnotContact.Thin.IsSteep.eventually_fibreClass`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

/-- A coordinate of a disc in the quadric is continuous up to the boundary. -/
theorem IsDisc.eq_quadricPoint {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {k : ℕ}
    {x : Fin k → ℝ} {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase} (hu : IsDisc L J x u top ends)
    {j : Fin 3} {Z : ℂ → ℂ} (hZ : ContinuousOn Z upperHalf)
    (h : ∀ z : ℂ, 0 < z.im → Z z = quadricPoint (u z) j) {y : ℝ} (hy : ∀ i, y ≠ x i) :
    Z y = quadricPoint (u y) j := by
  have hpos : {z : ℂ | 0 < z.im} ⊆ puncturedHalf x := fun z hz =>
    ⟨le_of_lt hz, fun i e => by simp [e] at hz⟩
  have hy' : (y : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i => by exact_mod_cast hy i⟩
  have : (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    ((Complex.closure_setOfPred_lt_im 0).superset (by simp))
  have h1 : Tendsto (fun z => quadricPoint (u z) j) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))
      (𝓝 (quadricPoint (u y) j)) :=
    ((continuous_apply j).tendsto _).comp ((continuousAt_quadricPoint
      (hu.fibre_ne_zero y hy')).tendsto.comp ((hu.contDiffOn.continuousOn y hy').mono hpos))
  have h2 : Tendsto Z (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 (Z y)) :=
    (hZ y hy'.1).mono fun z hz => (hpos hz).1
  refine tendsto_nhds_unique (h2.congr' ?_) h1
  filter_upwards [self_mem_nhdsWithin] with z hz using h z hz

/-- If `u` and `1 + Z` have no zeros, then the turns along the arcs give that of `1 - Z`. -/
theorem IsTurnLift.hasTurn_one_sub {u v Z : ℂ → ℂ} {m k : ℕ} {t : Fin k → ℝ} {Ψ : ℝ → ℝ} {θ : ℝ → ℂ}
    {A B : Fin (k + 1) → ℝ} {a b : Fin (k + 1) → ℂ} (h : IsTurnLift u v m t Ψ A B)
    (h' : IsSineLift Z t θ a b) (huv : ∀ z ∈ upperHalf, u z * v z = 1 - Z z ^ 2)
    (hu : ∀ z : ℂ, 0 < z.im → u z ≠ 0) (hZ : ∀ z : ℂ, 0 < z.im → Z z ≠ -1) :
    HasTurn (fun s => 1 - Z s) (-2 * ∑ i, (B i - A i)) := by
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  have hcases : ∀ z ∈ upperHalf, 0 < z.im ∨ ∃ s : ℝ, z = s := fun z hz =>
    (lt_or_eq_of_le hz).imp_right fun h => ⟨z.re, Complex.ext rfl (by simp [← h])⟩
  have huv' : ∀ z ∈ upperHalf, u z * v z = (1 - Z z) * (1 + Z z) := fun z hz =>
    (huv z hz).trans (by ring)
  have hb : ∀ s : ℝ, (1 - Z s) * (1 + Z s) ≠ 0 := fun s =>
    huv' s (hreal s) ▸ mul_ne_zero (h.ne_zero s).1 (h.ne_zero s).2
  obtain ⟨p, q, hp, hpq, hup, hvq⟩ := h.exists_tendsto
  have hl : p * q = (1 - Complex.sin (a 0)) * (1 + Complex.sin (a 0)) := by
    have : (cocompact ℂ ⊓ 𝓟 upperHalf).NeBot :=
      (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop).neBot
    exact tendsto_nhds_unique_of_eventuallyEq (hup.mul hvq)
      ((h'.tendsto.const_sub 1).mul (h'.tendsto.const_add 1)) (mem_inf_of_right huv')
  have hl0 := hl ▸ mul_ne_zero hp (norm_ne_zero_iff.1 (hpq ▸ norm_ne_zero_iff.2 hp))
  have h1 := hasTurn_zero_of_forall_ne_zero h.continuousOn.1 (fun z hz => by
    obtain h1 | ⟨s, rfl⟩ := hcases z hz
    exacts [hu z h1, (h.ne_zero s).1]) hup hp
  have h2 := hasTurn_zero_of_forall_ne_zero (f := fun z => 1 + Z z)
    (continuousOn_const.add h'.continuousOn) (fun z hz => by
      obtain h1 | ⟨s, rfl⟩ := hcases z hz
      exacts [fun h2 => hZ z h1 (eq_neg_of_add_eq_zero_right h2), right_ne_zero_of_mul (hb s)])
    (h'.tendsto.const_add 1) (right_ne_zero_of_mul hl0)
  obtain ⟨N, hN, -⟩ := exists_nat_hasTurn (f := fun z => 1 - Z z)
    (continuousOn_const.sub h'.continuousOn) (h'.differentiableOn.const_sub 1)
    (h'.tendsto.const_sub 1) (left_ne_zero_of_mul hl0) fun s => left_ne_zero_of_mul (hb s)
  have h3 := (hN.mul h2).mul h.hasTurn
  have h4 : (fun s : ℝ => (1 - Z s) * (1 + Z s) * (u s / v s)) = fun s : ℝ => u s * u s :=
    funext fun s => by
      rw [← huv' s (hreal s)]
      field_simp [(h.ne_zero s).2]
  rw [h4] at h3
  convert hN using 1
  linarith [h3.eq (h1.mul h1)]

end KnotContact

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ}

/-- **The fibre classes of the discs of the quadric over a thin knot.**  Of the four kinds of half
turns one has a fibre sphere: back round the axis and up with the covector. -/
theorem IsSteep.eventually_fibreClass (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (κ : ℤ) (γ : ℝ × ℝ → ℝ), S.IsFibreAngle κ γ →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsExact ∧ (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      ((∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ^ 2 ≠ 1) → 2 * Real.pi * ∑ j, (A j 2 : ℝ) =
        2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ - ∑ i, (F (e i)).turn γ) ∧
      ∀ σ δ : ℤˣ, ∑ j, n * (t j 0 - s j 0) = σ * Real.pi →
        (∀ y : ℂ, 0 < y.im → quadricPoint (u y) 2 ≠ -δ ∧
          quadricPoint (u y) 0 - σ * quadricPoint (u y) 1 * Complex.I ≠ 0) →
        2 * Real.pi * ∑ j, (A j 2 : ℝ) = 2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ -
          ∑ i, (F (e i)).turn γ + if σ = -1 ∧ δ = 1 then 2 * Real.pi else 0 := by
  obtain ⟨B, hB⟩ := IsSteep.exists_boundary_angles hm C hk hk₀ h1
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 1000 * m * C * ε < 1 :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [hB, h0, self_mem_nhdsWithin] with ε hε h0 (h0' : 0 < ε) ρ r z h
  intro K p i₀ hK S Θ hΘ hΘ' κ γ hγ F hF c k e x u A hu hA s t hs ht
  obtain ⟨w, θ, φ, Ψ, Λ, a, b, hw1, hw, hΛ, hΨ, -⟩ :=
    hε h K p i₀ hK S Θ hΘ hΘ' F (fun c => (hF c).2) c k e x u A hu hA s t hs ht
  have key := hγ.sum_eq hk hk₀ (h.exists_torus_angles hm h0' h0 K p i₀ hK).1
    (fun a ha => h1 a (by linarith)) hF hu hA
  refine ⟨fun h2 => key.1 fun y hy => .inl fun h3 => h2 y hy (by rw [h3, one_pow]),
    fun σ δ hσ h2 => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [if_neg fun h => absurd h.1 (by decide), add_zero]
    refine key.1 fun y hy => .inr ?_
    simpa [mul_comm] using (h2 y hy).2
  rcases Int.units_eq_one_or δ with rfl | rfl
  swap
  · rw [if_neg (by decide), add_zero]
    refine key.1 fun y hy => .inl ?_
    simpa using (h2 y hy).1
  rw [if_pos ⟨rfl, rfl⟩]
  have h3 := hΨ.hasTurn_one_sub hΛ (fun y hy => by
    have h3 := hw1 y hy
    rw [Fin.sum_univ_three] at h3
    linear_combination h3 - w y 1 ^ 2 * Complex.I_sq) (fun y hy => by
      simpa [hw y hy] using (h2 y hy).2) fun y hy => by simpa [hw y hy] using (h2 y hy).1
  simp only [← mul_sub] at h3
  rw [hσ] at h3
  obtain ⟨ν, hν, hν', l, hl, hl'⟩ := h3
  have h4 := key.2 ν 1 hν (fun y hy => by simpa [mul_comm] using (h2 y hy).2) (fun y hy => ?_)
    ⟨l, hl, by simpa using hl'⟩
  · simpa using h4
  · rw [← hu.eq_quadricPoint hΛ.continuousOn (fun z hz => congrFun (hw z hz) 2) hy]
    exact (hν' y).norm_eq

end KnotContact.Thin

end
