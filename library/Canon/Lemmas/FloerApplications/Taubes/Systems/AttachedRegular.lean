/-
Linear equations that are attached far out to an end of a punctured surface are uniquely solvable.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedTerms
import Canon.Lemmas.FloerApplications.Taubes.Systems.GluedSystems
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving

/-!
# Equations that are attached far out

A uniquely solvable linear equation on the cylinder is attached to an end of a punctured surface on
which such an equation is given.  Far out on the end the new equation is uniquely solvable, and the
bound only depends on those of the two equations.

## Main results

* `FarFloer.Taubes.SurfaceEnds.isSplit_attach`: the operator almost splits.
* `FarFloer.Taubes.exists_isRegular_attach`: **unique solvability**.
-/

universe u

open EmbeddedContact Filter MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} [CompactSpace v.Domain]
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ}

namespace SurfaceEnds

variable {hY : IsSurfaceField v σ l Y} {R₀ : ℝ} (W : SurfaceEnds hY R₀) {k : v.punctures}
  {r : Ioi (0 : ℝ)} {S : SurfaceSystem v} {ℓ : CylinderSystem} {ε R : ℝ}

/-- **The operator of a system that is attached to an end** almost splits. -/
theorem isSplit_attach (hB : IsBoundedTerm v S.term)
    (hB' : IsBoundedTerm v (S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).term)
    (hS : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖S.term z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (hS' : S.limit k = ℓ.limit (-σ k.1))
    (hSε : ∀ z ∈ (chartAt ℂ k.1).source, z ≠ k →
      R₀ + 3 + r / 2 < σ k.1 * (endCoordinate v k.1 (σ k.1) z).re → ∀ q,
        ‖endTurn v k.1 (σ k.1) (l k.1) z * S.term z q +
          S.limit k (endCoordinate v k.1 (σ k.1) z).im q.1‖ ≤ ε * ‖q‖) (hℓ : ℓ.IsRegular)
    (hℓR : ∀ s t, R ≤ -(σ k.1 * s) → ℓ.term (s, t) = ℓ.limit (-σ k.1) t) (hε : 0 ≤ ε)
    (hrR : 2 * R ≤ r) : (W.pieces k r).IsSplit (W.read (termOperator hY hB'))
      ((W.read (termOperator hY hB)).prodMap (periodicMap ℓ.term))
        (2 * (3 * (neckSlope / r) + 2 * ε)) := by
  have hr0 : (0 : ℝ) < r := r.2
  obtain ⟨C, hC⟩ := hℓ.exists_norm_le
  refine W.isSplit_read k hB' hB (memLp_top_of_bound (aestronglyMeasurable_onCylinder
    hℓ.continuous) C (.of_forall fun p => hC _)) hℓ.periodic (fun z hz P => ?_) hS r hε
      (fun z hz h => ?_) fun z hz hzk h q => ?_
  · rw [SurfaceSystem.term_attach_apply]
    exact hS z hz P
  · rw [S.term_attach_eq fun hz => hℓR _ _ ?_, sub_self, norm_zero]
    · exact hε
    · rw [mul_sub, ← mul_assoc, sign_mul_self, one_mul]
      linarith [h hz]
  · rw [S.endTurn_mul_term_attach _ hz, ← hS']
    exact hSε z hz hzk h q

include W in
/-- **A system that is attached far out is invertible.** -/
private theorem isInvertible_attach {c : ℝ} (hB : IsBoundedTerm v S.term)
    (hB' : IsBoundedTerm v (S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).term)
    (hS : ∀ z ∈ v.interior, ∀ P : ℂ × ℂ, ‖S.term z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (hS' : S.limit k = ℓ.limit (-σ k.1)) (hSε : S.IsClose σ l k.1 R₀ ε) (hℓ : ℓ.IsRegular)
    (hℓR : ∀ s t, R ≤ -(σ k.1 * s) → ℓ.term (s, t) = ℓ.limit (-σ k.1) t)
    (hℓb : ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation, Continuous f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ s t, (r : ℝ) / 2 ≤ |s| → f (s, t) = 0)
    (i : (S.operator hY hB).IsInvertible) (h₁ : ∀ x, ‖x‖ ≤ c * ‖S.operator hY hB x‖)
    (h₂ : ∀ x, ‖x‖ ≤ c * ‖ℓ.operator x‖) (hc : 4 ≤ c) (hε : 0 ≤ ε) (hεc : 16 * c ^ 2 * ε ≤ 1)
    (hr : neckSlope ≤ r) (hrc : 24 * c ^ 2 * neckSlope ≤ r) (hrR : 2 * R ≤ r) :
    ((S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).operator hY hB').IsInvertible ∧
      ∀ x, ‖x‖ ≤ 2 * c ^ 3 * ‖(S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).operator hY hB' x‖ := by
  have hr0 : (0 : ℝ) < r := r.2
  have hS0 (z) (hz : z ∈ (chartAt ℂ k.1).source) (hzk : z ≠ k)
      (h : R₀ + 3 + r / 2 ≤ σ k.1 * (endCoordinate v k.1 (σ k.1) z).re) :=
    hSε z hz hzk (by linarith)
  have h1 := W.isSplit_attach hB hB' hS hS' (fun z hz hzk h => (hS0 z hz hzk h.le).1) hℓ hℓR hε hrR
  have h2 : corner ℓ.operator = periodicMap ℓ.term := corner_borderedBy _ _ _ _
  rw [← W.corner_carried_operator hB, ← h2] at h1
  have h3 (y) : ‖y‖ ≤ c * ‖carried W.jets W.squares (S.operator hY hB) y‖ := by
    have h3 := h₁ (W.jets.symm y.1, y.2)
    rw [← W.norm_carried_apply, W.jets.apply_symm_apply, Prod.norm_mk, ← W.norm_jets,
      W.jets.apply_symm_apply] at h3
    exact h3
  have h4 : 0 ≤ neckSlope / r := div_nonneg neckSlope_nonneg hr0.le
  have h5 : 24 * c ^ 2 * (neckSlope / r) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hr0]
    exact hrc
  obtain ⟨h6, h7⟩ := h1.isInvertible_together
    (W.isFar_together hB (fun z hz hzk h => (hS0 z hz hzk h).2) hℓb)
    (((W.isEndSystem.neck k r.2).isBoundedBy_pieces hr).mono hc) (isInvertible_carried i)
    hℓ.isInvertible h3 h₂ (by linarith) (by positivity) (by linarith)
  rw [← W.carried_operator_attach hB hB' (fun z hz hzk h => (hS0 z hz hzk h).2) hℓb] at h6 h7
  refine ⟨?_, fun x => ?_⟩
  · rw [← carried_symm_carried (a := W.jets) (b := W.squares)
      ((S.attach σ l k.1 (R₀ + 2 * r + 3) ℓ).operator hY hB')]
    exact isInvertible_carried h6
  · have h8 : ‖(W.jets x.1, x.2)‖ = ‖x‖ := by
      rw [Prod.norm_mk, W.norm_jets]
      rfl
    exact h8.symm.trans_le ((h7 _).trans_eq (congrArg _ (W.norm_carried_apply _ x)))

end SurfaceEnds

variable {ℓ : CylinderSystem}

/-- The functions of the further unknowns and equations of a system on the cylinder. -/
theorem CylinderSystem.IsRegular.eventually_border (hℓ : ℓ.IsRegular) : ∀ᶠ b : ℝ in atTop,
    ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation, Continuous f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ s t, b ≤ |s| → f (s, t) = 0 :=
  (eventually_all_finite ((finite_range _).union (finite_range _))).2 fun f hf => by
    obtain ⟨h1, h2, R, hR⟩ := hℓ.border f hf
    filter_upwards [eventually_ge_atTop R] with b hb
    exact ⟨h1, h2, fun s t hs => hR s t (hb.trans hs)⟩

/-- **Systems that are attached far out are regular**, with one bound. -/
theorem exists_isRegular_attach (hY : IsSurfaceField v σ l Y) (hℓ : ℓ.IsRegular) {κ : ℝ}
    (hκ : 0 < κ) : ∃ ε > 0, ∃ κ' > 0, ∃ a : ℝ, ∀ (S : SurfaceSystem v) (p : v.Domain) (ρ x : ℝ),
      S.IsRegular hY κ → p ∈ v.punctures → S.limit p = ℓ.limit (-σ p) → S.IsClose σ l p ρ ε →
        a ≤ ρ → ρ + a ≤ x → (S.attach σ l p x ℓ).IsRegular hY κ' := by
  obtain ⟨c₀, hc₀⟩ := exists_isInvertibleBy hℓ.isInvertible
  obtain ⟨c, hc, hcκ, hc'⟩ : ∃ c : ℝ, 4 ≤ c ∧ κ⁻¹ ≤ c ∧ c₀ ≤ c :=
    ⟨max 4 (max κ⁻¹ c₀), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hc0 : 0 < c := by linarith
  obtain ⟨R₀, hR₀⟩ := exists_surfaceEnds hY
  obtain ⟨R, hR⟩ := hℓ.exists_eq
  have h1 : ∀ᶠ a : ℝ in atTop, 0 ≤ a ∧ R₀ ≤ a ∧ neckSlope ≤ a ∧ 24 * c ^ 2 * neckSlope ≤ a ∧
      2 * R ≤ a := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop R₀,
      eventually_ge_atTop neckSlope, eventually_ge_atTop (24 * c ^ 2 * neckSlope),
      eventually_ge_atTop (2 * R)] with a h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  have h2 : ∀ᶠ x : ℝ in atTop, ∀ p ∈ v.punctures,
      (∀ S : SurfaceSystem v, IsBoundedTerm v S.term →
        IsBoundedTerm v (S.attach σ l p x ℓ).term) ∧
      ∀ S : SurfaceSystem v, S.limit p = ℓ.limit (-σ p) → HasEndLoops σ l S.limit S.term →
        HasEndLoops σ l (S.attach σ l p x ℓ).limit (S.attach σ l p x ℓ).term :=
    (eventually_all_finset _).2 fun p hp => (SurfaceSystem.eventually_isBoundedTerm_attach hℓ
      hp).and (SurfaceSystem.eventually_hasEndLoops_attach hℓ)
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 (h1.and (h2.and hℓ.eventually_border))
  refine ⟨1 / (16 * c ^ 2), by positivity, 1 / (2 * c ^ 3), by positivity, 4 * |a₀| + 5,
    fun S p ρ x hS hp hSp hSε hρ hx => ?_⟩
  have ha := le_abs_self a₀
  have ha' := abs_nonneg a₀
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, ρ + 2 * r + 3 = x := ⟨(x - ρ - 3) / 2, by ring⟩
  have hr : 2 * |a₀| + 1 ≤ r := by linarith
  obtain ⟨-, h3, -⟩ := (ha₀ ρ (by linarith)).1
  obtain ⟨-, -, h4, h5, h6⟩ := (ha₀ r (by linarith)).1
  obtain ⟨h7, h8⟩ := (ha₀ (ρ + 2 * r + 3) (by linarith)).2.1 p hp
  have h9 := (ha₀ (r / 2) (by linarith)).2.2
  obtain ⟨W⟩ := hR₀ ρ h3
  have hB := h7 S hS.isBoundedTerm
  have hr0 : 0 < r := by linarith
  have hlim (q : v.Domain) : (S.attach σ l p (ρ + 2 * r + 3) ℓ).limit q = ℓ.limit (σ p) ∨
      (S.attach σ l p (ρ + 2 * r + 3) ℓ).limit q = S.limit q := by
    obtain rfl | hq := eq_or_ne p q
    · exact .inl (S.limit_attach_self _)
    · exact .inr (S.limit_attach_of_ne hq.symm _)
  have h10 (y) : ‖y‖ ≤ c * ‖S.operator hY hS.isBoundedTerm y‖ :=
    ((le_inv_mul_iff₀ hκ).2 (hS.le_norm y)).trans (mul_le_mul_of_nonneg_right hcκ (norm_nonneg _))
  obtain ⟨h11, h12⟩ := W.isInvertible_attach (k := ⟨p, hp⟩) (r := ⟨r, hr0⟩) (R := R) (c := c)
    hS.isBoundedTerm hB (fun z hz P => hS.norm_le z P hz) hSp hSε hℓ (fun s t h => hR _ _ _ (by
      rwa [Units.val_neg, Int.cast_neg, neg_mul])) h9 hS.isInvertible h10
    (fun y => (hc₀.norm_le y).trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))) hc
    (by positivity) (mul_one_div_cancel (by positivity)).le h4 h5 h6
  refine ⟨hB, fun z P hz => ?_, fun q hq => ?_, fun q hq => ?_, h8 S hSp hS.hasEndLoops,
    hS.even.add hℓ.even, h11, by positivity, fun y => ?_⟩
  · rw [SurfaceSystem.term_attach_apply]
    exact hS.norm_le z P hz
  · rcases hlim q with h | h <;> rw [h]
    exacts [hℓ.isSymmetricLoop _, hS.isSymmetricLoop q hq]
  · rcases hlim q with h | h <;> rw [h]
    exacts [hℓ.isNondegeneratePotential _, hS.isNondegeneratePotential q hq]
  · rw [one_div_mul_eq_div, div_le_iff₀' (by positivity)]
    exact h12 y

end FarFloer.Taubes
