/-
The boundary map keeps or reverses the cyclic order.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Independence
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue

/-!
# The boundary map and the cyclic order

An injective continuous map of the projective line keeps or reverses the cyclic order of all
tuples: after a rotation it fixes one point, the circle without the point is an interval of
angles, an injective continuous function there is monotone, and it extends to the angles of the
line by adding multiples of `π`.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isInPositiveOrder_or_rev`: the topological fact.
* `GarsideBaxter.HigherTeichmuller.exists_boundaryHomeomorphism`: two discrete faithful cocompact
  representations of one group are carried to each other by a bijection of the projective line,
  continuous both ways, equivariant, monotone, attracting points to attracting points.
* `GarsideBaxter.HigherTeichmuller.isPositiveRep_congr`: positivity does not depend on the
  hyperbolic structure.
-/

open Matrix Filter Topology Projectivization FockGoncharov GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization Real

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- The point of the disc of the line at an angle. -/
theorem lineDirection_circlePoint (θ : ℝ) :
    lineDirection (circlePoint θ) = (Real.sin θ ^ 2, Real.sin θ * Real.cos θ) := by
  simp [circlePoint, lineDirection_mk, Real.sin_sq_add_cos_sq]

/-- The point of the line at an angle depends continuously on the angle. -/
theorem continuous_lineDirection_circlePoint :
    Continuous fun θ => lineDirection (circlePoint θ) := by
  simp only [lineDirection_circlePoint]
  fun_prop

/-- The angle in `(0, π)` of a line other than that of angle `0`. -/
def slopeAngle (q : ℝ × ℝ) : ℝ :=
  π / 2 - Real.arctan (q.2 / q.1)

/-- The angle read from a point lies in `(0, π)`. -/
theorem slopeAngle_mem (q : ℝ × ℝ) : slopeAngle q ∈ Set.Ioo 0 π := by
  have h1 := Real.arctan_lt_pi_div_two (q.2 / q.1)
  have h2 := Real.neg_pi_div_two_lt_arctan (q.2 / q.1)
  constructor <;> simp only [slopeAngle] <;> linarith

/-- The angle read from the point of a line is an angle of that line. -/
theorem circlePoint_slopeAngle {x : ℙ ℝ (Fin 2 → ℝ)} (h : (lineDirection x).1 ≠ 0) :
    circlePoint (slopeAngle (lineDirection x)) = x := by
  induction x using Projectivization.ind with
  | h v hv =>
  have hp := (sq_add_sq_pos hv).ne'
  simp only [lineDirection_mk] at h ⊢
  have hv0 : v 0 ≠ 0 := fun e => h (by simp [e])
  have ht : v 0 * v 1 / (v 0 ^ 2 + v 1 ^ 2) / (v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2)) = v 1 / v 0 := by
    field_simp
  refine mk_eq_of_eq_smul _ _ (1 / Real.sqrt (1 + (v 1 / v 0) ^ 2) / v 0) ?_
  ext i
  simp only [slopeAngle, ht, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  fin_cases i <;> simp [Real.cos_arctan, Real.sin_arctan] <;> field_simp

/-- Only the line at angle zero has first coordinate zero on the circle. -/
theorem lineDirection_fst_ne_zero {x : ℙ ℝ (Fin 2 → ℝ)} (h : x ≠ circlePoint 0) :
    (lineDirection x).1 ≠ 0 := by
  induction x using Projectivization.ind with
  | h v hv =>
  intro h0
  simp [lineDirection_mk, (sq_add_sq_pos hv).ne'] at h0
  exact h (mk_eq_of_eq_smul _ _ (v 1) (funext fun i => by fin_cases i <;> simp [h0]))

/-- Angles of a monotone lift make an ordered tuple. -/
theorem isInPositiveOrder_of_lift {h : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)} {F : ℝ → ℝ}
    (hF : ∀ θ ∈ Set.Ico (0 : ℝ) π, h (circlePoint θ) = circlePoint (F θ))
    (hmono : StrictMonoOn F (Set.Ico 0 π))
    (hspan : ∀ a ∈ Set.Ico (0 : ℝ) π, ∀ b ∈ Set.Ico (0 : ℝ) π, F a < F b + π)
    {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} (hx : IsInPositiveOrder x) :
    IsInPositiveOrder fun i => h (x i) := by
  obtain ⟨θ, hθ, hθπ, hxθ⟩ := isInPositiveOrder_iff_exists_angle.1 hx
  set k : ℝ → ℤ := fun t => toIcoDiv Real.pi_pos 0 t
  set m : ℝ → ℝ := fun t => t - k t * π with hm
  have hmem : ∀ t, m t ∈ Set.Ico (0 : ℝ) π := fun t => by
    have := sub_toIcoDiv_zsmul_mem_Ico Real.pi_pos 0 t
    rwa [zero_add, zsmul_eq_mul] at this
  set ψ : ℝ → ℝ := fun t => F (m t) + k t * π with hψ
  have hcases : ∀ s t, s < t → k s < k t ∨ (k s = k t ∧ m s < m t) := fun s t hst => by
    rcases lt_trichotomy (k s) (k t) with h | h | h
    · exact .inl h
    · exact .inr ⟨h, by simp only [hm, h]; linarith⟩
    · have h' : (k t : ℝ) + 1 ≤ k s := by exact_mod_cast h
      obtain ⟨h1, -⟩ := hmem s
      obtain ⟨-, h2⟩ := hmem t
      simp only [hm] at h1 h2
      nlinarith [Real.pi_pos]
  have hψm : StrictMono ψ := fun s t hst => by
    rcases hcases s t hst with h | ⟨h, h'⟩
    · have h' : (k s : ℝ) + 1 ≤ k t := by exact_mod_cast h
      have := hspan _ (hmem s) _ (hmem t)
      simp only [hψ]
      nlinarith [Real.pi_pos]
    · have := hmono (hmem s) (hmem t) h'
      simp only [hψ, h]
      linarith
  refine isInPositiveOrder_iff_exists_angle.2 ⟨ψ ∘ θ, hψm.comp hθ, fun i j => ?_, fun i => ?_⟩
  · have e : ψ (θ i + π) = ψ (θ i) + π := by
      have hk : k (θ i + π) = k (θ i) + 1 := toIcoDiv_add_right Real.pi_pos 0 (θ i)
      simp only [hψ, hm, hk]
      push_cast
      rw [show θ i + π - ((k (θ i) : ℝ) + 1) * π = θ i - k (θ i) * π by ring]
      ring
    exact lt_of_lt_of_eq (hψm (hθπ i j)) e
  · show h (x i) = circlePoint (ψ (θ i))
    rw [hxθ, circlePoint_add_int_mul_pi, ← hF _ (hmem _)]
    congr 1
    show _ = circlePoint (θ i - (k (θ i) : ℝ) * π)
    rw [show θ i - (k (θ i) : ℝ) * π = θ i + ((-k (θ i) : ℤ) : ℝ) * π by push_cast; ring,
      circlePoint_add_int_mul_pi]

/-- Reversing an ordered tuple and reflecting the circle orders it again. -/
theorem isInPositiveOrder_of_lift_anti {h : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)} {F : ℝ → ℝ}
    (hF : ∀ θ ∈ Set.Ico (0 : ℝ) π, h (circlePoint θ) = circlePoint (F θ))
    (hanti : StrictAntiOn F (Set.Ico 0 π))
    (hspan : ∀ a ∈ Set.Ico (0 : ℝ) π, ∀ b ∈ Set.Ico (0 : ℝ) π, F a < F b + π)
    {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)} (hx : IsInPositiveOrder x) :
    IsInPositiveOrder fun i => h (x i.rev) := by
  set σ : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ) := fun z =>
    circlePoint (-(exists_circlePoint_eq z).choose)
  have hσ : ∀ θ, σ (circlePoint θ) = circlePoint (-θ) := fun θ => by
    have e := (exists_circlePoint_eq (circlePoint θ)).choose_spec
    refine lineDirection_injective ?_
    have e' := congrArg lineDirection e
    simp only [σ, lineDirection_circlePoint, Prod.mk.injEq, Real.sin_neg, Real.cos_neg] at e' ⊢
    exact ⟨by linear_combination e'.1, by linear_combination -e'.2⟩
  obtain ⟨θ, hθ, hθπ, hxθ⟩ := isInPositiveOrder_iff_exists_angle.1 <|
    isInPositiveOrder_of_lift (h := σ ∘ h) (F := fun t => -F t)
      (fun t ht => by rw [Function.comp_apply, hF t ht, hσ]) hanti.neg
      (fun a ha b hb => by linarith [hspan b hb a ha]) hx
  refine isInPositiveOrder_iff_exists_angle.2 ⟨fun i => -θ i.rev,
    fun i j hij => neg_lt_neg (hθ (Fin.rev_lt_rev.2 hij)),
    fun i j => by linarith [hθπ j.rev i.rev], fun i => ?_⟩
  refine lineDirection_injective ?_
  have e := congrArg lineDirection (hxθ i.rev)
  obtain ⟨t, ht⟩ := exists_circlePoint_eq (h (x i.rev))
  simp only [Function.comp_apply] at e ⊢
  rw [← ht, hσ] at e
  rw [← ht]
  simp only [lineDirection_circlePoint, Prod.mk.injEq, Real.sin_neg, Real.cos_neg] at e ⊢
  exact ⟨by linear_combination e.1, by linear_combination -e.2⟩

/-- **A continuous injective map of the circle keeps or reverses the cyclic order.** -/
theorem isInPositiveOrder_or_rev {h : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)}
    (hinj : Function.Injective h)
    (hc : ∀ θ, ContinuousAt (fun t => lineDirection (h (circlePoint t))) θ) :
    (∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
        IsInPositiveOrder fun i => h (x i)) ∨
      ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
        IsInPositiveOrder fun i => h (x i.rev) := by
  obtain ⟨b, hb⟩ := exists_circlePoint_eq (h (circlePoint 0))
  set R := planeRotation b
  set h' := fun z => R • h z with hh'
  have hfix : h' (circlePoint 0) = circlePoint 0 := by
    rw [hh']
    simp only [R, ← hb, planeRotation_smul_circlePoint, sub_self]
  have hinj' : Function.Injective h' := fun _ _ e => hinj (smul_left_cancel R e)
  set φ : ℝ → ℝ := fun t => slopeAngle (lineDirection (h' (circlePoint t))) with hφ
  have hne : ∀ t ∈ Set.Ioo (0 : ℝ) π, (lineDirection (h' (circlePoint t))).1 ≠ 0 := fun t ht =>
    lineDirection_fst_ne_zero fun e => ht.1.ne'
      (eq_zero_of_circlePoint_eq ⟨ht.1.le, ht.2⟩ (hinj' (e.trans hfix.symm)))
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) π, h' (circlePoint t) = circlePoint (φ t) := fun t ht =>
    (circlePoint_slopeAngle (hne t ht)).symm
  have hcont : ContinuousOn φ (Set.Ioo 0 π) := fun t ht => ContinuousAt.continuousWithinAt <| by
    have h1 : ContinuousAt (fun t => lineDirection (h' (circlePoint t))) t := by
      have := (continuousAt_moveDisk R (h (circlePoint t))).comp (f := fun t =>
        lineDirection (h (circlePoint t))) (x := t) (hc t)
      simpa only [hh', Function.comp_def, moveDisk_lineDirection] using this
    exact continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp'
      ((continuousAt_snd.comp' h1).div (continuousAt_fst.comp' h1) (hne t ht)))
  have hinjOn : Set.InjOn φ (Set.Ioo 0 π) := fun s hs t ht e => by
    have h1 : circlePoint s = circlePoint t :=
      hinj' (by rw [hval s hs, hval t ht, e])
    by_contra hne'
    have key : ∀ p q, p ∈ Set.Ioo (0 : ℝ) π → q ∈ Set.Ioo (0 : ℝ) π → p < q →
        circlePoint p ≠ circlePoint q := fun p q hp hq hpq e => by
      have e2 := congrArg (fun z => planeRotation p • z) e
      simp only [planeRotation_smul_circlePoint, sub_self] at e2
      linarith [eq_zero_of_circlePoint_eq ⟨by linarith, by linarith [hp.1, hq.2]⟩ e2.symm]
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact key s t hs ht hlt h1
    · exact key t s ht hs hlt h1.symm
  have back : ∀ {n : ℕ} (x : Fin n → ℙ ℝ (Fin 2 → ℝ)),
      IsInPositiveOrder (fun i => h' (x i)) → IsInPositiveOrder fun i => h (x i) := by
    intro n x hx
    have := IsInPositiveOrder.smul hx R⁻¹
    simpa only [hh', inv_smul_smul] using this
  set F : ℝ → ℝ := fun t => if t = 0 then 0 else φ t with hF
  set G : ℝ → ℝ := fun t => if t = 0 then π else φ t with hG
  have hφmem : ∀ t, φ t ∈ Set.Ioo 0 π := fun t => slopeAngle_mem _
  have hpos : ∀ {t : ℝ}, t ∈ Set.Ico (0 : ℝ) π → t ≠ 0 → t ∈ Set.Ioo (0 : ℝ) π := fun ht h0 =>
    ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo Real.pi_pos hcont hinjOn with hm | hm
  · left
    intro n x hx
    refine back x (isInPositiveOrder_of_lift (F := F) (fun t ht => ?_) ?_ ?_ hx)
    · by_cases h0 : t = 0
      · simp [hF, h0, hfix]
      · simp [hF, h0, hval t (hpos ht h0)]
    · intro s hs t ht hst
      have ht0 : t ≠ 0 := (lt_of_le_of_lt hs.1 hst).ne'
      by_cases hs0 : s = 0
      · simp only [hF, hs0, if_true, if_neg ht0]
        exact (hφmem t).1
      · simp only [hF, if_neg hs0, if_neg ht0]
        exact hm (hpos hs hs0) (hpos ht ht0) hst
    · intro s _ t _
      simp only [hF]
      split_ifs <;> linarith [Real.pi_pos, (hφmem s).2, (hφmem t).1]
  · right
    intro n x hx
    refine back (fun i => x i.rev)
      (isInPositiveOrder_of_lift_anti (F := G) (fun t ht => ?_) ?_ ?_ hx)
    · by_cases h0 : t = 0
      · have := circlePoint_add_int_mul_pi 0 1
        simp only [Int.cast_one, one_mul, zero_add] at this
        simp [hG, h0, hfix, this]
      · simp [hG, h0, hval t (hpos ht h0)]
    · intro s hs t ht hst
      have ht0 : t ≠ 0 := (lt_of_le_of_lt hs.1 hst).ne'
      by_cases hs0 : s = 0
      · simp only [hG, hs0, if_true, if_neg ht0]
        exact (hφmem t).2
      · simp only [hG, if_neg hs0, if_neg ht0]
        exact hm (hpos hs hs0) (hpos ht ht0) hst
    · intro s _ t _
      simp only [hG]
      split_ifs <;> linarith [Real.pi_pos, (hφmem s).2, (hφmem t).1]

variable {Γ : Type*} [Group Γ] {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)}

section

variable (h₀ : IsDiscreteFaithful ρ₀) (hc₀ : IsCocompactRep ρ₀) (h₁ : IsDiscreteFaithful ρ₁)
  (hc₁ : IsCocompactRep ρ₁)

include h₀ hc₀ h₁ hc₁

/-- The boundary map is continuous in the angle. -/
theorem continuousAt_boundaryMap_circlePoint (θ : ℝ) :
    ContinuousAt (fun t => lineDirection (boundaryMap ρ₀ ρ₁ (circlePoint t))) θ := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(continuous_lineDirection_circlePoint.tendsto θ).eventually
    (continuousAt_boundaryMap h₀ hc₀ h₁ hc₁ (circlePoint θ) hε)] with t ht
  exact ht _ rfl

/-- **The boundary homeomorphism.** -/
theorem exists_boundaryHomeomorphism :
    ∃ h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ),
      (∀ θ, ContinuousAt (fun t => lineDirection (h (circlePoint t))) θ) ∧
      (∀ θ, ContinuousAt (fun t => lineDirection (h.symm (circlePoint t))) θ) ∧
      (∀ (γ : Γ) (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
        ∀ x, h (M • x) = N • h x) ∧
      (∀ γ x, IsAttracting ρ₀ γ x → IsAttracting ρ₁ γ (h x)) ∧
      h '' geodesicEndpoints ρ₀ = geodesicEndpoints ρ₁ ∧
      ((∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
          IsInPositiveOrder fun i => h (x i)) ∨
        ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
          IsInPositiveOrder fun i => h (x i.rev)) := by
  have h01 := boundaryMap_leftInverse h₀ hc₀ h₁ hc₁
  have h10 := boundaryMap_leftInverse h₁ hc₁ h₀ hc₀
  refine ⟨⟨boundaryMap ρ₀ ρ₁, boundaryMap ρ₁ ρ₀, h01, h10⟩,
    continuousAt_boundaryMap_circlePoint h₀ hc₀ h₁ hc₁,
    continuousAt_boundaryMap_circlePoint h₁ hc₁ h₀ hc₀,
    fun γ M N hM hN x => boundaryMap_smul h₀ hc₀ h₁ hc₁ hM hN x,
    fun γ x hx => isAttracting_boundaryMap h₀ hc₀ h₁ hc₁ hx, Set.Subset.antisymm ?_ ?_,
    isInPositiveOrder_or_rev h01.injective
      (continuousAt_boundaryMap_circlePoint h₀ hc₀ h₁ hc₁)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact boundaryMap_mem_geodesicEndpoints h₀ hc₀ h₁ hc₁ hx
  · exact fun y hy => ⟨_, boundaryMap_mem_geodesicEndpoints h₁ hc₁ h₀ hc₀ hy, h10 y⟩

/-- **Positivity does not depend on the hyperbolic structure.** -/
theorem isPositiveRep_congr {m : ℕ} (ρ : Γ →* RealPGL m) :
    IsPositiveRep ρ₀ ρ ↔ IsPositiveRep ρ₁ ρ := by
  refine ⟨?_, ?_⟩
  · exact isPositiveRep_of_boundaryMap
      (fun γ x hx => isAttracting_boundaryMap h₁ hc₁ h₀ hc₀ hx)
      ((isInPositiveOrder_or_rev (boundaryMap_leftInverse h₁ hc₁ h₀ hc₀).injective
        (continuousAt_boundaryMap_circlePoint h₁ hc₁ h₀ hc₀)).imp
          (fun h n x _ => h n x) fun h n x _ => h n x)
  · exact isPositiveRep_of_boundaryMap
      (fun γ x hx => isAttracting_boundaryMap h₀ hc₀ h₁ hc₁ hx)
      ((isInPositiveOrder_or_rev (boundaryMap_leftInverse h₀ hc₀ h₁ hc₁).injective
        (continuousAt_boundaryMap_circlePoint h₀ hc₀ h₁ hc₁)).imp
          (fun h n x _ => h n x) fun h n x _ => h n x)

end

end GarsideBaxter.HigherTeichmuller
