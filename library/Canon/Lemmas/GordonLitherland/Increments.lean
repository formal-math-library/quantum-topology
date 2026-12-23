/-
Increases of real lifts of circle-valued functions along paths.
-/
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Knot.LinkingNumber

/-!
# Increases of lifts of circle-valued functions

For a continuous function on an interval with values in `ℝ / p` the increase of a real lift over
the interval does not depend on the lift.  It is additive, constant under deformations that keep
the two ends equal, and for the solid angle of a closed curve along another one it is the Gauss
linking integral.

## Main definitions

* `AddCircle.liftIncrease Φ a b`: the increase from `a` to `b` of a continuous lift of `Φ`.

## Main results

* `AddCircle.liftIncrease_eq`, `AddCircle.liftIncrease_add_adjacent`, `AddCircle.liftIncrease_add`.
* `AddCircle.liftIncrease_eq_of_homotopy`.
* `Knot.liftIncrease_solidAngleAt`.
-/

open Set

noncomputable section

namespace AddCircle

variable {p : ℝ}

/-- The increase from `a` to `b` of a continuous real lift of `Φ` on the interval between them;
`0` if there is no lift. -/
def liftIncrease (Φ : ℝ → AddCircle p) (a b : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc a b) ∧ ∀ t ∈ uIcc a b, (θ t : AddCircle p) = Φ t then
    h.choose b - h.choose a
  else 0

/-- A continuous real lift computes the increase. -/
theorem liftIncrease_eq {Φ : ℝ → AddCircle p} {a b : ℝ} {θ : ℝ → ℝ} {c : AddCircle p}
    (hθ : ContinuousOn θ (uIcc a b)) (h : ∀ t ∈ uIcc a b, (θ t : AddCircle p) = Φ t + c) :
    liftIncrease Φ a b = θ b - θ a := by
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hex : ∃ ψ : ℝ → ℝ, ContinuousOn ψ (uIcc a b) ∧
      ∀ t ∈ uIcc a b, (ψ t : AddCircle p) = Φ t :=
    ⟨fun t => θ t - d, hθ.sub continuousOn_const, fun t ht => by
      rw [AddCircle.coe_sub, h t ht]; exact add_sub_cancel_right _ _⟩
  rw [liftIncrease, dif_pos hex]
  obtain ⟨hc, hs⟩ := hex.choose_spec
  have key := AddCircle.sub_eq_sub_of_coe_sub_eq (p := p) (c := -(d : AddCircle p))
    isPreconnected_uIcc hc hθ (fun t ht => by rw [hs t ht, h t ht]; exact sub_add_cancel_left _ _)
    left_mem_uIcc right_mem_uIcc
  linarith

/-- A circle-valued function that is continuous on an interval has a continuous lift there. -/
theorem exists_lift_uIcc {Φ : ℝ → AddCircle p} {a b : ℝ} (hΦ : ContinuousOn Φ (uIcc a b)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc a b) ∧ ∀ t ∈ uIcc a b, (θ t : AddCircle p) = Φ t := by
  obtain ⟨g, hg, hgΦ⟩ := exists_continuousOn_lift_image (p := p) (b := fun x : ℝ => x)
    isCompact_uIcc (convex_uIcc a b) nonempty_uIcc continuousOn_id Function.injective_id.injOn
    (Ω := Φ) (by simpa using hΦ)
  exact ⟨g, by simpa using hg, fun t ht => hgΦ t ⟨t, ht, rfl⟩⟩

/-- The increase is a lift of the change of the function. -/
theorem coe_liftIncrease {Φ : ℝ → AddCircle p} {a b : ℝ} (hΦ : ContinuousOn Φ (uIcc a b)) :
    (liftIncrease Φ a b : AddCircle p) = Φ b - Φ a := by
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc hΦ
  rw [liftIncrease_eq (c := 0) hθ fun t ht => by rw [h t ht, add_zero], AddCircle.coe_sub,
    h b right_mem_uIcc, h a left_mem_uIcc]

/-- Functions that agree on the interval have the same increase. -/
theorem liftIncrease_congr {Φ Ψ : ℝ → AddCircle p} {a b : ℝ} (h : EqOn Φ Ψ (uIcc a b)) :
    liftIncrease Φ a b = liftIncrease Ψ a b := by
  have hiff : (fun θ : ℝ → ℝ => ContinuousOn θ (uIcc a b) ∧
      ∀ t ∈ uIcc a b, (θ t : AddCircle p) = Φ t) =
      fun θ : ℝ → ℝ => ContinuousOn θ (uIcc a b) ∧
        ∀ t ∈ uIcc a b, (θ t : AddCircle p) = Ψ t := by
    funext θ
    refine propext (and_congr_right fun _ => forall₂_congr fun t ht => ?_)
    rw [h ht]
  classical
  exact congrArg (fun P : (ℝ → ℝ) → Prop =>
    if h : ∃ θ, P θ then h.choose b - h.choose a else 0) hiff

/-- The increase from a point to itself vanishes. -/
theorem liftIncrease_self (Φ : ℝ → AddCircle p) (a : ℝ) : liftIncrease Φ a a = 0 := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (Φ a)
  rw [liftIncrease_eq (c := 0) (θ := fun _ => θ) continuousOn_const fun t ht => ?_, sub_self]
  rw [uIcc_self, mem_singleton_iff] at ht
  rw [ht, add_zero]
  exact hθ

/-- Increases over adjacent intervals add up. -/
theorem liftIncrease_add_adjacent {Φ : ℝ → AddCircle p} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hΦ : ContinuousOn Φ (Icc a c)) :
    liftIncrease Φ a b + liftIncrease Φ b c = liftIncrease Φ a c := by
  have hac := hab.trans hbc
  rw [← uIcc_of_le hac] at hΦ
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc hΦ
  have h1 : uIcc a b ⊆ uIcc a c := by
    rw [uIcc_of_le hab, uIcc_of_le hac]; exact Icc_subset_Icc_right hbc
  have h2 : uIcc b c ⊆ uIcc a c := by
    rw [uIcc_of_le hbc, uIcc_of_le hac]; exact Icc_subset_Icc_left hab
  rw [liftIncrease_eq (c := 0) hθ fun t ht => by rw [h t ht, add_zero],
    liftIncrease_eq (c := 0) (hθ.mono h1) fun t ht => by rw [h t (h1 ht), add_zero],
    liftIncrease_eq (c := 0) (hθ.mono h2) fun t ht => by rw [h t (h2 ht), add_zero]]
  ring

/-- The increase of a sum is the sum of the increases. -/
theorem liftIncrease_add {Φ Ψ : ℝ → AddCircle p} {a b : ℝ} (hΦ : ContinuousOn Φ (uIcc a b))
    (hΨ : ContinuousOn Ψ (uIcc a b)) :
    liftIncrease (fun t => Φ t + Ψ t) a b = liftIncrease Φ a b + liftIncrease Ψ a b := by
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc hΦ
  obtain ⟨η, hη, h'⟩ := exists_lift_uIcc hΨ
  rw [liftIncrease_eq (Φ := Φ) (c := 0) hθ fun t ht => by rw [h t ht, add_zero],
    liftIncrease_eq (Φ := Ψ) (c := 0) hη fun t ht => by rw [h' t ht, add_zero],
    liftIncrease_eq (Φ := fun t => Φ t + Ψ t) (c := 0) (θ := fun t => θ t + η t) (hθ.add hη)
      fun t ht => by rw [AddCircle.coe_add, h t ht, h' t ht, add_zero]]
  ring

/-- The increase of an integer multiple is the multiple of the increase. -/
theorem liftIncrease_zsmul {Φ : ℝ → AddCircle p} {a b : ℝ} (k : ℤ)
    (hΦ : ContinuousOn Φ (uIcc a b)) :
    liftIncrease (fun t => k • Φ t) a b = k * liftIncrease Φ a b := by
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc hΦ
  rw [liftIncrease_eq (Φ := Φ) (c := 0) hθ fun t ht => by rw [h t ht, add_zero],
    liftIncrease_eq (Φ := fun t => k • Φ t) (c := 0) (θ := fun t => (k : ℝ) * θ t)
      (continuousOn_const.mul hθ) fun t ht =>
      by rw [← zsmul_eq_mul, AddCircle.coe_zsmul, h t ht, add_zero]]
  ring

/-- The increase of a finite sum is the sum of the increases. -/
theorem liftIncrease_finsetSum {ι : Type*} (s : Finset ι) {Φ : ι → ℝ → AddCircle p} {a b : ℝ}
    (hΦ : ∀ i ∈ s, ContinuousOn (Φ i) (uIcc a b)) :
    liftIncrease (fun t => ∑ i ∈ s, Φ i t) a b = ∑ i ∈ s, liftIncrease (Φ i) a b := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [liftIncrease_eq (c := 0) (θ := fun _ => (0 : ℝ)) continuousOn_const fun t _ => by simp,
      sub_self]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [liftIncrease_add (hΦ i (Finset.mem_insert_self i s))
        (continuousOn_finsetSum s fun j hj => hΦ j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hΦ j (Finset.mem_insert_of_mem hj)]

/-- The increase along a path in a set with a continuous lift is the change of the lift. -/
theorem liftIncrease_comp_eq {E : Type*} [TopologicalSpace E] {Ω : E → AddCircle p} {B : Set E}
    {g : E → ℝ} {c : AddCircle p} (hg : ContinuousOn g B)
    (hgΩ : ∀ x ∈ B, (g x : AddCircle p) = Ω x + c) {γ : ℝ → E} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hB : MapsTo γ (uIcc a b) B) :
    liftIncrease (fun t => Ω (γ t)) a b = g (γ b) - g (γ a) :=
  liftIncrease_eq (hg.comp hγ hB) fun _ ht => hgΩ _ (hB ht)

/-- The increase over a full period does not depend on where the period starts. -/
theorem liftIncrease_periodic {Φ : ℝ → AddCircle p} {T : ℝ} (hΦ : Continuous Φ)
    (hT : Function.Periodic Φ T) (a b : ℝ) :
    liftIncrease Φ a (a + T) = liftIncrease Φ b (b + T) := by
  obtain ⟨g, hg, h⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t, (g t : AddCircle p) = Φ t := by
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (Φ 0)
    obtain ⟨F, ⟨-, hF⟩, -⟩ :=
      (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts ⟨Φ, hΦ⟩ (a₀ := 0)
        (e₀ := e) he
    exact ⟨F, F.continuous, congrFun hF⟩
  rw [liftIncrease_eq (c := 0) hg.continuousOn fun t _ => by rw [h, add_zero],
    liftIncrease_eq (c := 0) hg.continuousOn fun t _ => by rw [h, add_zero]]
  exact sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) isPreconnected_univ (f := fun t => g (t + T))
    (g := g) (by fun_prop) hg.continuousOn (fun t _ => by rw [h, h, hT t, sub_self])
    (mem_univ a) (mem_univ b)

/-- **Homotopy invariance.**  Along a continuous deformation that keeps equal values at the two
ends the increase does not change. -/
theorem liftIncrease_eq_of_homotopy {H : ℝ → ℝ → AddCircle p} {a b : ℝ}
    (hH : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ uIcc a b))
    (hends : ∀ s ∈ Icc (0 : ℝ) 1, H s a = H s b) :
    liftIncrease (H 0) a b = liftIncrease (H 1) a b := by
  obtain ⟨g, hg, hgH⟩ := exists_continuousOn_lift_image (p := p) (b := fun x : ℝ × ℝ => x)
    (isCompact_Icc.prod isCompact_uIcc) ((convex_Icc (0 : ℝ) 1).prod (convex_uIcc a b))
    ((nonempty_Icc.2 zero_le_one).prod nonempty_uIcc) continuousOn_id Function.injective_id.injOn
    (Ω := fun q : ℝ × ℝ => H q.1 q.2) (by simpa using hH)
  rw [image_id'] at hg hgH
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (fun t => (s, t)) (uIcc a b) (Icc 0 1 ×ˢ uIcc a b) :=
    fun s hs t ht => ⟨hs, ht⟩
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, liftIncrease (H s) a b = g (s, b) - g (s, a) := fun s hs =>
    liftIncrease_eq (c := 0) (hg.comp (by fun_prop) (hline s hs)) fun t ht => by
      rw [add_zero]; exact hgH _ (hline s hs ht)
  rw [hstep 0 (left_mem_Icc.2 zero_le_one), hstep 1 (right_mem_Icc.2 zero_le_one)]
  refine sub_eq_sub_of_coe_sub_eq (p := p) (c := 0) isPreconnected_Icc
    (f := fun s => g (s, b)) (g := fun s => g (s, a)) (hg.comp (by fun_prop) fun s hs =>
      ⟨hs, right_mem_uIcc⟩) (hg.comp (by fun_prop) fun s hs => ⟨hs, left_mem_uIcc⟩)
    (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [hgH _ ⟨hs, right_mem_uIcc⟩, hgH _ ⟨hs, left_mem_uIcc⟩, hends s hs, sub_self]

end AddCircle

namespace Knot

/-- The solid angle of a closed curve, followed along another, increases over one period by the
Gauss linking integral. -/
theorem liftIncrease_solidAngleAt {C γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ) (hne : ∀ u t, C u ≠ γ t) :
    AddCircle.liftIncrease (fun t => solidAngleAt C (γ t)) 0 (2 * Real.pi) =
      linkingIntegral C γ := by
  have : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩
  obtain ⟨F, hF, hFΩ, h⟩ := exists_lift_solidAngleAt hC hp hγ hne
  rw [AddCircle.liftIncrease_eq hF.continuousOn fun t _ => hFΩ t, h]

/-- In multiples of the period `4π` the increase is the linking number. -/
theorem liftIncrease_solidAngleAt_eq_mul {C γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hC : ContDiff ℝ 1 C)
    (hp : Function.Periodic C (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ (2 * Real.pi)) (hne : ∀ u t, C u ≠ γ t) :
    AddCircle.liftIncrease (fun t => solidAngleAt C (γ t)) 0 (2 * Real.pi) =
      4 * Real.pi * curveLinkingNumber C γ := by
  rw [liftIncrease_solidAngleAt hC hp hγ hne]
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral hC hγ hp hγp hne
  have hk' : curveLinkingNumber C γ = k := by
    rw [curveLinkingNumber, hk, mul_div_cancel_left₀ _ (by positivity), round_intCast]
  rw [hk', hk]

end Knot
