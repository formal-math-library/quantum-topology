/-
Renumbering and reparametrising the circles of a system.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ShiftTurns

/-!
# Reparametrised systems

A system renumbered and reparametrised, in either direction, has the same pairings of its arcs and
the same turns between base angles, so the number of a change of tether is that of the system at
the corresponding angles.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsReparametrised g g' ρ H`: the lifts of the changes of parameter.
* `FloerTheory.AbsoluteGrading.reparamAngles ρ H`: the corresponding angles.

## Main results

* `FloerTheory.AbsoluteGrading.IsReparametrised.baseTurns_eq`: the turns between base angles.
* `FloerTheory.AbsoluteGrading.IsReparametrised.changeNumber_eq`: the number of a change of tether.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} {d : ℕ}

/-- `g'` is `g` renumbered by `ρ`, its parameters changed by maps with lifts `H`. -/
structure IsReparametrised (g g' : Fin d → Circle → S) (ρ : Equiv.Perm (Fin d))
    (H : Fin d → ℝ → ℝ) : Prop where
  /-- The lifts are continuously differentiable. -/
  contDiff : ∀ k, ContDiff ℝ 1 (H k)
  /-- Their derivatives have no zero. -/
  deriv_ne_zero : ∀ k x, deriv (H k) x ≠ 0
  /-- The curves. -/
  curve : ∀ k x, g' k (Circle.exp x) = g (ρ k) (Circle.exp (H k x))

/-- The angles on the system of the angles `θ` on the reparametrised one. -/
def reparamAngles (ρ : Equiv.Perm (Fin d)) (H : Fin d → ℝ → ℝ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  fun j => H (ρ.symm j) (θ (ρ.symm j))

variable {g g' : Fin d → Circle → S} {ρ : Equiv.Perm (Fin d)} {H : Fin d → ℝ → ℝ}

/-- The corresponding angles give the same points. -/
theorem IsReparametrised.apply_angles (h : IsReparametrised g g' ρ H) (θ : Fin d → ℝ) (k : Fin d) :
    g (ρ k) (Circle.exp (reparamAngles ρ H θ (ρ k))) = g' k (Circle.exp (θ k)) := by
  rw [reparamAngles, Equiv.symm_apply_apply, h.curve]

/-- The ranges correspond. -/
theorem IsReparametrised.range_subset (h : IsReparametrised g g' ρ H) (k : Fin d) :
    range (g' k) ⊆ range (g (ρ k)) := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective t
  exact ⟨_, (h.curve k x).symm⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The velocity of a reparametrised curve. -/
theorem IsReparametrised.velocity_eq (h : IsReparametrised g g' ρ H) (hg : IsCurveFamily g)
    (hg' : IsCurveFamily g') (k : Fin d) (x : ℝ) :
    velocity (g' k) (Circle.exp x) =
      deriv (H k) x • velocity (g (ρ k)) (Circle.exp (H k x)) := by
  have h₁ := hasDerivAt_velocity (hg'.contMDiff k) x
  have h₂ := (hasDerivAt_velocity (hg.contMDiff (ρ k)) (H k x)).scomp x
    ((h.contDiff k).differentiable one_ne_zero x).hasDerivAt
  simp only [h.curve] at h₁
  exact h₁.unique h₂

/-- The ratio of the velocity of a reparametrised curve. -/
theorem IsReparametrised.velocityRatio_eq (h : IsReparametrised g g' ρ H) (hg : IsCurveFamily g)
    (hg' : IsCurveFamily g') (σ : S → ℂ) (k : Fin d) (x : ℝ) :
    velocityRatio σ (g' k) (Circle.exp x) =
      ((deriv (H k) x ^ 4 : ℝ) : ℂ) * velocityRatio σ (g (ρ k)) (Circle.exp (H k x)) := by
  simp only [velocityRatio, h.velocity_eq hg hg', h.curve, Complex.real_smul]
  push_cast
  ring

variable [Nonempty S] {Φ : ℝ → S → S} {V : S → ℂ} {W : Set S} {s : ℝ}

/-- **The arcs of a reparametrised system** pair as those of the system. -/
theorem IsReparametrised.pairing_arcs (h : IsReparametrised g g' ρ H) (hΦ : IsPush Φ V)
    (hs : s ≠ 0) (hg : ∀ k, Continuous (g k)) (hg' : ∀ k, Continuous (g' k))
    (hW : PushApart Φ W (⋃ k, range (g k)) s) {p q : Fin d → ℝ}
    (hp : ∀ k, g' k (Circle.exp (p k)) ∈ W) (hq : ∀ k, g' k (Circle.exp (q k)) ∈ W) {Q : Chain S}
    (hQ : IsPushable Φ s W Q) :
    pairing Φ s (arcs g' p q) Q =
      pairing Φ s (arcs g (reparamAngles ρ H p) (reparamAngles ρ H q)) Q := by
  refine linearMap_apply_eq fun δ hδ => ?_
  simp only [arcs, map_sum, LinearMap.coe_sum, Finset.sum_apply, pairing_single_single, one_mul]
  rw [← Equiv.sum_comp ρ fun k => pairWeight Φ s
    (arc (g k) (reparamAngles ρ H p k) (reparamAngles ρ H q k)) δ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [reparamAngles, Equiv.symm_apply_apply]
  have key : ∀ u, u ≠ 0 → |u| ≤ |s| → crossCount (Φ u) (arc (g' k) (p k) (q k)) δ =
      crossCount (Φ u) (arc (g (ρ k)) (H k (p k)) (H k (q k))) δ := by
    intro u hu hus
    have hWk : PushApart Φ W (range (g (ρ k))) u := fun t t' ht ht' hts h0 x hx y hy =>
      hW t t' (ht.trans hus) (ht'.trans hus) hts h0 x hx y (mem_iUnion.2 ⟨ρ k, hy⟩)
    have hWk' : PushApart Φ W (range (g' k)) u := fun t t' ht ht' hts h0 x hx y hy =>
      hWk t t' ht ht' hts h0 x hx y (h.range_subset k hy)
    have hd := (hQ δ hδ).mono hus
    have hpk : g (ρ k) (Circle.exp (H k (p k))) ∈ W := h.curve k _ ▸ hp k
    have hqk : g (ρ k) (Circle.exp (H k (q k))) ∈ W := h.curve k _ ▸ hq k
    have h₁ := isPushablePath_arc (hg' k) hWk' (hp k) (hq k)
    have h₂ := isPushablePath_arc (hg (ρ k)) hWk hpk hqk
    have hc : Continuous (Φ u ∘ δ) := (continuous_push hΦ u).comp hd.continuous
    have e₁ : ∀ v, g (ρ k) v ≠ (Φ u ∘ δ) 0 ∧ g (ρ k) v ≠ (Φ u ∘ δ) 1 := fun v =>
      ⟨hWk.symm.ne hΦ.apply_zero hu le_rfl (mem_range_self v) hd.start_mem,
        hWk.symm.ne hΦ.apply_zero hu le_rfl (mem_range_self v) hd.end_mem⟩
    have e₂ : ∀ {x : ℝ}, g' k (Circle.exp x) ∈ W → ∀ t, g' k (Circle.exp x) ≠ (Φ u ∘ δ) t :=
      fun hx t => hd.apart.ne hΦ.apply_zero hu le_rfl hx (mem_range_self t)
    refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
    rw [crossCount_mul (continuous_push hΦ u) h₁.continuous hd.continuous
        (endsApart_push hΦ hu h₁ hd),
      crossCount_mul (continuous_push hΦ u) h₂.continuous hd.continuous
        (endsApart_push hΦ hu h₂ hd),
      pairIncrement_arc_left (hg' k) hc (fun v => by
        obtain ⟨x, rfl⟩ := Circle.exp_surjective v
        rw [h.curve]
        exact e₁ _) fun t => ⟨e₂ (hp k) t, e₂ (hq k) t⟩,
      pairIncrement_arc_left (hg (ρ k)) hc e₁ fun t =>
        ⟨(h.curve k (p k)).symm ▸ e₂ (hp k) t, (h.curve k (q k)).symm ▸ e₂ (hq k) t⟩,
      show g' k ∘ Circle.exp = (g (ρ k) ∘ Circle.exp) ∘ H k from funext (h.curve k)]
    exact pairIncrement_comp ((hg (ρ k)).comp Circle.exp.continuous) hc (h.contDiff k).continuous
      continuous_id (fun x => e₁ _) fun t => by
        simp only [Function.comp_apply, ← h.curve]
        exact ⟨e₂ (hp k) t, e₂ (hq k) t⟩
  rw [pairWeight, pairWeight, key s hs le_rfl, key (-s) (neg_ne_zero.2 hs) (abs_neg s).le]

variable {I I' : IndexData S} {W' : Set S} {z z' : S} {τ τ₁ : Tether S d}

omit [Nonempty S] in
/-- **The turns between base angles** of a reparametrised system. -/
theorem IsReparametrised.baseTurns_eq (h : IsReparametrised g g' ρ H) (hI : IsIndexData I W z)
    (hI' : IsIndexData I' W' z') (hsect : I'.sect = I.sect) (hg : IsSystemData I W z g)
    (hg' : IsSystemData I' W' z' g') (τ τ₁ : Tether S d) :
    baseTurns I' g' τ τ₁ = baseTurns I g ⟨reparamAngles ρ H τ.base, τ.chain⟩
      ⟨reparamAngles ρ H τ₁.base, τ₁.chain⟩ := by
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [baseTurns_mul_velocity hI' hg', baseTurns_mul_velocity hI hg]
  conv_rhs => rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [reparamAngles, Equiv.symm_apply_apply, hsect]
  have hH := h.contDiff k
  set r : ℝ → ℂ := fun x => ((deriv (H k) x ^ 4 : ℝ) : ℂ)
  have hr0 : ∀ x, 0 < deriv (H k) x ^ 4 := fun x =>
    (by decide : Even 4).pow_pos (h.deriv_ne_zero k x)
  have hrc : Continuous r :=
    Complex.continuous_ofReal.comp (hH.continuous_deriv le_rfl |>.pow 4)
  have hv := continuous_velocityRatio hI.sect (hg.family.contMDiff (ρ k)) (hg.sect_ne_zero (ρ k))
  have hv0 : ∀ t, velocityRatio I.sect (g (ρ k)) t ≠ 0 :=
    velocityRatio_ne_zero (hg.family.velocity_ne_zero (ρ k)) (hg.sect_ne_zero (ρ k))
  have hL : ∀ x, Complex.log (r x * velocityRatio I.sect (g (ρ k)) (Circle.exp (H k x))) =
      (Real.log (deriv (H k) x ^ 4) : ℂ) +
        Complex.log (velocityRatio I.sect (g (ρ k)) (Circle.exp (H k x))) := fun x =>
    Complex.log_ofReal_mul (hr0 x) (hv0 _)
  have e₁ : increment r (τ₁.base k) (τ.base k) = (Real.log (deriv (H k) (τ.base k) ^ 4) : ℂ) -
      (Real.log (deriv (H k) (τ₁.base k) ^ 4) : ℂ) :=
    increment_eq (L := fun x => (Real.log (deriv (H k) x ^ 4) : ℂ))
      (Complex.continuous_ofReal.comp ((hH.continuous_deriv le_rfl |>.pow 4).log
        fun x => (hr0 x).ne')).continuousOn
      fun x _ => by rw [← Complex.ofReal_exp, Real.exp_log (hr0 x)]
  have e₂ : increment (fun x => velocityRatio I.sect (g (ρ k)) (Circle.exp (H k x))) (τ₁.base k)
      (τ.base k) = increment (fun x => velocityRatio I.sect (g (ρ k)) (Circle.exp x))
        (H k (τ₁.base k)) (H k (τ.base k)) := by
    obtain ⟨a, b, hab⟩ := bddBelow_bddAbove_iff_subset_Icc.1
      ⟨(isCompact_uIcc (a := τ₁.base k) (b := τ.base k)).bddBelow_image hH.continuous.continuousOn,
        (isCompact_uIcc (a := τ₁.base k) (b := τ.base k)).bddAbove_image
          hH.continuous.continuousOn⟩
    exact increment_comp (f := fun x => velocityRatio I.sect (g (ρ k)) (Circle.exp x))
      hH.continuous.continuousOn (fun x hx => hab (mem_image_of_mem _ hx))
      (hv.comp Circle.exp.continuous).continuousOn fun x _ => hv0 _
  simp only [h.velocityRatio_eq hg.family hg'.family]
  rw [increment_mul (g := fun x => velocityRatio I.sect (g (ρ k)) (Circle.exp (H k x)))
    hrc.continuousOn (fun x _ => Complex.ofReal_ne_zero.2 (hr0 x).ne')
    (hv.comp (Circle.exp.continuous.comp hH.continuous)).continuousOn (fun x _ => hv0 _), e₁, e₂,
    hL, hL]
  ring

/-- **The number of a change of tether** of a reparametrised system. -/
theorem IsReparametrised.changeNumber_eq (h : IsReparametrised g g' ρ H)
    (hI : IsIndexData I W z) (hg : IsSystemData I W z g) (hg' : IsSystemData I W z g')
    (hτ : IsTether I.push I.time W g' z τ) (hτ₁ : IsTether I.push I.time W g' z τ₁) :
    changeNumber I g' τ τ₁ = changeNumber I g ⟨reparamAngles ρ H τ.base, τ.chain⟩
      ⟨reparamAngles ρ H τ₁.base, τ₁.chain⟩ := by
  have hs := hI.ne_zero
  have hb : ∀ {θ : Fin d → ℝ}, (∀ k, g' k (Circle.exp (θ k)) ∈ W) →
      ∀ j, g j (Circle.exp (reparamAngles ρ H θ j)) ∈ W := fun {θ} hθ j => by
    rw [← Equiv.apply_symm_apply ρ j, h.apply_angles]
    exact hθ _
  have e : ∀ {Q : Chain S}, IsPushable I.push I.time W Q → _ := fun {Q} hQ =>
    h.pairing_arcs hI.push hs hg.family.continuous hg'.family.continuous hg.points hτ₁.base_mem
      hτ.base_mem (Q := Q) hQ
  simp only [changeNumber, tetherShift, tetherCycle, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, h.baseTurns_eq hI hI rfl hg hg', e hτ.pushable]
  rw [pairing_swap hI.push hs hτ₁.pushable (isPushable_arcs hg'.family.continuous hg'.points
      hτ₁.base_mem hτ.base_mem), e hτ₁.pushable,
    ← pairing_swap hI.push hs hτ₁.pushable (isPushable_arcs hg.family.continuous hg.points
      (hb hτ₁.base_mem) (hb hτ.base_mem))]

end FloerTheory.AbsoluteGrading
