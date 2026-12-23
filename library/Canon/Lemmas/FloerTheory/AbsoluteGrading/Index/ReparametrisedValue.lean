/-
The crossing value of a reparametrised system.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Reparametrise

/-!
# The crossing value of a reparametrised system

When the second of two systems is renumbered and its parameters are changed by increasing maps, the
crossing value at the corresponding angles does not change.

## Main results

* `FloerTheory.AbsoluteGrading.IsReparametrised.fieldLog_eq`: the logarithm.
* `FloerTheory.AbsoluteGrading.IsReparametrised.crossingValue_right`: **the value**.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {g g' e : Fin d → Circle → S} {ρ : Equiv.Perm (Fin d)} {H : Fin d → ℝ → ℝ}
  {I : IndexData S} {W : Set S} {z : S}

/-- **The logarithm of the field** does not change under an increasing change of parameter. -/
theorem IsReparametrised.fieldLog_eq (h : IsReparametrised g g' ρ H)
    (hH : ∀ k x, 0 < deriv (H k) x) (hI : IsIndexData I W z) (hg : IsSystemData I W z g)
    (hg' : IsCurveFamily g') (b θ : Fin d → ℝ) :
    fieldLog I.field I.sect g' b θ =
      fieldLog I.field I.sect g (reparamAngles ρ H b) (reparamAngles ρ H θ) := by
  rw [fieldLog, fieldLog]
  conv_rhs => rw [← Equiv.sum_comp ρ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [reparamAngles, Equiv.symm_apply_apply]
  have hc := (h.contDiff k).continuous
  set t := Circle.exp (H k (b k))
  set r := deriv (H k) (b k)
  have hr : 0 < r := hH k _
  have hv := hg.family.velocity_ne_zero (ρ k) t
  have hr4 : (0 : ℝ) < r ^ 4 := pow_pos hr 4
  have e₁ : Complex.log (velocity (g' k) (Circle.exp (b k)) ^ 4 /
      I.sect (g' k (Circle.exp (b k)))) = (Real.log (r ^ 4) : ℂ) +
        Complex.log (velocity (g (ρ k)) t ^ 4 / I.sect (g (ρ k) t)) := by
    rw [← Complex.log_ofReal_mul hr4 (div_ne_zero (pow_ne_zero _ hv) (hg.sect_ne_zero _ _)),
      h.velocity_eq hg.family hg', h.curve, Complex.real_smul, mul_pow, mul_div_assoc,
      Complex.ofReal_pow]
  have e₂ : Complex.log (I.field (g' k (Circle.exp (b k))) / velocity (g' k) (Circle.exp (b k))) =
      (Real.log r⁻¹ : ℂ) + Complex.log (I.field (g (ρ k) t) / velocity (g (ρ k)) t) := by
    rw [← Complex.log_ofReal_mul (inv_pos.2 hr) (div_ne_zero (hg.field_ne_zero _ _) hv),
      h.velocity_eq hg.family hg', h.curve, Complex.real_smul]
    congr 1
    push_cast
    rw [div_mul_eq_div_div, inv_mul_eq_div]
    ring
  have e₃ : increment (fieldRatio I.field I.sect (g' k)) (b k) (θ k) =
      increment (fieldRatio I.field I.sect (g (ρ k))) (H k (b k)) (H k (θ k)) := by
    obtain ⟨p, q, hpq⟩ := bddBelow_bddAbove_iff_subset_Icc.1
      ⟨(isCompact_uIcc (a := b k) (b := θ k)).bddBelow_image hc.continuousOn,
        (isCompact_uIcc (a := b k) (b := θ k)).bddAbove_image hc.continuousOn⟩
    rw [show fieldRatio I.field I.sect (g' k) =
      fun x => fieldRatio I.field I.sect (g (ρ k)) (H k x) from
        funext fun x => by simp only [fieldRatio, h.curve]]
    exact increment_comp hc.continuousOn (fun x hx => hpq (mem_image_of_mem _ hx))
      (continuous_fieldRatio hI.field hI.sect (hg.family.continuous _)
        (hg.sect_ne_zero _)).continuousOn
      fun x _ => div_ne_zero (pow_ne_zero _ (hg.field_ne_zero _ _)) (hg.sect_ne_zero _ _)
  rw [e₁, e₂, e₃, Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- The turn at a point does not see changes of parameter. -/
theorem IsReparametrised.turnTerm_eq (h : IsReparametrised g g' ρ H)
    (he : IsCurveFamily e) (hg : IsCurveFamily g) (hg' : IsCurveFamily g') (V : S → ℂ) {p : S}
    {i j : Fin d} {s : Circle} {x : ℝ} (hs : e i s = p) (hx : g' j (Circle.exp x) = p) :
    Index.turnTerm e g' V p = Index.turnTerm e g V p := by
  classical
  rw [Index.turnTerm_eq he hg' V hs hx, Index.turnTerm_eq he hg V hs ((h.curve j x).symm.trans hx)]
  refine if_congr ?_ rfl rfl
  rw [h.velocity_eq hg hg', Complex.real_smul]
  set u := velocity (e i) s
  set v := velocity (g (ρ j)) (Circle.exp (H j x))
  set r := deriv (H j) x
  rw [show (starRingEnd ℂ) u * ((r : ℂ) * v) = (r : ℂ) * ((starRingEnd ℂ) u * v) by ring,
    show (starRingEnd ℂ) (V p) * ((r : ℂ) * v) = (r : ℂ) * ((starRingEnd ℂ) (V p) * v) by ring,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  generalize ((starRingEnd ℂ) u * v).im = a
  generalize ((starRingEnd ℂ) (V p) * u).im = b
  generalize ((starRingEnd ℂ) (V p) * v).im = c
  rw [show r * a * b * (r * c) = (r * r) * (a * b * c) by ring]
  exact ⟨fun hh => (pos_iff_neg_of_mul_neg hh).1 (mul_self_pos.2 (h.deriv_ne_zero j x)),
    mul_neg_of_pos_of_neg (mul_self_pos.2 (h.deriv_ne_zero j x))⟩

variable [Nonempty S]

/-- **The crossing value** when the second system is reparametrised. -/
theorem IsReparametrised.crossingValue_right (h : IsReparametrised g g' ρ H)
    (hH : ∀ k x, 0 < deriv (H k) x) (hI : IsIndexData I W z) (hA : IsSystemData I W z e)
    (hg : IsSystemData I W z g) (hg' : IsSystemData I W z g') {τ τ' : Tether S d}
    (hτ : IsTether I.push I.time W e z τ) (hτ' : IsTether I.push I.time W g' z τ')
    {θ θ' : Fin d → ℝ} (hθ : ∀ k, e k (Circle.exp (θ k)) ∈ W)
    (hθ' : ∀ k, g' k (Circle.exp (θ' k)) ∈ W)
    (hm : SymmetricProductSpace.mk (fun k => e k (Circle.exp (θ k))) = SymmetricProductSpace.mk fun k => g' k (Circle.exp (θ' k))) :
    crossingValue I τ τ' e g' θ θ' = crossingValue I τ ⟨reparamAngles ρ H τ'.base, τ'.chain⟩ e g θ
      (reparamAngles ρ H θ') := by
  classical
  set τ₁ : Tether S d := ⟨reparamAngles ρ H τ'.base, τ'.chain⟩
  have hs := hI.ne_zero
  have hb : ∀ {θ : Fin d → ℝ}, (∀ k, g' k (Circle.exp (θ k)) ∈ W) →
      ∀ j, g j (Circle.exp (reparamAngles ρ H θ j)) ∈ W := fun {θ} hθ j => by
    rw [← Equiv.apply_symm_apply ρ j, h.apply_angles]
    exact hθ _
  have harc : ∀ {Q : Chain S}, IsPushable I.push I.time W Q →
      pairing I.push I.time Q (arcs g' τ'.base θ') =
        pairing I.push I.time Q (arcs g τ₁.base (reparamAngles ρ H θ')) := fun {Q} hQ => by
    rw [pairing_swap hI.push hs hQ (isPushable_arcs hg'.family.continuous hg'.points hτ'.base_mem
        hθ'), h.pairing_arcs hI.push hs hg.family.continuous hg'.family.continuous hg.points
        hτ'.base_mem hθ' hQ, ← pairing_swap hI.push hs hQ (isPushable_arcs hg.family.continuous
        hg.points (hb hτ'.base_mem) (hb hθ'))]
  have hft : fieldTurns I.field I.sect e g' τ.base τ'.base θ θ' =
      fieldTurns I.field I.sect e g τ.base τ₁.base θ (reparamAngles ρ H θ') := by
    rw [fieldTurns, fieldTurns, h.fieldLog_eq hH hI hg hg'.family]
  have hturn : ∀ k, Index.turnTerm e g' I.field (e k (Circle.exp (θ k))) =
      Index.turnTerm e g I.field (e k (Circle.exp (θ k))) := fun k => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hm
    exact h.turnTerm_eq hA.family hg.family hg'.family _ rfl
      (j := σ.symm k) (x := θ' (σ.symm k)) (by simpa using congrFun hσ (σ.symm k))
  have eP := harc (hτ.isPushable_position hA.family.continuous hA.points hθ)
  simp only [position, map_add, LinearMap.add_apply] at eP
  simp only [crossingValue, interiorValue, position, tetherShift, map_add, LinearMap.add_apply, hft,
    hturn, harc hτ'.pushable, show τ₁.chain = τ'.chain from rfl]
  linear_combination eP

end FloerTheory.AbsoluteGrading

end
