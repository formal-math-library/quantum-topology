import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Composition
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Moves

/-!
# Cocycles whose data compare without twists

If charges and scalars compare the data of two cocycles on one group, and there are no twists, then
the charges change the fermion layer of one cocycle to that of the other, and the scalars change the
phases.

## Main definitions

* `FurtherProofs.EmergentFermions.gaugeScalar`: the cochain that changes the phases.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {K : Type} [Group K] {c : CentralInvolution K} {z z' : Supersimplex K} {i : K → ZMod 2}
  {x x' : AssociatorCochain c} {L L' : K → K → K → K → ℂˣ} {a : K → K → ZMod 2}
  {S : K → K → K → ℂˣ}

theorem IsShiftInvariant.gauge (hz : IsShiftInvariant c z) {k : K → K → K → ZMod 2}
    (hk : ∀ e₀ e₁ e₂ a₀ a₁ a₂ g, k (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = k a₀ a₁ a₂) : IsShiftInvariant c (gauge k 0 z) where
  pullback_shift v e g := by
    obtain ⟨r, hr⟩ := hz.pullback_shift v e g
    refine ⟨r, ?_⟩
    change Supersimplex.gauge (fun a b d => k (c.shift (e a) (v a * g)) (c.shift (e b) (v b * g))
      (c.shift (e d) (v d * g))) 0 (pullback _ z) = _
    simp only [hk, hr]
    exact gauge_translate _ _ _ _

theorem AreComparable.charge_shift (h : AreComparable x L x' L' 0 a S) (e e' : ZMod 2) (k l : K) :
    a (c.shift e k) (c.shift e' l) = a k l := by
  obtain ⟨r, hr, rfl, -⟩ := h
  rw [r.charge_shift, hr, Pi.zero_apply, zero_mul, add_zero]

theorem AreComparable.scalar_shift (h : AreComparable x L x' L' 0 0 S) (e₀ e₁ e₂ : ZMod 2)
    (k l m : K) : S (c.shift e₀ k) (c.shift e₁ l) (c.shift e₂ m) = S k l m := by
  obtain ⟨r, hr, hr', -, h₂, -⟩ := h
  have h1 := isAssocScalar_iff.1 h₂ e₀ e₁ e₂ k l m
  have h0 : lift 0 = 0 := rfl
  simpa [hr, hr', sourceExponent, targetExponent, pairRoot, h0, root_zero] using h1

/-- Scalars that compare data change the phases. -/
theorem IsDatum.rephase (h' : IsDatum z i x' L') (h : AreComparable x L x' L' 0 0 S) :
    IsDatum (rephase (fun a₀ a₁ a₂ a₃ => S (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) (a₂ * a₃⁻¹)) z) i x L := by
  obtain ⟨r, hr, hr', h₁, h₂, h₃⟩ := h
  refine ⟨h'.bit_shift, h'.majorana, fun k l g => ?_, fun k l m g => ?_, fun k l m n g => ?_⟩
  · have h2 := h₁.twist k l
    simp only [hr, Pi.zero_apply, add_zero] at h2
    exact h2.trans (h'.twist k l g)
  · have h2 := h₁.charge k l m
    simp only [hr', Pi.zero_apply, add_zero, zero_add] at h2
    exact h2.trans (h'.charge k l m g)
  · have h2 := isHomomorphismScalar_iff.1 h₃ k l m n
    have h0 : lift 0 = 0 := rfl
    simp only [hr, hr', Pi.zero_apply, add_zero, mul_zero, zero_mul, h0, root_zero, one_mul,
      h'.phase k l m n g] at h2
    let F (a₀ a₁ a₂ a₃ : K) : ℂˣ := S (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) (a₂ * a₃⁻¹)
    have f₀ : F (l * (m * (n * g))) (m * (n * g)) (n * g) g = S l m n := by
      simp only [F, mul_inv_cancel_right]
    have f₁ : F (k * (l * (m * (n * g)))) (m * (n * g)) (n * g) g = S (k * l) m n := by
      simp only [F, mul_inv_cancel_right, ← mul_assoc k l]
    have f₂ : F (k * (l * (m * (n * g)))) (l * (m * (n * g))) (n * g) g = S k (l * m) n := by
      simp only [F, mul_inv_cancel_right, ← mul_assoc l m]
    have f₃ : F (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g)) g = S k l (m * n) := by
      simp only [F, mul_inv_cancel_right, ← mul_assoc m n]
    have f₄ : F (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g)) (n * g) = S k l m := by
      simp only [F, mul_inv_cancel_right]
    rw [← mul_div_cancel_right (L k l m n) (S (k * l) m n * S k l (m * n)), ← h2]
    simp only [EmergentFermions.rephase]
    change _ = _ * (F _ _ _ _ / F _ _ _ _ * F _ _ _ _ / F _ _ _ _ * F _ _ _ _) * _
    rw [f₀, f₁, f₂, f₃, f₄]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_div]
    abel

/-- The layers of a cocycle are functions of its data. -/
theorem IsDatum.layers_eq (h : IsDatum z i x L) (h' : IsDatum z' i x L) :
    Supercocycle.twist z.parity = Supercocycle.twist z'.parity ∧ z.majorana = z'.majorana ∧
      z.fermion = z'.fermion ∧ z.phase = z'.phase := by
  have h1 : z.majorana = z'.majorana := h.majorana.trans h'.majorana.symm
  have h2 : Supercocycle.twist z.parity = Supercocycle.twist z'.parity := by
    funext a b e
    have := (h.twist_apply a b e).symm.trans (h'.twist_apply a b e)
    rwa [h1, add_left_inj] at this
  have h3 : z.fermion = z'.fermion := by
    funext a b e f
    have := (h.charge_apply a b e f).symm.trans (h'.charge_apply a b e f)
    simpa only [closedFermion, h1, h2, add_left_inj] using this
  refine ⟨h2, h1, h3, ?_⟩
  funext a b e f g
  have := (h.phase_apply a b e f g).symm.trans (h'.phase_apply a b e f g)
  simpa only [h1, h2, h3, mul_left_inj] using this

/-- A function of pairs as a function of triples that right translations keep. -/
def homogeneousPair (a : K → K → ZMod 2) (a₀ a₁ a₂ : K) : ZMod 2 := a (a₀ * a₁⁻¹) (a₁ * a₂⁻¹)

/-- The cochain that changes the phases. -/
noncomputable def gaugeScalar (i : K → ZMod 2) (z : Supersimplex K) (a : K → K → ZMod 2)
    (S : K → K → K → ℂˣ) (k l m : K) : ℂˣ :=
  S k l m * root (2 * (2 * lift (gaugeCell (homogeneousPair a) (stepBit i) (twist z.parity)
    z.majorana z.fermion (k * (l * m)) (l * m) m 1 + (a k l + a (k * l) m + a l m + a k (l * m) +
      a k l * a (k * l) m + a l m * a k (l * m)))))

theorem compositeRoot_self (q₀ q₁ q₂ q₃ : ZMod 2) :
    compositeRoot 0 0 0 0 0 0 q₀ q₁ q₂ q₃ q₀ q₁ q₂ q₃ =
      2 * (2 * lift (q₀ + q₁ + q₂ + q₃ + q₀ * q₁ + q₂ * q₃)) := by
  revert q₀ q₁ q₂ q₃
  decide

/-- **Cocycles whose data compare without twists** differ by coboundaries in the fermion layer and
in the phases. -/
theorem AreComparable.eq_rephase_gauge (E : AreComparable x L x' L' 0 a S) (h : IsDatum z i x L)
    (h' : IsDatum z' i x' L') (hz : IsShiftInvariant c z') :
    let F := gaugeScalar i z' a S
    let y := rephase (fun a₀ a₁ a₂ a₃ => F (a₀ * a₁⁻¹) (a₁ * a₂⁻¹) (a₂ * a₃⁻¹))
      (gauge (homogeneousPair a) 0 z')
    (∀ e₀ e₁ e₂ k l m, F (c.shift e₀ k) (c.shift e₁ l) (c.shift e₂ m) = F k l m) ∧
      z.fermion = y.fermion ∧ z.phase = y.phase := by
  intro F y
  have hk (e₀ e₁ e₂ a₀ a₁ a₂ g) : homogeneousPair a (c.shift e₀ (a₀ * g)) (c.shift e₁ (a₁ * g))
      (c.shift e₂ (a₂ * g)) = homogeneousPair a a₀ a₁ a₂ := by
    simp only [homogeneousPair, IsDatum.shift_mul_inv_shift, E.charge_shift]
  obtain ⟨x'', L'', h''⟩ := (hz.gauge hk).exists_isDatum h'.bit_shift h'.majorana
  have h1 (k l : K) : homogeneousPair a (k * l) l 1 = a k l := by
    simp only [homogeneousPair, mul_inv_cancel_right, inv_one, mul_one]
  have h2 := E.trans (areComparable_gauge h' hk h'')
  have h3 : a + a = 0 := funext fun k => funext fun l => CharTwo.add_self_eq_zero _
  simp only [h1, add_zero] at h2
  have h5 : AreComparable x L x'' L'' 0 0 F := by
    convert h2 using 1
    · exact h3.symm
    · funext k l m
      simp only [F, gaugeScalar, Pi.zero_apply, compositeRoot_self, mul_assoc, ← root_add,
        ← four_lift_add]
  obtain ⟨-, -, h6, h7⟩ := h.layers_eq (h''.rephase h5)
  exact ⟨h5.scalar_shift, h6, h7⟩

end FurtherProofs.EmergentFermions
