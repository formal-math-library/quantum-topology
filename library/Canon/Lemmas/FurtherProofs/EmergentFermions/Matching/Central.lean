import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Cochains
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Adjustment
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Gauge
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Pullback

/-!
# Comparisons that a deck transformation passes

Let `u` be a central involution of a group `G` in the kernel of a homomorphism `π : G →* K`. If `u`
passes a comparison of data over `G` that come from `K`, then `u` passes its composites with
comparisons from `K`, and the cochain that changes the phases.

## Main definitions

* `FurtherProofs.EmergentFermions.IsCentralPair`: the charges of a comparison that `u` passes.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {G K : Type} [Group G] [Group K] {u : CentralInvolution G} {π : G →* K}

theorem IsCentralTriple.mul_root {S : G → G → G → ℂˣ} {κ : G → Additive ℂˣ}
    (h : IsCentralTriple u (fun g h k => .ofMul (S g h k)) κ)
    {P : G → G → G → ZMod 8} (hP : ∀ g h, P u.elt g h + P g h u.elt = P g u.elt h) :
    IsCentralTriple u (fun g h k => .ofMul (S g h k * root (P g h k))) κ := fun g g' => by
  simp only [← h g g', ofMul_mul, ← hP, root_add]
  abel

/-- The charges of a comparison that an involution passes. -/
structure IsCentralPair (u : CentralInvolution G) (a : G → G → ZMod 2) : Prop where
  comm (g : G) : a u.elt g = a g u.elt
  left (g h : G) : a (u.elt * g) h = a g h + a (g * h) u.elt + a g u.elt
  right (g h : G) : a g (u.elt * h) = a g h + a (g * h) u.elt + a h u.elt

variable {c : CentralInvolution K} {c' : CentralInvolution G} {hπ : π c'.elt = c.elt}
  {x x' : AssociatorCochain c} {L L' : G → G → G → G → ℂˣ} {t : G → ZMod 2} {a : G → G → ZMod 2}
  {S : G → G → G → ℂˣ}

theorem AreComparable.isCentralPair
    (h : AreComparable (x.pullback π hπ) L (x'.pullback π hπ) L' t a S) (hu : π u.elt = 1)
    (hx : x.IsNormal) (hx' : x'.IsNormal) (ha : ∀ g, a u.elt g = a g u.elt) :
    IsCentralPair u a := by
  obtain ⟨r, -, rfl, h₁, -⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hl (g h : G) : r.charge (u.elt * g) h =
      r.charge g h + r.charge (g * h) u.elt + r.charge g u.elt := by
    have h3 := h₁.charge u.elt g h
    change _ + (_ + x.charge (π _) _ _) = x'.charge (π _) _ _ + _ at h3
    rw [hu, hx.one_left, hx'.one_left, ha, ha] at h3
    linear_combination h3 - r.charge g u.elt * h2
  refine ⟨ha, hl, fun g h => ?_⟩
  have h3 := h₁.charge g u.elt h
  change _ + (_ + x.charge _ (π _) _) = x'.charge _ (π _) _ + _ at h3
  rw [hu, hx.one_middle, hx'.one_middle, u.comm g, hl, ha] at h3
  linear_combination -h3 + (r.charge g u.elt - r.charge h u.elt) * h2

theorem compositeRoot_deck (r₀ r₁ r₂ q e₀ e₁ e₂ k : ZMod 2) :
    compositeRoot 0 r₀ r₀ 0 r₀ r₀ e₀ (q + e₂ + e₀) q e₂ 0 k k 0 +
        compositeRoot r₀ r₁ r₂ r₀ r₁ r₂ q e₂ e₁ (q + e₂ + e₁) k 0 0 k =
      compositeRoot r₀ 0 r₀ r₀ 0 r₀ e₀ (q + e₂ + e₀) e₁ (q + e₂ + e₁) 0 k 0 k := by
  revert r₀ r₁ r₂ q e₀ e₁ e₂ k
  decide +kernel

/-- The scalars of the composite with a comparison from `K`. -/
theorem IsCentralTriple.trans {κ : G → Additive ℂˣ} {t' : K → ZMod 2} {a' : K → K → ZMod 2}
    {S' : K → K → K → ℂˣ} (h : IsCentralTriple u (fun g h k => .ofMul (S g h k)) κ)
    (ha : IsCentralPair u a) (h' : IsNormalComparison t' a' S') (hu : π u.elt = 1) :
    IsCentralTriple u (fun g h k => .ofMul (S g h k * S' (π g) (π h) (π k) *
      root (compositeRoot (t' (π g)) (t' (π h)) (t' (π (g * h))) (t' (π g)) (t' (π h))
        (t' (π (g * h))) (a g h) (a (g * h) k) (a h k) (a g (h * k)) (a' (π g) (π h))
          (a' (π (g * h)) (π k)) (a' (π h) (π k)) (a' (π g) (π (h * k)))))) κ := by
  refine IsCentralTriple.mul_root (fun g k => ?_) fun g k => ?_
  · simp only [hu, h'.scalar, mul_one]
    exact h g k
  · simp only [map_mul, hu, one_mul, h'.twist, h'.charge, u.comm, ha.left, ha.right, ha.comm]
    exact compositeRoot_deck ..

/-- The cochain that changes the phases. -/
theorem IsCentralTriple.gaugeScalar {κ : G → Additive ℂˣ} {z : Supersimplex K} {i : K → ZMod 2}
    (h : IsCentralTriple u (fun g h k => .ofMul (S g h k)) κ) (ha : IsCentralPair u a)
    (hz : IsNormalised z) (hi : ∀ k, stepBit i k k = 0) (hu : π u.elt = 1) :
    IsCentralTriple u (fun g h k => .ofMul (gaugeScalar (i ∘ π) (pullback π z) a S g h k)) κ := by
  refine h.mul_root fun g k => ?_
  rw [← four_lift_add]
  refine congrArg (fun b => 2 * (2 * lift b)) ?_
  have hi' (k l : G) : stepBit (i ∘ π) k l = stepBit i (π k) (π l) := by
    simp only [stepBit, Function.comp, map_mul, map_inv]
  have ht (g h k : G) : twist (pullback π z).parity g h k = twist z.parity (π g) (π h) (π k) := rfl
  have hm (g h k : G) : (pullback π z).majorana g h k = z.majorana (π g) (π h) (π k) := rfl
  have hf (g h k l : G) : (pullback π z).fermion g h k l = z.fermion (π g) (π h) (π k) (π l) := rfl
  have h₁ (g h k : G) : homogeneousPair a (g * (h * k)) (h * k) k = a g h := by
    simp [homogeneousPair, mul_assoc]
  have h₂ (g h k : G) : homogeneousPair a (g * (h * k)) k 1 = a (g * h) k := by
    simp [homogeneousPair, mul_assoc]
  have h₃ (g h : G) : homogeneousPair a (g * h) h 1 = a g h := by
    simp [homogeneousPair]
  simp only [gaugeCell, h₁, h₂, h₃, hi', ht, hm, hf]
  simp only [map_mul, map_one, hu, hi, hz.majorana, hz.fermion, twist_self hz.parity, u.comm,
    ha.left, ha.right, ha.comm, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  generalize a g k = b₀, a g u.elt = b₁, a k u.elt = b₂, a (g * k) u.elt = b₃,
    stepBit i (π k) 1 = b₄, z.majorana (π g * π k) (π k) 1 = b₅
  revert b₀ b₁ b₂ b₃ b₄ b₅
  decide

end FurtherProofs.EmergentFermions
