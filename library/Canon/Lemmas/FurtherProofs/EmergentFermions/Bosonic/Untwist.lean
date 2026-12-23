import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Phase

/-!
# Families whose phases do not depend on the twist
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

theorem Pairing.edges_self {ι : Type} (γ : Pairing ι) (i : ι) :
    edges (twist γ.val) i i i i i = 0 := by
  unfold edges
  rw [(γ.twist_self i i).1]
  decide

namespace Family

variable {V : Type} (Φ : Family V)

/-- The family of a cocycle of degree four, without Majorana and fermion layers. -/
def ofPhase (ν : V → V → V → V → V → Additive ℂˣ)
    (hν : ∀ a b c d e g, deltaFour ν a b c d e g = 0) : Family V where
  val γ v :=
    { zeroWith γ.val with
      phase := fun a b c d e => (ν (v a) (v b) (v c) (v d) (v e)).toMul
      phase_coboundary := fun a b c d e g => by
        refine Eq.trans ?_ ((zeroWith γ.val).coboundary_phase a b c d e g)
        refine Eq.trans (b := (1 : ℂˣ)) (hν (v a) (v b) (v c) (v d) (v e) (v g)) ?_
        simp [zeroWith, zero] }
  parity_eq _ _ := rfl
  val_comp _ _ _ := rfl
  val_shift _ _ _ := Supersimplex.ext rfl rfl rfl rfl

/-- The family with phases that do not depend on the twist. -/
noncomputable def untwist : Family V :=
  Φ.rephase (fun γ v => (-(homotopyThree (Φ.phaseOver γ) (0, v 0) (1, v 1) (2, v 2) (3, v 3) +
    ((twist γ.val 0 1 2).val : ℤ) • Φ.halfSlant (v 2) (v 3))).toMul) fun γ p v => by
      have h : Φ.phaseOver (γ.shift p) = Φ.phaseOver γ := by
        unfold phaseOver
        rw [over_shift]
        rfl
      rw [h, show twist (γ.shift p).val = twist γ.val from twist_add _ _]

theorem homotopyThree_comp {ι κ A : Type} [AddCommGroup A]
    (f : ι × V → ι × V → ι × V → ι × V → ι × V → A) (φ : κ → ι) (a b c d : κ × V) :
    homotopyThree (fun p q r s t => f (φ p.1, p.2) (φ q.1, q.2) (φ r.1, r.2) (φ s.1, s.2)
      (φ t.1, t.2)) a b c d =
      homotopyThree f (φ a.1, a.2) (φ b.1, b.2) (φ c.1, c.2) (φ d.1, d.2) := rfl

theorem val_untwist {ι : Type} (γ : Pairing ι) (v : ι → V) : Φ.untwist.val γ v =
    EmergentFermions.rephase (fun a b c d => (-(homotopyThree (Φ.phaseOver γ) (a, v a) (b, v b)
      (c, v c) (d, v d) + ((twist γ.val a b c).val : ℤ) • Φ.halfSlant (v c) (v d))).toMul)
      (Φ.val γ v) := by
  refine congrArg (EmergentFermions.rephase · _) (funext fun a => funext fun b => funext fun c =>
    funext fun d => ?_)
  have h : Φ.phaseOver (γ.comp ![a, b, c, d]) = fun p q r s t => Φ.phaseOver γ
      (![a, b, c, d] p.1, p.2) (![a, b, c, d] q.1, q.2) (![a, b, c, d] r.1, r.2)
      (![a, b, c, d] s.1, s.2) (![a, b, c, d] t.1, t.2) := by
    unfold phaseOver
    rw [over_comp]
    rfl
  beta_reduce
  rw [h, homotopyThree_comp]
  exact congrArg₂ (fun x y : Additive ℂˣ => (-(x + y)).toMul) rfl rfl

variable {Φ}

namespace IsPhase

theorem phase_untwist (h : Φ.IsPhase) (hs : ∀ x y z, Φ.slantTwo 1 x y z =
    Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y) {ι : Type} (γ : Pairing ι) (v : ι → V)
    (a b c d e : ι) : Additive.ofMul ((Φ.untwist.val γ v).phase a b c d e) =
      Φ.phase 0 (v a) (v b) (v c) (v d) (v e) := by
  have h1 := eq_deltaThree_homotopyThree (h.deltaFour_phaseOver γ) a b c d e
    (v a) (v b) (v c) (v d) (v e)
  have h2 (t : ZMod 2) (x y z : V) : Φ.slantTwo t x y z =
      (t.val : ℤ) • (Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y) := by
    have h3 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h3 t with rfl | rfl
    · exact (h.slantTwo_zero _ _ _).trans (zero_smul ℤ _).symm
    · exact (hs _ _ _).trans (one_zsmul _).symm
  have h4 : twist γ.val b c d = twist γ.val a b c + twist γ.val a b d + twist γ.val a c d := by
    rw [twist_eq γ.val a b c d]
    ring
  rw [h.shuffleOneThree_over, shuffleTwoTwo_over, shuffleThreeOne_over, h2,
    h.slantThree_eq (χ := Φ.halfSlant) fun x y => half_add_half _] at h1
  have h5 : Additive.ofMul ((Φ.val γ v).phase a b c d e) =
      Φ.phaseOver γ (a, v a) (b, v b) (c, v c) (d, v d) (e, v e) := by
    rw [phaseOver_eq, phase_eq]
  rw [val_untwist, ofMul_phase_rephase, h5, h1]
  simp only [phaseOver_eq, h.phase_const, γ.edges_self, deltaThree, h4]
  module

theorem deltaFour_phase (h : Φ.IsPhase) (a b c d e g : V) :
    deltaFour (Φ.phase 0) a b c d e g = 0 := by
  have h1 := h.deltaFour_phaseOver (.triangle 0) (0, a) (0, b) (0, c) (0, d) (0, e) (0, g)
  simp only [deltaFour, phaseOver_eq, Pairing.edges_self] at h1
  exact h1

theorem untwist_eq (h : Φ.IsPhase) (hs : ∀ x y z, Φ.slantTwo 1 x y z =
    Φ.halfSlant y z - Φ.halfSlant x z + Φ.halfSlant x y) :
    Φ.untwist = ofPhase (Φ.phase 0) h.deltaFour_phase := by
  refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
  refine Supersimplex.ext (Φ.untwist.parity_eq γ v) ?_ ?_ ?_
  · exact funext fun a => funext fun b => funext fun c =>
      (majorana_eq a b c).trans (h.majorana_zero _ _ _ _)
  · exact funext fun a => funext fun b => funext fun c => funext fun d =>
      (fermion_eq a b c d).trans (h.fermion_zero _ _ _ _ _ _ _)
  · exact funext fun a => funext fun b => funext fun c => funext fun d => funext fun e =>
      Additive.ofMul.injective (h.phase_untwist hs γ v a b c d e)

end IsPhase

end Family

end FurtherProofs.EmergentFermions
