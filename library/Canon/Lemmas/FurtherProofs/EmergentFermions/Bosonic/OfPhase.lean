import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Reduce

/-!
# Families of cocycles of degree four

The reduction fixes the family of a normalised cocycle of degree four.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type}

section EqSelf

variable {Φ : Family V}

theorem gauge_eq_self {k : Pairing (Fin 3) → (Fin 3 → V) → ZMod 2}
    (hk : ∀ γ p v, k (γ.shift p) v = k γ v) (h : ∀ γ v, k γ v = 0) : Φ.gauge k hk = Φ := by
  refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
  refine Eq.trans ?_ (gauge_zero (Φ.val γ v))
  exact congrArg (Supersimplex.gauge · 0 _) (funext fun a => funext fun b => funext fun c => h _ _)

theorem rephase_eq_self {F : Pairing (Fin 4) → (Fin 4 → V) → ℂˣ}
    (hF : ∀ γ p v, F (γ.shift p) v = F γ v) (h : ∀ γ v, F γ v = 1) : Φ.rephase F hF = Φ := by
  refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
  refine Eq.trans ?_ (rephase_one (Φ.val γ v))
  exact congrArg (EmergentFermions.rephase · _) (funext fun a => funext fun b => funext fun c =>
    funext fun d => h _ _)

end EqSelf

theorem ofPhase_congr {ν ν' : V → V → V → V → V → Additive ℂˣ} {hν hν'}
    (h : ∀ a b c d e, ν a b c d e = ν' a b c d e) : ofPhase ν hν = ofPhase ν' hν' := by
  obtain rfl : ν = ν' :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => h _ _ _ _ _
  rfl

/-- The stack of two families of cocycles. -/
theorem ofPhase_add {ν ν' ν'' : V → V → V → V → V → Additive ℂˣ} {hν hν' hν''}
    (h : ∀ a b c d e, ν'' a b c d e = ν a b c d e + ν' a b c d e) :
    ofPhase ν'' hν'' = (ofPhase ν hν).add (ofPhase ν' hν') := by
  refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
  obtain ⟨⟨h1, h2⟩, h3⟩ := NaturalCocycle.stack_of_eq_zero (x := (ofPhase ν hν).val γ v)
    (y := (ofPhase ν' hν').val γ v) rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  refine Supersimplex.ext rfl h1.symm h2.symm (Eq.trans ?_ h3.symm)
  exact funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => h _ _ _ _ _

variable {ν : V → V → V → V → V → Additive ℂˣ} {hν : ∀ a b c d e g, deltaFour ν a b c d e g = 0}

/-- The reduction fixes the family of a normalised cocycle. -/
theorem reduce_ofPhase (h : ∀ a b c d, ν a a b c d = 0 ∧ ν a b b c d = 0 ∧ ν a b c c d = 0 ∧
    ν a b c d d = 0) : (ofPhase ν hν).reduce = ofPhase ν hν := by
  have h0 {ι : Type} (γ : Pairing ι) (a b c d e : ι × V) :
      (ofPhase ν hν).phaseOver γ a b c d e = ν a.2 b.2 c.2 d.2 e.2 := rfl
  have h0' {ι : Type} (γ : Pairing ι) : ((ofPhase ν hν).over γ).fermion = 0 := rfl
  have h1 : (ofPhase ν hν).fillFermion = ofPhase ν hν := gauge_eq_self _ fun _ _ => sub_self 0
  have h2 : (ofPhase ν hν).fillPhase = ofPhase ν hν := rephase_eq_self _ fun γ v => by
    refine congrArg (fun x : Additive ℂˣ => (-x).toMul) (a₂ := 0) ?_
    change fillFour (fun a b c d e : Fin 4 => ν (v a) (v b) (v c) (v d) (v e)) 0 1 2 3 = 0
    simp only [fillFour, h, sub_self, add_zero]
  have h3 : (ofPhase ν hν).killMajorana = ofPhase ν hν := by
    have h3 : (ofPhase ν hν).slantOne 1 = 0 := by
      funext x y
      rw [slantOne, h0']
      rfl
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    rw [killMajorana, h3]
    exact stack_boundary_zero ((ofPhase ν hν).val γ v)
  have h4 : (ofPhase ν hν).straighten = ofPhase ν hν := gauge_eq_self _ fun γ _ => by
    rw [h0']
    rfl
  have h5 (x y : V) : (ofPhase ν hν).halfSlant x y = 0 := by
    simp only [halfSlant, slantThree, shuffleThreeOne, h0, h, sub_self, add_zero, half_zero]
  have h6 : (ofPhase ν hν).killFermion = ofPhase ν hν := gauge_eq_self _ fun _ v => by
    simp only [slantSign, h5, slantTwo, shuffleTwoTwo, h0, h, sub_self, add_zero, unsign, if_true]
  have h7 : (ofPhase ν hν).untwist = ofPhase ν hν := rephase_eq_self _ fun γ v => by
    simp only [homotopyThree, h0, h5, h, sub_self, add_zero, smul_zero, neg_zero, toMul_zero]
  rw [reduce, h1, h2, h3, h4, h6, h7]

end FurtherProofs.EmergentFermions.Family
