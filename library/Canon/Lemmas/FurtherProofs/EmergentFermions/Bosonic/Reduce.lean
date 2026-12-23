import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Untwist

/-!
# The reduction of a family to its phases
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V W : Type} (Φ : Family V)

/-- The reduction of a family to its phases. -/
noncomputable def reduce : Family V :=
  Φ.fillFermion.fillPhase.killMajorana.straighten.killFermion.untwist

variable {Φ} in
/-- The reduction has no Majorana and fermion layers, and its phases do not depend on the twist. -/
theorem exists_reduce_eq (h : ∀ {ι : Type} (γ : Pairing ι) (x : V),
    Φ.val γ (fun _ => x) = zeroWith γ.val) : ∃ ν hν, Φ.reduce = ofPhase ν hν := by
  have h1 := isNormal_fill h
  have h2 : Φ.fillFermion.fillPhase.killMajorana.straighten.IsStraight := by
    refine ⟨h1.killMajorana.straighten, fun a x y z => (majorana_straighten a x y z).trans
      (h1.majorana_killMajorana a x y z), fun a b c x y z u => ?_⟩
    have h3 := h1.killMajorana.fermion_straighten (h1.majorana_killMajorana 0)
      h1.slantOne_killMajorana
    rw [h3, h3]
  refine ⟨_, h2.isPhase_killFermion.deltaFour_phase, h2.isPhase_killFermion.untwist_eq ?_⟩
  simp only [h2.slantTwo_killFermion, h2.halfSlant_killFermion, implies_true]

section Comap

variable (a : W → V)

theorem over_comap {ι : Type} (γ : Pairing ι) :
    (Φ.comap a).over γ = pullback (fun p => (p.1, a p.2)) (Φ.over γ) :=
  Φ.val_comp (fun p : ι × W => (p.1, a p.2)) (γ.comp Prod.fst) Prod.snd

theorem slantOne_comap (x y : W) : (Φ.comap a).slantOne 1 x y = Φ.slantOne 1 (a x) (a y) := by
  unfold slantOne
  rw [over_comap]
  rfl

theorem halfSlant_comap (x y : W) : (Φ.comap a).halfSlant x y = Φ.halfSlant (a x) (a y) := by
  unfold halfSlant slantThree phaseOver
  rw [over_comap]
  rfl

theorem slantSign_comap (x y z : W) :
    (Φ.comap a).slantSign x y z = Φ.slantSign (a x) (a y) (a z) := by
  unfold slantSign slantTwo phaseOver
  rw [over_comap]
  simp only [halfSlant_comap]
  rfl

theorem reduce_comap : (Φ.comap a).reduce = Φ.reduce.comap a := by
  have h1 (Φ : Family V) : (Φ.comap a).killMajorana = Φ.killMajorana.comap a := by
    unfold killMajorana
    rw [funext fun x => funext fun y => Φ.slantOne_comap a x y]
    rfl
  have h2 (Φ : Family V) : (Φ.comap a).straighten = Φ.straighten.comap a := by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    rw [val_straighten, over_comap]
    exact (Φ.val_straighten γ (a ∘ v)).symm
  have h3 (Φ : Family V) : (Φ.comap a).killFermion = Φ.killFermion.comap a := by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    exact congrArg (Supersimplex.gauge · 0 (Φ.val γ (a ∘ v))) (funext fun i => funext fun j =>
      funext fun k => Φ.slantSign_comap a _ _ _)
  have h4 (Φ : Family V) : (Φ.comap a).untwist = Φ.untwist.comap a := by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    have h : (Φ.comap a).phaseOver γ = fun p q r s t => Φ.phaseOver γ (p.1, a p.2) (q.1, a q.2)
        (r.1, a r.2) (s.1, a s.2) (t.1, a t.2) := by
      unfold phaseOver
      rw [over_comap]
      rfl
    rw [val_untwist, h]
    simp only [halfSlant_comap]
    exact (Φ.val_untwist γ (a ∘ v)).symm
  have h5 (Φ : Family V) : (Φ.comap a).fillFermion = Φ.fillFermion.comap a := rfl
  have h6 (Φ : Family V) : (Φ.comap a).fillPhase = Φ.fillPhase.comap a := rfl
  rw [reduce, h5, h6, h1, h2, h3, h4]
  rfl

end Comap

/-! ### Classes -/

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1) {Φ : Family S.carrier}

theorem cls_killMajorana (hΦ : Φ.IsInvariant) :
    ∃ h : Φ.killMajorana.IsInvariant, cls hS h = cls hS hΦ :=
  cls_stackBoundary hS hΦ fun g x y => by rw [← slantOne_comap _ (· * g), hΦ g]

theorem cls_straighten (hΦ : Φ.IsInvariant) :
    ∃ h : Φ.straighten.IsInvariant, cls hS h = cls hS hΦ :=
  cls_gauge hS hΦ _ fun g γ v => by
    conv_rhs => rw [← hΦ g, over_comap]
    rfl

theorem cls_killFermion (hΦ : Φ.IsInvariant) :
    ∃ h : Φ.killFermion.IsInvariant, cls hS h = cls hS hΦ :=
  cls_gauge hS hΦ _ fun g γ v => by rw [← slantSign_comap _ (· * g), hΦ g]

theorem cls_untwist (hΦ : Φ.IsInvariant) :
    ∃ h : Φ.untwist.IsInvariant, cls hS h = cls hS hΦ :=
  cls_rephase hS hΦ _ fun g γ v => by
    refine congrArg₂ (fun x y : Additive ℂˣ => (-(x + _ • y)).toMul) ?_ ?_
    · conv_rhs => rw [← hΦ g]
      unfold phaseOver
      rw [over_comap]
      rfl
    · rw [← halfSlant_comap _ (· * g), hΦ g]

/-- The reduction does not change the class. -/
theorem cls_reduce (hΦ : Φ.IsInvariant) :
    ∃ h : Φ.reduce.IsInvariant, cls hS h = cls hS hΦ := by
  obtain ⟨h1, e1⟩ : ∃ h : Φ.fillFermion.IsInvariant, cls hS h = cls hS hΦ :=
    cls_gauge hS hΦ _ fun g γ v => by rw [hΦ.val_mul]
  obtain ⟨h2, e2⟩ : ∃ h : Φ.fillFermion.fillPhase.IsInvariant, cls hS h = cls hS h1 :=
    cls_rephase hS h1 _ fun g γ v => by rw [h1.val_mul]
  obtain ⟨h3, e3⟩ := cls_killMajorana hS h2
  obtain ⟨h4, e4⟩ := cls_straighten hS h3
  obtain ⟨h5, e5⟩ := cls_killFermion hS h4
  obtain ⟨h6, e6⟩ := cls_untwist hS h5
  exact ⟨h6, e6.trans (e5.trans (e4.trans (e3.trans (e2.trans e1))))⟩

end FurtherProofs.EmergentFermions.Family
