import Canon.Lemmas.FreeFermion.Change
import Canon.Lemmas.FreeFermion.Double

/-!
# The ten classes and their shifts

Symmetry data of the ten classes, and the step of the periodic table: adding to a class one
unitary involution that anticommutes with the Hamiltonian and with the antiunitary symmetries
commuting with it gives the class of the preceding degree.

## Main definitions

* `FreeFermion.noSymm`, `chiralSymm`, `timeSymm`, `chargeSymm`, `bothSymm`.
* `FreeFermion.momAct`: antiunitary symmetries reverse momenta.
* `FreeFermion.shiftNo`, `shiftChiral`, `shiftTime`, `shiftCharge`, `shiftBothEq`, `shiftBothNeg`.
-/

namespace FreeFermion

open Matrix

/-- No symmetry (class A). -/
abbrev noSymm : Symm := ⟨PEmpty, fun _ => false, fun _ => 1, fun _ => 1, fun _ _ => 1⟩

/-- A chiral symmetry (class AIII). -/
abbrev chiralSymm : Symm := ⟨Unit, fun _ => false, fun _ => -1, fun _ => 1, fun _ _ => 1⟩

/-- A time reversal of square `a` (classes AI and AII). -/
abbrev timeSymm (a : ℤˣ) : Symm := ⟨Unit, fun _ => true, fun _ => 1, fun _ => a, fun _ _ => 1⟩

/-- A particle-hole conjugation of square `b` (classes D and C). -/
abbrev chargeSymm (b : ℤˣ) : Symm := ⟨Unit, fun _ => true, fun _ => -1, fun _ => b, fun _ _ => 1⟩

/-- Commuting time reversal (`true`) and particle-hole conjugation (`false`) of squares `a` and
`b`. -/
abbrev bothSymm (a b : ℤˣ) : Symm :=
  ⟨Bool, fun _ => true, fun i => bif i then 1 else -1, fun i => bif i then a else b,
    fun _ _ => 1⟩

variable {G G' : Symm} {X : Type} [TopologicalSpace X]

/-- The antiunitary generators act by `τ`, the unitary ones trivially. -/
def momAct (G : Symm) (τ : C(X, X)) : G.ι → C(X, X) :=
  fun i => bif G.anti i then τ else ContinuousMap.id X

/-- Adding involutions to the momentum action. -/
theorem momAct_dbl (g : G.ι → ℤˣ) (τ : C(X, X)) :
    dblAct g (momAct G τ) = momAct (G.dbl g) τ :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- The momentum action on a point is trivial. -/
theorem momAct_point (G : Symm) : momAct G (ContinuousMap.id Unit) = pointAct G :=
  funext fun i => by cases h : G.anti i <;> simp [momAct, pointAct, h]

namespace Change

/-- Renaming respects momentum actions. -/
theorem respects_relabel_momAct (f : G'.ι → G.ι) (hanti) (hsq) (hrel)
    (hc : ∀ k, G.c (f k) = G'.c k) (τ : C(X, X)) :
    (relabel (G := G) (G' := G') f hanti hsq hrel).Respects (momAct G τ) (momAct G' τ) :=
  respects_relabel f hanti hsq hrel hc fun k x => by simp only [momAct, hanti]

/-- An adjoined product respects momentum actions when the action is involutive. -/
theorem respects_adjoin_momAct {τ : C(X, X)} (hτ : ∀ x, τ (τ x) = x) (i j : G.ι) (s : ℤˣ)
    (w : Bool) :
    (adjoin i j s w).Respects (momAct G τ) (momAct (G.adjoin i j w) τ) := by
  have h : momAct (G.adjoin i j w) τ = adjoinAct (momAct G τ) i j w := by
    funext k
    rcases k with _ | k
    · ext x; cases hi : G.anti i <;> cases hj : G.anti j <;> simp [momAct, adjoinAct, hi, hj, hτ]
    · rfl
  intro n _ _ R H hH
  rw [h]
  exact respects_adjoin i j s w R H hH

/-- Two products by one antiunitary generator cancel. -/
theorem mul_cj_cancel {n : Type} [Fintype n] [DecidableEq n] (R : Rep G n) (i : G.ι) {z r : ℂ}
    {a : ℤˣ} (ha : G.anti i = true) (hs : G.sq i = a)
    (h : z * ((starRingEnd ℂ) r * sgn a) = 1) (V : Matrix n n ℂ) :
    z • (R.U i * cj true (r • (R.U i * cj true V))) = V := by
  subst hs
  rw [← ha, cj_smul, cj_mul, cj_cj, Matrix.mul_smul, ← Matrix.mul_assoc, R.sq_mul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, smul_smul, ha, cond_true, mul_assoc, h, one_smul]

/-- The phases of the shifts cancel. -/
theorem phase_cancel (a : ℤˣ) (w : Bool) :
    phase a w * ((starRingEnd ℂ) (phase 1 w) * sgn a) = 1 ∧
      phase 1 w * ((starRingEnd ℂ) (phase a w) * sgn a) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> cases w <;> simp [phase]

end Change

open Change

variable {τ : C(X, X)} {Y : Set X}

/-- Class A goes to class AIII. -/
noncomputable def shiftNo (τ : C(X, X)) :
    Phases (noSymm.ext noSymm.phi) (momAct _ τ) Y ≃+ Phases chiralSymm (momAct _ τ) Y :=
  Change.equiv
    (relabel (G := noSymm.ext noSymm.phi) (G' := chiralSymm) (fun _ => none) (fun _ => rfl)
      (fun _ => rfl) fun _ _ => rfl)
    (relabel (G := chiralSymm) (G' := noSymm.ext noSymm.phi) (fun _ => ())
      (fun k => by rcases k with _ | ⟨⟨⟩⟩; rfl) (fun k => by rcases k with _ | ⟨⟨⟩⟩; rfl)
      fun k l => by rcases k with _ | ⟨⟨⟩⟩; rcases l with _ | ⟨⟨⟩⟩; rfl)
    (respects_relabel_momAct _ _ _ _ (by intro k; rfl) τ)
    (respects_relabel_momAct _ _ _ _ (fun k => by rcases k with _ | ⟨⟨⟩⟩; rfl) τ)
    (fun R i => by rcases i with _ | ⟨⟨⟩⟩; rfl)
    fun R i => rfl

/-- Class AIII goes to class A. -/
noncomputable def shiftChiral (τ : C(X, X)) :
    Phases (chiralSymm.ext chiralSymm.phi) (momAct _ τ) Y ≃+ Phases noSymm (momAct _ τ) Y :=
  (Change.equiv
    (relabel (G := chiralSymm.ext chiralSymm.phi) (G' := noSymm.dbl fun _ => 1)
      (Sum.elim PEmpty.elim fun b => bif b then none else some ())
      (by rintro (⟨⟨⟩⟩ | (_ | _)) <;> rfl) (by rintro (⟨⟨⟩⟩ | (_ | _)) <;> rfl)
      (by rintro (⟨⟨⟩⟩ | (_ | _)) (⟨⟨⟩⟩ | (_ | _)) <;> rfl))
    (relabel (G := noSymm.dbl fun _ => 1) (G' := chiralSymm.ext chiralSymm.phi)
      (fun k => Sum.inr k.isNone) (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) (_ | _) <;> rfl))
    (respects_relabel_momAct _ _ _ _ (by rintro (⟨⟨⟩⟩ | (_ | _)) <;> rfl) τ)
    (respects_relabel_momAct _ _ _ _ (by rintro (_ | _) <;> rfl) τ)
    (fun R i => by rcases i with _ | _ <;> rfl)
    (fun R i => by rcases i with ⟨⟨⟩⟩ | (_ | _) <;> rfl)).trans
  ((momAct_dbl (G := noSymm) (fun _ => 1) τ) ▸ Morita.equiv _)

/-- Time reversal of square `a` goes to both symmetries, of squares `a` and `-a`. -/
noncomputable def shiftTime (hτ : ∀ x, τ (τ x) = x) (a : ℤˣ) :
    Phases ((timeSymm a).ext (timeSymm a).phi) (momAct _ τ) Y ≃+
      Phases (bothSymm a (-a)) (momAct _ τ) Y :=
  Change.equiv
    ((Change.adjoin (G := (timeSymm a).ext (timeSymm a).phi) (some ()) none 1 true).trans
      (relabel (G' := bothSymm a (-a)) (fun k => bif k then some (some ()) else none)
        (by rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) (_ | _) <;> rfl)))
    ((Change.adjoin (G := bothSymm a (-a)) true false a true).trans
      (relabel (G' := (timeSymm a).ext (timeSymm a).phi) (fun k => k.map fun _ => true)
        (by rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) (_ | _) <;> rfl)))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) <;> rfl) τ))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | _) <;> rfl) τ))
    (fun {n _ _} R i => by
      rcases i with _ | _
      · exact mul_cj_cancel R (some ()) rfl rfl (phase_cancel a true).1 _
      · rfl)
    fun {n _ _} R i => by
      rcases i with _ | _
      · exact mul_cj_cancel R true rfl rfl (phase_cancel a true).2 _
      · rfl

/-- Particle-hole conjugation of square `b` goes to both symmetries, each of square `b`. -/
noncomputable def shiftCharge (hτ : ∀ x, τ (τ x) = x) (b : ℤˣ) :
    Phases ((chargeSymm b).ext (chargeSymm b).phi) (momAct _ τ) Y ≃+
      Phases (bothSymm b b) (momAct _ τ) Y :=
  Change.equiv
    ((Change.adjoin (G := (chargeSymm b).ext (chargeSymm b).phi) (some ()) none 1 false).trans
      (relabel (G' := bothSymm b b) (fun k => bif k then none else some (some ()))
        (by rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) (_ | _) <;> rfl)))
    ((Change.adjoin (G := bothSymm b b) false true b false).trans
      (relabel (G' := (chargeSymm b).ext (chargeSymm b).phi) (fun k => k.map fun _ => false)
        (by rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) (_ | _) <;> rfl)))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) <;> rfl) τ))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | _) <;> rfl) τ))
    (fun {n _ _} R i => by
      rcases i with _ | _
      · exact mul_cj_cancel R (some ()) rfl rfl (phase_cancel b false).1 _
      · rfl)
    fun {n _ _} R i => by
      rcases i with _ | _
      · rfl
      · exact mul_cj_cancel R false rfl rfl (phase_cancel b false).2 _

/-- Both symmetries of equal squares go to time reversal. -/
noncomputable def shiftBothEq (hτ : ∀ x, τ (τ x) = x) (a : ℤˣ) :
    Phases ((bothSymm a a).ext (bothSymm a a).phi) (momAct _ τ) Y ≃+
      Phases (timeSymm a) (momAct _ τ) Y :=
  (Change.equiv
    ((Change.adjoin (G := (bothSymm a a).ext (bothSymm a a).phi) (some true) (some false) 1
        false).trans
      (relabel (G' := (timeSymm a).dbl fun _ => -1)
        (Sum.elim (fun _ => some (some true)) fun k => bif k then some none else none)
        (by rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;>
          rintro (_ | (_ | _)) (_ | (_ | _)) <;> rfl)))
    ((Change.adjoin (G := (timeSymm a).dbl fun _ => -1) (Sum.inl ()) (Sum.inr false) a false).trans
      (relabel (G' := (bothSymm a a).ext (bothSymm a a).phi)
        (fun k => k.elim (some (Sum.inr true)) fun x => bif x then some (Sum.inl ()) else none)
        (by rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or a with rfl | rfl <;>
          rintro (_ | (_ | _)) (_ | (_ | _)) <;> rfl)))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl) τ))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or a with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl) τ))
    (fun {n _ _} R i => by
      rcases i with _ | (_ | _)
      · rfl
      · exact mul_cj_cancel R (some true) rfl rfl (phase_cancel a false).1 _
      · rfl)
    fun {n _ _} R i => by
      rcases i with _ | (_ | _)
      · rfl
      · exact mul_cj_cancel R (Sum.inl ()) rfl rfl (phase_cancel a false).2 _
      · rfl).trans
  ((momAct_dbl (G := timeSymm a) (fun _ => -1) τ) ▸ Morita.equiv _)

/-- Both symmetries of opposite squares go to particle-hole conjugation. -/
noncomputable def shiftBothNeg (hτ : ∀ x, τ (τ x) = x) (b : ℤˣ) :
    Phases ((bothSymm (-b) b).ext (bothSymm (-b) b).phi) (momAct _ τ) Y ≃+
      Phases (chargeSymm b) (momAct _ τ) Y :=
  (Change.equiv
    ((Change.adjoin (G := (bothSymm (-b) b).ext (bothSymm (-b) b).phi) (some false) (some true) 1
        true).trans
      (relabel (G' := (chargeSymm b).dbl fun _ => 1)
        (Sum.elim (fun _ => some (some false)) fun k => bif k then some none else none)
        (by rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;>
          rintro (_ | (_ | _)) (_ | (_ | _)) <;> rfl)))
    ((Change.adjoin (G := (chargeSymm b).dbl fun _ => 1) (Sum.inl ()) (Sum.inr false) b true).trans
      (relabel (G' := (bothSymm (-b) b).ext (bothSymm (-b) b).phi)
        (fun k => k.elim (some (Sum.inr true)) fun x => bif x then none else some (Sum.inl ()))
        (by rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl)
        (by rcases Int.units_eq_one_or b with rfl | rfl <;>
          rintro (_ | (_ | _)) (_ | (_ | _)) <;> rfl)))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl) τ))
    (Respects.trans (respects_adjoin_momAct hτ _ _ _ _)
      (respects_relabel_momAct _ _ _ _
        (by rcases Int.units_eq_one_or b with rfl | rfl <;> rintro (_ | (_ | _)) <;> rfl) τ))
    (fun {n _ _} R i => by
      rcases i with _ | (_ | _)
      · rfl
      · rfl
      · exact mul_cj_cancel R (some false) rfl rfl (phase_cancel b true).1 _)
    fun {n _ _} R i => by
      rcases i with _ | (_ | _)
      · rfl
      · exact mul_cj_cancel R (Sum.inl ()) rfl rfl (phase_cancel b true).2 _
      · rfl).trans
  ((momAct_dbl (G := chargeSymm b) (fun _ => 1) τ) ▸ Morita.equiv _)

end FreeFermion
