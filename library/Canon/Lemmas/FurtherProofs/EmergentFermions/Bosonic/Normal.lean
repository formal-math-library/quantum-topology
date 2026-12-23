import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Layers

/-!
# Normalised families of supercohomology cocycles
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type} (Φ : Family V)

/-- The layers of the family are trivial on degenerate simplices and over each element of `V`. -/
structure IsNormal : Prop where
  /-- The cocycles are normalised. -/
  isNormalised {ι : Type} (γ : Pairing ι) (v : ι → V) : IsNormalised (Φ.val γ v)
  /-- The cocycles over an element are trivial. -/
  val_const {ι : Type} (γ : Pairing ι) (x : V) : Φ.val γ (fun _ => x) = zeroWith γ.val

/-- The family with a fermion layer that is trivial on degenerate simplices. -/
noncomputable def fillFermion : Family V :=
  Φ.gauge (fun γ v => fillThree (Φ.val γ v).fermion 0 1 2) fun γ p v => by
    rw [Φ.val_shift]
    rfl

theorem val_fillFermion {ι : Type} (γ : Pairing ι) (v : ι → V) : Φ.fillFermion.val γ v =
    Supersimplex.gauge (fillThree (Φ.val γ v).fermion) 0 (Φ.val γ v) := by
  refine congrArg (Supersimplex.gauge · 0 _) (funext fun a => funext fun b => funext fun c => ?_)
  beta_reduce
  rw [Φ.val_comp]
  rfl

/-- The family with phases that are trivial on degenerate simplices. -/
noncomputable def fillPhase : Family V :=
  Φ.rephase (fun γ v => (-fillFour (fun a b c d e => Additive.ofMul
    ((Φ.val γ v).phase a b c d e)) 0 1 2 3).toMul) fun γ p v => by
      rw [Φ.val_shift]
      rfl

theorem val_fillPhase {ι : Type} (γ : Pairing ι) (v : ι → V) : Φ.fillPhase.val γ v =
    EmergentFermions.rephase (fun a b c d => (-fillFour (fun a b c d e => Additive.ofMul
      ((Φ.val γ v).phase a b c d e)) a b c d).toMul) (Φ.val γ v) := by
  refine congrArg (EmergentFermions.rephase · _) (funext fun a => funext fun b => funext fun c =>
    funext fun d => ?_)
  beta_reduce
  rw [Φ.val_comp]
  rfl

variable {Φ}

theorem zeroWith_gauge {ι : Type} (γ : ι → ι → ZMod 2) :
    Supersimplex.gauge (fillThree (zeroWith γ).fermion) 0 (zeroWith γ) = zeroWith γ := by
  refine (congrArg (Supersimplex.gauge · 0 _) ?_).trans (gauge_zero _)
  funext a b c
  simp [fillThree, zeroWith, zero]

theorem isNormal_fill (h : ∀ {ι : Type} (γ : Pairing ι) (x : V),
    Φ.val γ (fun _ => x) = zeroWith γ.val) : Φ.fillFermion.fillPhase.IsNormal := by
  have hγ {ι : Type} (γ : Pairing ι) (v : ι → V) (a : ι) : (Φ.val γ v).parity a a = 0 := by
    rw [Φ.parity_eq, γ.self]
  have hm {ι : Type} (γ : Pairing ι) (v : ι → V) (a b : ι) :
      (Φ.val γ v).majorana a a b = 0 ∧ (Φ.val γ v).majorana a b b = 0 := by
    have h1 : (Φ.val γ v).majorana = fun a b c => (Φ.val γ v).majorana a b c + twist
        (fun a _ => (Φ.val γ v).majorana a a a) a b c := by
      funext a b c
      have h2 (a : ι) : (Φ.val γ v).majorana a a a = 0 := by
        have h3 := h (γ.comp fun _ : Unit => a) (v a)
        rw [show (fun _ => v a) = v ∘ fun _ : Unit => a from rfl, Φ.val_comp] at h3
        exact congrArg (fun x => x.majorana () () ()) h3
      simp [twist, h2]
    rw [h1]
    exact majorana_self _ a b
  constructor
  · intro ι γ v
    rw [val_fillPhase, val_fillFermion]
    exact isNormalised_rephase (hγ γ v) (hm γ v) (fermion_gauge_self (hγ γ v) (hm γ v))
  · intro ι γ x
    rw [val_fillPhase, val_fillFermion, h, zeroWith_gauge]
    refine (congrArg (EmergentFermions.rephase · _) ?_).trans (rephase_one _)
    funext a b c d
    simp [fillFour, zeroWith, zero]

end FurtherProofs.EmergentFermions.Family
