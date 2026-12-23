import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Majorana

/-!
# The fermion layer of a family without Majorana layer

The fermion layer of a normalised family without Majorana layer is a cocycle.  If its slant product
with a triangle of the twist vanishes, it does not depend on the twist up to a coboundary.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type} (Φ : Family V)

theorem over_comp {ι κ : Type} (γ : Pairing ι) (φ : κ → ι) :
    Φ.over (γ.comp φ) = pullback (fun p => (φ p.1, p.2)) (Φ.over γ) :=
  Φ.val_comp (fun p : κ × V => (φ p.1, p.2)) (γ.comp Prod.fst) Prod.snd

theorem over_shift {ι : Type} (γ : Pairing ι) (p : ι → ZMod 2) :
    Φ.over (γ.shift p) = translate (fun q => p q.1) (Φ.over γ) :=
  Φ.val_shift (fun q : ι × V => p q.1) (γ.comp Prod.fst) Prod.snd

/-- The family with a fermion layer that does not depend on the twist. -/
noncomputable def straighten : Family V :=
  Φ.gauge (fun γ v => homotopyTwo (Φ.over γ).fermion (0, v 0) (1, v 1) (2, v 2)) fun γ p v => by
    rw [over_shift]
    rfl

theorem val_straighten {ι : Type} (γ : Pairing ι) (v : ι → V) : Φ.straighten.val γ v =
    Supersimplex.gauge (fun a b c => homotopyTwo (Φ.over γ).fermion (a, v a) (b, v b) (c, v c)) 0
      (Φ.val γ v) := by
  refine congrArg (Supersimplex.gauge · 0 _) (funext fun a => funext fun b => funext fun c => ?_)
  beta_reduce
  rw [over_comp]
  rfl

variable {Φ}

theorem homotopyTwo_self {ι A : Type} [AddCommGroup A] {f : ι × V → ι × V → ι × V → ι × V → A}
    (h : ∀ a b c, f a a b c = 0 ∧ f a b b c = 0 ∧ f a b c c = 0) (a b : ι × V) :
    homotopyTwo f a a b = 0 ∧ homotopyTwo f a b b = 0 := by
  simp [homotopyTwo, h]

theorem IsNormal.fermion_const (h : Φ.IsNormal) (a b c : ZMod 2) (x : V) :
    Φ.fermion a b c x x x x = 0 := by
  have h1 : ![x, x, x, x] = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [fermion, h1, h.val_const]
  rfl

theorem IsNormal.fermion_straighten (h : Φ.IsNormal) (hm : ∀ x y z, Φ.majorana 0 x y z = 0)
    (hs : ∀ a x y, Φ.slantOne a x y = 0) (a b c : ZMod 2) (x y z u : V) :
    Φ.straighten.fermion a b c x y z u = Φ.fermion 0 0 0 x y z u := by
  let F := (Φ.over (.tetrahedron a b c)).fermion
  have hF (p q r s t : Fin 4 × V) : deltaThree F p q r s t = 0 := by
    rw [deltaThree_fermion, fermionCoboundary, majorana_over, majorana_over, h.majorana_eq,
      h.majorana_eq (twist _ r.1 s.1 t.1), hm, hm, mul_zero]
  have h1 := eq_deltaTwo_homotopyTwo hF 0 1 2 3 x y z u
  have h2 (i j k l : Fin 4) : F (i, u) (j, u) (k, u) (l, u) = 0 :=
    (fermion_over _ _ _ _ _).trans (h.fermion_const _ _ _ u)
  have h3 : F (0, x) (0, y) (0, z) (0, u) = Φ.fermion 0 0 0 x y z u :=
    (fermion_over _ _ _ _ _).trans (by simp only [Pairing.twist_self])
  have h4 : F (0, x) (1, y) (2, z) (3, u) = Φ.fermion a b c x y z u :=
    (fermion_over _ _ _ _ _).trans (by simp only [Pairing.twist_tetrahedron])
  rw [h2, h3, h4, h.shuffleOneTwo_over, shuffleTwoOne_over, hs, add_zero, add_zero, add_zero] at h1
  have h5 : Φ.straighten.fermion a b c x y z u = Φ.fermion a b c x y z u +
      deltaTwo (homotopyTwo F) (0, x) (1, y) (2, z) (3, u) := by
    rw [fermion, val_straighten]
    exact congrArg (_ + ·) (coboundaryTwo_eq _ 0 1 2 3)
  rw [h5, h1]
  have h6 (p q : ZMod 2) : p + q + p = q := by
    revert p q
    decide
  exact h6 _ _

theorem IsNormal.straighten (h : Φ.IsNormal) : Φ.straighten.IsNormal where
  isNormalised γ v := by
    rw [val_straighten]
    refine (h.isNormalised γ v).gauge fun a b => ?_
    exact homotopyTwo_self (h.isNormalised (γ.comp Prod.fst) Prod.snd).fermion _ _
  val_const γ x := by
    have h1 : (fun a b c => homotopyTwo (Φ.over γ).fermion (a, x) (b, x) (c, x)) = 0 := by
      funext a b c
      simp only [homotopyTwo, fermion_over, h.fermion_const, sub_self, add_zero]
      rfl
    rw [val_straighten, h1, gauge_zero, h.val_const]

theorem majorana_straighten (a : ZMod 2) (x y z : V) :
    Φ.straighten.majorana a x y z = Φ.majorana a x y z := rfl

end FurtherProofs.EmergentFermions.Family
