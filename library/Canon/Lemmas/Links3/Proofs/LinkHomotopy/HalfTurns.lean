/-
Half turns of neighbouring points of a configuration and the Artin braid group.
-/
import Canon.Lemmas.ConfigurationSpace.StandardLoops
import Canon.Lemmas.FundamentalGroup.ConjLoop

/-!
# Half turns of neighbouring points

A family of distinct points of the plane is in *clear* position when the closed disc with two
neighbouring points as ends of a diameter contains none of the others.  Then two neighbours can
turn about their midpoint, and the half turns give Artin's isomorphism of the braid group with the
fundamental group of the unordered configurations, at every base point that a path of clear
positions joins to the points `1, …, n`.

## Main definitions and results

* `Published3.Links.HalfTurns.IsClear`, `Published3.Links.HalfTurns.turnLoop`.
* `Published3.Links.HalfTurns.exists_hom_bijective_of_path`: the isomorphism.
-/

open Set Complex UnorderedConfigurationSpace
open scoped unitInterval

noncomputable section

namespace Published3.Links.HalfTurns

variable {n : ℕ}

/-- The first of two neighbouring indices. -/
def left (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- The second of two neighbouring indices. -/
def right (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

/-- Neighbouring indices are different. -/
theorem left_ne_right (i : Fin (n - 1)) : left i ≠ right i := fun h => by
  have := congrArg Fin.val h
  simp [left, right] at this

/-- Half the segment between two neighbouring points. -/
def radius (x : Fin n → ℂ) (i : Fin (n - 1)) : ℂ := (x (right i) - x (left i)) / 2

/-- The midpoint of two neighbouring points. -/
def mid (x : Fin n → ℂ) (i : Fin (n - 1)) : ℂ := (x (left i) + x (right i)) / 2

/-- The family with two neighbouring points moved to `z` and `z'`. -/
def pair (x : Fin n → ℂ) (i : Fin (n - 1)) (z z' : ℂ) (k : Fin n) : ℂ :=
  if k = left i then z else if k = right i then z' else x k

/-- The place of the `k`-th point after two neighbouring points have turned counterclockwise about
their midpoint by the angle `π t`. -/
def turn (x : Fin n → ℂ) (i : Fin (n - 1)) (t : ℝ) : Fin n → ℂ :=
  pair x i (mid x i - radius x i * exp (Real.pi * t * Complex.I))
    (mid x i + radius x i * exp (Real.pi * t * Complex.I))

/-- The points are distinct, and the closed disc with two neighbouring points as ends of a diameter
contains none of the others. -/
def IsClear (x : Fin n → ℂ) : Prop :=
  Function.Injective x ∧
    ∀ i k, k ≠ left i → k ≠ right i → ‖radius x i‖ < ‖x k - mid x i‖

variable {x : Fin n → ℂ}

/-- The first of the moved points. -/
theorem pair_left (x : Fin n → ℂ) (i : Fin (n - 1)) (z z' : ℂ) : pair x i z z' (left i) = z :=
  if_pos rfl

/-- The second of the moved points. -/
theorem pair_right (x : Fin n → ℂ) (i : Fin (n - 1)) (z z' : ℂ) : pair x i z z' (right i) = z' := by
  rw [pair, if_neg (left_ne_right i).symm, if_pos rfl]

/-- The resting points. -/
theorem pair_of_ne (x : Fin n → ℂ) {i : Fin (n - 1)} (z z' : ℂ) {k : Fin n} (hl : k ≠ left i)
    (hr : k ≠ right i) : pair x i z z' k = x k := by
  rw [pair, if_neg hl, if_neg hr]

/-- The points stay distinct when the two moved points are distinct and off the others. -/
theorem pair_injective (hx : Function.Injective x) {i : Fin (n - 1)} {z z' : ℂ} (h : z ≠ z')
    (hz : ∀ k, k ≠ left i → k ≠ right i → z ≠ x k ∧ z' ≠ x k) :
    Function.Injective (pair x i z z') := by
  intro k l e
  unfold pair at e
  split_ifs at e with h1 h2 h3 h4 h5 h6 h7 h8
  · exact h1.trans h2.symm
  · exact absurd e h
  · exact absurd e (hz l h2 h3).1
  · exact absurd e.symm h
  · exact h4.trans h6.symm
  · exact absurd e (hz l h5 h6).2
  · exact absurd e.symm (hz k h1 h4).1
  · exact absurd e.symm (hz k h1 h4).2
  · exact hx e

/-- The rotation factor has norm one. -/
theorem norm_exp_pi (t : ℝ) : ‖exp (Real.pi * t * Complex.I)‖ = 1 := by
  rw [show (Real.pi : ℂ) * t * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- When the disc on two neighbouring points contains none of the others, the points are distinct
at every time of the half turn. -/
theorem turn_injective (hx : Function.Injective x) {i : Fin (n - 1)}
    (hi : ∀ k, k ≠ left i → k ≠ right i → ‖radius x i‖ < ‖x k - mid x i‖) (t : ℝ) :
    Function.Injective (turn x i t) := by
  refine pair_injective hx (fun e => ?_) fun k hl hr => ?_
  · have h0 : radius x i ≠ 0 :=
      div_ne_zero (sub_ne_zero.2 fun e => left_ne_right i (hx e).symm) two_ne_zero
    have : radius x i * exp (Real.pi * t * Complex.I) = 0 := by linear_combination -e / 2
    exact mul_ne_zero h0 (exp_ne_zero _) this
  · constructor <;> intro e <;> refine (hi k hl hr).ne ?_ <;> rw [← e]
    · rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_exp_pi, mul_one]
    · rw [add_sub_cancel_left, norm_mul, norm_exp_pi, mul_one]

/-- At every time of a half turn the points are distinct. -/
theorem IsClear.turn_injective (hx : IsClear x) (i : Fin (n - 1)) (t : ℝ) :
    Function.Injective (turn x i t) :=
  HalfTurns.turn_injective hx.1 (hx.2 i) t

/-- At the start nothing has moved. -/
theorem turn_zero (x : Fin n → ℂ) (i : Fin (n - 1)) : turn x i 0 = x := by
  funext k
  rcases eq_or_ne k (left i) with rfl | hl
  · rw [turn, pair_left]; simp [mid, radius]; ring
  rcases eq_or_ne k (right i) with rfl | hr
  · rw [turn, pair_right]; simp [mid, radius]; ring
  · exact pair_of_ne x _ _ hl hr

/-- At the end the two points have changed places. -/
theorem turn_one (x : Fin n → ℂ) (i : Fin (n - 1)) :
    turn x i 1 = x ∘ Equiv.swap (left i) (right i) := by
  funext k
  rcases eq_or_ne k (left i) with rfl | hl
  · rw [turn, pair_left]; simp [mid, radius]; ring
  rcases eq_or_ne k (right i) with rfl | hr
  · rw [turn, pair_right]; simp [mid, radius]; ring
  · rw [turn, pair_of_ne x _ _ hl hr, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hr]

/-- A family of distinct points as an unordered configuration. -/
abbrev conf (x : Fin n → ℂ) (h : Function.Injective x) : UnorderedConfigurationSpace (Fin n) ℂ :=
  UnorderedConfigurationSpace.mk ⟨x, h⟩

/-- The family depends continuously on its points and on the two moved points. -/
theorem continuous_pair {Y : Type*} [TopologicalSpace Y] {X : Y → Fin n → ℂ}
    (hX : ∀ k, Continuous fun y => X y k) {z z' : Y → ℂ} (hz : Continuous z) (hz' : Continuous z')
    (i : Fin (n - 1)) (k : Fin n) : Continuous fun y => pair (X y) i (z y) (z' y) k := by
  unfold pair
  split_ifs
  exacts [hz, hz', hX k]

/-- The moving points depend continuously on the family and on the time. -/
theorem continuous_turn {Y : Type*} [TopologicalSpace Y] {X : Y → Fin n → ℂ}
    (hX : ∀ k, Continuous fun y => X y k) {t : Y → ℝ} (ht : Continuous t) (i : Fin (n - 1))
    (k : Fin n) : Continuous fun y => turn (X y) i (t y) k := by
  have hl := hX (left i)
  have hr := hX (right i)
  exact continuous_pair hX (by unfold mid radius; fun_prop) (by unfold mid radius; fun_prop) i k

/-- The half turn of two neighbouring points, as a loop of unordered configurations. -/
def turnLoop (hx : IsClear x) (i : Fin (n - 1)) : Path (conf x hx.1) (conf x hx.1) where
  toFun t := conf (turn x i t) (hx.turn_injective i t)
  continuous_toFun := continuous_mk.comp (continuous_tuple fun k =>
    continuous_turn (X := fun _ => x) (fun _ => continuous_const) continuous_subtype_val i k)
  source' := congrArg UnorderedConfigurationSpace.mk (Subtype.ext (turn_zero x i))
  target' := (mk_eq_mk_iff.2 ⟨Equiv.swap (left i) (right i), turn_one x i⟩).symm

/-- The class of a loop in the group whose product runs the first loop first. -/
def cls {X : Type*} [TopologicalSpace X] {a : X} (γ : Path a a) : (FundamentalGroup X a)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

/-- Homotopic loops have the same class. -/
theorem cls_congr {X : Type*} [TopologicalSpace X] {a : X} {γ δ : Path a a} (h : γ.Homotopic δ) :
    cls γ = cls δ :=
  congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound h)

/-- The class of a concatenation. -/
theorem cls_trans {X : Type*} [TopologicalSpace X] {a : X} (γ δ : Path a a) :
    cls (γ.trans δ) = cls γ * cls δ :=
  rfl

/-- A family of clear positions carries the half turns at its start to those at its end. -/
theorem turnLoop_trans_homotopic {X : I → Fin n → ℂ} (hc : ∀ k, Continuous fun r => X r k)
    (hX : ∀ r, IsClear (X r)) (i : Fin (n - 1)) :
    let δ : Path (conf (X 0) (hX 0).1) (conf (X 1) (hX 1).1) :=
      { toFun := fun r => conf (X r) (hX r).1
        continuous_toFun := continuous_mk.comp (continuous_tuple hc)
        source' := rfl
        target' := rfl }
    ((turnLoop (hX 0) i).trans δ).Homotopic (δ.trans (turnLoop (hX 1) i)) := by
  intro δ
  refine Path.Homotopic.of_square ⟨fun w => conf (turn (X w.2) i w.1) ((hX w.2).turn_injective i _),
    continuous_mk.comp (continuous_tuple fun k => continuous_turn
      (fun k => (hc k).comp continuous_snd) (continuous_subtype_val.comp continuous_fst) i k)⟩
    _ _ _ _ (fun s => rfl) (fun s => ?_) (fun s => ?_) (fun s => rfl)
  · exact mk_eq_mk_iff.2 ⟨Equiv.swap (left i) (right i), turn_one _ i⟩
  · exact congrArg UnorderedConfigurationSpace.mk (Subtype.ext (turn_zero _ i).symm)

/-- The points `1, …, n` turn as in Artin's presentation. -/
theorem turn_natTuple (i : Fin (n - 1)) (k : Fin n) (t : ℝ) :
    turn (ConfigurationSpace.natTuple n).1 i t k = ConfigurationSpace.halfTurnPoint i k t := by
  have h1 : (k = left i) ↔ k.val = i.val := Fin.ext_iff
  have h2 : (k = right i) ↔ k.val = i.val + 1 := Fin.ext_iff
  rw [turn, pair, ConfigurationSpace.halfTurnPoint]
  simp only [h1, h2]
  split_ifs <;> simp only [mid, radius, left, right, ConfigurationSpace.natTuple] <;> push_cast <;>
    ring

/-- The change of base point along `p` sends the class of a loop `ℓ` to that of `ℓ'` when
`ℓ · p` and `p · ℓ'` are homotopic. -/
theorem mulEquivOfPath_eq {X : Type*} [TopologicalSpace X] {a b : X} {p : Path a b}
    {ℓ : Path a a} {ℓ' : Path b b} (h : (ℓ.trans p).Homotopic (p.trans ℓ')) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ') := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  refine Quotient.sound (s := Path.Homotopic.setoid b b)
    (?_ : (p.symm.trans (ℓ.trans p)).Homotopic ℓ')
  have h1 : (p.symm.trans (p.trans ℓ')).Homotopic ((p.symm.trans p).trans ℓ') :=
    ⟨(Path.Homotopy.transAssoc p.symm p ℓ').symm⟩
  have h2 : ((p.symm.trans p).trans ℓ').Homotopic ((Path.refl b).trans ℓ') :=
    Path.Homotopic.hcomp ⟨(Path.Homotopy.reflSymmTrans p).symm⟩ (Path.Homotopic.refl ℓ')
  exact ((Path.Homotopic.refl _).hcomp h).trans
    (h1.trans (h2.trans ⟨Path.Homotopy.reflTrans ℓ'⟩))

/-- **Artin's isomorphism at other base points.**  When a path of clear positions leads from the
points `1, …, n` to the points `x`, the half turns of neighbouring points of `x` give an isomorphism
of the braid group with the fundamental group of the unordered configurations at `x`. -/
theorem exists_hom_bijective_of_path {X : I → Fin n → ℂ} (hc : ∀ k, Continuous fun r => X r k)
    (hX : ∀ r, IsClear (X r)) (h0 : X 0 = (ConfigurationSpace.natTuple n).1) :
    ∃ φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (conf (X 1) (hX 1).1))ᵐᵒᵖ,
      Function.Bijective φ ∧ ∀ i, φ (Braid.BraidGroup.σ i) = cls (turnLoop (hX 1) i) := by
  obtain ⟨φ, hφ, hσ⟩ : ∃ φ : Braid.BraidGroup n →*
      (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (conf (X 0) (hX 0).1))ᵐᵒᵖ,
      Function.Bijective φ ∧ ∀ i, φ (Braid.BraidGroup.σ i) = cls (turnLoop (hX 0) i) := by
    obtain ⟨φ, hφ, -, hσ⟩ := ConfigurationSpace.exists_hom_bijective_natTuple n
    have key : ∃ φ : Braid.BraidGroup n →* (FundamentalGroup
        (UnorderedConfigurationSpace (Fin n) ℂ)
          (UnorderedConfigurationSpace.mk (ConfigurationSpace.natTuple n)))ᵐᵒᵖ,
        Function.Bijective φ ∧ ∀ i (γ : Path (UnorderedConfigurationSpace.mk
          (ConfigurationSpace.natTuple n)) (UnorderedConfigurationSpace.mk
          (ConfigurationSpace.natTuple n))),
        (∀ t : I, γ t = conf (turn (X 0) i t) ((hX 0).turn_injective i t)) →
          φ (Braid.BraidGroup.σ i) = cls γ :=
      ⟨φ, hφ, fun i γ hγ => hσ i γ fun t => ⟨_, hγ t, fun k => by rw [← turn_natTuple, ← h0]⟩⟩
    rw [show ConfigurationSpace.natTuple n = ⟨X 0, (hX 0).1⟩ from Subtype.ext h0.symm] at key
    obtain ⟨φ, hφ, hσ⟩ := key
    exact ⟨φ, hφ, fun i => hσ i _ fun t => rfl⟩
  let δ : Path (conf (X 0) (hX 0).1) (conf (X 1) (hX 1).1) :=
    { toFun := fun r => conf (X r) (hX r).1
      continuous_toFun := continuous_mk.comp (continuous_tuple hc)
      source' := rfl
      target' := rfl }
  let Ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath δ
  refine ⟨(MonoidHom.op Ψ.toMonoidHom).comp φ,
    (MulOpposite.op_bijective.comp (Ψ.bijective.comp MulOpposite.unop_bijective)).comp hφ,
    fun i => ?_⟩
  show MulOpposite.op (Ψ (φ (Braid.BraidGroup.σ i)).unop) = _
  rw [hσ]
  exact congrArg MulOpposite.op (mulEquivOfPath_eq (turnLoop_trans_homotopic hc hX i))

end Published3.Links.HalfTurns

end
