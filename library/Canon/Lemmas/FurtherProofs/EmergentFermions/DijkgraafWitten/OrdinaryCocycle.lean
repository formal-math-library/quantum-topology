import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Basic
import Canon.FurtherNotions.OrdinaryClass

/-!
# Data of ordinary cocycles

An ordinary cocycle `α` of `G/ε` gives a cocycle on the supergroup `(G, ε)` with trivial Majorana
and fermion layers. Since the Majorana layer is trivial, the group of its data is the product of
`G/ε` and `ℤ/2`. On the first factor the associator has no charge, and the scalars of the
pentagonator are the values of `α`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ordinaryCocycle`: the cocycle on the supergroup.
* `FurtherProofs.EmergentFermions.mk_cls_ordinaryCocycle`: its class.
* `FurtherProofs.EmergentFermions.exists_section_of_matches`: the first factor.
-/

open CategoryTheory HigherFusion StatementNotions Supercocycle Supersimplex FurtherNotions

namespace FurtherProofs.EmergentFermions

variable {S : FiniteSupergroup.{0}} {γ : S.carrier → S.carrier → ZMod 2}
  {α : (Fin 4 → S.carrier ⧸ Subgroup.zpowers S.parity) → ℂˣ} (hα : IsNormalizedCocycle α)

theorem quotient_mk_move (p : ZMod 2) (g a : S.carrier) :
    (move S p g a : S.carrier ⧸ Subgroup.zpowers S.parity) = a * g := by
  have h : (S.parity : S.carrier ⧸ Subgroup.zpowers S.parity) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  unfold move
  split_ifs <;> simp [h]

theorem quotient_mk_eq_iff {a b : S.carrier} :
    (a : S.carrier ⧸ Subgroup.zpowers S.parity) = b ↔ (superInvolution S).Congruent a b := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h.symm)
    have h2 : S.parity ^ (2 : ℤ) = 1 := by
      rw [zpow_two, S.parity_mul_self]
    have hc : b * S.parity = S.parity * b := Subgroup.mem_center_iff.1 S.parity_mem_center b
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · rw [zpow_mul, h2, one_zpow] at hn
      exact .of_eq (inv_mul_eq_one.1 hn.symm).symm
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, eq_inv_mul_iff_mul_eq, hc] at hn
      exact ⟨1, hn.symm.trans ((superInvolution S).shift_one b).symm⟩
  · rintro ⟨e, rfl⟩
    have h := quotient_mk_move (S := S) e 1 b
    rwa [move_eq, mul_one, QuotientGroup.mk_one, mul_one] at h

/-- The cocycle on a supergroup with the phases of an ordinary cocycle. -/
def ordinaryCocycle (x : GroupCocycle S γ) : GroupCocycle S γ where
  val := ordinarySupercocycle hα γ QuotientGroup.mk
  parity_eq := rfl
  pullback_shift v p g := by
    have h := ordinarySupercocycle_congr hα
      (funext fun i => funext fun j => x.parity_move (p i) (p j) g (v i) (v j)) fun i j =>
        (congrArg₂ (· / ·) (quotient_mk_move (p i) g (v i)) (quotient_mk_move (p j) g (v j))).trans
          (mul_div_mul_right_eq_div _ _ _)
    exact Supersimplex.ext (congrArg (·.parity) h :) rfl rfl (congrArg (·.phase) h :)
  isNormalised :=
    { parity := x.parity_self
      majorana := fun _ _ => ⟨rfl, rfl⟩
      fermion := fun _ _ _ => ⟨rfl, rfl, rfl⟩
      phase := fun a b c d => by
        refine ⟨hα.apply_eq_one _ ⟨0, ?_⟩, hα.apply_eq_one _ ⟨1, ?_⟩, hα.apply_eq_one _ ⟨2, ?_⟩,
          hα.apply_eq_one _ ⟨3, ?_⟩⟩ <;> exact div_self' _ }

/-- The class of the cocycle on the supergroup is that of the ordinary cocycle. -/
theorem mk_cls_ordinaryCocycle (x : GroupCocycle S γ) :
    QuotientAddGroup.mk (ordinaryCocycle hα x).cls = ordinaryClass S α hα := by
  refine congrArg QuotientAddGroup.mk ((mk_matched (zeroMap _) _).symm.trans
    (congrArg SSet.π₀.mk (map_ext fun p => ?_)))
  let y := pullback (vertexElement (θ := parityInvolution S) p.2) (ordinaryCocycle hα x).val
  have h₁ : y.majorana = 0 := rfl
  have h₂ : y.fermion = 0 := rfl
  refine Supersimplex.ext (parity_withParity _ y) rfl (?_ : (withParity _ y).fermion = 0)
    (?_ : (withParity _ y).phase = y.phase)
  · ext
    simp [withParity, retwist, change, h₁, h₂]
  · simp [withParity, retwist, change, retwistRoot, cross, h₁, h₂, lift_zero, root_zero]

/-- The group of the data of an ordinary cocycle of `G/ε` contains `G/ε`. There the associator has
no charge, and the scalars are the values of the cocycle. -/
theorem exists_section_of_matches (x : GroupCocycle S γ) {d : FermionDatum}
    (h : Matches (ordinaryCocycle hα x).val d.cochain d.scalar) :
    ∃ s : S.carrier ⧸ Subgroup.zpowers S.parity →* d.group,
      (∀ g h k, d.cochain.charge (s g) (s h) (s k) = 0) ∧
      (∀ g h k l, d.scalar (s g) (s h) (s k) (s l) = α ![g, h, k, l]) ∧
      ∀ g h e, s h = d.involution.shift e (s g) → h = g := by
  obtain ⟨p, i, hp, hd⟩ := h
  let π : d.group →* S.carrier ⧸ Subgroup.zpowers S.parity :=
    .mk' (fun k => p k) fun k l => quotient_mk_eq_iff.2 (hp.map_mul k l)
  have hi (k l : d.group) : i (k * l) = i k + i l := by
    have h : 0 = i (l * 1⁻¹) + i (k * l * 1⁻¹) + i (k * l * l⁻¹) := hd.majorana_apply (k * l) l 1
    rw [inv_one, mul_one, mul_one, mul_inv_cancel_right] at h
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination -h - (i k + i l) * h2
  let j : d.group →* Multiplicative (ZMod 2) := .mk' (fun k => .ofAdd (i k)) fun k l =>
    congrArg Multiplicative.ofAdd (hi k l)
  have hj : i 1 = 0 := congrArg Multiplicative.toAdd (map_one j)
  have hf : Function.Bijective (π.prod j) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun k hk => ?_, fun ⟨q, b⟩ => ?_⟩
    · obtain ⟨e, rfl⟩ := hp.congruent_iff.1
        (quotient_mk_eq_iff.1 ((congrArg Prod.fst hk).trans (map_one π).symm))
      have h : i (d.involution.shift e 1) = 0 := congrArg (fun v => v.2.toAdd) hk
      rw [hd.bit_shift, hj, zero_add] at h
      rw [h, d.involution.shift_zero]
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := hp.exists_congruent a
      refine ⟨d.involution.shift (i k + b.toAdd) k, Prod.ext (quotient_mk_eq_iff.2 (.trans
        (hp.congruent_iff.2 (.shift _ k)) hk)) (Multiplicative.toAdd.injective ?_)⟩
      exact (hd.bit_shift _ _).trans (CharTwo.add_cancel_left _ _)
  let s := (MulEquiv.ofBijective _ hf).symm.toMonoidHom.comp (MonoidHom.inl _ _)
  have hs (g) : (π.prod j) (s g) = (g, 1) := (MulEquiv.ofBijective _ hf).apply_symm_apply (g, 1)
  have hs₁ (g) : π (s g) = g := congrArg Prod.fst (hs g)
  have hs₂ (g) : i (s g) = 0 := congrArg (fun v => v.2.toAdd) (hs g)
  have hb (g) : stepBit i (s g) 1 = 0 := by
    rw [stepBit, inv_one, mul_one, hs₂]
  have hq (v w : d.group) : (p (v * w) / p w : S.carrier ⧸ Subgroup.zpowers S.parity) = π v :=
    (congrArg (· / π w) (map_mul π v w)).trans (mul_div_cancel_right _ _)
  have hq' (v : d.group) : (p v / p 1 : S.carrier ⧸ Subgroup.zpowers S.parity) = π v := by
    rw [← hq v 1, mul_one]
  let z := pullback p (ordinaryCocycle hα x).val
  have hm : z.majorana = 0 := rfl
  have hf : z.fermion = 0 := rfl
  refine ⟨s, fun g h k => (hd.charge _ _ _ 1).trans ?_, fun g h k l =>
    (hd.phase _ _ _ _ 1).trans ?_, fun g h e he => ?_⟩
  · rw [mul_one, closedFermion, hb, mul_zero, add_zero]
    rfl
  · have h₁ : trivialisationRoot (stepBit i) (twist z.parity) z.majorana z.fermion
        (s g * (s h * (s k * s l))) (s h * (s k * s l)) (s k * s l) (s l) 1 = 0 := by
      simp [trivialisationRoot, hm, hf, hb, lift_zero]
    rw [mul_one, h₁, root_zero, mul_one]
    refine congrArg α ?_
    simp only [hq, hq', hs₁]
  · have h₁ : i (s h) = i (s g) + e := (congrArg i he).trans (hd.bit_shift _ _)
    rw [hs₂, hs₂, zero_add] at h₁
    rw [← h₁, d.involution.shift_zero] at he
    rw [← hs₁ h, he, hs₁]

end FurtherProofs.EmergentFermions
