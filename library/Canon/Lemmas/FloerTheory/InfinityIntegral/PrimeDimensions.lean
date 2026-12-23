/-
The homology modulo a prime is determined by the homology over the integers.
-/
import Canon.Lemmas.FloerTheory.InfinityIntegral.FoldedInvariant
import Canon.Lemmas.FloerTheory.InfinityIntegral.OneTower
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Dimensions modulo a prime

For a differential on the combinations of finitely many generators over the integers, the cycles
are a direct summand.  So the reductions of the cycles have dimension the rank of the cycles,
those of the boundaries have index in them the order of the homology modulo `q`, and the
dimension of the homology modulo a prime `q` depends only on the homology over the integers.

## Main results

* `FloerTheory.finrank_reduceModulo_of_equiv`: isomorphic homologies have equal dimensions modulo
  every prime.
* `FloerTheory.finrank_folded_modulo_of_equiv`: isomorphic `HF^∞` over the integers gives equal
  folded dimensions modulo every prime.
-/

open scoped Polynomial
open Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory

variable {G : Type*} [Finite G] {d : Module.End ℤ (G →₀ ℤ)}
  {dq : ∀ q : ℕ, Module.End (ZMod q) (G →₀ ZMod q)}

/-- The cycles of a differential modulo its boundaries. -/
abbrev integralHomology (d : Module.End ℤ (G →₀ ℤ)) : Type _ :=
  ↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)

/-- The multiples of `q` in a module over the integers. -/
abbrev multiples (H : Type*) [AddCommGroup H] (q : ℕ) : AddSubgroup H :=
  (zsmulAddGroupHom (q : ℤ) : H →+ H).range

/-- **The order of the homology modulo a prime**: with the rank modulo `q` it makes up the rank of
the cycles. -/
theorem pow_mul_card_quotient_multiples (hd : ∀ v, d (d v) = 0)
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v)) (q : ℕ) [Fact q.Prime] :
    q ^ finrank (ZMod q) (LinearMap.range (dq q)) *
        Nat.card (integralHomology d ⧸ multiples (integralHomology d) q) =
      q ^ finrank ℤ (LinearMap.ker d) := by
  classical
  have := Fintype.ofFinite G
  let ρ : ↥(LinearMap.ker d) →+ (G →₀ ZMod q) :=
    ((reduceModulo q).comp (LinearMap.ker d).subtype).toAddMonoidHom
  let N : AddSubgroup (G →₀ ZMod q) := (LinearMap.range (dq q)).toAddSubgroup
  -- cycles that reduce to zero are multiples of cycles
  have hρ : ∀ v, ρ v = 0 ↔ ∃ w, v = (q : ℤ) • w := fun v => by
    refine ⟨fun h => ?_, fun ⟨w, hw⟩ => ?_⟩
    · obtain ⟨w, hw⟩ := exists_smul_of_reduceModulo_eq_zero (q := q) (v := v.1) h
      refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
      have h0 := v.2
      rw [LinearMap.mem_ker, hw, map_smul] at h0
      exact (smul_eq_zero.1 h0).resolve_left
        (Int.natCast_ne_zero.2 (Fact.out : q.Prime).ne_zero)
    · rw [hw, map_zsmul]
      exact (Int.cast_smul_eq_zsmul (ZMod q) _ _).symm.trans (by simp)
  have hN : ∀ v, ρ v ∈ N ↔ ∃ w, v.1 - (q : ℤ) • (w : ↥(LinearMap.ker d)).1 ∈
      LinearMap.range d := fun v => by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨u, rfl⟩ := reduceModulo_surjective q u
      rw [hdq] at hu
      have h0 : ρ (v - ⟨d u, by simp [hd]⟩) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 hu.symm
      obtain ⟨w, hw⟩ := (hρ _).1 h0
      refine ⟨w, u, ?_⟩
      have := congrArg Subtype.val hw
      simp only [Submodule.coe_sub, Submodule.coe_smul] at this
      rw [← this]
      abel
    · rintro ⟨w, u, hu⟩
      refine ⟨reduceModulo q u, ?_⟩
      rw [hdq, hu, map_sub]
      change ρ v - ρ ((q : ℤ) • w) = ρ v
      rw [(hρ _).2 ⟨w, rfl⟩, sub_zero]
  -- the reductions of the cycles have dimension the rank of the cycles
  have hNle : N ≤ ρ.range := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨u, rfl⟩ := reduceModulo_surjective q u
    exact ⟨⟨d u, by simp [hd]⟩, (hdq q u).symm⟩
  have : Module.Finite ℤ (LinearMap.ker d) := Module.Finite.iff_fg.2 (IsNoetherian.noetherian _)
  let b := Module.finBasis ℤ (LinearMap.ker d)
  let coord : ↥(LinearMap.ker d) →+ (Fin (finrank ℤ (LinearMap.ker d)) → ZMod q) :=
    AddMonoidHom.mk' (fun v i => ((b.repr v i : ℤ) : ZMod q)) fun v w => funext fun i => by simp
  have hcoord : Function.Surjective coord := fun x => by
    choose y hy using fun i => ZMod.intCast_surjective (x i)
    exact ⟨b.equivFun.symm y, funext fun i => by
      rw [← hy i]
      exact congrArg (Int.cast : ℤ → ZMod q) (congrFun (b.equivFun.apply_symm_apply y) i)⟩
  have hker : ρ.ker = coord.ker := by
    ext v
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hρ]
    refine ⟨fun ⟨w, hw⟩ => funext fun i => by simp [coord, hw], fun h => ?_⟩
    choose y hy using fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
    refine ⟨b.equivFun.symm y, b.equivFun.injective (funext fun i => ?_)⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    simpa using hy i
  have hcard : Nat.card ρ.range = q ^ finrank ℤ (LinearMap.ker d) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ρ).toEquiv, hker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective coord hcoord).toEquiv,
      Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  -- the cycles that reduce to boundaries
  let π : ↥(LinearMap.ker d) →+ integralHomology d ⧸ multiples (integralHomology d) q :=
    (QuotientAddGroup.mk' _).comp ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ.toAddMonoidHom
  have hπ : Function.Surjective π :=
    (QuotientAddGroup.mk'_surjective _).comp (Submodule.mkQ_surjective _)
  have hπker : π.ker = (N.addSubgroupOf ρ.range).comap ρ.rangeRestrict := by
    ext v
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf,
      AddMonoidHom.coe_rangeRestrict, hN]
    change (QuotientAddGroup.mk (Submodule.Quotient.mk v) :
      integralHomology d ⧸ multiples (integralHomology d) q) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨w, (Submodule.Quotient.eq ((LinearMap.range d).submoduleOf (LinearMap.ker d))).1
        (hy.symm.trans (Submodule.Quotient.mk_smul _ (q : ℤ) w).symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨Submodule.Quotient.mk w,
        (((Submodule.Quotient.eq ((LinearMap.range d).submoduleOf (LinearMap.ker d))).2 hw).trans
          (Submodule.Quotient.mk_smul _ (q : ℤ) w)).symm⟩
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv, hπker,
    ← AddSubgroup.index_eq_card, AddSubgroup.index_comap_of_surjective _
      ρ.rangeRestrict_surjective, ← hcard,
    show q ^ finrank (ZMod q) (LinearMap.range (dq q)) = Nat.card (N.addSubgroupOf ρ.range) by
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hNle).toEquiv]
      exact ((Module.natCard_eq_pow_finrank (K := ZMod q) (V := LinearMap.range (dq q))).trans
        (by rw [Nat.card_zmod])).symm,
    AddSubgroup.card_mul_index]

variable {G' : Type*} [Finite G'] {d' : Module.End ℤ (G' →₀ ℤ)}
  {dq' : ∀ q : ℕ, Module.End (ZMod q) (G' →₀ ZMod q)}

/-- **Isomorphic homologies have equal dimensions modulo every prime.** -/
theorem finrank_reduceModulo_of_equiv (hd : ∀ v, d (d v) = 0) (hd' : ∀ v, d' (d' v) = 0)
    (hdq : ∀ q v, dq q (reduceModulo q v) = reduceModulo q (d v))
    (hdq' : ∀ q v, dq' q (reduceModulo q v) = reduceModulo q (d' v))
    (e : integralHomology d ≃ₗ[ℤ] integralHomology d') (q : ℕ) [Fact q.Prime] :
    finrank (ZMod q) (LinearMap.ker (dq q)) + finrank (ZMod q) (LinearMap.range (dq' q)) =
      finrank (ZMod q) (LinearMap.ker (dq' q)) + finrank (ZMod q) (LinearMap.range (dq q)) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  have hcard : Nat.card (integralHomology d ⧸ multiples (integralHomology d) q) =
      Nat.card (integralHomology d' ⧸ multiples (integralHomology d') q) := by
    refine Nat.card_congr (QuotientAddGroup.congr _ _ e.toAddEquiv ?_).toEquiv
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, (map_zsmul e (q : ℤ) y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(q : ℤ) • e.symm y, ⟨e.symm y, rfl⟩, by simp [zsmulAddGroupHom]⟩
  have h₁ := pow_mul_card_quotient_multiples hd hdq q
  have h₂ := pow_mul_card_quotient_multiples hd' hdq' q
  rw [← hcard] at h₂
  have hk : finrank (ZMod q) (LinearMap.range (dq q)) + finrank ℤ (LinearMap.ker d') =
      finrank (ZMod q) (LinearMap.range (dq' q)) + finrank ℤ (LinearMap.ker d) := by
    refine Nat.pow_right_injective (Fact.out : q.Prime).two_le ?_
    show q ^ _ = q ^ _
    rw [pow_add, pow_add, ← h₁, ← h₂]
    ring
  have hr : finrank ℤ (integralHomology d) = finrank ℤ (integralHomology d') := e.finrank_eq
  have a₁ := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have a₂ := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d').submoduleOf (LinearMap.ker d'))
  rw [(Submodule.submoduleOfEquivOfLe
    (LinearMap.range_le_ker_iff.2 (LinearMap.ext hd))).finrank_eq] at a₁
  rw [(Submodule.submoduleOfEquivOfLe
    (LinearMap.range_le_ker_iff.2 (LinearMap.ext hd'))).finrank_eq] at a₂
  have b₁ : finrank ℤ (LinearMap.range d) + finrank ℤ (LinearMap.ker d) = Nat.card G := by
    rw [← LinearEquiv.finrank_eq d.quotKerEquivRange, Submodule.finrank_quotient_add_finrank,
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have b₂ : finrank ℤ (LinearMap.range d') + finrank ℤ (LinearMap.ker d') = Nat.card G' := by
    rw [← LinearEquiv.finrank_eq d'.quotKerEquivRange, Submodule.finrank_quotient_add_finrank,
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have c₁ := (dq q).finrank_range_add_finrank_ker
  have c₂ := (dq' q).finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card] at c₁ c₂
  change finrank ℤ (_ ⧸ _) = finrank ℤ (_ ⧸ _) at hr
  omega

variable {c : G → G → ℤ → ℤ} {M : G → ℤ} {c' : G' → G' → ℤ → ℤ} {M' : G' → ℤ}

/-- **`HF^∞` over the integers determines the folded dimensions modulo every prime.** -/
theorem finrank_folded_modulo_of_equiv (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]]
      levelHomology c' Flavour.infinity.levels) (q : ℕ) [Fact q.Prime] :
    finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y n => (c x y n : ZMod q))) +
        finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y n => (c' x y n : ZMod q))) =
      finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y n => (c' x y n : ZMod q))) +
        finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y n => (c x y n : ZMod q))) :=
  finrank_reduceModulo_of_equiv (dq := fun q => foldedDifferential fun x y n => (c x y n : ZMod q))
    (dq' := fun q => foldedDifferential fun x y n => (c' x y n : ZMod q))
    (foldedDifferential_foldedDifferential H hsq) (foldedDifferential_foldedDifferential H' hsq')
    (foldedDifferential_reduceModulo H) (foldedDifferential_reduceModulo H')
    (nonempty_foldedHomology_equiv H H' e).some q

end FloerTheory
