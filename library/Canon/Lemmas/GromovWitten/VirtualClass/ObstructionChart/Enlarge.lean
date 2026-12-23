/-
Charts of an obstruction theory with larger bundles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Basic

/-!
# Larger bundles of deformations and obstructions

The bundles of a chart of an obstruction theory are not unique.  Another section, of a bundle over
the total space of a larger one, can have the same zeros.  Then it gives a chart of the same
objects.

## Main definitions

* `GromovWitten.ObstructionChart.Enlargement`: larger bundles with a section.
* `GromovWitten.ObstructionChart.Enlargement.toChart`: their chart.
-/

open Function Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ObstructionChart

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)} (K : ObstructionChart aut chart i)
  {r s : ℕ} {w : Fin r → ℕ} {u : Fin s → ℕ} {E : Orbibundle chart w} {O : Orbibundle chart u}

/-- **Larger bundles for the chart `K`**: the total space of its deformations is a retract of that
of `E`, and the section `f` of `O` vanishes exactly at the zeros of the section of `K`. -/
structure Enlargement (ρ : E.LinearAction) (σ : O.LinearAction) (f : C(E.Total, O.Total)) where
  eq_zero_of_act : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero
  proj_apply : ∀ x, O.proj (f x) = E.proj x
  apply_act : ∀ t x, f (ρ.act t x) = σ.act t (f x)
  /-- The deformations of the chart as vectors of `E`. -/
  inclusion : C(K.deformations.Total, E.Total)
  /-- The retraction. -/
  retraction : C(E.Total, K.deformations.Total)
  retraction_inclusion : ∀ x, retraction (inclusion x) = x
  inclusion_act : ∀ t x, inclusion (K.action.act t x) = ρ.act t (inclusion x)
  inclusion_zero : ∀ b, inclusion (K.deformations.zero b) = E.zero b
  stabilizerCard_inclusion : ∀ x,
    E.stabilizerCard (inclusion x) = K.deformations.stabilizerCard x
  mem_range_zero_iff : ∀ x, f x ∈ range O.zero ↔
    ∃ y, inclusion y = x ∧ K.toFun y ∈ range K.obstructions.zero

namespace Enlargement

variable {K} {ρ : E.LinearAction} {σ : O.LinearAction} {f : C(E.Total, O.Total)}
  (L : K.Enlargement ρ σ f)

/-- The zeros of the chart as vectors of `E`. -/
def domain : SubMulAction (Unit → ℂˣ) ρ.Space where
  carrier := range fun y : K.domain => L.inclusion y.1
  smul_mem' := by
    rintro t _ ⟨y, rfl⟩
    exact ⟨t • y, L.inclusion_act (t ()) y.1⟩

private theorem retraction_mem (x : L.domain) : L.retraction x.1 ∈ K.domain := by
  obtain ⟨_, y, rfl⟩ := x
  exact mem_of_eq_of_mem (L.retraction_inclusion y.1) y.2

/-- They are the same. -/
def homeomorph : K.domain ≃ₜ L.domain where
  toFun y := ⟨L.inclusion y.1, mem_range_self y⟩
  invFun x := ⟨L.retraction x.1, L.retraction_mem x⟩
  left_inv y := Subtype.ext (L.retraction_inclusion y.1)
  right_inv := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (congrArg L.inclusion (L.retraction_inclusion y.1))
  continuous_toFun := (L.inclusion.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.retraction.continuous.comp continuous_subtype_val).subtype_mk _

theorem homeomorph_smul (t : Unit → ℂˣ) (y : K.domain) :
    L.homeomorph (t • y) = t • L.homeomorph y :=
  Subtype.ext (L.inclusion_act (t ()) y.1)

/-- **The chart with larger bundles.** -/
def toChart : ObstructionChart aut chart i where
  rank := r
  weight := w
  deformations := E
  action := ρ
  eq_zero_of_act := L.eq_zero_of_act
  obstructionRank := s
  obstructionWeight := u
  obstructions := O
  obstructionAction := σ
  toFun := f
  proj_toFun := L.proj_apply
  toFun_act := L.apply_act
  domain := L.domain
  zero_mem b := ⟨⟨_, K.zero_mem b⟩, L.inclusion_zero b⟩
  exists_isOpen := by
    obtain ⟨U, hU, h⟩ := K.exists_isOpen
    refine ⟨L.retraction ⁻¹' U, hU.preimage L.retraction.continuous, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact ⟨mem_of_eq_of_mem (s := U) (L.retraction_inclusion y.1) ((h y.1).1 y.2).1,
        (L.mem_range_zero_iff _).2 ⟨y.1, rfl, ((h y.1).1 y.2).2⟩⟩
    · rintro ⟨hx, h1⟩
      obtain ⟨y, rfl, hy⟩ := (L.mem_range_zero_iff x).1 h1
      exact ⟨⟨y, (h y).2 ⟨mem_of_eq_of_mem (L.retraction_inclusion y).symm hx, hy⟩⟩, rfl⟩
  toSpace := K.toSpace.comp (L.homeomorph.symm : C(_, _))
  isOpenMap_toSpace := K.isOpenMap_toSpace.comp L.homeomorph.symm.isOpenMap
  toSpace_zero b := Eq.trans (congrArg K.toSpace (L.homeomorph.symm_apply_eq.2
    (Subtype.ext (L.inclusion_zero b).symm))) (K.toSpace_zero b)
  power := K.power
  power_pos := K.power_pos
  toSpace_smul t x := Eq.trans (congrArg K.toSpace (L.homeomorph.symm_apply_eq.2
    ((congrArg (t • ·) (L.homeomorph.apply_symm_apply x).symm).trans
      (L.homeomorph_smul t _).symm))) (K.toSpace_smul t _)
  degree := K.degree
  degree_pos := K.degree_pos
  finsum_div_stabilizerCard x := by
    refine Eq.trans (finsum_mem_eq_of_bijOn L.homeomorph ⟨fun y hy => ?_,
      L.homeomorph.injective.injOn, fun y hy => ?_⟩ fun y _ => ?_).symm
        (K.finsum_div_stabilizerCard (L.homeomorph.symm x))
    · exact (congrArg K.toSpace (L.homeomorph.symm_apply_apply y)).trans hy
    · exact ⟨L.homeomorph.symm y, hy, L.homeomorph.apply_symm_apply y⟩
    · exact congrArg (fun k : ℕ => _ / (k : ℚ)) (L.stabilizerCard_inclusion y.1).symm

end Enlargement

end GromovWitten.ObstructionChart
