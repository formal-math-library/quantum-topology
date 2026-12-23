import Canon.Lemmas.GromovWitten.Orbibundle.LinearAction

/-!
# Multiplication of vectors by complex numbers

The complex numbers act on an orbibundle with given weights.  They also act with all weights one:
this is the multiplication of vectors in each fibre.  So every orbibundle is one with weights one,
and linear actions on it commute with the multiplication.

## Main definitions

* `GromovWitten.Orbibundle.unweighted`: the orbibundle with weights one.
* `GromovWitten.Orbibundle.LinearAction.unweighted`: a linear action on it.

## Main results

* `GromovWitten.Orbibundle.LinearAction.act_unweighted_scale`: linear actions commute with the
  multiplication.
-/

open Set StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

section

universe u

variable {B : Type u} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}

/-- The multiple of a vector does not depend on the chart. -/
theorem toFun_smul (E : Orbibundle chart w) {b b' : B} {u u' : Fin D → ℂ}
    (hu : u ∈ (E.chartAt b).source) (hu' : u' ∈ (E.chartAt b').source) {y y' : Fin v → ℂ}
    (h : (E.chartAt b').toFun (u', y') = (E.chartAt b).toFun (u, y)) (t : ℂ) :
    (E.chartAt b').toFun (u', t • y') = (E.chartAt b).toFun (u, t • y) := by
  have hb := congrArg E.proj h
  rw [(E.chartAt b').proj_apply u' hu', (E.chartAt b).proj_apply u hu] at hb
  obtain ⟨A, hA⟩ := E.exists_linear b' b u' hu' u hu hb
  rw [hA] at h ⊢
  obtain ⟨γ, hγ, rfl⟩ := ((E.chartAt b).eq_iff u hu u hu _ _).1 h
  exact ((E.chartAt b).eq_iff u hu u hu _ _).2 ⟨γ, hγ, by rw [map_smul, map_smul]⟩

/-- The orbibundle with **the multiplication of vectors by complex numbers** as the action, with all
weights one. -/
def unweighted (E : Orbibundle chart w) : Orbibundle chart fun _ : Fin v => 1 where
  __ := E
  scale t x := (E.chartAt (E.proj x)).toFun (0, t • (E.exists_eq x).choose)
  scale_apply b u hu t y :=
    (E.toFun_smul hu (E.chartAt _).zero_mem (E.exists_eq _).choose_spec t).trans
      (congrArg (fun z => (E.chartAt b).toFun (u, z)) (funext fun i => by simp [weightScale]))
  weight_pos _ := one_pos

/-- The multiplication in a chart. -/
theorem unweighted_scale_toFun (E : Orbibundle chart w) {b : B} {u : Fin D → ℂ}
    (hu : u ∈ (E.chartAt b).source) (t : ℂ) (y : Fin v → ℂ) :
    E.unweighted.scale t ((E.chartAt b).toFun (u, y)) = (E.chartAt b).toFun (u, t • y) :=
  E.toFun_smul hu (E.chartAt _).zero_mem (E.exists_eq _).choose_spec t

end

variable {B : Type} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  {E : Orbibundle chart w}

/-- A linear action on the orbibundle with weights one. -/
def LinearAction.unweighted (ρ : E.LinearAction) : E.unweighted.LinearAction :=
  { ρ with }

/-- Linear actions commute with the multiplication of vectors by complex numbers. -/
theorem LinearAction.act_unweighted_scale (ρ : E.LinearAction) (t : ℂˣ) (s : ℂ) (x : E.Total) :
    ρ.act t (E.unweighted.scale s x) = E.unweighted.scale s (ρ.act t x) := by
  obtain ⟨b, q, hq, rfl⟩ : ∃ b, ∃ q ∈ (E.chartAt b).source ×ˢ univ, (E.chartAt b).toFun q = x :=
    ⟨_, E.exists_mem_source x⟩
  obtain ⟨L, hL⟩ := ρ.exists_linear b q.1 hq.1 t
  rw [E.unweighted_scale_toFun hq.1, hL, hL, E.unweighted_scale_toFun hq.1, map_smul]

end GromovWitten.Orbibundle
