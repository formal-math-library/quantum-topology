/-
The reverse of a matching of cubes.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps

/-!
# Reversed matchings

A matching of two cubes read backwards is a matching, natural if the first is.  Its components
across are those back of the first.

* `FloerLinks.Sweep.matchReverse`: the matching read backwards.
* `FloerLinks.Sweep.isNatural_matchReverse`: it is natural.
* `FloerLinks.Sweep.matchEntry_matchReverse`: its components.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace FloerLinks.Sweep

section One

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
  [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none)}
  {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}

/-- The matching backwards: each map is the inverse. -/
def matchReverse (m : BraidCube.Match K L) : BraidCube.Match L K where
  top := m.topInv
  topInv := m.top
  ab := m.bc.symm
  bc := m.ab.symm
  b := m.c.symm
  c := m.b.symm
  none := m.none.symm
  top_spec := ⟨m.top_spec.2.1, m.top_spec.1, m.top_spec.2.2.2, m.top_spec.2.2.1⟩
  top_step := by
    have hk : ∀ x, K.topPart (m.topInv x) = m.topInv x := fun x => by
      rw [← m.top_spec.2.1 x, K.topPart_topPart]
    refine ⟨fun x => m.bc.injective ?_, fun x => m.ab.injective ?_⟩
    · rw [LinearEquiv.apply_symm_apply, ← m.top_spec.2.2.2 x, m.top_step.2, hk]
    · rw [LinearEquiv.apply_symm_apply, ← m.top_spec.2.2.2 x, m.top_step.1, hk]
  ab_step := by
    refine ⟨fun x => m.c.injective ?_, fun x => m.b.injective ?_⟩ <;>
      rw [LinearEquiv.apply_symm_apply]
    · conv_rhs => rw [← m.bc.apply_symm_apply x]
      rw [m.bc_step.2]
    · conv_rhs => rw [← m.bc.apply_symm_apply x]
      rw [m.bc_step.1]
  bc_step := by
    refine ⟨fun x => m.c.injective ?_, fun x => m.b.injective ?_⟩ <;>
      rw [LinearEquiv.apply_symm_apply]
    · conv_rhs => rw [← m.ab.apply_symm_apply x]
      rw [m.ab_step.2]
    · conv_rhs => rw [← m.ab.apply_symm_apply x]
      rw [m.ab_step.1]
  bot_step := by
    refine ⟨fun x => m.none.injective ?_, fun x => m.none.injective ?_⟩ <;>
      rw [LinearEquiv.apply_symm_apply]
    · conv_rhs => rw [← m.c.apply_symm_apply x]
      rw [m.bot_step.2]
    · conv_rhs => rw [← m.b.apply_symm_apply x]
      rw [m.bot_step.1]

/-- The components across of the matching backwards are those back. -/
theorem matchEntry_matchReverse (m : BraidCube.Match K L) :
    matchEntry (matchReverse m) = matchEntryBack m :=
  rfl

end One

section Families

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
  {K : ∀ o, BraidCube.Over R M o} {L : ∀ o, BraidCube.Over R M' o}
  {m : ∀ o, BraidCube.Match (K o) (L o)}

/-- **The matching backwards is natural.** -/
theorem isNatural_matchReverse (hm : BraidCube.Match.IsNatural F F' step step' m) :
    BraidCube.Match.IsNatural F' F step' step fun o => matchReverse (m o) where
  top := ⟨hm.top.2, hm.top.1⟩
  pairs := ⟨hm.pairs.2.symm hm.symm_part.2.1, hm.pairs.1.symm hm.symm_part.1⟩
  singles := ⟨hm.singles.2.1.symm hm.symm_part.2.2.2.1, hm.singles.1.symm hm.symm_part.2.2.1,
    hm.singles.2.2.symm hm.symm_part.2.2.2.2⟩
  symm_part := ⟨hm.pairs.2.1, hm.pairs.1.1, hm.singles.2.1.1, hm.singles.1.1, hm.singles.2.2.1⟩

end Families

end FloerLinks.Sweep

end
