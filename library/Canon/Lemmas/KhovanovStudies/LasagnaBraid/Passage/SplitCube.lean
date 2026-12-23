/-
Cubes with steps in both directions and a split middle corner.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube

/-!
# Cubes with steps in both directions

When crossings of a third move are switched, some steps of its cube run backwards, so such a
cube has a map down and a map up along each edge.  The middle corner is split by a section of the
step down at the last crossing and a retraction of the step up there, with the detour at the
middle crossing minus one; then the turn between the lower outer corners is invertible.  Two such
cubes are matched by maps of their tops, upper pairs and lower corners that commute with the
steps in both directions.

* `KhovanovStudies.LasagnaBraid.TwoWayCube`: the steps down and up, which commute.
* `KhovanovStudies.LasagnaBraid.SplitCube`: with the split middle corner, `SplitCube.turn`,
  `SplitCube.turnBack` and `SplitCube.topPart`.
* `KhovanovStudies.LasagnaBraid.SplitMatch`: the matchings, and `SplitMatch.symm`.
-/

open GlFoam GlFoam.BraidCorner

noncomputable section

namespace KhovanovStudies.LasagnaBraid

variable (R : Type) [CommRing R] (S : BraidCorner → Type) [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)]

/-- A map down and a map up along each edge of a cube; those at different crossings commute. -/
structure TwoWayCube where
  /-- The step down. -/
  down : ∀ {i : Fin 3} {x y : BraidCorner}, IsDrop i x y → S x →ₗ[R] S y
  /-- The step up. -/
  up : ∀ {i : Fin 3} {x y : BraidCorner}, IsDrop i x y → S y →ₗ[R] S x
  /-- Steps down commute. -/
  down_down : ∀ {i j : Fin 3} {x y z w : BraidCorner} (h : IsDrop i x y) (h' : IsDrop j y w)
    (g : IsDrop j x z) (g' : IsDrop i z w), i ≠ j → ∀ a, down h' (down h a) = down g' (down g a)
  /-- Steps up commute. -/
  up_up : ∀ {i j : Fin 3} {x y z w : BraidCorner} (h : IsDrop i x y) (h' : IsDrop j y w)
    (g : IsDrop j x z) (g' : IsDrop i z w), i ≠ j → ∀ a, up h (up h' a) = up g (up g' a)
  /-- A step down and a step up commute. -/
  down_up : ∀ {i j : Fin 3} {x y z w : BraidCorner} (h : IsDrop i x y) (h' : IsDrop j y w)
    (g : IsDrop j x z) (g' : IsDrop i z w), i ≠ j → ∀ a, down g (up h a) = up g' (down h' a)

/-- A cube with its middle corner `{a, c}` split. -/
structure SplitCube extends TwoWayCube R S where
  /-- The section of the step down at `c`. -/
  sec : S .a →ₗ[R] S .ac
  /-- The retraction of the step up at `c`. -/
  ret : S .ac →ₗ[R] S .a
  /-- The section is one. -/
  down_sec : ∀ p, down (show IsDrop 2 .ac .a by decide) (sec p) = p
  /-- The retraction is one. -/
  ret_up : ∀ p, ret (up (show IsDrop 2 .ac .a by decide) p) = p
  /-- The retraction kills the section. -/
  ret_sec : ∀ p, ret (sec p) = 0
  /-- The detour at the middle crossing is minus one. -/
  detour : ∀ p, ret (down (show IsDrop 1 .abc .ac by decide)
    (up (show IsDrop 1 .abc .ac by decide) (sec p))) = -p
  /-- The step down and the retraction tell vectors apart. -/
  eq_zero : ∀ v, down (show IsDrop 2 .ac .a by decide) v = 0 → ret v = 0 → v = 0
  /-- The turn after the way back. -/
  turn_turnBack : ∀ r, down (show IsDrop 0 .ac .c by decide)
    (sec (ret (up (show IsDrop 0 .ac .c by decide) r))) = r
  /-- The way back after the turn. -/
  turnBack_turn : ∀ p, ret (up (show IsDrop 0 .ac .c by decide)
    (down (show IsDrop 0 .ac .c by decide) (sec p))) = p

namespace SplitCube

variable {R S} (K : SplitCube R S)

/-- The turn from `{a}` to `{c}`. -/
def turn : S .a →ₗ[R] S .c :=
  K.down (show IsDrop 0 .ac .c by decide) ∘ₗ K.sec

/-- The way back from `{c}` to `{a}`. -/
def turnBack : S .c →ₗ[R] S .a :=
  K.ret ∘ₗ K.up (show IsDrop 0 .ac .c by decide)

/-- The idempotent at the top. -/
def topPart : S .abc →ₗ[R] S .abc :=
  LinearMap.id + K.up (show IsDrop 1 .abc .ac by decide) ∘ₗ K.sec ∘ₗ K.ret ∘ₗ
    K.down (show IsDrop 1 .abc .ac by decide)

/-- The turn after the way back is one. -/
@[simp]
theorem turn_turnBack_apply (r : S .c) : K.turn (K.turnBack r) = r :=
  K.turn_turnBack r

/-- The way back after the turn is one. -/
@[simp]
theorem turnBack_turn_apply (p : S .a) : K.turnBack (K.turn p) = p :=
  K.turnBack_turn p

/-- The turn carries the step up at `a` to that at `c`. -/
theorem turn_up (o : S .none) : K.turn (K.up (show IsDrop 0 .a .none by decide) o) =
    K.up (show IsDrop 2 .c .none by decide) o := by
  have e : K.turnBack (K.up (show IsDrop 2 .c .none by decide) o) =
      K.up (show IsDrop 0 .a .none by decide) o := by
    rw [turnBack, LinearMap.comp_apply, ← K.up_up (show IsDrop 2 .ac .a by decide)
      (show IsDrop 0 .a .none by decide) (show IsDrop 0 .ac .c by decide)
      (show IsDrop 2 .c .none by decide) (by decide), K.ret_up]
  rw [← e, K.turn_turnBack_apply]

/-- The steps down from `{a}` and, after the turn, from `{c}` agree. -/
theorem down_turn (p : S .a) : K.down (show IsDrop 2 .c .none by decide) (K.turn p) =
    K.down (show IsDrop 0 .a .none by decide) p := by
  rw [turn, LinearMap.comp_apply, K.down_down (show IsDrop 0 .ac .c by decide)
    (show IsDrop 2 .c .none by decide) (show IsDrop 2 .ac .a by decide)
    (show IsDrop 0 .a .none by decide) (by decide), K.down_sec]

/-- The retraction kills what comes down from the kernel. -/
theorem ret_down_topPart (x : S .abc) :
    K.ret (K.down (show IsDrop 1 .abc .ac by decide) (K.topPart x)) = 0 := by
  simp [topPart, K.detour]

/-- The idempotent at the top is one. -/
theorem topPart_topPart (x : S .abc) : K.topPart (K.topPart x) = K.topPart x := by
  show K.topPart x + K.up (show IsDrop 1 .abc .ac by decide) (K.sec (K.ret
    (K.down (show IsDrop 1 .abc .ac by decide) (K.topPart x)))) = K.topPart x
  rw [K.ret_down_topPart, map_zero, map_zero, add_zero]

end SplitCube

variable {R S} {S' : BraidCorner → Type} [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]

/-- Two split cubes matched, the upper pairs and the lower corners changing places. -/
structure SplitMatch (K : SplitCube R S) (L : SplitCube R S') where
  /-- The map at the top. -/
  top : S .abc →ₗ[R] S' .abc
  /-- The map back at the top. -/
  topBack : S' .abc →ₗ[R] S .abc
  /-- The first upper pair goes to the last. -/
  ab : S .ab ≃ₗ[R] S' .bc
  /-- The last upper pair goes to the first. -/
  bc : S .bc ≃ₗ[R] S' .ab
  /-- The middle lower corner goes to the last. -/
  b : S .b ≃ₗ[R] S' .c
  /-- The last lower corner goes to the middle. -/
  c : S .c ≃ₗ[R] S' .b
  /-- The bottom. -/
  none : S .none ≃ₗ[R] S' .none
  /-- The map at the top starts from the kernel. -/
  top_topPart : ∀ x, top (K.topPart x) = top x
  /-- It ends there. -/
  topPart_top : ∀ x, L.topPart (top x) = top x
  /-- The map back starts from the kernel. -/
  topBack_topPart : ∀ y, topBack (L.topPart y) = topBack y
  /-- It ends there. -/
  topPart_topBack : ∀ y, K.topPart (topBack y) = topBack y
  /-- Back after the map is the idempotent. -/
  topBack_top : ∀ x, topBack (top x) = K.topPart x
  /-- The map after back is the idempotent. -/
  top_topBack : ∀ y, top (topBack y) = L.topPart y
  /-- Down at `a'` from the top. -/
  top_down_fst : ∀ x, L.down (show IsDrop 0 .abc .bc by decide) (top x) =
    ab (K.down (show IsDrop 2 .abc .ab by decide) (K.topPart x))
  /-- Down at `c'` from the top. -/
  top_down_last : ∀ x, L.down (show IsDrop 2 .abc .ab by decide) (top x) =
    bc (K.down (show IsDrop 0 .abc .bc by decide) (K.topPart x))
  /-- Down at `b'` from the first pair. -/
  ab_down_mid : ∀ x, L.down (show IsDrop 1 .bc .c by decide) (ab x) =
    b (K.down (show IsDrop 0 .ab .b by decide) x)
  /-- Down at `c'` from the first pair. -/
  ab_down_last : ∀ x, L.down (show IsDrop 2 .bc .b by decide) (ab x) =
    c (K.turn (K.down (show IsDrop 1 .ab .a by decide) x))
  /-- Down at `b'` from the last pair. -/
  bc_down_mid : ∀ x, L.turn (L.down (show IsDrop 1 .ab .a by decide) (bc x)) =
    b (K.down (show IsDrop 2 .bc .b by decide) x)
  /-- Down at `a'` from the last pair. -/
  bc_down_fst : ∀ x, L.down (show IsDrop 0 .ab .b by decide) (bc x) =
    c (K.down (show IsDrop 1 .bc .c by decide) x)
  /-- Down from the middle corner. -/
  b_down : ∀ x, L.down (show IsDrop 2 .c .none by decide) (b x) =
    none (K.down (show IsDrop 1 .b .none by decide) x)
  /-- Down from the last corner. -/
  c_down : ∀ x, L.down (show IsDrop 1 .b .none by decide) (c x) =
    none (K.down (show IsDrop 2 .c .none by decide) x)
  /-- Up at `a` to the top. -/
  top_up_fst : ∀ x, top (K.up (show IsDrop 0 .abc .bc by decide) x) =
    L.topPart (L.up (show IsDrop 2 .abc .ab by decide) (bc x))
  /-- Up at `c` to the top. -/
  top_up_last : ∀ x, top (K.up (show IsDrop 2 .abc .ab by decide) x) =
    L.topPart (L.up (show IsDrop 0 .abc .bc by decide) (ab x))
  /-- Up at `a` to the first pair. -/
  ab_up_fst : ∀ x, ab (K.up (show IsDrop 0 .ab .b by decide) x) =
    L.up (show IsDrop 1 .bc .c by decide) (b x)
  /-- Up at `b` to the first pair. -/
  ab_up_mid : ∀ x, ab (K.up (show IsDrop 1 .ab .a by decide) (K.turnBack x)) =
    L.up (show IsDrop 2 .bc .b by decide) (c x)
  /-- Up at `c` to the last pair. -/
  bc_up_last : ∀ x, bc (K.up (show IsDrop 2 .bc .b by decide) x) =
    L.up (show IsDrop 1 .ab .a by decide) (L.turnBack (b x))
  /-- Up at `b` to the last pair. -/
  bc_up_mid : ∀ x, bc (K.up (show IsDrop 1 .bc .c by decide) x) =
    L.up (show IsDrop 0 .ab .b by decide) (c x)
  /-- Up to the middle corner. -/
  b_up : ∀ o, b (K.up (show IsDrop 1 .b .none by decide) o) =
    L.up (show IsDrop 2 .c .none by decide) (none o)
  /-- Up to the last corner. -/
  c_up : ∀ o, c (K.up (show IsDrop 2 .c .none by decide) o) =
    L.up (show IsDrop 1 .b .none by decide) (none o)

namespace SplitMatch

variable {K : SplitCube R S} {L : SplitCube R S'} (m : SplitMatch K L)

/-- A matching read backwards. -/
def symm : SplitMatch L K where
  top := m.topBack
  topBack := m.top
  ab := m.bc.symm
  bc := m.ab.symm
  b := m.c.symm
  c := m.b.symm
  none := m.none.symm
  top_topPart := m.topBack_topPart
  topPart_top := m.topPart_topBack
  topBack_topPart := m.top_topPart
  topPart_topBack := m.topPart_top
  topBack_top := m.top_topBack
  top_topBack := m.topBack_top
  top_down_fst y := by
    rw [LinearEquiv.eq_symm_apply, ← m.top_topBack, m.top_down_last, m.topPart_topBack]
  top_down_last y := by
    rw [LinearEquiv.eq_symm_apply, ← m.top_topBack, m.top_down_fst, m.topPart_topBack]
  ab_down_mid x := by
    obtain ⟨x, rfl⟩ := m.bc.surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply, m.bc_down_fst]
  ab_down_last x := by
    obtain ⟨x, rfl⟩ := m.bc.surjective x
    rw [LinearEquiv.symm_apply_apply, m.bc_down_mid, LinearEquiv.symm_apply_apply]
  bc_down_mid x := by
    obtain ⟨x, rfl⟩ := m.ab.surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply, m.ab_down_last]
  bc_down_fst x := by
    obtain ⟨x, rfl⟩ := m.ab.surjective x
    rw [LinearEquiv.symm_apply_apply, m.ab_down_mid, LinearEquiv.symm_apply_apply]
  b_down x := by
    obtain ⟨x, rfl⟩ := m.c.surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply, m.c_down]
  c_down x := by
    obtain ⟨x, rfl⟩ := m.b.surjective x
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply, m.b_down]
  top_up_fst y := by
    obtain ⟨x, rfl⟩ := m.ab.surjective y
    rw [LinearEquiv.symm_apply_apply, ← m.topBack_topPart, ← m.top_up_last, m.topBack_top]
  top_up_last y := by
    obtain ⟨x, rfl⟩ := m.bc.surjective y
    rw [LinearEquiv.symm_apply_apply, ← m.topBack_topPart, ← m.top_up_fst, m.topBack_top]
  ab_up_fst x := by
    obtain ⟨x, rfl⟩ := m.c.surjective x
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply, m.bc_up_mid]
  ab_up_mid x := by
    rw [LinearEquiv.symm_apply_eq, m.bc_up_last, LinearEquiv.apply_symm_apply]
  bc_up_last x := by
    rw [LinearEquiv.symm_apply_eq, m.ab_up_mid, LinearEquiv.apply_symm_apply]
  bc_up_mid x := by
    obtain ⟨x, rfl⟩ := m.b.surjective x
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_apply, m.ab_up_fst]
  b_up o := by
    rw [LinearEquiv.symm_apply_eq, m.c_up, LinearEquiv.apply_symm_apply]
  c_up o := by
    rw [LinearEquiv.symm_apply_eq, m.b_up, LinearEquiv.apply_symm_apply]

end SplitMatch

end KhovanovStudies.LasagnaBraid

end
