import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The kernel of the points on one side of the hexagons

The curves of plaquettes cross lifted configurations in a way that is computed from pairs of
points of the hexagons. Once the parts that chords without crossings cancel are removed, only
pairs of points at one dart are left, on the middle of its edge or on the corner after it. This
file gives the kernel of these pairs and the two facts used about it: the four terms of two
different pairs of joined points cancel, and a pair of joined points with itself gives one.

## Main results

* `LatticeConjectures.sideKernel_join`: two different joined pairs cancel.
* `LatticeConjectures.two_mul_sum_sideKernel`: the sum of the kernel against
  two flows that change sign along `joinPoint`.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ} (dir : E → D)

/-- The order of two points at one dart: those on the middle of the edge come before those on
the corner, and points on one side go counterclockwise. -/
def sideBefore (x y : Γ.SidePoint mid corner) : ℤ :=
  if toLex (x.2.1, (x.2.2.2 : ℕ)) < toLex (y.2.1, (y.2.2.2 : ℕ)) then 1 else 0

/-- What is left of the crossing of the projections of two points at one dart, after what
disjoint chords cancel has been removed. -/
def sideKernel (a b : Γ.SidePoint mid corner) : ℤ :=
  if a.1 = b.1 then
    if a.2.2.1 = false then
      if b.2.2.1 = false then (pointShift Γ dir a : ℤ) - sideBefore b a
      else (pointShift Γ dir a : ℤ) + (pointShift Γ dir b : ℤ) - 1
    else
      if b.2.2.1 = false then 0 else (pointShift Γ dir b : ℤ) - sideBefore a b
  else 0

omit [DecidableEq D] in
/-- Two points at one dart in one sheet are the same when their kinds and numbers agree. -/
theorem sidePoint_mk_ne {d : D} {c t : Bool} {i j : Fin (Γ.sidePoints mid corner d c t)}
    (h : (⟨d, c, t, i⟩ : Γ.SidePoint mid corner) ≠ ⟨d, c, t, j⟩) : (i : ℕ) ≠ j :=
  fun h' => h (by rw [Fin.ext h'])

variable {dir} (hdir : ∀ e, Γ.edge (dir e) = e)
include hdir

omit [DecidableEq D] in
/-- An edge sets out at the other end exactly when it does not set out at this one. -/
theorem dir_eq_flip_iff (d : D) : dir (Γ.edge d) = Γ.flip d ↔ ¬dir (Γ.edge d) = d := by
  rcases (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir _).symm with h | h <;> rw [h]
  · simp [(Γ.flip_ne d).symm]
  · simp [Γ.flip_ne d]

/-- The kernel of two points on the middle of an edge at one dart cancels with the kernel of the
two points on the other side, where the order is reversed. -/
theorem sideKernel_mid {d : D} {t t' : Bool} {i : Fin (Γ.sidePoints mid corner d false t)}
    {j : Fin (Γ.sidePoints mid corner d false t')}
    (h : (⟨d, false, t, i⟩ : Γ.SidePoint mid corner) ≠ ⟨d, false, t', j⟩) :
    sideKernel dir (⟨d, false, t, i⟩ : Γ.SidePoint mid corner) ⟨d, false, t', j⟩ +
      sideKernel dir (joinPoint (⟨d, false, t, i⟩ : Γ.SidePoint mid corner))
        (joinPoint ⟨d, false, t', j⟩) = 0 := by
  cases t <;> cases t' <;>
    simp [sideKernel, pointShift, sideBefore, joinPoint, Γ.edge_flip_apply, dir_eq_flip_iff hdir,
        Prod.Lex.toLex_lt_toLex,
      sidePoints] <;>
    by_cases ho : dir (Γ.edge d) = d <;> simp [ho] <;>
    (have hne := sidePoint_mk_ne h
     have hi := i.isLt
     have hj := j.isLt
     simp only [sidePoints, cond_false] at hi hj
     split_ifs <;> omega)

/-- The four terms of the kernel from two different pairs of joined points cancel. -/
theorem sideKernel_join {a b : Γ.SidePoint mid corner} (h : b ≠ a) (h' : b ≠ joinPoint a) :
    sideKernel dir a b - sideKernel dir (joinPoint a) b - sideKernel dir a (joinPoint b) +
      sideKernel dir (joinPoint a) (joinPoint b) = 0 := by
  obtain ⟨d, c, t, i⟩ := a
  obtain ⟨d', c', t', i'⟩ := b
  cases c <;> cases c'
  · by_cases h₁ : d = d'
    · subst h₁
      have := sideKernel_mid hdir (Ne.symm h)
      simpa [sideKernel, joinPoint, Γ.flip_ne, (Γ.flip_ne _).symm] using this
    · by_cases h₂ : d' = Γ.flip d
      · subst h₂
        have hmid := sideKernel_mid hdir (t := t) (t' := t')
          (i := Fin.cast (congrArg (fun e => mid e t)
            ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl))) i.rev) (j := i') (Ne.symm h')
        have hj := joinPoint_joinPoint (⟨d, false, t, i⟩ : Γ.SidePoint mid corner)
        change sideKernel dir (joinPoint (⟨d, false, t, i⟩ : Γ.SidePoint mid corner)) _ +
          sideKernel dir (joinPoint (joinPoint (⟨d, false, t, i⟩ : Γ.SidePoint mid corner))) _ = 0
          at hmid
        rw [hj] at hmid
        have h₀ : ∀ x y : Γ.SidePoint mid corner, x.1 ≠ y.1 → sideKernel dir x y = 0 :=
          fun x y hxy => if_neg hxy
        rw [h₀ _ _ (Γ.flip_ne d).symm,
          h₀ (joinPoint (⟨d, false, t, i⟩ : Γ.SidePoint mid corner))
              (joinPoint (⟨Γ.flip d, false, t', i'⟩ : Γ.SidePoint mid corner))
            (Γ.flip_ne (Γ.flip d)).symm]
        linarith
      · have h₃ : Γ.flip d ≠ Γ.flip d' := fun e => h₁ (by
          simpa [Γ.flip_flip] using congrArg Γ.flip e)
        have h₄ : d ≠ Γ.flip d' := fun e => h₂ (by rw [e, Γ.flip_flip])
        simp [sideKernel, joinPoint, h₁, Ne.symm h₂, h₃, h₄]
  · by_cases h₁ : d = d' <;> by_cases h₂ : Γ.flip d = d' <;>
      cases t <;> cases t' <;>
      simp [sideKernel, pointShift, sideBefore, joinPoint, Prod.Lex.toLex_lt_toLex, h₁, h₂,
        (by decide : ¬(true < false))]
  · by_cases h₁ : d = d' <;> by_cases h₂ : d = Γ.flip d' <;>
      cases t <;> cases t' <;>
      simp [sideKernel, pointShift, sideBefore, joinPoint, Prod.Lex.toLex_lt_toLex, h₁, h₂,
        (by decide : ¬(true < false))]
  · by_cases h₁ : d = d'
    · subst h₁
      have hne : (i : ℕ) ≠ i' := by
        intro e
        cases t <;> cases t'
        · exact h (by rw [Fin.ext e])
        · exact h' (by rw [joinPoint, Fin.ext e]; rfl)
        · exact h' (by rw [joinPoint, Fin.ext e]; rfl)
        · exact h (by rw [Fin.ext e])
      cases t <;> cases t' <;>
        simp [sideKernel, pointShift, sideBefore, joinPoint, Prod.Lex.toLex_lt_toLex] <;>
        split_ifs <;> omega
    · simp [sideKernel, joinPoint, h₁]

/-- The four terms of the kernel from a pair of joined points and itself give one. -/
theorem sideKernel_self (a : Γ.SidePoint mid corner) :
    sideKernel dir a a - sideKernel dir (joinPoint a) a - sideKernel dir a (joinPoint a) +
      sideKernel dir (joinPoint a) (joinPoint a) = 1 := by
  obtain ⟨d, c, t, i⟩ := a
  cases c <;> cases t <;>
    simp [sideKernel, pointShift, sideBefore, joinPoint, Γ.edge_flip_apply, dir_eq_flip_iff hdir,
        Γ.flip_ne,
        (Γ.flip_ne _).symm] <;>
    by_cases ho : dir (Γ.edge d) = d <;> simp [ho]

/-- Against two flows that change sign along `joinPoint`, twice the sum of the kernel is the
sum of the products of the flows. -/
theorem two_mul_sum_sideKernel (u w : Γ.SidePoint mid corner → ℤ)
    (hu : ∀ x, u (joinPoint x) = -u x) (hw : ∀ x, w (joinPoint x) = -w x) :
    2 * ∑ a, ∑ b, sideKernel dir a b * (u a * w b) = ∑ a, u a * w a := by
  let J : Γ.SidePoint mid corner ≃ Γ.SidePoint mid corner :=
    ⟨joinPoint, joinPoint, joinPoint_joinPoint, joinPoint_joinPoint⟩
  set S := ∑ a, ∑ b, sideKernel dir a b * (u a * w b) with hS
  have e₁ : ∑ a, ∑ b, sideKernel dir (joinPoint a) b * (u a * w b) = -S := by
    rw [hS, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv J _ _ fun a => ?_
    simp [J, hu, ← Finset.sum_neg_distrib]
  have e₂ : ∀ a, ∑ b, sideKernel dir a (joinPoint b) * (u a * w b) =
      -∑ b, sideKernel dir a b * (u a * w b) := by
    intro a
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv J _ _ fun b => ?_
    simp [J, hw]
  have e₂' : ∑ a, ∑ b, sideKernel dir a (joinPoint b) * (u a * w b) = -S := by
    simp only [e₂, Finset.sum_neg_distrib, hS]
  have e₃ : ∑ a, ∑ b, sideKernel dir (joinPoint a) (joinPoint b) * (u a * w b) = S := by
    rw [hS]
    refine Fintype.sum_equiv J _ _ fun a => ?_
    refine Fintype.sum_equiv J _ _ fun b => ?_
    simp [J, hu, hw]
  have e₄ : ∑ a, ∑ b, (sideKernel dir a b - sideKernel dir (joinPoint a) b -
      sideKernel dir a (joinPoint b) + sideKernel dir (joinPoint a) (joinPoint b)) *
        (u a * w b) = 4 * S := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [e₁, e₂', e₃, ← hS]
    ring
  have e₅ : ∀ a, ∑ b, (sideKernel dir a b - sideKernel dir (joinPoint a) b -
      sideKernel dir a (joinPoint b) + sideKernel dir (joinPoint a) (joinPoint b)) *
        (u a * w b) = 2 * (u a * w a) := by
    intro a
    rw [← Finset.sum_subset (Finset.subset_univ {a, joinPoint a}),
      Finset.sum_pair (joinPoint_ne a).symm]
    · have h₁ := sideKernel_self hdir a
      rw [joinPoint_joinPoint, hw, h₁]
      have h₂ : sideKernel dir a (joinPoint a) - sideKernel dir (joinPoint a) (joinPoint a) -
          sideKernel dir a a + sideKernel dir (joinPoint a) a = -1 := by linarith
      rw [h₂]
      ring
    · intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rw [sideKernel_join hdir hb.1 hb.2, zero_mul]
  simp only [e₅, ← Finset.mul_sum] at e₄
  linarith

end LatticeConjectures
