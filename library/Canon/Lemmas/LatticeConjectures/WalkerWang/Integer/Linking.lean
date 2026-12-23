import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Chord
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Kernel

/-!
# The crossings of two fluxes in the two sheets

The crossing of two points at one vertex, seen from above with the bottom sheet under, splits
into the part that disjoint chords cancel and the kernel of the points at one dart. Summed
against two fluxes both parts are multiples of the product of the fluxes, and they cancel: the
crossings of two fluxes in the top sheet differ, when the two are exchanged, by the ribbon form
of their chains.

## Main results

* `LatticeConjectures.overlapKernel_eq_add`: the splitting of the kernel.
* `LatticeConjectures.PlaquetteCurves.fluxPotential_chainOf`: the intersection of two chains is
  the antisymmetric part of the crossings in the top sheet.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  (Γ : CombinatorialMapB D V E F) (r : V → D) (dir : E → D) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- One if the flow at the dart of the point `a` counts in the potential at the point `x`. -/
def passedKernel (a x : Γ.SidePoint mid corner) : ℤ :=
  if Γ.vert a.1 = Γ.vert x.1 then
    (if cutPosition Γ r a.1 < cutPosition Γ r x.1 + pointShift Γ dir x then 1 else 0)
  else 0

/-- The crossing of two points: the first counts where it is in the bottom sheet and passes the
dart of the second, the second where it is in the top sheet and passes the dart of the first. -/
def overlapKernel (a b : Γ.SidePoint mid corner) : ℤ :=
  (if a.2.2.1 = false then passedKernel Γ r dir b a else 0) +
    if b.2.2.1 = true then passedKernel Γ r dir a b else 0

variable {Γ r}

/-- Away from one vertex there is no crossing. -/
theorem overlapKernel_eq_zero {a b : Γ.SidePoint mid corner} (h : Γ.vert b.1 ≠ Γ.vert a.1) :
    overlapKernel Γ r dir a b = 0 := by
  simp [overlapKernel, passedKernel, h, h.symm]

/-- The crossing of two points at one vertex is the kernel that chords cancel and the kernel of
the points at one dart. -/
theorem overlapKernel_eq_add (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {a b : Γ.SidePoint mid corner} (hv : Γ.vert b.1 = Γ.vert a.1) :
    overlapKernel Γ r dir a b = chordKernel Γ r a b + sideKernel dir a b := by
  have hcut : cutPosition Γ r a.1 = cutPosition Γ r b.1 ↔ a.1 = b.1 :=
    ⟨fun h => cutPosition_injective hΓ hr hv h, fun h => by rw [h]⟩
  have ha := pointShift_le_one Γ dir a
  have hb := pointShift_le_one Γ dir b
  simp only [overlapKernel, passedKernel, hv, ↓reduceIte, chordKernel, sideKernel, before,
    hexagonKey, sideBefore, Prod.Lex.toLex_lt_toLex]
  by_cases hd : a.1 = b.1
  · have hc := hcut.2 hd
    rw [if_pos hd, hc]
    rcases Bool.eq_false_or_eq_true a.2.2.1 with ta | ta <;>
      rcases Bool.eq_false_or_eq_true b.2.2.1 with tb | tb <;>
      simp [ta, tb] <;> split_ifs <;> omega
  · have hne : cutPosition Γ r a.1 ≠ cutPosition Γ r b.1 := fun h => hd (hcut.1 h)
    rcases Bool.eq_false_or_eq_true a.2.2.1 with ta | ta <;>
      rcases Bool.eq_false_or_eq_true b.2.2.1 with tb | tb <;>
      simp [ta, tb, hd, hne, hne.symm] <;> split_ifs <;> omega

/-- A flux paired with the potentials of the chain of another is the sum of the passed pairs of
points. -/
theorem pointPotential_chainOf (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {w : Γ.SidePoint mid corner → ℤ} (hw : ∀ x, w (joinPoint x) = -w x)
    (x : Γ.SidePoint mid corner) :
    pointPotential Γ r dir (chainOf Γ w) x = ∑ a, passedKernel Γ r dir a x * w a := by
  rw [pointPotential_eq_sum Γ r dir hΓ hr]
  have hcor : ∑ a : Γ.SidePoint mid corner,
      (if a.2.1 = true then passedKernel Γ r dir a x * w a else 0) = 0 := by
    refine Finset.sum_involution (fun a _ => joinPoint a) (fun a _ => ?_) (fun a _ h e => h ?_)
      (fun a _ => Finset.mem_univ _) (fun a _ => joinPoint_joinPoint a)
    · rw [joinPoint_side, hw]
      cases hc : a.2.1
      · simp
      · simp [passedKernel, joinPoint_dart_of_corner hc]
    · have h0 : w a = 0 := by
        have := hw a
        rw [e] at this
        omega
      simp [h0]
  refine Eq.trans ?_ (show ∑ a : Γ.SidePoint mid corner, passedKernel Γ r dir a x * w a -
      ∑ a : Γ.SidePoint mid corner,
        (if a.2.1 = true then passedKernel Γ r dir a x * w a else 0) =
      ∑ a, passedKernel Γ r dir a x * w a by rw [hcor, sub_zero])
  rw [← Finset.sum_sub_distrib]
  have key : ∀ d : D, (if Γ.vert d = Γ.vert x.1 then
      (if cutPosition Γ r d < cutPosition Γ r x.1 + pointShift Γ dir x then chainOf Γ w d else 0)
      else 0) = ∑ a : Γ.SidePoint mid corner, (if a.2.1 = false ∧ a.1 = d then
        passedKernel Γ r dir a x * w a else 0) := by
    intro d
    have h : ∀ a : Γ.SidePoint mid corner, (if a.2.1 = false ∧ a.1 = d then
        passedKernel Γ r dir a x * w a else 0) =
        (if Γ.vert d = Γ.vert x.1 then
          (if cutPosition Γ r d < cutPosition Γ r x.1 + pointShift Γ dir x then 1 else 0) else 0) *
          (if a.2.1 = false ∧ a.1 = d then w a else 0) := fun a => by
      by_cases hc : a.2.1 = false ∧ a.1 = d
      · rw [if_pos hc, if_pos hc, passedKernel, hc.2]
      · rw [if_neg hc, if_neg hc, mul_zero]
    simp only [h, ← Finset.mul_sum, chainOf]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun d _ => key d, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hc : a.2.1 <;> simp

namespace PlaquetteCurves

variable {P : Type*} (L : PlaquetteCurves Γ P)

/-- The intersection of the chains of two fluxes is the antisymmetric part of their crossings in
the top sheet. -/
theorem fluxPotential_chainOf (hr : ∀ v, Γ.vert (r v) = v) (hdir : ∀ e, Γ.edge (dir e) = e)
    {u w : Γ.SidePoint L.mid L.corner → ℤ} (hu : ∀ x, u (joinPoint x) = -u x)
    (huc : ∀ x, u (L.chord x) = -u x) (hw : ∀ x, w (joinPoint x) = -w x)
    (hwc : ∀ x, w (L.chord x) = -w x) :
    fluxPotential Γ r dir u (chainOf Γ w) =
      topFluxPotential Γ r dir u (chainOf Γ w) - topFluxPotential Γ r dir w (chainOf Γ u) := by
  have hK := two_mul_sum_sideKernel hdir u w hu hw
  have hR := two_mul_sum_chordKernel L hr u w huc hwc
  have h₀ : ∑ a, ∑ b, overlapKernel Γ r dir a b * (u a * w b) = 0 := by
    have h : ∀ a b : Γ.SidePoint L.mid L.corner, overlapKernel Γ r dir a b * (u a * w b) =
        sideKernel dir a b * (u a * w b) +
          (if Γ.vert b.1 = Γ.vert a.1 then chordKernel Γ r a b * (u a * w b) else 0) := by
      intro a b
      by_cases hv : Γ.vert b.1 = Γ.vert a.1
      · rw [if_pos hv, overlapKernel_eq_add dir L.trivalent hr hv]
        ring
      · rw [if_neg hv, overlapKernel_eq_zero dir hv, sideKernel,
          if_neg fun e => hv (by rw [e])]
        simp
    simp only [h, Finset.sum_add_distrib]
    omega
  simp only [overlapKernel, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib] at h₀
  rw [Finset.sum_comm (f := fun a b : Γ.SidePoint L.mid L.corner =>
    if b.2.2.1 = true then passedKernel Γ r dir a b * (u a * w b) else 0)] at h₀
  simp only [fluxPotential, topFluxPotential, smul_eq_mul,
    pointPotential_chainOf dir L.trivalent hr hw, pointPotential_chainOf dir L.trivalent hr hu,
    Finset.mul_sum, Finset.ite_sum_zero]
  rw [← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h₀, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases a.2.2.1 <;> simp <;> ring

end PlaquetteCurves

end LatticeConjectures
