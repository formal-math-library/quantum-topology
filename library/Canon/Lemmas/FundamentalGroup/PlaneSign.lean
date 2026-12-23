/-
The sign cocycle of the punctured plane.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Mathlib.Analysis.Complex.Basic

/-!
# The sign cocycle of the punctured plane

The double covering of the punctured plane by the squaring map gives a cocycle with values `±1`
on the paths of the complex plane which avoid the origin: the parity of the number of times
that a path crosses a ray from the origin.  This file constructs such a cocycle for the lower
half of the imaginary axis, by gluing the trivial cocycle off the closed lower half of the
imaginary axis and the gauge transform of the trivial cocycle by the side of the imaginary axis
off its closed upper half.

* `VanKampen.sideSign`: the side of the imaginary axis.
* `VanKampen.planeSign`: the cocycle.
* `VanKampen.isCocycleOn_planeSign`: it is a cocycle on the paths which avoid the origin.
* `VanKampen.planeSign_eq_one`: it is trivial on the paths which avoid the closed lower half of
  the imaginary axis.
* `VanKampen.planeSign_eq_sideSign`: on a path which avoids the closed upper half of the
  imaginary axis it compares the sides of the two ends.
* `VanKampen.planeSign_map_loop_eq_neg_one`: its value on the image of a loop, under a map to
  the plane, which runs once around the origin, first above and then below the real axis.
-/

open Set Topology unitInterval

noncomputable section

namespace VanKampen

/-- The side of the imaginary axis on which a complex number lies: `1` on the right, where the
real part is positive, and `-1` elsewhere. -/
def sideSign (z : ℂ) : ℤˣ := if 0 < z.re then 1 else -1

/-- The side of a number with positive real part. -/
theorem sideSign_of_pos {z : ℂ} (h : 0 < z.re) : sideSign z = 1 := if_pos h

/-- The side of a number with nonpositive real part. -/
theorem sideSign_of_nonpos {z : ℂ} (h : z.re ≤ 0) : sideSign z = -1 := if_neg (not_lt.2 h)

/-- Two numbers whose real parts have opposite signs lie on opposite sides. -/
theorem sideSign_mul_sideSign_of_neg {z w : ℂ} (h : z.re * w.re < 0) :
    sideSign z * sideSign w = -1 := by
  rcases lt_or_ge 0 z.re with hz | hz
  · have hw : w.re ≤ 0 := by
      by_contra hcon
      exact absurd h (not_lt.2 (mul_nonneg hz.le (not_le.1 hcon).le))
    rw [sideSign_of_pos hz, sideSign_of_nonpos hw, one_mul]
  · have hw : 0 < w.re := by
      by_contra hcon
      exact absurd h (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos hz (not_lt.1 hcon)))
    rw [sideSign_of_nonpos hz, sideSign_of_pos hw, mul_one]

/-- Along a path which does not meet the imaginary axis the side does not change. -/
theorem sideSign_eq_of_forall_re_ne {a b : ℂ} (p : Path a b) (hp : ∀ t, (p t).re ≠ 0) :
    sideSign a = sideSign b := by
  have hc : Continuous fun t : I => (p t).re := Complex.continuous_re.comp p.continuous
  have key : ∀ t : I, (0 < (p 0).re ↔ 0 < (p t).re) := by
    intro t
    constructor
    · intro h0
      by_contra ht
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 ht⟩ ⟨0, h0.le⟩
      exact hp s hs
    · intro ht
      by_contra h0
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, not_lt.1 h0⟩ ⟨t, ht.le⟩
      exact hp s hs
  have h1 := key 1
  rw [p.source, p.target] at h1
  unfold sideSign
  by_cases ha : 0 < a.re
  · rw [if_pos ha, if_pos (h1.1 ha)]
  · rw [if_neg ha, if_neg fun hb => ha (h1.2 hb)]

/-- **The sign cocycle of the punctured plane.**  There is a cocycle with values `±1` on the
paths of the complex plane which avoid the origin that is trivial on the paths which avoid the
closed lower half of the imaginary axis and takes the value `sideSign a * sideSign b` on the
paths from `a` to `b` which avoid the closed upper half of the imaginary axis: the parity of the
number of times that a path crosses the lower half of the imaginary axis. -/
theorem exists_isCocycleOn_punctured_plane : ∃ W : ∀ a b : ℂ, Path a b → ℤˣ,
    IsCocycleOn {z : ℂ | z ≠ 0} W ∧
    (∀ {a b : ℂ} (p : Path a b), (∀ t, ¬((p t).re = 0 ∧ (p t).im ≤ 0)) → W _ _ p = 1) ∧
    ∀ {a b : ℂ} (p : Path a b), (∀ t, ¬((p t).re = 0 ∧ 0 ≤ (p t).im)) →
      W _ _ p = sideSign a * sideSign b := by
  set U : Set ℂ := {z | ¬(z.re = 0 ∧ z.im ≤ 0)} with hUdef
  set V : Set ℂ := {z | ¬(z.re = 0 ∧ 0 ≤ z.im)} with hVdef
  have hU : IsOpen U :=
    ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const)).isOpen_compl
  have hV : IsOpen V :=
    ((isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)).isOpen_compl
  have hcU : IsCocycleOn U fun (_ _ : ℂ) (_ : Path _ _) => (1 : ℤˣ) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ _ _ _ => rfl⟩
  have hcV : IsCocycleOn V fun (a b : ℂ) (_ : Path a b) => sideSign a * sideSign b := by
    refine ⟨fun {a b c} _ _ _ _ => ?_, fun _ _ _ _ _ => rfl⟩
    change sideSign a * sideSign c = sideSign a * sideSign b * (sideSign b * sideSign c)
    rw [mul_assoc, ← mul_assoc (sideSign b), Int.units_mul_self, one_mul]
  obtain ⟨W, hW, hWU, hWV⟩ := exists_isCocycleOn_union_of_eq hU hV hcU hcV
    fun {a b} p hpU hpV => by
      have hre : ∀ t, (p t).re ≠ 0 := fun t h0 =>
        (le_total (p t).im 0).elim (fun h => hpU t ⟨h0, h⟩) fun h => hpV t ⟨h0, h⟩
      change (1 : ℤˣ) = sideSign a * sideSign b
      rw [sideSign_eq_of_forall_re_ne p hre, Int.units_mul_self]
  have hUV : {z : ℂ | z ≠ 0} ⊆ U ∪ V := by
    intro z hz
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have h1 : z.re = 0 ∧ z.im ≤ 0 := not_not.1 hcon.1
    have h2 : z.re = 0 ∧ 0 ≤ z.im := not_not.1 hcon.2
    exact hz (Complex.ext h1.1 (le_antisymm h1.2 h2.2))
  exact ⟨W, hW.mono hUV, fun p hp => hWU p hp, fun p hp => hWV p hp⟩

/-- The sign cocycle of the punctured plane: a cocycle with values `±1` on the paths of the
complex plane which avoid the origin, the parity of the number of times that a path crosses the
lower half of the imaginary axis. -/
def planeSign : ∀ a b : ℂ, Path a b → ℤˣ :=
  exists_isCocycleOn_punctured_plane.choose

/-- The sign cocycle of the punctured plane is a cocycle on the paths which avoid the origin. -/
theorem isCocycleOn_planeSign : IsCocycleOn {z : ℂ | z ≠ 0} planeSign :=
  exists_isCocycleOn_punctured_plane.choose_spec.1

/-- The sign cocycle of the punctured plane is trivial on the paths which avoid the closed lower
half of the imaginary axis. -/
theorem planeSign_eq_one {a b : ℂ} (p : Path a b) (hp : ∀ t, ¬((p t).re = 0 ∧ (p t).im ≤ 0)) :
    planeSign _ _ p = 1 :=
  exists_isCocycleOn_punctured_plane.choose_spec.2.1 p hp

/-- On a path which avoids the closed upper half of the imaginary axis the sign cocycle of the
punctured plane compares the sides of the imaginary axis on which the two ends lie. -/
theorem planeSign_eq_sideSign {a b : ℂ} (p : Path a b)
    (hp : ∀ t, ¬((p t).re = 0 ∧ 0 ≤ (p t).im)) : planeSign _ _ p = sideSign a * sideSign b :=
  exists_isCocycleOn_punctured_plane.choose_spec.2.2 p hp

/-- **A loop around the origin.**  Let `f` be a continuous map of a space to the complex plane,
`γ` a loop of the space along which `f` does not vanish and `s` a time such that the imaginary
part of `f` is nonnegative along the loop up to the time `s` and nonpositive from then on, and
that the real parts of `f` at the beginning and at the time `s` have opposite signs.  Then the
sign cocycle of the punctured plane takes the value `-1` on the image of the loop. -/
theorem planeSign_map_loop_eq_neg_one {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) {x : X} (γ : Path x x) (s : I) (hne : ∀ t, f (γ t) ≠ 0)
    (hup : ∀ t : I, t ≤ s → 0 ≤ (f (γ t)).im) (hdown : ∀ t : I, s ≤ t → (f (γ t)).im ≤ 0)
    (hre : (f x).re * (f (γ s)).re < 0) : planeSign _ _ (γ.map hf) = -1 := by
  have hc := isCocycleOn_planeSign.comap hf
  have h0 : (0 : I) ≤ s := unitInterval.nonneg'
  have h1 : s ≤ (1 : I) := unitInterval.le_one'
  have hmul := hc.subpath_mul γ h0 h1 fun t _ => hne t
  have hfull : planeSign _ _ ((γ.subpath 0 1).map hf) = planeSign _ _ (γ.map hf) :=
    congr_of_forall_eq planeSign _ _ fun t => by
      change f (γ (Icc.convexComb 0 1 t)) = f (γ t)
      rw [Icc.convexComb_zero_one]
  have hmem : ∀ {u v : I} (huv : u ≤ v) (r : I), ∃ t ∈ Icc u v, γ.subpath u v r = γ t := by
    intro u v huv r
    have hr : γ.subpath u v r ∈ range (γ.subpath u v) := ⟨r, rfl⟩
    rw [Path.range_subpath_of_le γ _ _ huv] at hr
    obtain ⟨t, ht, htr⟩ := hr
    exact ⟨t, ht, htr.symm⟩
  have e1 : planeSign _ _ ((γ.subpath 0 s).map hf) = 1 := by
    refine planeSign_eq_one _ fun r hr => ?_
    obtain ⟨t, ht, htr⟩ := hmem h0 r
    change (f (γ.subpath 0 s r)).re = 0 ∧ (f (γ.subpath 0 s r)).im ≤ 0 at hr
    rw [htr] at hr
    exact hne t (Complex.ext hr.1 (le_antisymm hr.2 (hup t ht.2)))
  have e2 : planeSign _ _ ((γ.subpath s 1).map hf) = sideSign (f (γ s)) * sideSign (f (γ 1)) := by
    refine planeSign_eq_sideSign _ fun r hr => ?_
    obtain ⟨t, ht, htr⟩ := hmem h1 r
    change (f (γ.subpath s 1 r)).re = 0 ∧ 0 ≤ (f (γ.subpath s 1 r)).im at hr
    rw [htr] at hr
    exact hne t (Complex.ext hr.1 (le_antisymm (hdown t ht.1) hr.2))
  change planeSign _ _ ((γ.subpath 0 1).map hf) = planeSign _ _ ((γ.subpath 0 s).map hf) *
    planeSign _ _ ((γ.subpath s 1).map hf) at hmul
  rw [← hfull, hmul, e1, e2, γ.target, one_mul, mul_comm]
  exact sideSign_mul_sideSign_of_neg hre

end VanKampen
