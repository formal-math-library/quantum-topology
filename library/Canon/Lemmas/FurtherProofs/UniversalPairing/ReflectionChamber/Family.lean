/-
The chamber of a locally finite family of planes closed under its reflections.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Determination
import Canon.Lemmas.Hyperbolic.Reflection.Group
import Canon.Lemmas.Hyperbolic.Reflection.Recognition

/-!
# The chamber of a family of planes

Let a locally finite family of planes of hyperbolic 3-space be closed under the reflections in
them, let planes that cross be orthogonal, and let all planes be oriented towards one point that
is on none of them.  A plane is *simple* if no other plane separates it from the point.  Simple
planes are orthogonal or apart and positively placed, so their reflections form a right-angled
family; every reflection of the family is conjugate to a simple one by an element of the group
that the simple ones generate.

## Main definitions and results

* `UniversalPairing.ReflectionFamily`, `UniversalPairing.ReflectionFamily.IsSimple`.
* `UniversalPairing.ReflectionFamily.simpleWalls`: the simple planes as a right-angled family.
* `UniversalPairing.ReflectionFamily.exists_conj_simple`: every reflection is conjugate to a simple
  one.
-/

open Hyperbolic Set

noncomputable section

namespace UniversalPairing

/-- Of two planes positively nested, with the functions ordered at one point, the functions are
ordered everywhere. -/
theorem value_lt_value {u v : Wall} (h : 1 ≤ u.inner v) {o : UpperHalfSpace}
    (ho : u.value o < v.value o) (p : UpperHalfSpace) : u.value p < v.value p := by
  have hn : u.neg.inner v ≤ -1 := by
    have : u.neg.inner v = -u.inner v := by
      simp only [Wall.inner, Wall.neg, map_neg, neg_mul, Complex.neg_re]
      ring
    linarith
  have := Wall.value_add_pos (o := o) p hn (by rw [Wall.value_neg]; linarith)
  rw [Wall.value_neg] at this
  linarith

/-- Planes positively nested whose functions agree at one point are equal. -/
theorem eq_of_value_eq {u v : Wall} (h : 1 ≤ u.inner v) {o : UpperHalfSpace}
    (ho : u.value o = v.value o) : u = v := by
  refine Wall.ext_of_value fun p => ?_
  rcases lt_trichotomy (u.value p) (v.value p) with hp | hp | hp
  · exact absurd ho (value_lt_value h hp o).ne
  · exact hp
  · exact absurd ho (value_lt_value (by rwa [Wall.inner_comm]) hp o).ne'

/-- If the function of one plane is everywhere below that of another, and positive somewhere, the
planes have positive product. -/
theorem inner_pos_of_value_lt {u v : Wall} {o : UpperHalfSpace} (ho : 0 < u.value o)
    (h : ∀ p, u.value p < v.value p) : 0 < v.inner u := by
  by_contra! hn
  have h1 := h (v.refl o)
  rw [Wall.value_refl_self, Wall.value_refl] at h1
  have h2 := h o
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (ho.trans h2).le]

/-- A locally finite family of planes closed under its reflections, crossing only at right angles
and oriented towards a point on none of them. -/
structure ReflectionFamily (ι : Type*) where
  /-- The planes. -/
  wall : ι → Wall
  /-- The point. -/
  base : UpperHalfSpace
  /-- The point is on every positive side. -/
  value_base_pos : ∀ i, 0 < (wall i).value base
  /-- Different planes have different reflections. -/
  refl_injective : Function.Injective fun i => (wall i).refl
  /-- Planes are orthogonal or do not cross. -/
  inner_eq_zero_or : ∀ i j, i ≠ j → (wall i).inner (wall j) = 0 ∨ 1 ≤ |(wall i).inner (wall j)|
  /-- Only finitely many planes come near the point. -/
  finite_near : ∀ R, {i | (wall i).value base ≤ R}.Finite
  /-- The family is closed under its reflections. -/
  exists_conj : ∀ i j, ∃ k, (wall k).refl = (wall i).refl * (wall j).refl * (wall i).refl

namespace ReflectionFamily

variable {ι : Type*} (P : ReflectionFamily ι)

/-- A plane is simple if no plane of the family separates it from the point. -/
def IsSimple (i : ι) : Prop := ∀ j, ∃ p, (P.wall i).value p ≤ (P.wall j).value p

/-- Planes with ordered functions are positively nested. -/
theorem one_le_inner {i j : ι} (h : ∀ p, (P.wall j).value p < (P.wall i).value p) :
    1 ≤ (P.wall i).inner (P.wall j) := by
  have hpos := inner_pos_of_value_lt (P.value_base_pos j) h
  have hne : i ≠ j := by
    rintro rfl
    exact (h P.base).false
  rcases P.inner_eq_zero_or i j hne with h0 | h1
  · exact absurd h0 hpos.ne'
  · rwa [abs_of_pos hpos] at h1

/-- Different simple planes are orthogonal or apart and positively placed. -/
theorem inner_eq_zero_or_le {i j : ι} (hi : P.IsSimple i) (hj : P.IsSimple j) (hne : i ≠ j) :
    (P.wall i).inner (P.wall j) = 0 ∨ (P.wall i).inner (P.wall j) ≤ -1 := by
  refine (P.inner_eq_zero_or i j hne).imp_right fun h => ?_
  rcases le_abs'.1 h with h | h
  · exact h
  exfalso
  rcases lt_trichotomy ((P.wall i).value P.base) ((P.wall j).value P.base) with ho | ho | ho
  · obtain ⟨p, hp⟩ := hj i
    exact absurd (value_lt_value h ho p) hp.not_gt
  · exact hne (P.refl_injective (congrArg Wall.refl (eq_of_value_eq h ho)))
  · obtain ⟨p, hp⟩ := hi j
    exact absurd (value_lt_value (by rwa [Wall.inner_comm]) ho p) hp.not_gt

/-- The function of a plane that is not simple lies above that of a simple plane. -/
theorem exists_simple_lt {i : ι} (hi : ¬ P.IsSimple i) :
    ∃ j, P.IsSimple j ∧ ∀ p, (P.wall j).value p < (P.wall i).value p := by
  set T := {j | ∀ p, (P.wall j).value p < (P.wall i).value p}
  have hT : T.Finite := (P.finite_near ((P.wall i).value P.base)).subset fun j hj => (hj P.base).le
  have hne : T.Nonempty := by
    simp only [IsSimple, not_forall, not_exists, not_le] at hi
    exact hi
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image (fun j => (P.wall j).value P.base) hT hne
  refine ⟨j, ?_, hj⟩
  by_contra hs
  obtain ⟨k, hk⟩ : ∃ k, ∀ p, (P.wall k).value p < (P.wall j).value p := by
    simpa only [IsSimple, not_forall, not_exists, not_le] using hs
  exact (hmin k fun p => (hk p).trans (hj p)).not_gt (hk P.base)

/-- A point on the positive side of the simple planes is on the positive side of all. -/
theorem value_pos_of_simple {p : UpperHalfSpace}
    (h : ∀ i, P.IsSimple i → 0 < (P.wall i).value p) (i : ι) : 0 < (P.wall i).value p := by
  by_cases hi : P.IsSimple i
  · exact h i hi
  · obtain ⟨j, hj, hlt⟩ := P.exists_simple_lt hi
    exact (h j hj).trans (hlt p)

/-- The simple planes form a right-angled family. -/
def simpleWalls : RightAngledWalls {i // P.IsSimple i} where
  wall i := P.wall i
  inner_eq_zero_or_le i j hij :=
    P.inner_eq_zero_or_le i.2 j.2 fun h => hij (Subtype.ext h)
  base := P.base
  value_base_pos i := P.value_base_pos i

/-- The reflection of a simple plane lies in the group that they generate. -/
theorem refl_mem_group {i : ι} (hi : P.IsSimple i) : (P.wall i).refl ∈ P.simpleWalls.group :=
  Subgroup.subset_closure ⟨⟨i, hi⟩, rfl⟩

/-- Reflecting a plane in a plane that separates it from the point brings it nearer. -/
theorem exists_conj_lt {i j : ι} (h : ∀ p, (P.wall j).value p < (P.wall i).value p) :
    ∃ k, (P.wall k).refl = (P.wall j).refl * (P.wall i).refl * (P.wall j).refl ∧
      (P.wall k).value P.base < (P.wall i).value P.base := by
  obtain ⟨k, hk⟩ := P.exists_conj j i
  refine ⟨k, hk, ?_⟩
  have h1 := P.one_le_inner h
  have hj := P.value_base_pos j
  have hb := (P.wall j).value_refl (P.wall i) P.base
  rw [Wall.inner_comm] at hb
  have hlow := h ((P.wall j).refl P.base)
  rw [Wall.value_refl_self] at hlow
  have hup := h P.base
  have hinv : ((P.wall j).refl)⁻¹ = (P.wall j).refl :=
    inv_eq_of_mul_eq_one_right (P.wall j).refl_mul_refl
  have hrefl : ((P.wall j).reflect (P.wall i)).refl = (P.wall k).refl := by
    have h : ∀ p, ((P.wall j).reflect (P.wall i)).value ((P.wall j).refl p) =
        (P.wall i).value p := fun p => by rw [Wall.value_reflect, Wall.refl_refl]
    rw [hk, ← Wall.conj_refl h, hinv]
  have hpos := P.value_base_pos k
  rcases Wall.eq_or_eq_neg_of_refl_eq hrefl with e | e
  · rw [e, Wall.value_reflect, hb] at hpos ⊢
    nlinarith
  · rw [e, Wall.value_neg, Wall.value_reflect, hb]
    linarith

/-- **Every reflection is conjugate to a simple one** by an element of the group that the simple
ones generate. -/
theorem exists_conj_simple (i : ι) : ∃ g ∈ P.simpleWalls.group, ∃ j, P.IsSimple j ∧
    g * (P.wall i).refl * g⁻¹ = (P.wall j).refl := by
  set T := {k | ∃ g ∈ P.simpleWalls.group, g * (P.wall i).refl * g⁻¹ = (P.wall k).refl}
  obtain ⟨k, ⟨⟨g, hg, hk⟩, hki⟩, hmin⟩ :=
    (T ∩ {k | (P.wall k).value P.base ≤ (P.wall i).value P.base}).exists_min_image
      (fun k => (P.wall k).value P.base) ((P.finite_near _).subset inter_subset_right)
      ⟨i, ⟨1, one_mem _, by simp⟩, le_refl ((P.wall i).value P.base)⟩
  refine ⟨g, hg, k, ?_, hk⟩
  by_contra hs
  obtain ⟨j, hj, hlt⟩ := P.exists_simple_lt hs
  obtain ⟨l, hl, hlk⟩ := P.exists_conj_lt hlt
  refine (hmin l ⟨⟨(P.wall j).refl * g, mul_mem (P.refl_mem_group hj) hg, ?_⟩,
    hlk.le.trans hki⟩).not_gt hlk
  have hinv : ((P.wall j).refl)⁻¹ = (P.wall j).refl :=
    inv_eq_of_mul_eq_one_right (P.wall j).refl_mul_refl
  rw [hl, ← hk, mul_inv_rev, hinv]
  simp only [mul_assoc]

/-- Every reflection of the family lies in the group of the simple planes. -/
theorem refl_mem (i : ι) : (P.wall i).refl ∈ P.simpleWalls.group := by
  obtain ⟨g, hg, j, hj, h⟩ := P.exists_conj_simple i
  have : (P.wall i).refl = g⁻¹ * (P.wall j).refl * g := by rw [← h]; group
  rw [this]
  exact mul_mem (mul_mem (inv_mem hg) (P.refl_mem_group hj)) hg

end ReflectionFamily

end UniversalPairing

end
