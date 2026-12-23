import Canon.Lemmas.Hyperbolic.Reflection.CuspedRadial
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Links3.Proofs.Hyperbolic.LocallyFinitePlanes
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Family
import Canon.Published3.Hyperbolic.MirrorFamily

/-!
# Families of planes closed under their reflections

A `UniversalPairing.ReflectionFamily` is a locally finite family of planes of hyperbolic 3-space,
oriented towards a point, which is closed under its reflections and has only right angles.  It is an
injective enumeration of the mirrors of a right-angled reflection group, in the official sense of
`Published3.Hyperbolic.OrientedPlane.IsMirrorFamily`.

## Main definition

* `reflectionFamilyEquiv`: the two kinds of families correspond to each other.
-/

open Set Metric
open _root_.Hyperbolic (UpperHalfSpace Wall)
open Published3.Hyperbolic Published3.Links.OrientedPlane

namespace Published3.Links.ReflectionFamily

variable {ι : Type*}

/-- Two planes of a family with a common point have product less than one in absolute value, if
their reflections are different. -/
private theorem abs_inner_lt {u v : Wall} (h : u.refl ≠ v.refl) {p : UpperHalfSpace}
    (hu : u.value p = 0) (hv : v.value p = 0) : |u.inner v| < 1 := by
  by_contra! hn
  rcases le_abs'.1 hn with hn | hn
  · refine h ?_
    have h1 : 1 ≤ u.neg.inner v := by
      have : u.neg.inner v = -u.inner v := by
        simp only [Wall.inner, Wall.neg, map_neg, neg_mul, Complex.neg_re]
        ring
      linarith
    rw [← Wall.refl_neg, UniversalPairing.eq_of_value_eq h1
      (show u.neg.value p = v.value p by rw [Wall.value_neg, hu, hv, neg_zero])]
  · exact h (congrArg Wall.refl (UniversalPairing.eq_of_value_eq hn (hu.trans hv.symm)))

/-- The planes of a family are the mirrors of a right-angled reflection group. -/
theorem isMirrorFamily (P : UniversalPairing.ReflectionFamily ι) :
    OrientedPlane.IsMirrorFamily (range fun i => planeEquiv (P.wall i)) P.base where
  side_pos := by
    rintro _ ⟨i, rfl⟩
    have := P.value_base_pos i
    rw [value_eq] at this
    linarith
  finite p r := by
    refine ((P.finite_near (1 + 2 * Real.cosh (2 * (r + dist p P.base)))).image
      fun i => planeEquiv (P.wall i)).subset ?_
    rintro _ ⟨⟨i, rfl⟩, q, hq, hq0⟩
    refine ⟨i, (le_abs_self _).trans (((P.wall i).abs_value_le (p := q) ?_).trans ?_), rfl⟩
    · rw [value_eq, hq0, mul_zero, zero_mul]
    · have h1 := (dist_triangle q p P.base).trans (add_le_add_left (mem_closedBall.1 hq) _)
      have h2 : Real.cosh (2 * dist q P.base) ≤ Real.cosh (2 * (r + dist p P.base)) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left h1 two_pos.le).trans (le_abs_self _)
      linarith
  reflect_mem := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := P.exists_conj i j
    rw [← Wall.refl_reflect_eq] at hk
    rcases Wall.eq_or_eq_neg_of_refl_eq hk with h | h
    · exact Or.inl ⟨k, by rw [← reflect_eq, h]⟩
    · refine Or.inr ⟨k, ?_⟩
      rw [← reflect_eq, h]
      exact OrientedPlane.ext (neg_neg _).symm (neg_neg _).symm (neg_neg _).symm
  orthogonal_or_disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hne : i ≠ j := fun h => hij (by rw [h])
    refine (P.inner_eq_zero_or i j hne).imp id fun h p hp hp' => h.not_gt ?_
    refine abs_inner_lt (fun h => hne (P.refl_injective h)) (p := p) ?_ ?_
    · rw [value_eq, hp, mul_zero]
    · rw [value_eq, hp', mul_zero]

/-- **Families of planes closed under their reflections.**  They are the injective enumerations of
the mirrors of a right-angled reflection group, together with the point towards which the mirrors
are oriented. -/
def reflectionFamilyEquiv : UniversalPairing.ReflectionFamily ι ≃
    {x : (ι → OrientedPlane) × UpperHalfSpace //
      Function.Injective x.1 ∧ OrientedPlane.IsMirrorFamily (range x.1) x.2} where
  toFun P := ⟨(fun i => planeEquiv (P.wall i), P.base),
    fun _ _ h => P.refl_injective (congrArg Wall.refl (planeEquiv.injective h)), isMirrorFamily P⟩
  invFun x := by
    have hpos : ∀ i, 0 < (planeEquiv.symm (x.1.1 i)).value x.1.2 := fun i => by
      rw [value_eq, Equiv.apply_symm_apply]
      exact mul_pos two_pos (x.2.2.side_pos _ ⟨i, rfl⟩)
    have hinj : Function.Injective fun i => (planeEquiv.symm (x.1.1 i)).refl := fun i j h => by
      rcases Wall.eq_or_eq_neg_of_refl_eq h with h | h
      · exact (x.2.1 (planeEquiv.symm.injective h)).symm
      · have := hpos j
        rw [h, Wall.value_neg] at this
        linarith [hpos i]
    exact {
      wall i := planeEquiv.symm (x.1.1 i)
      base := x.1.2
      value_base_pos := hpos
      refl_injective := hinj
      inner_eq_zero_or i j hij := by
        refine (x.2.2.orthogonal_or_disjoint _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ (x.2.1.ne hij)).imp id
          fun h => ?_
        by_contra! hn
        obtain ⟨q, hq, hq'⟩ := Wall.exists_value_eq_zero_pair hn
        rw [value_eq, Equiv.apply_symm_apply, mul_eq_zero_iff_left two_ne_zero] at hq hq'
        exact h q hq hq'
      finite_near R := by
        refine ((x.2.2.finite x.1.2 R).preimage x.2.1.injOn).subset fun i hi => ?_
        obtain ⟨q, hq, hqb⟩ := LocallyFinitePlanes.exists_value_eq_zero
          (planeEquiv.symm (x.1.1 i)) x.1.2
        rw [abs_of_pos (hpos i)] at hqb
        rw [value_eq, Equiv.apply_symm_apply, mul_eq_zero_iff_left two_ne_zero] at hq
        exact ⟨⟨i, rfl⟩, q, hqb.trans hi, hq⟩
      exists_conj i j := by
        simp only [← Wall.refl_reflect_eq]
        rcases x.2.2.reflect_mem _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
        · have h : planeEquiv.symm (x.1.1 k) =
              (planeEquiv.symm (x.1.1 i)).reflect (planeEquiv.symm (x.1.1 j)) :=
            congrArg planeEquiv.symm hk
          exact ⟨k, by rw [h]⟩
        · have h : planeEquiv.symm (x.1.1 k) =
              ((planeEquiv.symm (x.1.1 i)).reflect (planeEquiv.symm (x.1.1 j))).neg :=
            congrArg planeEquiv.symm hk
          exact ⟨k, by rw [h, Wall.refl_neg]⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

end Published3.Links.ReflectionFamily
