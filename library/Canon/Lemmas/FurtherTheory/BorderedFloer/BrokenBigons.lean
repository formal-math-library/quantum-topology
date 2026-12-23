/-
Pairs of consecutive bigons between two crossings of pulled tight curves are even in number.
-/
import Canon.Lemmas.FurtherTheory.CurveFloer.Position

/-!
# Broken bigons

Two pulled tight closed curves of the punctured torus cross transversely.  Finitely many bigons
start at one crossing, and the ways to go from one crossing to another one along two consecutive
bigons are even in number: the crossings of two lifts form a finite or a periodic meander, the
bigons are its lunes, and the lunes of a finite stretch of a meander square to zero.

## Main results

* `FurtherTheory.CurveFloer.finite_isBigon`: finitely many bigons start at a crossing.
* `FurtherTheory.CurveFloer.even_ncard_isBigon_isBigon`: broken bigons come in pairs.
-/

open Set Matrix
open BorderedFloer BorderedFloer.CurveFloer BorderedFloer.CurvePosition

noncomputable section

namespace FurtherTheory.CurveFloer

open Classical in
/-- If the matrix of a relation squares to zero modulo two, the paths of length two between any two
points are even in number. -/
theorem even_ncard_of_mul_self_eq_zero {ι : Type*} [Fintype ι] {r : ι → ι → Prop}
    (h : (Matrix.of fun x y => if r x y then (1 : ZMod 2) else 0) *
      (Matrix.of fun x y => if r x y then (1 : ZMod 2) else 0) = 0) (x z : ι) :
    Even {y | r x y ∧ r y z}.ncard := by
  have hxz := congrFun (congrFun h x) z
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ← ite_and,
    Matrix.zero_apply, Finset.sum_boole] at hxz
  rw [Set.ncard_eq_toFinset_card', ← ZMod.natCast_eq_zero_iff_even, ← hxz]
  congr 2
  ext y
  simp [and_comm]

section Walk

variable {w : ℤ → ℝ} {p : ℕ}

/-- Finitely many lunes of a periodic walk start at one time. -/
theorem finite_luneBetween (hw : IsPeriodicWalk w p) (t : ℤ) :
    {t' | LuneBetween w t t'}.Finite := by
  obtain ⟨c, e, hc, he, -, -⟩ := hw.exists_cuts
  obtain ⟨q, hq⟩ := exists_int_gt (w t - c)
  obtain ⟨q', hq'⟩ := exists_int_lt (w t - e)
  refine (hw.finite_preimage_Icc (min (w t) (e + q')) (max (w t) (c + q))).subset fun t' h => ?_
  have he' : IsUpperCut (mirror w) (-(e + q')) := by
    have := he.add_intCast hw.mirror (-q')
    rwa [show -(e + (q' : ℝ)) = -e + ((-q' : ℤ) : ℝ) by push_cast; ring]
  rcases le_total (w t) (w t') with hle | hle
  · refine ⟨(min_le_left _ _).trans hle, ?_⟩
    rcases hle.eq_or_lt with h0 | hlt
    · exact h0 ▸ le_max_left _ _
    · refine le_trans (not_lt.1 fun h' => ?_) (le_max_right _ _)
      exact h.notMem_of_upperCut (hc.add_intCast hw q) hlt ⟨by linarith, h'⟩
  · refine ⟨?_, hle.trans (le_max_left _ _)⟩
    rcases hle.eq_or_lt with h0 | hlt
    · exact h0 ▸ min_le_left _ _
    · refine le_trans (min_le_right _ _) (not_lt.1 fun h' => ?_)
      exact h.notMem_of_lowerCut he' hlt ⟨h', by linarith⟩

/-- Pairs of consecutive lunes of a periodic walk between two times are even in number. -/
theorem even_ncard_luneBetween (hw : IsPeriodicWalk w p) (t t'' : ℤ) :
    Even {t' | LuneBetween w t t' ∧ LuneBetween w t' t''}.ncard := by
  classical
  obtain ⟨A, m, hfin, hwin⟩ :=
    hw.exists_window (insert t (insert t'' (finite_luneBetween hw t).toFinset))
  have hinj : Function.Injective fun k : Fin (m + 1) => w (A + (k : ℕ)) := fun i j h => by
    have := hw.injective h
    exact Fin.ext (by omega)
  let pt : Fin (m + 1) ≃ range fun k : Fin (m + 1) => w (A + (k : ℕ)) := Equiv.ofInjective _ hinj
  have hval : ∀ x : range fun k : Fin (m + 1) => w (A + (k : ℕ)), (x : ℝ) =
      w (A + (pointIndex pt x : ℕ)) := fun x =>
    (congrArg Subtype.val (pt.apply_symm_apply x)).symm
  have hsq := luneMatrix_mul_self (w := fun k : ℕ => w (A + k)) (s := decide (Even A)) (pt := pt)
    (fun x y => by rw [← hval, ← hval]; rfl) hfin
  -- the times of the stretch are its points
  have hpoint : ∀ s, A ≤ s → s ≤ A + m → ∃ x, A + (pointIndex pt x : ℤ) = s := fun s h₁ h₂ => by
    obtain ⟨x, hx⟩ := exists_pointIndex pt (k := (s - A).toNat) (by omega)
    exact ⟨x, by omega⟩
  obtain ⟨x, hx⟩ := hpoint t (hwin t (by simp)).1 (hwin t (by simp)).2
  obtain ⟨z, hz⟩ := hpoint t'' (hwin t'' (by simp)).1 (hwin t'' (by simp)).2
  have heven := even_ncard_of_mul_self_eq_zero hsq x z
  have hrel : ∀ x y, luneRel (fun k : ℕ => w (A + k)) (decide (Even A)) m (pointIndex pt x)
      (pointIndex pt y) ↔ LuneBetween w (A + pointIndex pt x) (A + pointIndex pt y) := fun x y =>
    luneRel_window w (pointIndex_le pt x) (pointIndex_le pt y)
  simp only [hrel, hx, hz] at heven
  rw [← Set.ncard_image_of_injective _ (f := fun y => A + (pointIndex pt y : ℤ)) fun y y' h =>
    pointIndex_injective pt (by simpa using h)] at heven
  refine (congrArg Even (congrArg Set.ncard (Subset.antisymm ?_ ?_))).mp heven
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · intro s hs
    obtain ⟨y, rfl⟩ := hpoint s (hwin s (by simp [hs.1])).1 (hwin s (by simp [hs.1])).2
    exact ⟨y, hs, rfl⟩

end Walk

section Curves

variable {c c' : DecoratedCurve}

/-- Bigons between the crossings of two lifts: finitely many start at each crossing, and pairs of
consecutive ones between two crossings are even in number. -/
theorem finite_and_even_liftCrossings (hc : c.IsPulledTight) (hc' : c'.IsPulledTight)
    (htr : IsTransverse c.curve c'.curve) (L : LiftedPair c.curve c'.curve)
    (g : FreeGroup (Fin 2)) (x : L.liftCrossings g) :
    {y : L.liftCrossings g | IsBigon c.curve c'.curve (x : ℝ × ℝ).1 (y : ℝ × ℝ).1 (x : ℝ × ℝ).2
        (y : ℝ × ℝ).2}.Finite ∧
      ∀ z : L.liftCrossings g, Even {y : L.liftCrossings g |
        IsBigon c.curve c'.curve (x : ℝ × ℝ).1 (y : ℝ × ℝ).1 (x : ℝ × ℝ).2 (y : ℝ × ℝ).2 ∧
          IsBigon c.curve c'.curve (y : ℝ × ℝ).1 (z : ℝ × ℝ).1 (y : ℝ × ℝ).2
            (z : ℝ × ℝ).2}.ncard := by
  obtain ⟨h₁, h₂⟩ := injective_lifts_of_isPulledTight hc hc' L
  have hW := LiftedPair.ne_one_of_injective L.isEquivariantCurve_lift₁ h₁
  rcases L.fixer_eq_bot_or_eq_zmultiples (LiftedPair.period_ne_one (L := L) hc.1)
    (LiftedPair.period₂_ne_one (L := L) hc'.1) g with hg | ⟨a, ha₁, ha₂, hg⟩
  · have := (L.finite_liftCrossings c.isImmersed.2.1 c'.isImmersed.2.1 c.isImmersed.2.2 htr hW h₁
      hg).fintype
    exact ⟨Set.toFinite _, fun z =>
      even_ncard_of_mul_self_eq_zero (LiftedPair.liftMatrix_mul_self htr h₁ h₂) x z⟩
  · obtain ⟨p, w, e, hw, -, hb⟩ := LiftedPair.exists_periodicWalk c.isImmersed.2.1
      c'.isImmersed.2.1 c.isImmersed.2.2 c'.isImmersed.2.2 htr h₁ h₂ hW ha₁ ha₂
      (hg ▸ AddSubgroup.mem_zmultiples a) ⟨x, x.2⟩
    obtain ⟨t, rfl⟩ := e.surjective x
    refine ⟨((finite_luneBetween hw t).image e).subset fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨t', rfl⟩ := e.surjective y
      exact ⟨t', (hb t t').1 hy, rfl⟩
    · obtain ⟨t'', rfl⟩ := e.surjective z
      have h := even_ncard_luneBetween hw t t''
      rw [← Set.ncard_image_of_injective _ e.injective] at h
      refine (congrArg Even (congrArg Set.ncard (Subset.antisymm ?_ ?_))).mp h
      · rintro _ ⟨t', h', rfl⟩
        exact ⟨(hb t t').2 h'.1, (hb t' t'').2 h'.2⟩
      · intro y hy
        obtain ⟨t', rfl⟩ := e.surjective y
        exact ⟨t', ⟨(hb t t').1 hy.1, (hb t' t'').1 hy.2⟩, rfl⟩

/-- **Finitely many bigons of two pulled tight curves start at one crossing.** -/
theorem finite_isBigon (hc : c.IsPulledTight) (hc' : c'.IsPulledTight)
    (htr : IsTransverse c.curve c'.curve) (x : ℝ × ℝ) :
    {y : ℝ × ℝ | IsBigon c.curve c'.curve x.1 y.1 x.2 y.2}.Finite := by
  obtain ⟨L⟩ := nonempty_liftedPair c.isImmersed.1 c'.isImmersed.1
  by_cases hx : x ∈ crossings c.curve c'.curve
  · refine ((finite_and_even_liftCrossings hc hc' htr L (L.label x) ⟨x, hx, rfl⟩).1.image
      Subtype.val).subset fun y hy => ?_
    exact ⟨⟨y, (mem_crossings_of_isBigon hy).2, (L.label_eq_of_isBigon hy).symm⟩, hy, rfl⟩
  · exact Set.finite_empty.subset fun y hy => hx (mem_crossings_of_isBigon hy).1

/-- **Broken bigons come in pairs**: two crossings of pulled tight curves are joined by an even
number of pairs of consecutive bigons. -/
theorem even_ncard_isBigon_isBigon (hc : c.IsPulledTight) (hc' : c'.IsPulledTight)
    (htr : IsTransverse c.curve c'.curve) (x z : ℝ × ℝ) :
    Even {y : ℝ × ℝ | IsBigon c.curve c'.curve x.1 y.1 x.2 y.2 ∧
      IsBigon c.curve c'.curve y.1 z.1 y.2 z.2}.ncard := by
  obtain ⟨L⟩ := nonempty_liftedPair c.isImmersed.1 c'.isImmersed.1
  rcases Set.eq_empty_or_nonempty {y : ℝ × ℝ | IsBigon c.curve c'.curve x.1 y.1 x.2 y.2 ∧
      IsBigon c.curve c'.curve y.1 z.1 y.2 z.2} with h0 | ⟨y₀, hxy, hyz⟩
  · simp [h0]
  have hz : L.label z = L.label x :=
    (L.label_eq_of_isBigon hyz).symm.trans (L.label_eq_of_isBigon hxy).symm
  have h := (finite_and_even_liftCrossings hc hc' htr L (L.label x)
    ⟨x, (mem_crossings_of_isBigon hxy).1, rfl⟩).2 ⟨z, (mem_crossings_of_isBigon hyz).2, hz⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at h
  refine (congrArg Even (congrArg Set.ncard (Subset.antisymm ?_ fun y hy => ?_))).mp h
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · exact ⟨⟨y, (mem_crossings_of_isBigon hy.1).2, (L.label_eq_of_isBigon hy.1).symm⟩, hy, rfl⟩

end Curves

end FurtherTheory.CurveFloer
