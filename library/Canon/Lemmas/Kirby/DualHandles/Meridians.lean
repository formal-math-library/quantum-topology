/-
Meridians of the dotted circle at the two ends of a chain of ring maps.
-/
import Canon.Lemmas.Kirby.DualHandles.BoostFamily
import Canon.Lemmas.Kirby.DualHandles.Chain
import Canon.Lemmas.Kirby.DualHandles.SlideMap
import Canon.Lemmas.Kirby.HopfSlide

/-!
# The ends of a chain

A component of a dotted link is a meridian when on the sphere it is the circle over a point `y`
of the pole chart just outside the unit disc, in one of the two directions.  A translation of the
chart carries it to the circle over `0`, and a component is left alone where `3/5 ≤ r`.  So when
related links have meridians at both ends, the chain, translated at both ends and squeezed, is a
spreading self-map of the ring, and the tubes that it and its inverse carry to the lower half
have as cores the components that go to the meridians.  A second meridian beside the first gives
the parallel of the tube.

## Main definitions

* `Kirby.DualHandles.IsMeridian`.

## Main results

* `Kirby.DualHandles.exists_spread_tubes`: the spreading map and the two tubes.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ}

/-- The component `m`, run backwards for `s`, is the circle of shift `θ` over `y` in the chart,
just outside the unit disc. -/
structure IsMeridian (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (m : Fin n)
    (s : Bool) (θ : ℝ) (y : ℂ) : Prop where
  /-- The point is outside the disc. -/
  one_lt : 1 < ‖y‖
  /-- The point is close to the disc. -/
  lt : ‖y‖ < 13 / 10
  /-- The component in the coordinates of the ring. -/
  eq : ∀ t, ringSphere (L m.succ (Knot.Link.flip s t)) =
    ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 y)

/-- A translation of the chart near the disc that leaves `3/5 ≤ r` alone on the sphere. -/
theorem exists_translation (y y₂ : ℂ) (hy : ‖y‖ < 13 / 10) (hy₂ : ‖y₂‖ < 13 / 10)
    (hd : ‖y₂ - y‖ < 13 / 10) :
    ∃ Ψ : RingMap, (∀ u : ℂ, ‖u‖ = 1 → ∀ z : ℂ, z = y ∨ z = y₂ →
        Ψ (ringPoint (u, polePoint 1 z)) = ringPoint (u, polePoint 1 (z - y))) ∧
      ∀ x ∈ solidRing, ‖x‖ = 1 → 3 / 5 ≤ ‖zPart x‖ → Ψ x = x := by
  set a := max (max ‖y‖ ‖y₂‖) (max ‖y₂ - y‖ 1)
  have ha : a < 13 / 10 := max_lt (max_lt hy hy₂) (max_lt hd (by norm_num))
  have ha0 : 0 < a := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Ψ, -, hfix, hmove⟩ := RingMap.exists_slide (v := fun _ => -y) contDiff_const
    (fun _ => le_rfl) ha0 ha
  refine ⟨Ψ, fun u hu z hz => ?_, fun x hx hn hr => hfix x hx (Or.inl ?_)⟩
  · rw [hmove u 1 z hu (by norm_num) le_rfl ?_ ?_, sub_eq_add_neg]
    · rcases hz with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [← sub_eq_add_neg]
      rcases hz with rfl | rfl
      · simp [ha0.le]
      · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact le_norm_ringCoord_of_le hn hr

/-- A point of the ring at height `-1` is on the circle over `0`. -/
theorem exists_eq_ringPoint_of_height_eq_neg_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ solidRing) (ha : (ringCoord x).2.1 = -1) (θ : ℝ) :
    ∃ t : ℝ, x = ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 0) := by
  obtain ⟨hu, hb⟩ := ringCoord_mem_coordRing hx
  rw [ha] at hb
  have hw : (ringCoord x).2.2 = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
  refine ⟨Complex.arg (ringCoord x).1 - θ, ?_⟩
  have e := Complex.norm_mul_exp_arg_mul_I (ringCoord x).1
  rw [hu, Complex.ofReal_one, one_mul] at e
  rw [sub_add_cancel, Circle.coe_exp, e, polePoint_zero,
    show ((ringCoord x).1, (-1, 0)) = ringCoord x from
      Prod.ext rfl (Prod.ext ha.symm hw.symm), ringPoint_ringCoord (zPart_ne_zero hx)]

/-- The sphere link of a reoriented sublink in the coordinates of the ring. -/
theorem coe_rotate_toSphere_reorient {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (f : Fin m ↪ Fin (n + 1)) (s : Bool)
    (j : Fin m) (t : ℝ) :
    (((L.sublink f).reorient fun _ => s).toSphere.rotate Manifold.swapPairs j t :
        EuclideanSpace ℝ (Fin 4)) = ringSphere (L (f j) (Knot.Link.flip s t)) := by
  rw [Knot.Link.coe_rotate_apply, ringSphere_eq_swapPairs]
  rfl

/-- **The tubes at the ends of a chain.**  The component `a` of `L` and the components `f 0`,
`f 1` of `L'` are meridians, and the components of the other link in their places are away from
the chart disc.  Then a spreading self-map of the ring has tubes carried to the lower half, one
around the component `a` of `L'`, the other around the component `f 0` of `L` and with the
component `f 1` of `L` as parallel. -/
theorem exists_spread_tubes {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : IsRingRelated L L') (hL : IsDotted L) (hL' : IsDotted L') {a : Fin n}
    {f : Fin 2 ↪ Fin n} {s s' : Bool} {θ θ' : ℝ} {y : ℂ} {y' : Fin 2 → ℂ}
    (ha : IsMeridian L a s θ y) (hf : ∀ j, IsMeridian L' (f j) s' θ' (y' j))
    (hne : y' 0 ≠ y' 1) (hd : ‖y' 1 - y' 0‖ ≤ 1)
    (hfar : ∀ j t, 3 / 5 ≤ ‖zPart (ringSphere (L (f j).succ t))‖)
    (hfar' : ∀ t, 3 / 5 ≤ ‖zPart (ringSphere (L' a.succ t))‖) :
    ∃ (Φ : RingMap) (K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (T : Knot.Tube K) (T' : Knot.Tube K'),
      Φ.IsSpread ∧
      (∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
        (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p))) ∧
      (∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
        (T' 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ (lowPoint ((Circle.exp t : ℂ), p))) ∧
      (T.corePair 0).IsotopicB
        ((L.sublink (f.trans (Fin.succEmb n))).reorient fun _ => s').toSphere ∧
      K'.IsotopicB ((L'.component a.succ).reorient fun _ => s).toSphere := by
  obtain ⟨Θ, hΘ⟩ := h.exists_carries hL hL'
  obtain ⟨Ψ, hΨ, hΨfix⟩ := exists_translation y y ha.lt ha.lt (by norm_num)
  obtain ⟨Ψ', hΨ', hΨfix'⟩ := exists_translation (y' 0) (y' 1) (hf 0).lt (hf 1).lt
    (hd.trans_lt (by norm_num))
  set Φ₁ := (Ψ.symm.trans Θ).trans Ψ'
  -- what the translated chain does with the circles at the ends
  have hto : ∀ t, Φ₁ (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 0)) =
      ringSphere (L' a.succ (Knot.Link.flip s t)) := fun t => by
    have hu := Circle.norm_coe (Circle.exp (t + θ))
    have e : Ψ.invFun (ringPoint ((Circle.exp (t + θ) : ℂ), polePoint 1 0)) =
        ringSphere (L a.succ (Knot.Link.flip s t)) := by
      rw [← sub_self y, ← hΨ _ hu y (Or.inl rfl), ← ha.eq]
      exact Ψ.left_inv _ (hL.mem_solidRing a _)
    show Ψ' (Θ (Ψ.invFun _)) = _
    rw [e, hΘ]
    exact hΨfix' _ (hL'.mem_solidRing a _) (norm_ringSphere _) (hfar' _)
  have hfrom : ∀ (j : Fin 2) (t : ℝ),
      Φ₁.invFun (ringPoint ((Circle.exp (t + θ') : ℂ), polePoint 1 (y' j - y' 0))) =
        ringSphere (L (f j).succ (Knot.Link.flip s' t)) := fun j t => by
    have hu := Circle.norm_coe (Circle.exp (t + θ'))
    have hj : y' j = y' 0 ∨ y' j = y' 1 := by fin_cases j <;> simp
    have e : Ψ'.invFun (ringPoint ((Circle.exp (t + θ') : ℂ), polePoint 1 (y' j - y' 0))) =
        ringSphere (L' (f j).succ (Knot.Link.flip s' t)) := by
      rw [← hΨ' _ hu _ hj, ← (hf j).eq]
      exact Ψ'.left_inv _ (hL'.mem_solidRing _ _)
    show Ψ (Θ.invFun (Ψ'.invFun _)) = _
    rw [e, ← hΘ, Θ.left_inv _ (hL.mem_solidRing _ _)]
    exact hΨfix _ (hL.mem_solidRing _ _) (norm_ringSphere _) (hfar _ _)
  have hfrom0 : ∀ t, Φ₁.invFun (ringPoint ((Circle.exp (t + θ') : ℂ), polePoint 1 0)) =
      ringSphere (L (f 0).succ (Knot.Link.flip s' t)) := fun t => by
    rw [← hfrom, sub_self]
  have hoff : ∀ x ∈ solidRing, (ringCoord x).2.1 = -1 → 0 < (ringCoord (Φ₁ x)).2.1 :=
    fun x hx hxa => by
      obtain ⟨t, rfl⟩ := exists_eq_ringPoint_of_height_eq_neg_one hx hxa θ
      rw [hto]
      exact height_pos_of_half_lt (hL'.half_lt a _)
  have hoff' : ∀ x ∈ solidRing, (ringCoord x).2.1 = -1 → 0 < (ringCoord (Φ₁.symm x)).2.1 :=
    fun x hx hxa => by
      obtain ⟨t, rfl⟩ := exists_eq_ringPoint_of_height_eq_neg_one hx hxa θ'
      show 0 < (ringCoord (Φ₁.invFun _)).2.1
      rw [hfrom0]
      exact height_pos_of_half_lt (hL.half_lt (f 0) _)
  obtain ⟨l, hl, Φ₂, hspread, htoFun, hinv⟩ := Φ₁.exists_isSpread fun x hx hxa =>
    ⟨fun e => (hoff x hx hxa).not_ge (e.le.trans (by norm_num)),
      fun e => (hoff' x hx hxa).not_ge (e.le.trans (by norm_num))⟩
  set M := ((L.sublink (f.trans (Fin.succEmb n))).reorient fun _ => s').toSphere with hMdef
  set M' := ((L'.component a.succ).reorient fun _ => s).toSphere with hM'def
  obtain ⟨K, T, hT, hpair⟩ := exists_squeezed_tube Φ₁ Φ₂ hl hspread hinv hoff
    (M := M.rotate Manifold.swapPairs) (θ := θ') (sub_ne_zero.2 hne.symm) hd
    (Embedding.refl _) (fun j t => by
      rw [hMdef, coe_rotate_toSphere_reorient]
      fin_cases j
      · exact (hfrom0 t).symm
      · exact (hfrom 1 t).symm)
    (fun j t => by
      rw [hMdef, coe_rotate_toSphere_reorient]
      exact hL.half_lt (f j) _)
  obtain ⟨K', T', hT', hcore⟩ := exists_squeezed_tube Φ₁.symm Φ₂.symm hl hspread.symm htoFun hoff'
    (M := M'.rotate Manifold.swapPairs) (θ := θ) (one_ne_zero (α := ℂ)) (by simp)
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩ (fun j t => by
      rw [hM'def, Knot.Link.component, coe_rotate_toSphere_reorient]
      exact (hto t).symm)
    (fun j t => by
      rw [hM'def, Knot.Link.component, coe_rotate_toSphere_reorient]
      exact hL'.half_lt a _)
  refine ⟨Φ₂, K, K', T, T', hspread, hT, hT', hpair.trans (isotopic_rotate_swapPairs M).symm, ?_⟩
  have hK : (T'.corePair 0).sublink ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩ = K' :=
    Knot.Link.ext fun j t => by
      rw [Subsingleton.elim j 0]
      show T' 0 (t, ((0 : ℕ) : ℂ)) = K' 0 t
      rw [Nat.cast_zero]
      exact T'.core' 0 t
  rw [hK] at hcore
  exact hcore.trans (isotopic_rotate_swapPairs M').symm

end Kirby.DualHandles

end
