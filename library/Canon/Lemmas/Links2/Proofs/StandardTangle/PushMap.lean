/-
The standard link of rectangles of a matching after a small horizontal push.
-/
import Canon.Lemmas.Links2.Proofs.StandardTangle.Push
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Ambient
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps

/-!
# The standard link of rectangles after a push

A small horizontal push keeps the points of the standard rectangles of a matching that lie in the
interior of the cylinder in the interior, and fixes the ends of the rectangles.  So it moves the
link of the rectangles through an isotopy.

## Main results

* `Published2.Links.StandardTangle.eventually_isRelLinkParam`: the pushed rectangles.
* `Published2.Links.StandardTangle.eventually_relBandIsotopic`: the isotopy.
-/

open Set Skein Skein.RelKauffmanCylinder
open scoped Manifold ContDiff Topology

namespace Published2.Links.StandardTangle

variable {n : ℕ} (θ : Fin (2 * n) → ℝ) (m : Matching n)

/-- The push by `ε` as a map of space. -/
noncomputable def pushMap (ε : ℝ) (p : E3) : E3 :=
  p + ε • push θ m (p 2)

/-- The push keeps the height. -/
theorem pushMap_apply_two (ε : ℝ) (p : E3) : pushMap θ m ε p 2 = p 2 := by
  simp [pushMap, push_apply_two]

/-- The push by `-ε` undoes the push by `ε`. -/
theorem pushMap_neg (ε : ℝ) (p : E3) : pushMap θ m (-ε) (pushMap θ m ε p) = p := by
  rw [pushMap, pushMap_apply_two, pushMap, neg_smul, add_neg_cancel_right]

/-- The points at mid-height are fixed. -/
theorem pushMap_of_half (ε : ℝ) {p : E3} (h : p 2 = 1 / 2) : pushMap θ m ε p = p := by
  rw [pushMap, h, push_half, smul_zero, add_zero]

/-- The push is smooth, jointly in its size and the point. -/
theorem contDiff_pushMap : ContDiff ℝ ∞ fun q : ℝ × E3 => pushMap θ m q.1 q.2 :=
  contDiff_snd.add (contDiff_fst.smul ((contDiff_push θ m).comp
    ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)))

/-- The push by `ε` is smooth. -/
theorem contDiff_pushMap_right (ε : ℝ) : ContDiff ℝ ∞ (pushMap θ m ε) :=
  (contDiff_pushMap θ m).comp (contDiff_const.prodMk contDiff_id)

/-- The push is bounded. -/
theorem exists_abs_push_le : ∃ B, ∀ z i, |push θ m z i| ≤ B := by
  have h : HasCompactSupport (push θ m) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun z hz => ?_
    refine Finset.sum_eq_zero fun g _ => ?_
    have hs := slabStep_pos n
    rcases lt_or_ge z 0 with h | h
    · rw [wave_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [half_lt_slabLevel n g]) hs.le),
        zero_smul]
    · have h1 : 1 < z := not_le.1 fun h' => hz ⟨h, h'⟩
      rw [wave_of_ge ((one_le_div hs).2 (by linarith [slabLevel_add_lt g.2])), zero_smul]
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuous (contDiff_push θ m).continuous
  exact ⟨B, fun z i => (PiLp.norm_apply_le (push θ m z) i).trans (hB z)⟩

/-- A small push keeps the points of a standard band in the interior of the cylinder. -/
theorem eventually_mem_interior : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ (w : ℝ) (g : Fin (2 * n)) (γ : ℝ → ℝ) (τ t : ℝ), |t| ≤ 1 →
      canonBand (θ g) (θ (m.1 g)) w n g γ (τ, t) ∈ interior cyl →
      pushMap θ m (u * ε) (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, t)) ∈ interior cyl := by
  obtain ⟨B, hB⟩ := exists_abs_push_le θ m
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * B < 1 / 8 :=
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by norm_num)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0 u hu w g γ τ t ht hx
  have hε0 : 0 < ε := hε0
  set x := canonBand (θ g) (θ (m.1 g)) w n g γ (τ, t) with hxdef
  have hx2 : x 2 = canonHeight n g τ := canonBand_apply_two _ _ _ _ _ _ _
  by_cases hτ : τ ≤ -(1 / 16) ∨ 17 / 16 ≤ τ
  · rw [pushMap_of_half θ m _ (hx2.trans (hτ.elim (canonHeight_of_le n g) (canonHeight_of_ge n g)))]
    exact hx
  rw [not_or, not_le, not_le] at hτ
  have hr : x 0 ^ 2 + x 1 ^ 2 ≤ (11 / 16) ^ 2 := by
    rcases le_total τ (1 / 16) with h | h
    · rw [hxdef, canonBand_sq_add_sq_of_le h]
      nlinarith
    rcases le_total (15 / 16) τ with h' | h'
    · rw [hxdef, canonBand_sq_add_sq_of_ge h']
      nlinarith
    · exact (canonBand_sq_add_sq_lt h h' ht).le.trans (by norm_num)
  have hd (i : Fin 3) : |u * ε * push θ m (x 2) i| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1, abs_of_pos hε0, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hu.2).trans
      ((mul_le_mul_of_nonneg_left (hB _ i) hε0.le).trans hε.le)
  have e (i : Fin 3) : pushMap θ m (u * ε) x i = x i + u * ε * push θ m (x 2) i := by
    simp [pushMap]
  have h0 := abs_le.1 (hd 0)
  have h1 := abs_le.1 (hd 1)
  refine mem_interior_cyl ?_ ?_ ?_
  · rw [e, e]
    nlinarith [sq_nonneg (x 0 - 2 * (u * ε * push θ m (x 2) 0)),
      sq_nonneg (x 1 - 2 * (u * ε * push θ m (x 2) 1))]
  · rw [pushMap_apply_two, hx2]
    linarith [half_le_canonHeight n g τ]
  · rw [pushMap_apply_two, hx2]
    linarith [canonHeight_lt g.2 τ]

/-! ### The pushed link -/

variable {θ} {w : ℝ} (hθ : IsStdAngles θ w) {γ : Fin (2 * n) → ℝ → ℝ}
  (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))

include hθ hγ in
/-- The link of the standard rectangles is a relative link. -/
theorem isRelLink_modelArcs :
    Directed.IsRelLink 𝓘(ℝ, E3) cyl (stdPts θ w) (arcSet (modelArcs θ w m γ)) :=
  isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγ)

include hθ hγ in
/-- A push fixes the points of the link on the boundary of the cylinder. -/
theorem pushMap_of_mem_frontier (ε : ℝ) {x : E3} (hx : x ∈ arcSet (modelArcs θ w m γ))
    (hf : x ∈ frontier cyl) : pushMap θ m ε x = x := by
  obtain ⟨i, t, -, rfl⟩ := (isRelLink_modelArcs m hθ hγ).exists_eq_of_mem_frontier hx hf
  exact pushMap_of_half θ m ε (by simp [stdPts, collar])

/-- A push is injective. -/
theorem injective_pushMap (ε : ℝ) : Function.Injective (pushMap θ m ε) :=
  Function.LeftInverse.injective (pushMap_neg θ m ε)

/-- The differential of a push is injective. -/
theorem injective_fderiv_pushMap (ε : ℝ) (x : E3) :
    Function.Injective (fderiv ℝ (pushMap θ m ε) x) :=
  injective_fderiv_of_leftInverse (contDiff_pushMap_right θ m ε) (contDiff_pushMap_right θ m (-ε))
    (pushMap_neg θ m ε) x

include hθ hγ in
/-- A small push moves the link of the standard rectangles through an isotopy. -/
theorem eventually_relBandIsotopic : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl
    (stdPts θ w) (arcSet (modelArcs θ w m γ)) (pushMap θ m ε '' arcSet (modelArcs θ w m γ)) := by
  filter_upwards [eventually_mem_interior θ m] with ε hε
  have h : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w)
      (pushMap θ m (0 * ε) '' arcSet (modelArcs θ w m γ))
      (pushMap θ m (1 * ε) '' arcSet (modelArcs θ w m γ)) := by
    refine (isRelLink_modelArcs m hθ hγ).relBandIsotopic_of_family
      (fun u => pushMap θ m (u * ε))
      ((contDiff_pushMap θ m).comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd))
      (fun u _ => (injective_pushMap m _).injOn) (fun u _ x _ => injective_fderiv_pushMap m _ x)
      ?_ fun u _ x hx hf => pushMap_of_mem_frontier m hθ hγ _ hx hf
    rintro u hu _ ⟨j, s, t, -, -, ht, rfl⟩ hi
    exact hε u hu w _ _ _ t ht hi
  have h0 : pushMap θ m 0 = id := funext fun p => by simp [pushMap]
  rwa [zero_mul, one_mul, h0, image_id] at h

include hθ hγ in
/-- After a small push the standard rectangles still form a relative link. -/
theorem eventually_isRelLinkParam : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsRelLinkParam 𝓘(ℝ, E3) cyl
    (stdPts θ w) (fun i : Fin 0 => i.elim0) fun j p => pushMap θ m ε (modelArcs θ w m γ j p) := by
  filter_upwards [eventually_mem_interior θ m] with ε hε
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E3)) ∪ arcSet (modelArcs θ w m γ) =
      arcSet (modelArcs θ w m γ) := union_eq_right.2 fun x ⟨i, _⟩ => i.elim0
  have hi : ∀ x ∈ bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E3)) ∪ arcSet (modelArcs θ w m γ),
      x ∈ interior cyl → pushMap θ m ε x ∈ interior cyl := by
    rw [hb]
    rintro _ ⟨j, s, t, -, -, ht, rfl⟩ hi
    have h := hε 1 ⟨zero_le_one, le_rfl⟩ w _ _ _ t ht hi
    rwa [one_mul] at h
  have h := (isRelLinkParam_modelArcs hθ m hγ).comp_of_injOn (contDiff_pushMap_right θ m ε)
    (injective_pushMap m ε).injOn (fun x _ => injective_fderiv_pushMap m ε x) hi
    fun x hx hf => pushMap_of_mem_frontier m hθ hγ ε (hb ▸ hx) hf
  have he : (fun (i : Fin 0) (p : ℝ × ℝ) => pushMap θ m ε ((i.elim0 : ℝ × ℝ → E3) p)) =
      fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  rwa [he] at h

end Published2.Links.StandardTangle
