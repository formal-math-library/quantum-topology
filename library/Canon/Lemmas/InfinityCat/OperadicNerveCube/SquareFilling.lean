/-
Squares with given sides.
-/
import Mathlib.Topology.Homotopy.Path

/-!
# Squares with given sides

If the composite of the bottom and the right side of a square of paths is homotopic to the
composite of the left and the top side, the square extends to a continuous map of the filled
square.

* `FactorizationHomology.Bridge.exists_square`.
-/

open Set Filter Topology

open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

/-- The height of a point of the square between two opposite corners. -/
def diagHeight (p : I × I) : I :=
  ⟨((p.1 : ℝ) + p.2) / 2, by
    have h₁ := p.1.2.1
    have h₂ := p.1.2.2
    have h₃ := p.2.2.1
    have h₄ := p.2.2.2
    constructor <;> linarith⟩

/-- The position of a point of the square across the segment of its height. -/
def diagPosition (p : I × I) : I :=
  projIcc (0 : ℝ) 1 zero_le_one (1 / 2 - ((p.1 : ℝ) - p.2) /
    (4 * min ((diagHeight p : I) : ℝ) (1 - (diagHeight p : I))))

theorem continuous_diagHeight : Continuous diagHeight :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuousAt_diagPosition {p : I × I} (h₀ : diagHeight p ≠ 0) (h₁ : diagHeight p ≠ 1) :
    ContinuousAt diagPosition p := by
  refine (continuous_projIcc (h := zero_le_one)).continuousAt.comp ?_
  refine ContinuousAt.sub continuousAt_const (ContinuousAt.div ?_ ?_ ?_)
  · fun_prop
  · have := continuous_subtype_val.comp continuous_diagHeight
    exact (continuous_const.mul (this.min (continuous_const.sub this))).continuousAt
  · have e₀ : 0 < ((diagHeight p : I) : ℝ) :=
      lt_of_le_of_ne (diagHeight p).2.1 fun e => h₀ (Subtype.ext e.symm)
    have e₁ : ((diagHeight p : I) : ℝ) < 1 :=
      lt_of_le_of_ne (diagHeight p).2.2 fun e => h₁ (Subtype.ext e)
    have : 0 < min ((diagHeight p : I) : ℝ) (1 - (diagHeight p : I)) :=
      lt_min e₀ (sub_pos.2 e₁)
    positivity

variable {X : Type*} [TopologicalSpace X] {x y z a : X}

/-- A square whose two ways round are homotopic can be filled. -/
theorem exists_square {bottom : Path x y} {right : Path y a} {left : Path x z} {top : Path z a}
    (h : (bottom.trans right).Homotopic (left.trans top)) :
    ∃ K : C(I × I, X), (∀ t, K (t, 0) = bottom t) ∧ (∀ t, K (1, t) = right t) ∧
      (∀ t, K (0, t) = left t) ∧ ∀ t, K (t, 1) = top t := by
  obtain ⟨H⟩ := h
  let G : I × I → X := fun p => H (diagPosition p, diagHeight p)
  have corner : ∀ (e : I) (v : X), (∀ s, H (s, e) = v) → ∀ p, diagHeight p = e →
      ContinuousAt G p := by
    intro e v hv p hp V hV
    have hVG : V ∈ 𝓝 v := by
      have : G p = v := by
        change H (diagPosition p, diagHeight p) = v
        rw [hp, hv]
      rwa [this] at hV
    have key : ∀ᶠ u in 𝓝 e, ∀ s ∈ (univ : Set I), H (s, u) ∈ V := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : ContinuousAt (fun q : I × I => H (q.2, q.1)) (e, s) :=
        (H.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
      exact hc (show V ∈ 𝓝 (H (s, e)) by rw [hv]; exact hVG)
    have := (continuous_diagHeight.continuousAt (x := p)).tendsto
    rw [hp] at this
    exact mem_map.2 (mem_of_superset (this key) fun q hq => hq _ trivial)
  have hG : Continuous G := continuous_iff_continuousAt.2 fun p => by
    by_cases h₀ : diagHeight p = 0
    · exact corner 0 x (fun s => H.source s) p h₀
    by_cases h₁ : diagHeight p = 1
    · exact corner 1 a (fun s => H.target s) p h₁
    exact H.continuous.continuousAt.comp
      ((continuousAt_diagPosition h₀ h₁).prodMk continuous_diagHeight.continuousAt)
  have side : ∀ p (e : I), (diagHeight p = 0 ∨ diagHeight p = 1 ∨ diagPosition p = e) →
      G p = H (e, diagHeight p) := by
    rintro p e (h | h | h)
    · simp only [G, h, H.source]
    · simp only [G, h, H.target]
    · simp only [G, h]
  refine ⟨⟨G, hG⟩, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine (side (t, 0) 0 ?_).trans ((H.apply_zero _).trans ?_)
    · rcases eq_or_ne t 0 with rfl | ht
      · exact Or.inl (Subtype.ext (by simp [diagHeight]))
      refine Or.inr (Or.inr ?_)
      have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
      have hm : min ((t : ℝ) / 2) (1 - (t : ℝ) / 2) = t / 2 :=
        min_eq_left (by linarith [t.2.2])
      refine (projIcc_eq_left zero_lt_one).2 (le_of_eq ?_)
      simp only [diagHeight, Icc.coe_zero, add_zero, hm]
      field_simp
      ring
    · change (bottom.trans right) _ = bottom t
      rw [Path.trans_apply, dif_pos (by simp [diagHeight]; linarith [t.2.2])]
      exact congrArg bottom (Subtype.ext (by simp [diagHeight]; ring))
  · refine (side (1, t) 0 ?_).trans ((H.apply_zero _).trans ?_)
    · rcases eq_or_ne t 1 with rfl | ht
      · exact Or.inr (Or.inl (Subtype.ext (by simp [diagHeight])))
      refine Or.inr (Or.inr ?_)
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
      have hm : min (((1 : ℝ) + t) / 2) (1 - (1 + (t : ℝ)) / 2) = 1 - (1 + (t : ℝ)) / 2 :=
        min_eq_right (by linarith [t.2.1])
      refine (projIcc_eq_left zero_lt_one).2 (le_of_eq ?_)
      simp only [diagHeight, Icc.coe_one, hm]
      have e₁ : 4 * (1 - (1 + (t : ℝ)) / 2) = 2 * (1 - t) := by ring
      have : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht').ne'
      rw [e₁]
      field_simp
      ring
    · change (bottom.trans right) _ = right t
      rw [Path.trans_apply]
      split_ifs with ht
      · have ht0 : t = 0 := by
          simp [diagHeight] at ht
          exact Subtype.ext (le_antisymm (by norm_num at ht ⊢; linarith) t.2.1)
        subst ht0
        refine (congrArg bottom (Subtype.ext ?_)).trans (bottom.target.trans right.source.symm)
        simp [diagHeight]
      · exact congrArg right (Subtype.ext (by simp [diagHeight]; ring))
  · refine (side (0, t) 1 ?_).trans ((H.apply_one _).trans ?_)
    · rcases eq_or_ne t 0 with rfl | ht
      · exact Or.inl (Subtype.ext (by simp [diagHeight]))
      refine Or.inr (Or.inr ?_)
      have ht' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
      have hm : min ((t : ℝ) / 2) (1 - (t : ℝ) / 2) = t / 2 :=
        min_eq_left (by linarith [t.2.2])
      refine (projIcc_eq_right zero_lt_one).2 (le_of_eq ?_)
      simp only [diagHeight, Icc.coe_zero, zero_add, hm]
      field_simp
      ring
    · change (left.trans top) _ = left t
      rw [Path.trans_apply, dif_pos (by simp [diagHeight]; linarith [t.2.2])]
      exact congrArg left (Subtype.ext (by simp [diagHeight]; ring))
  · refine (side (t, 1) 1 ?_).trans ((H.apply_one _).trans ?_)
    · rcases eq_or_ne t 1 with rfl | ht
      · exact Or.inr (Or.inl (Subtype.ext (by simp [diagHeight])))
      refine Or.inr (Or.inr ?_)
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht (Subtype.ext e)
      have hm : min (((t : ℝ) + 1) / 2) (1 - ((t : ℝ) + 1) / 2) = 1 - ((t : ℝ) + 1) / 2 :=
        min_eq_right (by linarith [t.2.1])
      refine (projIcc_eq_right zero_lt_one).2 (le_of_eq ?_)
      simp only [diagHeight, Icc.coe_one, hm]
      have e₂ : 4 * (1 - ((t : ℝ) + 1) / 2) = 2 * (1 - t) := by ring
      have : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht').ne'
      rw [e₂]
      field_simp
      ring
    · change (left.trans top) _ = top t
      rw [Path.trans_apply]
      split_ifs with ht
      · have ht0 : t = 0 := by
          simp [diagHeight] at ht
          exact Subtype.ext (le_antisymm (by norm_num at ht ⊢; linarith) t.2.1)
        subst ht0
        refine (congrArg left (Subtype.ext ?_)).trans (left.target.trans top.source.symm)
        simp [diagHeight]
      · exact congrArg top (Subtype.ext (by simp [diagHeight]; ring))

end FactorizationHomology.Bridge

end
