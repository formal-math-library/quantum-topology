import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxBicollar

/-!
# Squeezing a box above different levels

For a coordinate of a box there is an interval of levels such that squeezing the box above these
levels moves near points to near points, uniformly in the level: conjugate the squeeze above one
level with homeomorphisms that move this level and change distances by at most a factor of two.

## Main results

* `PLTopology.exists_bumpHomeo`: homeomorphisms of a box that move a level.
* `PLTopology.exists_boxBicollar_uniform`: squeezes of a box with the same modulus of continuity.
-/

open Set PLBlob
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace PLTopology

/-- Squeezing above a level only depends on the order of the values of the function. -/
theorem HalfBicollar.IsAbove.congr {k : ℕ} {M : Manifold (k + 1)} {H : HalfBicollar M}
    {h h' : M → ℝ} {β β' γ : ℝ} (hH : H.IsAbove h β γ) (h1 : ∀ m, β' ≤ h' m ↔ β ≤ h m)
    (h2 : ∀ m, h' m ≤ β' ↔ h m ≤ β) (h3 : ∀ m, γ ≤ h' m → γ ≤ h m) (h4 : ∀ m, h m ≤ γ → h' m ≤ γ) :
    H.IsAbove h' β' γ where
  mem_range_push_iff := hH.mem_range_push_iff.trans (h1 _).symm
  mem_range_collar_iff := hH.mem_range_collar_iff.trans (h2 _).symm
  push_eq hm := hH.push_eq (h3 _ hm)
  incl_le d := h4 _ (hH.incl_le d)

/-- The map of the line that moves `β` to `β + c` and fixes the points with distance at least `w`
from `β`. -/
def bump (β w c s : ℝ) : ℝ := s + c * max (1 - |s - β| * w⁻¹) 0

section bump

variable {β w c : ℝ}

theorem bump_of_le (hw : 0 < w) {s : ℝ} (hs : w ≤ |s - β|) : bump β w c s = s := by
  have : 1 ≤ |s - β| * w⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hw, one_mul]
  rw [bump, max_eq_right (by linarith), mul_zero, add_zero]

theorem bump_self : bump β w c β = β + c := by simp [bump]

theorem abs_bump_sub_le (hw : 0 < w) (hc : |c| ≤ w / 2) (s t : ℝ) :
    |bump β w c s - bump β w c t - (s - t)| ≤ |s - t| / 2 := by
  have h1 : |max (1 - |s - β| * w⁻¹) 0 - max (1 - |t - β| * w⁻¹) 0| ≤ |s - t| * w⁻¹ := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_mul, abs_mul, abs_of_pos (inv_pos.2 hw)]
    refine mul_le_mul_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans_eq ?_) (inv_pos.2 hw).le
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  rw [show bump β w c s - bump β w c t - (s - t) =
    c * (max (1 - |s - β| * w⁻¹) 0 - max (1 - |t - β| * w⁻¹) 0) by unfold bump; ring, abs_mul]
  refine (mul_le_mul hc h1 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem strictMono_bump (hw : 0 < w) (hc : |c| ≤ w / 2) : StrictMono (bump β w c) := fun s t h ↦ by
  have h1 := abs_le.1 (abs_bump_sub_le (β := β) hw hc t s)
  rw [abs_of_pos (sub_pos.2 h)] at h1
  linarith [h1.1]

theorem continuous_bump : Continuous (bump β w c) := by
  unfold bump
  fun_prop

end bump

variable {m : ℕ}

/-- The homeomorphism of a box that moves the points with `i`-th coordinate `β` to points with
coordinate `β + c`. -/
theorem exists_bumpHomeo {a b : Fin m → ℝ} (hab : ∀ l, a l < b l) (i : Fin m) {β w c : ℝ}
    (hw : 0 < w) (hc : |c| ≤ w / 2) (ha : a i ≤ β - w) (hb : β + w ≤ b i) :
    ∃ e : (box a b hab).Homeo (box a b hab),
      ∀ x, (e x).1 = Function.update x.1 i (bump β w c (x.1 i)) := by
  have hm := strictMono_bump (β := β) hw hc
  have h1 : bump β w c (a i) = a i := bump_of_le hw (le_abs.2 (.inr (by linarith)))
  have h2 : bump β w c (b i) = b i := bump_of_le hw (le_abs.2 (.inl (by linarith)))
  have hmaps : MapsTo (fun x : Fin m → ℝ ↦ Function.update x i (bump β w c (x i))) (Icc a b)
      (Icc a b) := fun x hx ↦
    ⟨le_update_iff.2 ⟨h1 ▸ hm.monotone (hx.1 i), fun l _ ↦ hx.1 l⟩,
      update_le_iff.2 ⟨h2 ▸ hm.monotone (hx.2 i), fun l _ ↦ hx.2 l⟩⟩
  have hpl : IsPiecewiseAffine fun x : Fin m → ℝ ↦ Function.update x i (bump β w c (x i)) := by
    refine .pi fun l ↦ ?_
    have h := (IsPiecewiseAffine.id (E := Fin m → ℝ)).apply l
    rcases eq_or_ne l i with rfl | hl
    · simp only [Function.update_self]
      exact h.add ((((IsPiecewiseAffine.const 1).sub ((isPiecewiseAffine_abs
        (h.sub (.const β))).mul_const _)).max (.const 0)).const_mul c)
    · simpa only [Function.update_of_ne hl] using h
  suffices hbij : Function.Bijective (hmaps.restrict _ (Icc a b) (Icc a b)) by
    obtain ⟨e, he⟩ := exists_homeo_of_bijective (X := box a b hab) (Y := box a b hab)
      (isPL_of_isPiecewiseAffine hpl hmaps) hbij
    exact ⟨e, fun x ↦ congrArg Subtype.val (congrFun he x)⟩
  refine ⟨fun x y hxy ↦ Subtype.ext (funext fun l ↦ ?_), fun y ↦ ?_⟩
  · have hl := congrFun (congrArg Subtype.val hxy) l
    rcases eq_or_ne l i with rfl | hne
    · simpa [hm.injective.eq_iff] using hl
    · simpa [Function.update_of_ne hne] using hl
  · obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc (hab i).le continuous_bump.continuousOn
      (h1.symm ▸ h2.symm ▸ ⟨y.2.1 i, y.2.2 i⟩ : y.1 i ∈ Icc (bump β w c (a i)) (bump β w c (b i)))
    refine ⟨⟨Function.update y.1 i s, le_update_iff.2 ⟨hs.1, fun l _ ↦ y.2.1 l⟩,
      update_le_iff.2 ⟨hs.2, fun l _ ↦ y.2.2 l⟩⟩, Subtype.ext ?_⟩
    change Function.update (Function.update y.1 i s) i
      (bump β w c (Function.update y.1 i s i)) = y.1
    rw [Function.update_self, hsy, Function.update_idem, Function.update_eq_self]

/-- **Squeezes of a box with the same modulus of continuity.** For a coordinate `i` there is an
interval of levels in the lower half of the box such that pushing the box above these levels moves
near points to near points, uniformly in the level. -/
theorem exists_boxBicollar_uniform {a b : Fin (m + 1) → ℝ} (hab : ∀ l, a l < b l) (i : Fin (m + 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∃ lo hi : ℝ, lo < hi ∧ a i + (b i - a i) / 8 ≤ lo ∧
      ∀ β ∈ Ioo lo hi, ∃ (H : HalfBicollar (box a b hab)) (γ : ℝ),
        γ ≤ a i + (b i - a i) / 2 ∧ H.IsAbove (fun x ↦ x.1 i) β γ ∧
          ∀ x y, dist x y < δ → dist (H.push x) (H.push y) < ε := by
  have hl := sub_pos.2 (hab i)
  obtain ⟨l, hl'⟩ : ∃ l, l = (b i - a i) / 40 := ⟨_, rfl⟩
  have hβ : a i < a i + 8 * l := by linarith
  let H := boxBicollar hab i hβ (by linarith)
  obtain ⟨δ, hδ, hHδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous H.isPL_push.continuous) (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, a i + 7 * l, a i + 9 * l, by linarith, by linarith, fun β hβ' ↦ ?_⟩
  have hc : |β - (a i + 8 * l)| ≤ 2 * l / 2 := abs_le.2 ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩
  have hw : 0 < 2 * l := by linarith
  obtain ⟨e, he⟩ := exists_bumpHomeo hab i (β := a i + 8 * l) hw hc (by linarith) (by linarith)
  have hmono := strictMono_bump (β := a i + 8 * l) hw hc
  have hself : bump (a i + 8 * l) (2 * l) (β - (a i + 8 * l)) (a i + 8 * l) = β :=
    bump_self.trans (add_sub_cancel _ _)
  have hfix : bump (a i + 8 * l) (2 * l) (β - (a i + 8 * l)) (a i + 8 * l + (a i + 8 * l - a i)) =
      a i + 8 * l + (a i + 8 * l - a i) := bump_of_le hw (le_abs.2 (.inl (by linarith)))
  have habs := abs_bump_sub_le (β := a i + 8 * l) hw hc
  generalize bump (a i + 8 * l) (2 * l) (β - (a i + 8 * l)) = f at he hmono hself hfix habs
  have hei (x : box a b hab) : x.1 i = f ((e.symm x).1 i) := by
    have h := congrFun (he (e.symm x)) i
    rwa [e.apply_symm_apply, Function.update_self] at h
  have hpi {x y x' y' : Fin (m + 1) → ℝ} (h : ∀ j, |x j - y j| ≤ 2 * |x' j - y' j|) :
      dist x y ≤ 2 * dist x' y' := (dist_pi_le_iff (by positivity)).2 fun j ↦
    (h j).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x' y' j) zero_le_two)
  have hdist (x y : box a b hab) :
      dist (e x) (e y) ≤ 2 * dist x y ∧ dist x y ≤ 2 * dist (e x) (e y) := by
    refine ⟨hpi fun j ↦ ?_, hpi fun j ↦ ?_⟩
    all_goals
      have h0 := abs_nonneg (x.1 j - y.1 j)
      rw [he, he]
      rcases eq_or_ne j i with rfl | hne
      · have h := habs (x.1 j) (y.1 j)
        have h1 := abs_sub_abs_le_abs_sub (x.1 j - y.1 j) (f (x.1 j) - f (y.1 j))
        have h2 := abs_sub_abs_le_abs_sub (f (x.1 j) - f (y.1 j)) (x.1 j - y.1 j)
        rw [abs_sub_comm (x.1 j - y.1 j)] at h1
        rw [Function.update_self, Function.update_self]
        linarith
      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
        linarith
  refine ⟨H.map e, a i + 8 * l + (a i + 8 * l - a i), by linarith,
    (isAbove_boxBicollar.map e).congr (fun x ↦ ?_) (fun x ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_),
    fun x y hxy ↦ ?_⟩
  · rw [hei, ← hself, hmono.le_iff_le]
    rfl
  · rw [hei, ← hself, hmono.le_iff_le]
    rfl
  · rwa [hei, ← hfix, hmono.le_iff_le] at hx
  · rw [hei, ← hfix]
    exact hmono.monotone hx
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x
    obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    rw [H.push_map, H.push_map]
    have h1 := hHδ (a := x) (b := y) (by linarith [(hdist x y).2])
    linarith [(hdist (H.push x) (H.push y)).1]

end PLTopology

end
