/-
Moving the zigzag strand past a path over the other point.
-/
import Canon.Lemmas.LinkHomotopy.Relation.Zigzag

/-!
# Switching and straightening the zigzag

A path over `-1` that carries loops at levels outside the twist band lets the zigzag untwist
without meeting it, and one that carries them outside the fold lets the zigzag straighten.  A
path over `-1` with one loop low or high is brought to a standard form.

## Main definitions and results

* `LinkHomotopy.Relation.jPath`: the path over `-1` with a loop inserted low.
* `LinkHomotopy.Relation.zigzag_switch`, `LinkHomotopy.Relation.zigzag_straighten`.
* `LinkHomotopy.Relation.jPath_bottom`, `LinkHomotopy.Relation.jPath_top`: the standard forms.
-/

open Set
open scoped unitInterval

noncomputable section

namespace LinkHomotopy.Relation

variable {D : Set ℂ} {γ : Path Complex.I Complex.I} {X : Set (ℂ × ℝ)}

/-- The path over `-1` with a loop at the height `1 / 20` inserted. -/
def jPath (ω : Path (((-1 : ℂ), (1 / 20 : ℝ))) (-1, 1 / 20)) :
    Path (((-1 : ℂ), (0 : ℝ))) (-1, 1) :=
  ((up (Path.refl (-1 : ℂ)) 0 (1 / 20)).trans ω).trans (up (Path.refl (-1 : ℂ)) (1 / 20) 1)

/-- Vertical pieces over `-1` stay in a set that holds the column. -/
theorem vertical_mem (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (t : I) :
    up (Path.refl (-1 : ℂ)) a b t ∈ X :=
  up_mem (convex_Icc _ _) ha hb (fun _ y hy => hc y hy) t

/-- Where the path lies. -/
theorem jPath_mem (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X)
    {ω : Path (((-1 : ℂ), (1 / 20 : ℝ))) (-1, 1 / 20)} (hω : ∀ t, ω t ∈ X) (t : I) :
    jPath ω t ∈ X :=
  Path.trans_mem (Path.trans_mem (vertical_mem hc (by norm_num) (by norm_num)) hω)
    (vertical_mem hc (by norm_num) (by norm_num)) t

/-- Homotopic loops give homotopic paths. -/
theorem jPath_congr (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X)
    {ω ω' : Path (((-1 : ℂ), (1 / 20 : ℝ))) (-1, 1 / 20)} (h : ω.HomotopicIn X ω') :
    (jPath ω).HomotopicIn X (jPath ω') :=
  ((Path.HomotopicIn.refl (vertical_mem hc (by norm_num) (by norm_num))).hcomp h).hcomp
    (Path.HomotopicIn.refl (vertical_mem hc (by norm_num) (by norm_num)))

/-- Inner points of the path have inner heights when the loop does. -/
theorem jPath_height {ω : Path (((-1 : ℂ), (1 / 20 : ℝ))) (-1, 1 / 20)}
    (hω : ∀ t, (ω t).2 ∈ Ioo (0 : ℝ) 1) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (jPath ω t).2 ∈ Ioo (0 : ℝ) 1 := by
  have ht0 : (0 : ℝ) < t := t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm)
  have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)
  simp only [jPath, Path.trans_apply]
  split_ifs with h h'
  · simp only [up_apply, mem_Ioo]
    constructor <;> nlinarith
  · exact hω _
  · simp only [up_apply, mem_Ioo]
    constructor <;> nlinarith

/-- Raised homotopic paths are homotopic. -/
theorem up_congr {a b : ℂ} {f g : Path a b} {A : Set ℂ} {h₀ h₁ : ℝ} {C : Set ℝ}
    (hC : Convex ℝ C) (h0 : h₀ ∈ C) (h1 : h₁ ∈ C) (hA : ∀ z ∈ A, ∀ y ∈ C, (z, y) ∈ X)
    (h : f.HomotopicIn A g) : (up f h₀ h₁).HomotopicIn X (up g h₀ h₁) := by
  obtain ⟨F, hF⟩ := h.exists_homotopy
  exact Path.HomotopicIn.of_homotopy
    { toFun := fun z => (F z, (1 - (z.2 : ℝ)) * h₀ + z.2 * h₁)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [up_apply]
      map_one_left := fun t => by simp [up_apply]
      prop' := fun u t ht => by rcases ht with rfl | rfl <;> simp }
    fun z => hA _ (hF z) _ (hC h0 h1 (sub_nonneg.2 z.2.2.2) z.2.2.1 (sub_add_cancel 1 _))

/-- A path with one loop, as a loop between two levels. -/
theorem jPath_levelLoop {A : Set ℂ} {a h b : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) (hhb : h ≤ b)
    (hb : b ≤ 1) (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X)
    (hA : ∀ z ∈ A, ∀ y ∈ Icc a b, (z, y) ∈ X) {l : Path (-1 : ℂ) (-1)} (hl : ∀ t, l t ∈ A) :
    (jPath (levelLoop (1 / 20) h l)).HomotopicIn X
      (((up (Path.refl (-1 : ℂ)) 0 a).trans (up l a b)).trans
        (up (Path.refl (-1 : ℂ)) b 1)) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have iδ : (1 / 20 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ia : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have ih : h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ib : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb⟩
  have hv : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      ∀ t, up (Path.refl (-1 : ℂ)) x y t ∈ X := fun hx hy => vertical_mem hc hx hy
  have hm : ∀ {x y z : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → z ∈ Icc (0 : ℝ) 1 →
      ((up (Path.refl (-1 : ℂ)) x y).trans (up (Path.refl (-1 : ℂ)) y z)).HomotopicIn X
        (up (Path.refl (-1 : ℂ)) x z) :=
    fun hx hy hz => up_refl_trans_homotopicIn (convex_Icc 0 1) hc hx hy hz
  have hL : ∀ t, up l h h t ∈ X :=
    up_mem (convex_Icc a b) ⟨hah, hhb⟩ ⟨hah, hhb⟩ fun t y hy => hA _ (hl t) y hy
  have hP : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → ∀ t,
      ((up (Path.refl (-1 : ℂ)) x h).trans (up l h h)).trans
        (up (Path.refl (-1 : ℂ)) h y) t ∈ X := fun hx hy =>
    Path.trans_mem (Path.trans_mem (hv hx ih) hL) (hv ih hy)
  -- to one loop between the two outer levels
  have h1 : (jPath (levelLoop (1 / 20) h l)).HomotopicIn X
      (((up (Path.refl (-1 : ℂ)) 0 h).trans (up l h h)).trans (up (Path.refl (-1 : ℂ)) h 1)) := by
    refine Path.HomotopicIn.trans (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl (hv iδ i1)))
      ((Path.HomotopicIn.assoc (Path.trans_mem (hv i0 ih) hL) (hv ih iδ) (hv iδ i1)).trans
        ((Path.HomotopicIn.refl (Path.trans_mem (hv i0 ih) hL)).hcomp (hm ih iδ i1)))
    refine (Path.HomotopicIn.assoc (hv i0 iδ) (Path.trans_mem (hv iδ ih) hL) (hv ih iδ)).symm.trans
      (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl (hv ih iδ)))
    exact (Path.HomotopicIn.assoc (hv i0 iδ) (hv iδ ih) hL).symm.trans
      ((hm i0 iδ ih).hcomp (Path.HomotopicIn.refl hL))
  -- the middle piece is the raised loop
  have h2 : (((up (Path.refl (-1 : ℂ)) a h).trans (up l h h)).trans
      (up (Path.refl (-1 : ℂ)) h b)).HomotopicIn X (up l a b) := by
    have hl' : ∀ t, ((Path.refl (-1 : ℂ)).trans l).trans (Path.refl (-1 : ℂ)) t ∈ A :=
      Path.trans_mem (Path.trans_mem (fun _ => by simpa using hl 0) hl)
        fun _ => by simpa using hl 0
    refine Path.HomotopicIn.trans (homotopicIn_of_fst_eq (q' := up (((Path.refl (-1 : ℂ)).trans
      l).trans (Path.refl (-1 : ℂ))) a b) ?_ ?_) (up_congr (convex_Icc a b) ⟨le_rfl, by linarith⟩
        ⟨by linarith, le_rfl⟩ hA ((Path.HomotopicIn.trans_refl (Path.trans_mem
          (fun _ => by simpa using hl 0) hl)).trans (Path.HomotopicIn.refl_trans hl)))
    · intro t
      simp only [up_apply, Path.trans_apply]
      split_ifs <;> rfl
    · intro t y hy
      have key : ∀ {u v : ℂ} (f : Path u v) {x z : ℝ}, x ∈ Icc a b → z ∈ Icc a b →
          ∀ s, up f x z s ∈ univ ×ˢ Icc a b :=
        fun f _ _ hx hz => up_mem (convex_Icc a b) hx hz fun _ _ hw => ⟨mem_univ _, hw⟩
      have e1 := (Path.trans_mem (Path.trans_mem
        (key (Path.refl (-1 : ℂ)) ⟨le_rfl, by linarith⟩ ⟨hah, hhb⟩)
        (key l ⟨hah, hhb⟩ ⟨hah, hhb⟩))
        (key (Path.refl (-1 : ℂ)) ⟨hah, hhb⟩ ⟨by linarith, le_rfl⟩) t).2
      have e2 := (key (((Path.refl (-1 : ℂ)).trans l).trans (Path.refl (-1 : ℂ)))
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ t).2
      refine hA _ ?_ y ((convex_Icc a b).segment_subset e1 e2 hy)
      convert hl' t using 1
      simp only [up_apply, Path.trans_apply]
      split_ifs <;> rfl
  refine h1.trans ?_
  refine Path.HomotopicIn.trans ((((hm i0 ia ih).symm).hcomp (Path.HomotopicIn.refl hL)).hcomp
    (hm ih ib i1).symm) ?_
  refine (Path.HomotopicIn.assoc (Path.trans_mem (Path.trans_mem (hv i0 ia) (hv ia ih)) hL)
    (hv ih ib) (hv ib i1)).symm.trans (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl (hv ib i1)))
  refine ((Path.HomotopicIn.assoc (hv i0 ia) (hv ia ih) hL).hcomp
    (Path.HomotopicIn.refl (hv ih ib))).trans ?_
  exact (Path.HomotopicIn.assoc (hv i0 ia) (Path.trans_mem (hv ia ih) hL) (hv ih ib)).trans
    ((Path.HomotopicIn.refl (hv i0 ia)).hcomp h2)

/-- A loop low on the path, in standard form. -/
theorem jPath_bottom {A : Set ℂ} (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X)
    (hA : ∀ z ∈ A, ∀ y ∈ Icc (0 : ℝ) (1 / 4), (z, y) ∈ X) {l : Path (-1 : ℂ) (-1)}
    (hl : ∀ t, l t ∈ A) :
    (jPath (levelLoop (1 / 20) (1 / 8) l)).HomotopicIn X
      (up ((l.trans (Path.refl _)).trans (Path.refl _)) 0 1) := by
  have hv : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      ∀ t, up (Path.refl (-1 : ℂ)) x y t ∈ X := fun hx hy => vertical_mem hc hx hy
  have hu : ∀ t, up l 0 (1 / 4) t ∈ X :=
    up_mem (convex_Icc 0 (1 / 4 : ℝ)) (by norm_num) (by norm_num) fun t y hy => hA _ (hl t) y hy
  refine (jPath_levelLoop le_rfl (by norm_num) (by norm_num) (by norm_num) hc hA hl).trans ?_
  have e0 : up (Path.refl (-1 : ℂ)) 0 0 = Path.refl _ :=
    Path.ext (funext fun t => by simp [up_apply])
  have e : up ((l.trans (Path.refl _)).trans (Path.refl _)) 0 1 =
      ((up l 0 (1 / 4)).trans (up (Path.refl (-1 : ℂ)) (1 / 4) (1 / 2))).trans
        (up (Path.refl (-1 : ℂ)) (1 / 2) 1) := by
    refine Path.ext (funext fun t => ?_)
    simp only [up_apply, Path.trans_apply]
    split_ifs <;> exact Prod.ext rfl (by ring)
  rw [e0, e]
  refine Path.HomotopicIn.trans ((Path.HomotopicIn.refl_trans hu).hcomp
    (up_refl_trans_homotopicIn (convex_Icc (0 : ℝ) 1) hc (h₁ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).symm) ?_
  exact (Path.HomotopicIn.assoc hu (hv (by norm_num) (by norm_num))
    (hv (by norm_num) (by norm_num))).symm

/-- A loop high on the path, in standard form. -/
theorem jPath_top {A : Set ℂ} (hc : ∀ y ∈ Icc (0 : ℝ) 1, ((-1 : ℂ), y) ∈ X)
    (hA : ∀ z ∈ A, ∀ y ∈ Icc (1 / 2 : ℝ) 1, (z, y) ∈ X) {l : Path (-1 : ℂ) (-1)}
    (hl : ∀ t, l t ∈ A) :
    (jPath (levelLoop (1 / 20) (3 / 4) l)).HomotopicIn X
      (up (((Path.refl _).trans (Path.refl _)).trans l) 0 1) := by
  have hu : ∀ t, up l (1 / 2) 1 t ∈ X :=
    up_mem (convex_Icc (1 / 2 : ℝ) 1) (by norm_num) (by norm_num) fun t y hy => hA _ (hl t) y hy
  refine (jPath_levelLoop (by norm_num) (by norm_num) (by norm_num) le_rfl hc hA hl).trans ?_
  have e1 : up (Path.refl (-1 : ℂ)) 1 1 = Path.refl _ :=
    Path.ext (funext fun t => by simp [up_apply])
  have e : up (((Path.refl _).trans (Path.refl _)).trans l) 0 1 =
      ((up (Path.refl (-1 : ℂ)) 0 (1 / 4)).trans (up (Path.refl (-1 : ℂ)) (1 / 4) (1 / 2))).trans
        (up l (1 / 2) 1) := by
    refine Path.ext (funext fun t => ?_)
    simp only [up_apply, Path.trans_apply]
    split_ifs <;> exact Prod.ext rfl (by ring)
  rw [e1, e]
  refine (Path.HomotopicIn.trans_refl (Path.trans_mem
    (vertical_mem hc (by norm_num) (by norm_num)) hu)).trans ?_
  exact ((up_refl_trans_homotopicIn (convex_Icc (0 : ℝ) 1) hc (by norm_num) (by norm_num)
    (by norm_num)).symm).hcomp (Path.HomotopicIn.refl hu)

/-! ### Moving the strand -/

/-- An affine relation between paths passes to concatenations. -/
theorem affine_trans {a b c : ℂ × ℝ} {α β : ℝ} {p q r : Path a b} {p' q' r' : Path b c}
    (h : ∀ s, α • p s + β • q s = r s) (h' : ∀ s, α • p' s + β • q' s = r' s) (t : I) :
    α • p.trans p' t + β • q.trans q' t = r.trans r' t := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- Between two twist parameters the zigzag moves on straight lines. -/
theorem zigzag_affine (γ : Path Complex.I Complex.I) {α β : ℝ} (h : α + β = 1) (t : I) :
    α • zigzag 1 γ t + β • zigzag 0 γ t = zigzag α γ t := by
  have hid : ∀ {a b : ℂ × ℝ} (p : Path a b) s, α • p s + β • p s = p s := fun p s => by
    rw [← add_smul, h, one_smul]
  refine affine_trans (affine_trans (hid _) (affine_trans (affine_trans (affine_trans
    (affine_trans (fun s => ?_) (hid _)) (hid _)) (hid _)) (hid _))) (hid _) t
  simp only [up_apply, band_apply, one_smul, zero_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero]
  exact Prod.ext rfl (by rw [← add_smul, h, one_smul])

/-- Outside the twist band the zigzags agree. -/
theorem zigzag_eq_of_height (u : ℝ) (γ : Path Complex.I Complex.I) (t : I)
    (h : (zigzag u γ t).2 ≤ 34 / 100 ∨ 39 / 100 ≤ (zigzag u γ t).2) :
    zigzag u γ t = zigzag 0 γ t := by
  revert h
  simp only [zigzag, fold, Path.trans_apply]
  split_ifs
  all_goals
    first
    | exact fun _ => rfl
    | (simp only [up_apply, band_apply, zero_smul]
       intro h
       refine Prod.ext ?_ rfl
       rcases h with h | h
       · rw [clamp_of_le_zero (by linarith)]
         simp [twist_zero]
       · rw [clamp_of_one_le (by linarith)]
         simp [twist_one_origin])

/-- A point of the path over `-1` is off the moving strand. -/
theorem switch_mem (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)}
    (hq : ∀ t, q t ∈ offSpace D (zigzag 0 γ))
    (hlev : ∀ t, (q t).1 = -1 ∨ (q t).2 ≤ 34 / 100 ∨ 39 / 100 ≤ (q t).2) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (t : I) : zigzag u γ t ∈ offSpace D q := by
  obtain ⟨hz, hy⟩ := zigzag_spec hD hγD hγ hu0 hu1 t
  refine ⟨⟨hz.1, hy⟩, ?_⟩
  rintro ⟨s, e⟩
  rcases hlev s with h | h
  · rw [e] at h
    exact hz.2 h
  · rw [e] at h
    exact (hq s).2 ⟨t, (zigzag_eq_of_height u γ t h).symm.trans e.symm⟩

/-- **Untwisting the zigzag.** -/
theorem zigzag_switch (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)}
    (hq : ∀ t, q t ∈ offSpace D (zigzag 0 γ))
    (hlev : ∀ t, (q t).1 = -1 ∨ (q t).2 ≤ 34 / 100 ∨ 39 / 100 ≤ (q t).2) :
    (zigzag 1 γ).HomotopicIn (offSpace D q) (zigzag 0 γ) := by
  refine Path.HomotopicIn.of_segment fun t => ?_
  rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
  rw [zigzag_affine γ hαβ]
  exact switch_mem hD hγD hγ hq hlev hα (by linarith) t

/-- The untwisted zigzag and its straightened form differ in height only, and only in the fold. -/
theorem zigzag_straight_cases (γ : Path Complex.I Complex.I) (t : I) :
    (zigzag 0 γ t).1 = (straightened γ t).1 ∧
      ((zigzag 0 γ t).2 = (straightened γ t).2 ∨
        (zigzag 0 γ t).2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
          (straightened γ t).2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) := by
  simp only [zigzag, straightened, up_apply, Path.trans_apply]
  split_ifs with h h'
  · exact ⟨rfl, Or.inl (by ring)⟩
  · refine ⟨fold_fst γ _, Or.inr ⟨fold_height 0 γ _, ?_⟩⟩
    constructor <;> linarith
  · exact ⟨rfl, Or.inl (by ring)⟩

/-- The straightened strand stays in the allowed set. -/
theorem straightened_spec (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) (t : I) :
    straightened γ t ∈ (D \ {-1}) ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← (zigzag_straight_cases γ t).1]
    exact (zigzag_spec hD hγD hγ le_rfl zero_le_one t).1
  · rw [straightened_apply]
    exact t.2

/-- **Straightening the untwisted zigzag.** -/
theorem zigzag_straighten (hD : Metric.ball (0 : ℂ) 4 ⊆ D) (hγD : ∀ t, γ t ∈ D)
    (hγ : ∀ t, 13 / 10 ≤ ‖γ t + 1‖) {q : Path (((-1 : ℂ), (0 : ℝ))) (-1, 1)}
    (hq : ∀ t, q t ∈ offSpace D (zigzag 0 γ))
    (hlev : ∀ t, (q t).1 = -1 ∨ (q t).2 < 1 / 4 ∨ 1 / 2 < (q t).2) :
    (zigzag 0 γ).HomotopicIn (offSpace D q) (straightened γ) := by
  refine homotopicIn_of_fst_eq (fun t => (zigzag_straight_cases γ t).1) fun t y hy => ?_
  obtain ⟨hz, hh⟩ := zigzag_spec hD hγD hγ le_rfl zero_le_one t
  obtain ⟨he, hcase⟩ := zigzag_straight_cases γ t
  refine ⟨⟨hz.1, segment_mem_Icc hh (straightened_spec hD hγD hγ t).2 hy⟩, ?_⟩
  rintro ⟨s, e⟩
  rcases hcase with hc | ⟨hc, hc'⟩
  · rw [← hc, segment_same, mem_singleton_iff] at hy
    subst hy
    exact (hq s).2 ⟨t, e.symm⟩
  · obtain ⟨hy0, hy1⟩ := segment_mem_Icc hc hc' hy
    rcases hlev s with h | h | h <;> rw [e] at h
    · exact hz.2 h
    all_goals linarith

end LinkHomotopy.Relation

end
