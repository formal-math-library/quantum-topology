/-
Maps of segments in a convex set of regular parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Families

/-!
# Segments of regular parameters

Over a convex set that a smooth map sends to regular parameters, the map of a rested path depends
only on its ends, because the straight homotopy stays regular.  So the maps of rested segments
form a transitive system of comparisons.

## Main results

* `LevelFamily.segPath`: the rested segment.
* `SpaceTheory.pathMap_eq_of_convex`: paths in a convex set with common rests have one map.
* `SpaceTheory.segMap`, `SpaceTheory.segMap_self`, `SpaceTheory.segMap_segMap`,
  `SpaceTheory.segMap_zero_one`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

namespace LevelFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The segment from `x` to `y` run along the rested profile. -/
def segPath (x y : V) (u : ℝ) : V := x + restProfile u • (y - x)

theorem segPath_of_le (x y : V) {u : ℝ} (hu : u ≤ 1 / 8) : segPath x y u = x := by
  simp [segPath, restProfile_of_le hu]

theorem segPath_of_ge (x y : V) {u : ℝ} (hu : 7 / 8 ≤ u) : segPath x y u = y := by
  simp [segPath, restProfile_of_ge hu]

@[simp]
theorem segPath_zero (x y : V) : segPath x y 0 = x := segPath_of_le x y (by norm_num)

@[simp]
theorem segPath_one (x y : V) : segPath x y 1 = y := segPath_of_ge x y (by norm_num)

theorem segPath_mem {C : Set V} (hC : Convex ℝ C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (u : ℝ) :
    segPath x y u ∈ C :=
  hC.add_smul_sub_mem hx hy (restProfile_mem_Icc u)

theorem contDiff_segPath (x y : V) : ContDiff ℝ ∞ (segPath x y) :=
  contDiff_const.add (contDiff_restProfile.smul contDiff_const)

theorem segPath_rested {Y : Type*} (f : V → Y) (x y : V) :
    ∃ ε > 0, (∀ u < ε, f (segPath x y u) = f (segPath x y 0)) ∧
      ∀ u > 1 - ε, f (segPath x y u) = f (segPath x y 1) :=
  ⟨1 / 8, by norm_num, fun u hu => by rw [segPath_zero, segPath_of_le x y hu.le],
    fun u hu => by rw [segPath_one, segPath_of_ge x y (by linarith)]⟩

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {F : V → Q}
  {C : Set V}

theorem isTransversal_segPath (hF : ContDiff ℝ ∞ F) (hC : Convex ℝ C)
    (hreg : ∀ z ∈ C, W.IsRegular (F z)) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    W.IsTransversal fun u => F (segPath x y u) :=
  isTransversal_of_isRegular (hF.comp (contDiff_segPath x y)) (segPath_rested F x y)
    fun u => hreg _ (segPath_mem hC hx hy u)

end LevelFamily

namespace SpaceTheory

open LevelFamily (segPath segPath_zero segPath_one segPath_of_le segPath_of_ge segPath_mem
  contDiff_segPath isTransversal_segPath)

variable {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → Q} {C : Set V} {L M N : SpaceLink}

/-- **Paths in a convex set of regular parameters with common rests have one map.**  The paths
are given as images of paths of the set. -/
theorem pathMap_eq_of_convex (hF : ContDiff ℝ ∞ F) (hC : Convex ℝ C)
    (hreg : ∀ z ∈ C, W.IsRegular (F z)) {γ₀ γ₁ : ℝ → Q} {σ₀ σ₁ : ℝ → V}
    (hσ₀ : ContDiff ℝ ∞ σ₀) (hσ₁ : ContDiff ℝ ∞ σ₁) (hm₀ : ∀ t, σ₀ t ∈ C) (hm₁ : ∀ t, σ₁ t ∈ C)
    (e₀ : ∀ t, γ₀ t = F (σ₀ t)) (e₁ : ∀ t, γ₁ t = F (σ₁ t))
    (hends : ∃ ε > 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t,
      (t < ε → F (σ₀ t + r • (σ₁ t - σ₀ t)) = F (σ₀ 0)) ∧
        (1 - ε < t → F (σ₀ t + r • (σ₁ t - σ₀ t)) = F (σ₀ 1)))
    (h₀ : W.IsTransversal γ₀) (h₁ : W.IsTransversal γ₁) (hL₀ : W.IsLevelLink (γ₀ 0) L)
    (hM₀ : W.IsLevelLink (γ₀ 1) M) (hL₁ : W.IsLevelLink (γ₁ 0) L)
    (hM₁ : W.IsLevelLink (γ₁ 1) M) (n : ℤ) :
    A.pathMap h₀ hL₀ hM₀ n = A.pathMap h₁ hL₁ hM₁ n := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism h₀ hL₀ hM₀
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism h₁ hL₁ hM₁
  rw [A.pathMap_eq _ _ _ hS, A.pathMap_eq _ _ _ hS']
  obtain ⟨ε, hε, he⟩ := hends
  set H : ℝ → ℝ → Q := fun u t => F (σ₀ t + restProfile u • (σ₁ t - σ₀ t))
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => H q.1 q.2 :=
    hF.comp ((hσ₀.comp contDiff_snd).add ((contDiff_restProfile.comp contDiff_fst).smul
      ((hσ₁.comp contDiff_snd).sub (hσ₀.comp contDiff_snd))))
  have hends : ∀ u t, (t < ε → H u t = H 0 0) ∧ (1 - ε < t → H u t = H 0 1) := by
    intro u t
    have h00 : H 0 0 = F (σ₀ 0) := by simp [H, restProfile_of_le]
    have h01 : H 0 1 = F (σ₀ 1) := by simp [H, restProfile_of_le]
    rw [h00, h01]
    exact he _ (restProfile_mem_Icc u) t
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u) := fun u _ => by
    refine LevelFamily.isTransversal_of_isRegular (hH.comp (contDiff_const.prodMk contDiff_id))
      ⟨ε, hε, fun t ht => ?_, fun t ht => ?_⟩
      fun t => hreg _ (hC.add_smul_sub_mem (hm₀ t) (hm₁ t) (restProfile_mem_Icc u))
    · exact ((hends u t).1 ht).trans ((hends u 0).1 hε).symm
    · exact ((hends u t).2 ht).trans ((hends u 1).2 (sub_lt_self 1 hε)).symm
  have hH0 : H 0 = γ₀ := funext fun t => by simp [H, restProfile_of_le, e₀]
  have hH1 : H 1 = γ₁ := funext fun t => by
    simp [H, e₁, restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]
  exact congrFun (A.map_isotopic' S S' (LevelFamily.isotopicB_of_homotopy hH hW
    ⟨ε, hε, hends⟩ S S' (hH0 ▸ hS) (hH1 ▸ hS'))) n

variable {x y z : V}

/-- The map of the rested segment between two parameters of a convex regular set. -/
def segMap (hF : ContDiff ℝ ∞ F) (hC : Convex ℝ C) (hreg : ∀ z ∈ C, W.IsRegular (F z))
    (hx : x ∈ C) (hy : y ∈ C) (hL : W.IsLevelLink (F x) L) (hM : W.IsLevelLink (F y) M) (n : ℤ) :
    A.space L n →ₗ[k] A.space M n :=
  A.pathMap (isTransversal_segPath hF hC hreg hx hy) (by simpa using hL) (by simpa using hM) n

/-- The segment at one parameter gives the identity. -/
@[simp]
theorem segMap_self (hF : ContDiff ℝ ∞ F) (hC : Convex ℝ C)
    (hreg : ∀ z ∈ C, W.IsRegular (F z)) (hx : x ∈ C) (hL : W.IsLevelLink (F x) L) (n : ℤ) :
    A.segMap hF hC hreg hx hx hL hL n = LinearMap.id := by
  rw [segMap, A.pathMap_eq_of_convex hF hC hreg (γ₁ := fun _ => F x) (contDiff_segPath x x)
    contDiff_const (segPath_mem hC hx hx) (fun _ => hx) (fun _ => rfl) (fun _ => rfl)
    ⟨1, one_pos, fun r _ t => by simp [segPath]⟩ _ (hreg x hx).isTransversal_const _ _ hL hL]
  exact A.pathMap_const (hreg x hx) hL n

/-- **Segments compose.** -/
theorem segMap_segMap (hF : ContDiff ℝ ∞ F) (hC : Convex ℝ C)
    (hreg : ∀ z ∈ C, W.IsRegular (F z)) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hL : W.IsLevelLink (F x) L) (hM : W.IsLevelLink (F y) M) (hN : W.IsLevelLink (F z) N)
    (n : ℤ) : A.segMap hF hC hreg hy hz hM hN n ∘ₗ A.segMap hF hC hreg hx hy hL hM n =
      A.segMap hF hC hreg hx hz hL hN n := by
  have T₁ := isTransversal_segPath hF hC hreg hx hy
  have T₂ := isTransversal_segPath hF hC hreg hy hz
  have he : F (segPath x y 1) = F (segPath y z 0) := by simp
  set γ₀ := pathJoin (fun u => F (segPath x y u)) fun u => F (segPath y z u)
  let σ : ℝ → V := fun t =>
    x + restProfile (2 * t) • (y - x) + restProfile (2 * t - 1) • (z - y)
  have hσ : ContDiff ℝ ∞ σ :=
    (contDiff_const.add ((contDiff_restProfile.comp (contDiff_const.mul contDiff_id)).smul
      contDiff_const)).add ((contDiff_restProfile.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const)
  have hcase : ∀ t, (t ≤ 1 / 2 → σ t = segPath x y (2 * t - 0)) ∧
      (1 / 2 ≤ t → σ t = segPath y z (2 * t - 1)) := by
    refine fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · simp [σ, segPath, restProfile_of_le (show 2 * t - 1 ≤ 1 / 8 by linarith)]
    · simp [σ, segPath, restProfile_of_ge (show 7 / 8 ≤ 2 * t by linarith)]
  have hσC : ∀ t, σ t ∈ C := fun t => by
    rcases le_total t (1 / 2) with ht | ht
    · rw [(hcase t).1 ht]; exact segPath_mem hC hx hy _
    · rw [(hcase t).2 ht]; exact segPath_mem hC hy hz _
  have e₀ : ∀ t, γ₀ t = F (σ t) := fun t => by
    simp only [γ₀, pathJoin]
    split_ifs with ht
    · rw [(hcase t).1 ht]
    · rw [(hcase t).2 (le_of_not_ge ht)]
  have hlow : ∀ t, t < 1 / 16 → σ t = x := fun t ht => by
    rw [(hcase t).1 (by linarith), segPath_of_le x y (by linarith)]
  have hhigh : ∀ t, 1 - 1 / 16 < t → σ t = z := fun t ht => by
    rw [(hcase t).2 (by linarith), segPath_of_ge y z (by linarith)]
  have hj0 : pathJoin (fun u => F (segPath x y u)) (fun u => F (segPath y z u)) 0 = F x :=
    (e₀ 0).trans (congrArg F (hlow 0 (by norm_num)))
  have hj1 : pathJoin (fun u => F (segPath x y u)) (fun u => F (segPath y z u)) 1 = F z :=
    (e₀ 1).trans (congrArg F (hhigh 1 (by norm_num)))
  rw [segMap, segMap, segMap,
    ← A.pathMap_join T₁ T₂ he (by simpa using hL) (by simpa using hM) (by simpa using hN)
      (by rwa [hj0]) (by rwa [hj1])]
  refine A.pathMap_eq_of_convex hF hC hreg hσ (contDiff_segPath x z) hσC (segPath_mem hC hx hz)
    e₀ (fun _ => rfl) ⟨1 / 16, by norm_num, fun r _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    _ _ _ _ _ _ n
  · rw [hlow t ht, segPath_of_le x z (by linarith), hlow 0 (by norm_num)]
    simp
  · rw [hhigh t ht, segPath_of_ge x z (by linarith), hhigh 1 (by norm_num)]
    simp

/-- For a path that rests near the ends the segment from `0` to `1` has the map of the path. -/
theorem segMap_zero_one {G : ℝ → Q} (hG : ContDiff ℝ ∞ G) (hreg : ∀ s, W.IsRegular (G s))
    (h : W.IsTransversal G) (hL : W.IsLevelLink (G 0) L) (hM : W.IsLevelLink (G 1) M) (n : ℤ) :
    A.segMap hG convex_univ (fun s _ => hreg s) (mem_univ 0) (mem_univ 1) hL hM n =
      A.pathMap h hL hM n := by
  obtain ⟨ε, hε, h0, h1⟩ := h.2.1
  refine A.pathMap_eq_of_convex hG convex_univ (fun s _ => hreg s) (contDiff_segPath 0 1)
    contDiff_id (fun _ => mem_univ _) (fun _ => mem_univ _) (fun _ => rfl) (fun _ => rfl)
    ⟨min ε (1 / 8), lt_min hε (by norm_num), fun r hr t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    _ h _ _ hL hM n
  · rw [segPath_of_le _ _ (ht.trans_le (min_le_right _ _)).le, segPath_zero, id]
    refine h0 _ ?_
    rcases le_total t 0 with h' | h' <;>
      simp only [sub_zero, zero_add, smul_eq_mul] <;>
      nlinarith [hr.1, hr.2, ht.trans_le (min_le_left ε (1 / 8))]
  · have ht' : 7 / 8 ≤ t := by linarith [min_le_right ε (1 / 8 : ℝ)]
    rw [segPath_of_ge _ _ ht', segPath_one, id]
    refine h1 _ ?_
    rcases le_total t 1 with h' | h' <;> simp only [smul_eq_mul] <;>
      nlinarith [hr.1, hr.2, min_le_left ε (1 / 8 : ℝ)]

end SpaceTheory

end Lasagna.GlTwo

end
