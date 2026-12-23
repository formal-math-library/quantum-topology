/-
The square of a path and a motion.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Moved
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Path
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Commuting squares of moved paths

A transversal path of a family and a motion give a square: first move the link at the start and
follow the moved path, or follow the path and move the link at the end.  The two ways are homotopic
through transversal paths of the moved family, so a link homology sees one map.

## Main results

* `Lasagna.GlTwo.ramp`: the time profile of a motion.
* `Lasagna.GlTwo.isotopicB_moved_square_along`: the square commutes up to isotopy.
* `Lasagna.GlTwo.SpaceTheory.map_moved_square`: the square commutes, also, by
  `SpaceTheory.map_moved_square_along`, when the motion runs with the time.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A time profile that rests at `0` until `1 / 3` and at `1` from `2 / 3` on. -/
def ramp (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem ramp_of_le {t : ℝ} (h : t ≤ 1 / 3) : ramp t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem ramp_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : ramp t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

@[simp] theorem ramp_zero : ramp 0 = 0 := ramp_of_le (by norm_num)

@[simp] theorem ramp_one : ramp 1 = 1 := ramp_of_ge (by norm_num)

theorem ramp_mem (t : ℝ) : ramp t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem pathJoin_prodMk {P Q : Type*} (a a' : ℝ → P) (b b' : ℝ → Q) :
    pathJoin (fun t => (a t, b t)) (fun t => (a' t, b' t)) =
      fun t => (pathJoin a a' t, pathJoin b b' t) := by
  funext t
  unfold pathJoin
  split_ifs <;> rfl

theorem pathJoin_mem {P : Type*} {s : Set P} {a a' : ℝ → P} (ha : ∀ t, a t ∈ s)
    (ha' : ∀ t, a' t ∈ s) (t : ℝ) : pathJoin a a' t ∈ s := by
  unfold pathJoin
  split_ifs
  exacts [ha _, ha' _]

theorem pathJoin_zero {P : Type*} (a a' : ℝ → P) : pathJoin a a' 0 = a 0 := by
  simp [pathJoin]

theorem pathJoin_one {P : Type*} (a a' : ℝ → P) : pathJoin a a' 1 = a' 1 := by
  norm_num [pathJoin]

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}

/-- Both ends of a transversal path are regular. -/
theorem IsTransversal.isRegular_ends {τ : ℝ → Q} (h : W.IsTransversal τ) :
    W.IsRegular (τ 0) ∧ W.IsRegular (τ 1) := by
  obtain ⟨ε, hε, hb, ht⟩ := h.2.1
  constructor
  · refine h.isRegular ?_
    have he : τ =ᶠ[𝓝 0] fun _ => τ 0 := eventually_of_mem (Iio_mem_nhds hε) hb
    rw [he.deriv_eq, deriv_const]
  · refine h.isRegular ?_
    have he : τ =ᶠ[𝓝 1] fun _ => τ 1 :=
      eventually_of_mem (Ioi_mem_nhds (show 1 - ε < 1 by linarith)) ht
    rw [he.deriv_eq, deriv_const]

variable {G : Motion} {D : Set ℝ} {hD : IsOpen D}
  {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- The path at a fixed time of the motion is transversal. -/
theorem isTransversal_moved_const {T : ℝ → Q} (hT : W.IsTransversal T) {u : ℝ} (hu : u ∈ D) :
    (moved W G D hD hA).IsTransversal fun t => (u, T t) :=
  isTransversal_moved hT contDiff_const ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ fun _ => hu

/-- The path of a motion over a regular parameter is transversal. -/
theorem isTransversal_moved_ramp {q : Q} (hq : W.IsRegular q) (h01 : Icc 0 1 ⊆ D) :
    (moved W G D hD hA).IsTransversal fun t => (ramp t, q) :=
  isTransversal_moved hq.isTransversal_const contDiff_ramp
    ⟨1 / 3, by norm_num, fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
    fun t => h01 (ramp_mem t)

end LevelFamily

open LevelFamily

variable {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {G : Motion} {D : Set ℝ}
  {hD : IsOpen D} {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- **The square of a path and a motion that runs with the time commutes up to isotopy.** -/
theorem isotopicB_moved_square_along {C : Set ℝ} (hC : Convex ℝ C) (hCD : C ⊆ D)
    (h0C : (0 : ℝ) ∈ C) (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y) {τ : ℝ → Q}
    (hτ : W.IsTransversal τ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrest : ∃ ε > 0, (∀ t < ε, r t = r 0) ∧ ∀ t > 1 - ε, r t = r 1) (hrC : ∀ t, r t ∈ C)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM' : (moved W G D hD hA).IsLevelLink (r 1, τ 1) M')
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (r t, τ t)) S')
    {PL : Knot.LinkCobordism L.2 L'.2}
    (hPL : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 0, τ 0)) PL)
    {PM : Knot.LinkCobordism M.2 M'.2}
    (hPM : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 1, τ 1)) PM) :
    (PL.stack (S'.stack (Knot.LinkCobordism.cylinder M'.2))).IsotopicB
      ((Knot.LinkCobordism.cylinder L.2).stack (S.stack PM)) := by
  set W' := moved W G D hD hA
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hz : (0 : ℝ) ∈ D := hCD h0C
  have hscale : ∀ (b : ℝ), b ∈ C → ∀ t, ramp t * b ∈ C := fun b hb t => by
    simpa using hC h0C hb (sub_nonneg.2 (ramp_mem t).2) (ramp_mem t).1 (sub_add_cancel 1 (ramp t))
  have tramp : ∀ {q}, W.IsRegular q → ∀ b ∈ C, W'.IsTransversal fun t => (ramp t * b, q) :=
    fun {q} hq b hb => isTransversal_moved hq.isTransversal_const
      (contDiff_ramp.mul contDiff_const) ⟨1 / 3, by norm_num,
        fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
        fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
      fun t => hCD (hscale b hb t)
  have tS : W'.IsTransversal fun t => (0, τ t) := isTransversal_moved_const hτ hz
  have tS' : W'.IsTransversal fun t => (r t, τ t) :=
    isTransversal_moved hτ hr hrest fun t => hCD (hrC t)
  have tPL : W'.IsTransversal fun t => (ramp t * r 0, τ 0) := tramp hr0 _ (hrC 0)
  have tPM : W'.IsTransversal fun t => (ramp t * r 1, τ 1) := tramp hr1 _ (hrC 1)
  have t0 : W'.IsTransversal fun _ => ((0 : ℝ), τ 0) :=
    isTransversal_moved_const hr0.isTransversal_const hz
  have hr1' : W'.IsRegular (r 1, τ 1) := tS'.isRegular_ends.2
  have hS₀ : W'.IsPathCobordism (fun t => (0, τ t)) S :=
    hS.congr hτ tS (agreeAlong_moved_zero h0 hz hτ.1 hτ.2.2.1)
  have hC₀ : W'.IsPathCobordism (fun _ => ((0 : ℝ), τ 0)) (L := L) (M := L)
      (Knot.LinkCobordism.cylinder L.2) :=
    (isPathCobordism_cylinder hr0 hL).congr hr0.isTransversal_const t0
      (agreeAlong_moved_zero h0 hz contDiff_const fun _ => hr0.1)
  have hC₁ : W'.IsPathCobordism (fun _ => (r 1, τ 1)) (L := M') (M := M')
      (Knot.LinkCobordism.cylinder M'.2) := isPathCobordism_cylinder hr1' hM'
  have tA' : W'.IsTransversal (pathJoin (fun t => (r t, τ t)) fun _ => (r 1, τ 1)) :=
    tS'.join hr1'.isTransversal_const rfl
  have tA := tPL.join tA' (by rw [pathJoin_zero, ramp_one, one_mul])
  have hA₁ := hPL.stack (hS'.stack hC₁ tS' hr1'.isTransversal_const rfl) tPL tA'
    (by rw [pathJoin_zero, ramp_one, one_mul])
  have tB' : W'.IsTransversal (pathJoin (fun t => (0, τ t)) fun t => (ramp t * r 1, τ 1)) :=
    tS.join tPM (by rw [ramp_zero, zero_mul])
  have hB₁ := hC₀.stack (hS₀.stack hPM tS tPM (by rw [ramp_zero, zero_mul])) t0 tB'
    (by rw [pathJoin_zero])
  have tB := t0.join tB' (by rw [pathJoin_zero])
  set r₀ := pathJoin (fun t => ramp t * r 0) (pathJoin r fun _ => r 1)
  set r₁ := pathJoin (fun _ => (0 : ℝ)) (pathJoin (fun _ => (0 : ℝ)) fun t => ramp t * r 1)
  set T := pathJoin (fun _ => τ 0) (pathJoin τ fun _ => τ 1)
  have eA : pathJoin (fun t => (ramp t * r 0, τ 0))
      (pathJoin (fun t => (r t, τ t)) fun _ => (r 1, τ 1)) = fun t => (r₀ t, T t) := by
    rw [pathJoin_prodMk r (fun _ => r 1) τ fun _ => τ 1,
      pathJoin_prodMk (fun t => ramp t * r 0) _ (fun _ => τ 0)]
  have eB : pathJoin (fun _ => ((0 : ℝ), τ 0))
      (pathJoin (fun t => ((0 : ℝ), τ t)) fun t => (ramp t * r 1, τ 1)) = fun t => (r₁ t, T t) := by
    rw [pathJoin_prodMk (fun _ => (0 : ℝ)) (fun t => ramp t * r 1) τ fun _ => τ 1,
      pathJoin_prodMk (fun _ => (0 : ℝ)) _ (fun _ => τ 0)]
  rw [eA] at tA hA₁
  rw [eB] at tB hB₁
  have hT : W.IsTransversal T := hr0.isTransversal_const.join
    (hτ.join hr1.isTransversal_const rfl) (by rw [pathJoin_zero])
  have hm₀ : ∀ t, r₀ t ∈ C :=
    pathJoin_mem (hscale _ (hrC 0)) (pathJoin_mem hrC fun _ => hrC 1)
  have hm₁ : ∀ t, r₁ t ∈ C :=
    pathJoin_mem (fun _ => h0C) (pathJoin_mem (fun _ => h0C) (hscale _ (hrC 1)))
  have hs₀ : ContDiff ℝ ∞ r₀ := tA.1.fst
  have hs₁ : ContDiff ℝ ∞ r₁ := tB.1.fst
  obtain ⟨ε₀, hε₀, hb₀, ht₀⟩ := tA.2.1
  obtain ⟨ε₁, hε₁, hb₁, ht₁⟩ := tB.2.1
  have e00 : r₀ 0 = r₁ 0 := by simp [r₀, r₁, pathJoin_zero]
  have e01 : r₀ 1 = r₁ 1 := by simp [r₀, r₁, pathJoin_one]
  have hb : ∀ t < min ε₀ ε₁, r₀ t = r₀ 0 ∧ r₁ t = r₀ 0 ∧ T t = T 0 := fun t h =>
    ⟨congrArg Prod.fst (hb₀ t (h.trans_le (min_le_left _ _))),
      (congrArg Prod.fst (hb₁ t (h.trans_le (min_le_right _ _)))).trans e00.symm,
      congrArg Prod.snd (hb₀ t (h.trans_le (min_le_left _ _)))⟩
  have ht : ∀ t > 1 - min ε₀ ε₁, r₀ t = r₀ 1 ∧ r₁ t = r₀ 1 ∧ T t = T 1 := fun t h =>
    ⟨congrArg Prod.fst (ht₀ t (by linarith [min_le_left ε₀ ε₁])),
      (congrArg Prod.fst (ht₁ t (by linarith [min_le_right ε₀ ε₁]))).trans e01.symm,
      congrArg Prod.snd (ht₀ t (by linarith [min_le_left ε₀ ε₁]))⟩
  set H : ℝ → ℝ → ℝ × Q := fun u t => ((1 - u) * r₀ t + u * r₁ t, T t)
  have hH0 : H 0 = fun t => (r₀ t, T t) := funext fun t => by simp [H]
  have hH1 : H 1 = fun t => (r₁ t, T t) := funext fun t => by simp [H]
  exact isotopicB_of_homotopy (W := W') (H := H)
    ((((contDiff_const.sub contDiff_fst).mul (hs₀.comp contDiff_snd)).add
      (contDiff_fst.mul (hs₁.comp contDiff_snd))).prodMk (hT.1.comp contDiff_snd))
    (fun u hu => isTransversal_moved hT
      ((contDiff_const.mul hs₀).add (contDiff_const.mul hs₁))
      ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t h => by
        obtain ⟨a, b, -⟩ := hb t h
        rw [a, b, ← e00], fun t h => by
        obtain ⟨a, b, -⟩ := ht t h
        rw [a, b, ← e01]⟩
      fun t => hCD (hC (hm₀ t) (hm₁ t) (by linarith [hu.2]) hu.1 (by ring)))
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun u t => ⟨fun h => by
      obtain ⟨a, b, c⟩ := hb t h
      simp only [H, a, b, c]
      congr 1
      ring, fun h => by
      obtain ⟨a, b, c⟩ := ht t h
      simp only [H, a, b, c]
      congr 1
      ring⟩⟩ _ _ (hH0 ▸ hA₁) (hH1 ▸ hB₁)

/-- **The square of a path and a motion that runs with the time commutes.** -/
theorem SpaceTheory.map_moved_square_along {C : Set ℝ} (hC : Convex ℝ C) (hCD : C ⊆ D)
    (h0C : (0 : ℝ) ∈ C) (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y) {τ : ℝ → Q}
    (hτ : W.IsTransversal τ) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    (hrest : ∃ ε > 0, (∀ t < ε, r t = r 0) ∧ ∀ t > 1 - ε, r t = r 1) (hrC : ∀ t, r t ∈ C)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM' : (moved W G D hD hA).IsLevelLink (r 1, τ 1) M')
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (r t, τ t)) S')
    {PL : Knot.LinkCobordism L.2 L'.2}
    (hPL : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 0, τ 0)) PL)
    {PM : Knot.LinkCobordism M.2 M'.2}
    (hPM : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t * r 1, τ 1)) PM) (h : ℤ) :
    A.map S' h ∘ₗ A.map PL h = A.map PM h ∘ₗ A.map S h := by
  have hmap := congrFun (A.map_isotopic' _ _
    (isotopicB_moved_square_along hC hCD h0C h0 hτ hr hrest hrC hL hM' hS hS' hPL hPM)) h
  simp only [A.map_stack', A.map_cylinder', LinearMap.id_comp, LinearMap.comp_id] at hmap
  exact hmap

/-- **The square of a path and a motion commutes.** -/
theorem SpaceTheory.map_moved_square (h01 : Icc 0 1 ⊆ D)
    (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y) {τ : ℝ → Q} (hτ : W.IsTransversal τ)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM' : (moved W G D hD hA).IsLevelLink (1, τ 1) M')
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (moved W G D hD hA).IsPathCobordism (fun t => (1, τ t)) S')
    {PL : Knot.LinkCobordism L.2 L'.2}
    (hPL : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t, τ 0)) PL)
    {PM : Knot.LinkCobordism M.2 M'.2}
    (hPM : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t, τ 1)) PM) (h : ℤ) :
    A.map S' h ∘ₗ A.map PL h = A.map PM h ∘ₗ A.map S h :=
  A.map_moved_square_along (convex_Icc 0 1) h01 (left_mem_Icc.2 zero_le_one) h0 hτ contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => right_mem_Icc.2 zero_le_one) hL hM' hS
    hS' (by simpa using hPL) (by simpa using hPM) h

end Lasagna.GlTwo

end
