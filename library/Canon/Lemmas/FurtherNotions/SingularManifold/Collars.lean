import Canon.Lemmas.FurtherNotions.SingularManifold.Push
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Commuting collars

A smooth manifold with finitely many functions `h i > 0`, the distances from the walls of a cut-open
form, and maps that put one of the small distances to a given value and commute.  The points can be
moved away from all walls at once (`exists_isPush`).
-/

open Real Set Function Filter Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

variable (d : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  {ι : Type*}

/-- Commuting collars of width `4 a`: for every `i` a distance `h i > 0` and a map `σ i` that puts
the distance, when it is less than the width, to a given value, and leaves the others. -/
structure IsCollared (a : ℝ) (h : ι → S → ℝ) (σ : ι → ℝ × S → S) : Prop where
  pos : 0 < a
  height_pos : ∀ i x, 0 < h i x
  continuous_height : ∀ i, Continuous (h i)
  smooth_height : ∀ i, ContMDiffOn (𝓡 d) 𝓘(ℝ) ∞ (h i) {x | h i x < 4 * a}
  smooth_slide : ∀ i, ContMDiffOn (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) ∞ (σ i)
    {q | (0 < q.1 ∧ q.1 < 4 * a) ∧ h i q.2 < 4 * a}
  slide_height : ∀ i x, h i x < 4 * a → σ i (h i x, x) = x
  height_slide : ∀ i x r, h i x < 4 * a → 0 < r → r < 4 * a → h i (σ i (r, x)) = r
  slide_slide : ∀ i x r r', h i x < 4 * a → 0 < r → r < 4 * a → 0 < r' → r' < 4 * a →
    σ i (r, σ i (r', x)) = σ i (r, x)
  height_slide_of_ne : ∀ i i' x r, i' ≠ i → h i x < 4 * a → 0 < r → r < 4 * a →
    h i' (σ i (r, x)) = h i' x
  slide_comm : ∀ i i' x r r', i ≠ i' → h i x < 4 * a → h i' x < 4 * a → 0 < r → r < 4 * a →
    0 < r' → r' < 4 * a → σ i (r, σ i' (r', x)) = σ i' (r', σ i (r, x))
  isCompact_le : ∀ δ > 0, IsCompact {x | ∀ i, δ ≤ h i x}

namespace IsCollared

variable {d} {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S} (H : IsCollared d a h σ)

open Classical in
/-- Moves the points away from the wall `i`, to the distance `a` at least. -/
noncomputable def pushOne (a : ℝ) (h : ι → S → ℝ) (σ : ι → ℝ × S → S) (i : ι) (x : S) : S :=
  if h i x < 4 * a then σ i (pushIn a (h i x), x) else x

include H

/-- Distances less than the width stay less than it. -/
theorem pushIn_lt {r : ℝ} (hr : r < 4 * a) : pushIn a r < 4 * a :=
  (pushIn_le_max H.pos).trans_lt (max_lt (by linarith [H.pos]) hr)

/-- The moved distances are positive. -/
theorem pushIn_pos {r : ℝ} : 0 < pushIn a r := H.pos.trans_le (le_pushIn H.pos)

/-- Points at the distance `2 a` at least are not moved. -/
theorem pushOne_of_le {i : ι} {x : S} (hx : 2 * a ≤ h i x) : pushOne a h σ i x = x := by
  unfold pushOne
  split_ifs with h1
  · rw [pushIn_of_two_mul_le H.pos hx, H.slide_height i x h1]
  · rfl

/-- The points are moved away from one wall smoothly. -/
theorem contMDiff_pushOne (i : ι) : ContMDiff (𝓡 d) (𝓡 d) ∞ (pushOne a h σ i) := by
  intro x
  by_cases hx : h i x < 4 * a
  · have hopen : IsOpen {x | h i x < 4 * a} := isOpen_lt (H.continuous_height i) continuous_const
    have h1 : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun x => σ i (pushIn a (h i x), x))
        {x | h i x < 4 * a} := by
      refine (H.smooth_slide i).comp (ContMDiffOn.prodMk
        ((contDiff_pushIn.contMDiff).comp_contMDiffOn (H.smooth_height i)) contMDiffOn_id)
        fun y hy => ⟨⟨H.pushIn_pos, H.pushIn_lt hy⟩, hy⟩
    refine (h1.contMDiffAt (hopen.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact if_pos hy
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have hopen : IsOpen {x | 2 * a < h i x} := isOpen_lt continuous_const (H.continuous_height i)
    filter_upwards [hopen.mem_nhds (show 2 * a < h i x by linarith [H.pos, not_lt.1 hx])] with y hy
    exact H.pushOne_of_le (le_of_lt hy)

/-- The distance from the wall becomes that of `pushIn`. -/
theorem height_pushOne (i : ι) (x : S) : h i (pushOne a h σ i x) = pushIn a (h i x) := by
  unfold pushOne
  split_ifs with h1
  · exact H.height_slide i x _ h1 H.pushIn_pos (H.pushIn_lt h1)
  · exact (pushIn_of_two_mul_le H.pos (by linarith [H.pos, not_lt.1 h1])).symm

/-- The distances from the other walls stay. -/
theorem height_pushOne_of_ne {i i' : ι} (hne : i' ≠ i) (x : S) :
    h i' (pushOne a h σ i x) = h i' x := by
  unfold pushOne
  split_ifs with h1
  · exact H.height_slide_of_ne i i' x _ hne h1 H.pushIn_pos (H.pushIn_lt h1)
  · rfl

/-- Moving the points away from one wall commutes with changing the distance from another. -/
theorem pushOne_slide_of_ne {i i' : ι} (hne : i' ≠ i) {x : S} (hx : h i' x < 4 * a) {r : ℝ}
    (h0 : 0 < r) (hr : r < 4 * a) :
    pushOne a h σ i (σ i' (r, x)) = σ i' (r, pushOne a h σ i x) := by
  unfold pushOne
  rw [H.height_slide_of_ne i' i x r hne.symm hx h0 hr]
  split_ifs with h1
  · exact H.slide_comm i i' x _ r hne.symm h1 hx H.pushIn_pos (H.pushIn_lt h1) h0 hr
  · rfl

/-- The push undone, where the height is given. -/
theorem slide_pushOne {i : ι} {x : S} (hx : h i x < 4 * a) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * a) :
    σ i (r, pushOne a h σ i x) = σ i (r, x) := by
  rw [pushOne, if_pos hx]
  exact H.slide_slide i x r _ hx h0 hr H.pushIn_pos (H.pushIn_lt hx)

omit H in
/-- The map `κ` moves the points away from the walls in `J`, to the distance `a` at least. -/
structure IsPush (d : ℕ) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] {ι : Type*} (a : ℝ) (h : ι → S → ℝ)
    (σ : ι → ℝ × S → S) (J : Finset ι) (κ : S → S) : Prop where
  smooth : ContMDiff (𝓡 d) (𝓡 d) ∞ κ
  height_mem : ∀ i ∈ J, ∀ x, h i (κ x) = pushIn a (h i x)
  height_notMem : ∀ i ∉ J, ∀ x, h i (κ x) = h i x
  slide_mem : ∀ i ∈ J, ∀ x r, h i x ≤ a → 0 < r → r ≤ a → κ (σ i (r, x)) = κ x
  slide_notMem : ∀ i ∉ J, ∀ x r, h i x < 4 * a → 0 < r → r < 4 * a →
    κ (σ i (r, x)) = σ i (r, κ x)
  injective : ∀ x y, κ x = κ y → (∀ i ∈ J, levelOff a (h i x) = levelOff a (h i y)) → x = y
  immersive : ∀ x (v : TangentSpace (𝓡 d) x), mfderiv (𝓡 d) (𝓡 d) κ x v = 0 →
    (∀ i ∈ J, mfderiv (𝓡 d) 𝓘(ℝ) (fun y => levelOff a (h i y)) x v = 0) → v = 0

/-- The points can be moved away from any walls at once. -/
theorem exists_isPush (J : Finset ι) : ∃ κ, IsPush d a h σ J κ := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨id, contMDiff_id, by simp, by simp, by simp, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ he _ => he, fun x v hv _ => ?_⟩
    rw [mfderiv_id] at hv
    exact hv
  | insert i J hi ih =>
    obtain ⟨κ, K⟩ := ih
    have hκ : ∀ x, h i (pushOne a h σ i (κ x)) = pushIn a (h i x) := fun x => by
      rw [H.height_pushOne, K.height_notMem i hi]
    have hopen : IsOpen {x | h i x < 4 * a} := isOpen_lt (H.continuous_height i) continuous_const
    refine ⟨fun x => pushOne a h σ i (κ x), (H.contMDiff_pushOne i).comp K.smooth, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro i' hi' x
      rcases Finset.mem_insert.1 hi' with rfl | hJ
      · exact hκ x
      · have hne : i' ≠ i := fun e => hi (e ▸ hJ)
        rw [H.height_pushOne_of_ne hne, K.height_mem i' hJ]
    · intro i' hi' x
      rw [Finset.mem_insert, not_or] at hi'
      rw [H.height_pushOne_of_ne hi'.1, K.height_notMem i' hi'.2]
    · intro i' hi' x r hx h0 hr
      have h4 : r < 4 * a := by linarith [H.pos]
      have hx4 : h i' x < 4 * a := by linarith [H.pos]
      rcases Finset.mem_insert.1 hi' with rfl | hJ
      · have hκx : h i' (κ x) < 4 * a := by rwa [K.height_notMem i' hi]
        show pushOne a h σ i' (κ (σ i' (r, x))) = pushOne a h σ i' (κ x)
        rw [K.slide_notMem i' hi x r hx4 h0 h4]
        unfold pushOne
        rw [H.height_slide i' _ r hκx h0 h4, if_pos h4, if_pos hκx, pushIn_of_le H.pos hr,
          pushIn_of_le H.pos (by rwa [K.height_notMem i' hi])]
        exact H.slide_slide i' _ a r hκx H.pos (by linarith [H.pos]) h0 h4
      · show pushOne a h σ i (κ (σ i' (r, x))) = _
        rw [K.slide_mem i' hJ x r hx h0 hr]
    · intro i' hi' x r hx h0 hr
      rw [Finset.mem_insert, not_or] at hi'
      show pushOne a h σ i (κ (σ i' (r, x))) = _
      rw [K.slide_notMem i' hi'.2 x r hx h0 hr, H.pushOne_slide_of_ne hi'.1
        (by rwa [K.height_notMem i' hi'.2]) h0 hr]
    · intro x y he hJ
      have he' : pushOne a h σ i (κ x) = pushOne a h σ i (κ y) := he
      have h1 : h i x = h i y := eq_of_pushIn_eq_of_levelOff_eq H.pos
        (by rw [← hκ, ← hκ, he']) (hJ i (Finset.mem_insert_self i J))
      refine K.injective x y ?_ fun i' hi' => hJ i' (Finset.mem_insert_of_mem hi')
      by_cases hx : h i x < 4 * a
      · have hx' : h i (κ x) < 4 * a := by rwa [K.height_notMem i hi]
        have hy' : h i (κ y) < 4 * a := by rwa [K.height_notMem i hi, ← h1]
        have e1 := H.slide_pushOne hx' (H.height_pos i (κ x)) hx'
        have e2 := H.slide_pushOne hy' (H.height_pos i (κ y)) hy'
        rw [H.slide_height i _ hx'] at e1
        rw [H.slide_height i _ hy'] at e2
        rw [← e1, ← e2, he', K.height_notMem i hi, K.height_notMem i hi, h1]
      · have h2 : 2 * a ≤ h i (κ x) := by
          rw [K.height_notMem i hi]
          linarith [H.pos, not_lt.1 hx]
        have h3 : 2 * a ≤ h i (κ y) := by
          rw [K.height_notMem i hi, ← h1]
          linarith [H.pos, not_lt.1 hx]
        rwa [H.pushOne_of_le h2, H.pushOne_of_le h3] at he'
    · intro x v hv hJ
      refine K.immersive x v ?_ fun i' hi' => hJ i' (Finset.mem_insert_of_mem hi')
      have hκ' : MDifferentiableAt (𝓡 d) (𝓡 d) (fun x => pushOne a h σ i (κ x)) x :=
        (((H.contMDiff_pushOne i).comp K.smooth) x).mdifferentiableAt (by simp)
      by_cases hx : h i x < 4 * a
      · have hh : MDifferentiableAt (𝓡 d) 𝓘(ℝ) (h i) x :=
          ((H.smooth_height i).contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp)
        have hpx : h i (pushOne a h σ i (κ x)) < 4 * a := by
          rw [hκ]
          exact H.pushIn_lt hx
        -- the height does not change along `v`
        have hd : mfderiv (𝓡 d) 𝓘(ℝ) (h i) x v = 0 := by
          have h1 : mfderiv (𝓡 d) 𝓘(ℝ) (fun y => pushIn a (h i y)) x v = 0 := by
            have e : (fun y => pushIn a (h i y)) = h i ∘ fun y => pushOne a h σ i (κ y) :=
              funext fun y => (hκ y).symm
            rw [e]
            refine (mfderiv_comp_apply x (((H.smooth_height i).contMDiffAt
              (hopen.mem_nhds hpx)).mdifferentiableAt (by simp)) hκ' v).trans ?_
            exact (congrArg _ hv).trans (map_zero _)
          have h3 : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → deriv f (h i x) ≠ 0 →
              mfderiv (𝓡 d) 𝓘(ℝ) (fun y => f (h i y)) x v = 0 →
              mfderiv (𝓡 d) 𝓘(ℝ) (h i) x v = 0 := by
            intro f hf hne h0
            have h4 := mfderiv_comp_apply (I := 𝓡 d) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) x
              ((hf.contMDiff (h i x)).mdifferentiableAt (by simp)) hh v
            rw [mfderiv_eq_fderiv] at h4
            have h5 : fderiv ℝ f (h i x) (mfderiv (𝓡 d) 𝓘(ℝ) (h i) x v) = 0 := h4.symm.trans h0
            have h6 : ∀ u : ℝ, fderiv ℝ f (h i x) u = 0 → u = 0 := fun u hu => by
              rw [fderiv_eq_smul_deriv] at hu
              exact (mul_eq_zero.1 hu).resolve_right hne
            exact h6 _ h5
          rcases deriv_pushIn_ne_zero_or H.pos (h i x) with h4 | h4
          · exact h3 _ contDiff_pushIn h4 h1
          · exact h3 _ contDiff_levelOff h4 (hJ i (Finset.mem_insert_self i J))
        have e : κ =ᶠ[𝓝 x] fun y => σ i (h i y, pushOne a h σ i (κ y)) := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          have hy' : h i (κ y) < 4 * a := by rwa [K.height_notMem i hi]
          have e1 := H.slide_pushOne hy' (H.height_pos i (κ y)) hy'
          rw [H.slide_height i _ hy', K.height_notMem i hi] at e1
          exact e1.symm
        have hσ : MDifferentiableAt (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) (σ i)
            (h i x, pushOne a h σ i (κ x)) := by
          refine ((H.smooth_slide i).contMDiffAt (IsOpen.mem_nhds ?_
            ⟨⟨H.height_pos i x, hx⟩, hpx⟩)).mdifferentiableAt (by simp)
          exact ((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).inter
              (isOpen_lt ((H.continuous_height i).comp continuous_snd) continuous_const)
        rw [e.mfderiv_eq]
        have h5 := mfderiv_comp_apply (I := 𝓡 d) (I' := 𝓘(ℝ).prod (𝓡 d)) (I'' := 𝓡 d) x hσ
          (hh.prodMk hκ') v
        refine h5.trans ?_
        rw [mfderiv_prodMk hh hκ']
        have h6 : ((mfderiv (𝓡 d) 𝓘(ℝ) (h i) x).prod
            (mfderiv (𝓡 d) (𝓡 d) (fun x => pushOne a h σ i (κ x)) x)) v = 0 := Prod.ext hd hv
        exact (congrArg _ h6).trans (map_zero _)
      · have h2a : 2 * a < h i x := by linarith [H.pos, not_lt.1 hx]
        have e : (fun x => pushOne a h σ i (κ x)) =ᶠ[𝓝 x] κ := by
          filter_upwards [(isOpen_lt continuous_const (H.continuous_height i)).mem_nhds h2a]
            with y hy
          exact H.pushOne_of_le (by rw [K.height_notMem i hi]; exact le_of_lt hy)
        rwa [e.mfderiv_eq] at hv

end IsCollared

end CobordismSingularities
