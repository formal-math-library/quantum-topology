/-
Smooth braids and string links with one moving strand.
-/
import Canon.Lemmas.Knot.DiscStringLink.Twist
import Canon.Lemmas.LinkHomotopy.Config
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smooth representatives of braids with one moving strand

A loop of the closed disc that avoids the other points is homotopic off these points to a smooth
loop of the open disc that rests near its ends.  Raised at unit speed it is a string link whose
other strands are straight.

## Main results

* `LinkHomotopy.exists_contDiff_near`: smooth paths near a continuous one, resting near the ends.
* `LinkHomotopy.exists_smooth_loop`: smooth loops of the open disc in a given homotopy class.
* `LinkHomotopy.exists_discStringLink_of_loop`: the string link of a loop.
* `LinkHomotopy.Config.homotopic_of_horizontal`: such configurations are classified by a loop.
* `LinkHomotopy.Config.exists_discStringLink`: they are link-homotopic to string links.
-/

open Set Metric Filter MeasureTheory
open scoped unitInterval ContDiff Topology Convolution
open DiscStringLink (openDisc)

noncomputable section

namespace LinkHomotopy

/-- A continuous curve that rests outside `[1/3, 2/3]` is close to a smooth curve that rests
outside `[1/4, 3/4]`. -/
theorem exists_contDiff_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {y : ℝ → E} (hy : Continuous y) {a b : E} (ha : ∀ t, t ≤ 1 / 3 → y t = a)
    (hb : ∀ t, 2 / 3 ≤ t → y t = b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ (∀ t, t ≤ 1 / 4 → g t = a) ∧ (∀ t, 3 / 4 ≤ t → g t = b) ∧
      ∀ t, dist (g t) (y t) ≤ ε := by
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hy.continuousOn)
    ε hε
  let r : ℝ := min η (1 / 12)
  have hr : 0 < r := lt_min hη (by norm_num)
  let φ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] y,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hy.locallyIntegrable, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · have h : ∀ s ∈ ball t r, y s = a := fun s hs => ha s (by
      have := (abs_lt.1 (Real.dist_eq s t ▸ mem_ball.1 hs)).2
      linarith [min_le_right η (1 / 12 : ℝ)])
    rw [φ.normed_convolution_eq_right fun s hs => (h s hs).trans (h t (mem_ball_self hr)).symm]
    exact h t (mem_ball_self hr)
  · have h : ∀ s ∈ ball t r, y s = b := fun s hs => hb s (by
      have := (abs_lt.1 (Real.dist_eq s t ▸ mem_ball.1 hs)).1
      linarith [min_le_right η (1 / 12 : ℝ)])
    rw [φ.normed_convolution_eq_right fun s hs => (h s hs).trans (h t (mem_ball_self hr)).symm]
    exact h t (mem_ball_self hr)
  · refine φ.dist_normed_convolution_le hy.aestronglyMeasurable fun s hs => ?_
    have hs' : |s - t| < r := Real.dist_eq s t ▸ mem_ball.1 hs
    have hr' : r ≤ 1 / 12 := min_le_right _ _
    obtain ⟨h1, h2⟩ := abs_lt.1 hs'
    rcases le_or_gt t (1 / 4) with h | h
    · rw [ha s (by linarith), ha t (by linarith), dist_self]
      exact hε.le
    rcases le_or_gt (3 / 4) t with h' | h'
    · rw [hb s (by linarith), hb t (by linarith), dist_self]
      exact hε.le
    exact (hη' s ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq]; exact hs'.trans_le (min_le_left _ _))).le

/-- A loop of the closed disc at an interior point that avoids a finite set is homotopic off the
set to a smooth loop of the open disc that rests near its ends. -/
theorem exists_smooth_loop {F : Set ℂ} (hF : F.Finite) {z : ℂ} (hz : ‖z‖ < 1) (l : Path z z)
    (hl : ∀ t, l t ∈ closedBall (0 : ℂ) 1 \ F) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → g t = z) ∧
      (∀ t, g t ∈ ball (0 : ℂ) 1 \ F) ∧
      ∃ l' : Path z z, (∀ t : I, l' t = g t) ∧ l'.HomotopicIn (closedBall 0 1 \ F) l := by
  -- a margin about the set
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t, ∀ w ∈ F, δ ≤ dist (l t) w := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨δ, hδ, h⟩ := isCompact_univ.exists_forall_le' (f := fun t => infDist (l t) F)
      ((continuous_infDist_pt F).comp l.continuous).continuousOn (a := 0) fun t _ =>
        (hF.isClosed.notMem_iff_infDist_pos hne).1 (hl t).2
    exact ⟨δ, hδ, fun t w hw => (h t (mem_univ t)).trans (infDist_le_dist_of_mem hw)⟩
  -- the loop run fast in the middle and pushed inwards
  let f : I → I := fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)
  have hf : Continuous f := continuous_projIcc.comp (by fun_prop)
  have hf0 : f 0 = 0 := projIcc_of_le_left _ (by norm_num)
  have hf1 : f 1 = 1 := projIcc_of_right_le _ (by norm_num)
  let η : ℝ := min (δ / 8) (1 / 2)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη' : η ≤ 1 / 2 := min_le_right _ _
  let y : ℝ → ℂ := fun t => (1 - η) • l.extend (3 * t - 1) + η • z
  have hy : Continuous y := by fun_prop
  have hyn : ∀ t, ‖y t‖ ≤ 1 - η * (1 - ‖z‖) := fun t => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - η),
      Real.norm_of_nonneg hη.le]
    have : ‖l.extend (3 * t - 1)‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (hl (projIcc 0 1 zero_le_one (3 * t - 1))).1
    nlinarith
  have hyl : ∀ t : I, dist (y t) (l (f t)) ≤ δ / 4 := fun t => by
    have e : l.extend (3 * (t : ℝ) - 1) = l (f t) := rfl
    rw [dist_eq_norm, show y t - l (f t) = η • (z - l (f t)) by
      simp only [y, e, sub_smul, one_smul, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hη.le]
    have h2 : ‖z - l (f t)‖ ≤ 2 := by
      linarith [norm_sub_le z (l (f t)), mem_closedBall_zero_iff.1 (hl (f t)).1]
    nlinarith [min_le_left (δ / 8) (1 / 2 : ℝ), norm_nonneg (z - l (f t))]
  let ε : ℝ := min (δ / 4) (η * (1 - ‖z‖) / 2)
  have hzη : 0 < η * (1 - ‖z‖) := mul_pos hη (sub_pos.2 hz)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨g, hg, hga, hgb, hgd⟩ := exists_contDiff_near hy (a := z) (b := z)
    (fun t ht => by
      simp only [y, l.extend_of_le_zero (show 3 * t - 1 ≤ 0 by linarith)]
      rw [← add_smul, sub_add_cancel, one_smul])
    (fun t ht => by
      simp only [y, l.extend_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]
      rw [← add_smul, sub_add_cancel, one_smul]) hε
  have hgn : ∀ t, ‖g t‖ < 1 := fun t => by
    have h := hgd t
    rw [dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (g t) (y t), hyn t,
      min_le_right (δ / 4) (η * (1 - ‖z‖) / 2)]
  have hgl : ∀ t : I, dist (g t) (l (f t)) ≤ δ / 2 := fun t => by
    linarith [dist_triangle (g t) (y t) (l (f t)), hgd t, hyl t,
      min_le_left (δ / 4) (η * (1 - ‖z‖) / 2)]
  have hgF : ∀ t, g t ∉ F := by
    intro t hw
    rcases lt_or_ge t 0 with h | h
    · rw [hga t (by linarith)] at hw
      exact (hl 0).2 (by simpa using hw)
    rcases lt_or_ge 1 t with h' | h'
    · rw [hgb t (by linarith)] at hw
      exact (hl 0).2 (by simpa using hw)
    linarith [hδ' (f ⟨t, h, h'⟩) _ hw, hgl ⟨t, h, h'⟩, dist_comm (g t) (l (f ⟨t, h, h'⟩))]
  have hends : ∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → g t = z := fun t ht => ht.elim (hga t) (hgb t)
  refine ⟨g, hg, hends, fun t => ⟨mem_ball_zero_iff.2 (hgn t), hgF t⟩, ?_⟩
  let l' : Path z z :=
    { toFun := fun t => g t
      continuous_toFun := hg.continuous.comp continuous_subtype_val
      source' := hends 0 (Or.inl (by norm_num))
      target' := hends 1 (Or.inr (by norm_num)) }
  refine ⟨l', fun t => rfl, ?_⟩
  have h1 : l'.HomotopicIn (closedBall 0 1 \ F) (l.reparam f hf hf0 hf1) := by
    refine Path.HomotopicIn.of_segment fun t w hw => ⟨?_, fun hwF => ?_⟩
    · exact (convex_closedBall (0 : ℂ) 1).segment_subset
        (mem_closedBall_zero_iff.2 (hgn t).le) (hl (f t)).1 hw
    · have h2 : segment ℝ (g t) (l (f t)) ⊆ closedBall (l (f t)) (δ / 2) :=
        (convex_closedBall _ _).segment_subset (hgl t) (mem_closedBall_self (by linarith))
      have := mem_closedBall.1 (h2 hw)
      linarith [hδ' (f t) w hwF, dist_comm w (l (f t))]
  exact h1.trans (Path.HomotopicIn.of_homotopy (Path.Homotopy.reparam l f hf hf0 hf1)
    fun x => hl _).symm

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- Every loop at a point `p i` that avoids the other points is homotopic off them to the
horizontal part of the `i`-th strand of a string link that rises at unit speed and has its other
strands straight. -/
theorem exists_discStringLink_of_loop (i : Fin n) (l : Path (p i : ℂ) (p i : ℂ))
    (hl : ∀ t, l t ∈ closedBall (0 : ℂ) 1 \ (fun j => (p j : ℂ)) '' {i}ᶜ) :
    ∃ L : DiscStringLink p, (∀ j, j ≠ i → L.IsStraight j) ∧
      (∀ j s, L.height j s = s) ∧
      ∃ l' : Path (p i : ℂ) (p i : ℂ), (∀ t : I, l' t = (L.strand i t : ℂ)) ∧
        l'.HomotopicIn (closedBall 0 1 \ (fun j => (p j : ℂ)) '' {i}ᶜ) l := by
  classical
  obtain ⟨g, hg, hend, hmem, l', hl', hhom⟩ :=
    exists_smooth_loop ((Set.toFinite _).image _) (mem_ball_zero_iff.1 (p i).2) l hl
  let G : Fin n → ℝ → openDisc :=
    Function.update (fun j _ => p j) i fun t => ⟨g t, (hmem t).1⟩
  have hGi : G i = fun t => ⟨g t, (hmem t).1⟩ := Function.update_self ..
  have hGne : ∀ j, j ≠ i → G j = fun _ => p j := fun j hj => Function.update_of_ne hj ..
  refine ⟨DiscStringLink.ofHorizontal p G (fun j => ?_) (fun j t ht => ?_) (fun a b t e => ?_),
    fun j hj s => congrArg Subtype.val (congrFun (hGne j hj) s), fun j s => rfl, l',
    fun t => (hl' t).trans (congrArg Subtype.val (congrFun hGi (t : ℝ))).symm, hhom⟩
  · rcases eq_or_ne j i with rfl | h
    · rw [hGi]; exact hg
    · rw [hGne j h]; exact contDiff_const
  · rcases eq_or_ne j i with rfl | h
    · rw [hGi]; exact Subtype.ext (hend t ht)
    · rw [hGne j h]
  · rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
    · rfl
    · rw [hGi, hGne b hb] at e
      exact absurd ⟨b, hb, (congrArg Subtype.val e).symm⟩ (hmem t).2
    · rfl
    · rcases eq_or_ne b i with rfl | hb'
      · rw [hGi, hGne a ha] at e
        exact absurd ⟨a, ha, congrArg Subtype.val e⟩ (hmem t).2
      · rw [hGne a ha, hGne b hb'] at e
        exact p.injective e

/-- The horizontal part of a strand. -/
def Config.horizontal {p : Fin n → ℂ} (c : Config p) (i : Fin n) : Path (p i) (p i) :=
  ((c.path i).map continuous_fst).cast rfl rfl

/-- A strand takes every height. -/
theorem Config.exists_height_eq {p : Fin n → ℂ} (c : Config p) (j : Fin n) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) : ∃ t, (c.path j t).2 = h := by
  have := intermediate_value_univ (f := fun t => (c.path j t).2) (0 : I) 1
    (continuous_snd.comp (c.path j).continuous)
  simp only [Path.source, Path.target] at this
  exact this hh

/-- When the other strands stand over their points, the horizontal part of a strand avoids
these points. -/
theorem Config.horizontal_mem {p : Fin n → ℂ} (c : Config p) {i : Fin n}
    (hs : ∀ j, j ≠ i → ∀ t, (c.path j t).1 = p j) (t : I) :
    c.horizontal i t ∈ closedBall (0 : ℂ) 1 \ p '' {i}ᶜ := by
  refine ⟨(c.mem i t).1, ?_⟩
  rintro ⟨j, hj, e⟩
  obtain ⟨u, hu⟩ := c.exists_height_eq j (c.mem i t).2
  exact c.path_ne j i hj u t (Prod.ext ((hs j hj u).trans e) hu)

/-- Configurations whose strands but one stand over their points are link-homotopic when the
horizontal parts of that strand are homotopic off the other points. -/
theorem Config.homotopic_of_horizontal {p : Fin n → ℂ} (hp : Function.Injective p)
    {c c' : Config p} {i : Fin n} (hs : ∀ j, j ≠ i → ∀ t, (c.path j t).1 = p j)
    (hs' : ∀ j, j ≠ i → ∀ t, (c'.path j t).1 = p j)
    (h : (c.horizontal i).HomotopicIn (closedBall 0 1 \ p '' {i}ᶜ) (c'.horizontal i)) :
    c.Homotopic c' := by
  classical
  obtain ⟨F, hF⟩ := h.exists_homotopy
  let X : I → Fin n → I → ℂ := fun u j s => if j = i then F (u, s) else p j
  let Z : I → Fin n → I → ℝ := fun u j s =>
    (1 - (u : ℝ)) • (c.path j s).2 + (u : ℝ) • (c'.path j s).2
  have hZ : ∀ (u : I) (S : Set ℝ), Convex ℝ S → ∀ j s, (c.path j s).2 ∈ S → (c'.path j s).2 ∈ S →
      Z u j s ∈ S := fun u S hS j s h h' =>
    hS h h' (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _)
  have hc0 : ∀ j t, j ≠ i → p j ∈ closedBall (0 : ℂ) 1 := fun j t hj =>
    hs j hj t ▸ (c.mem j t).1
  let C : I → Config p := fun u =>
    { path := fun j =>
        { toFun := fun s => (X u j s, Z u j s)
          continuous_toFun := by
            refine Continuous.prodMk ?_ (by fun_prop)
            by_cases hj : j = i
            · simp only [X, if_pos hj]; fun_prop
            · simp only [X, if_neg hj]; exact continuous_const
          source' := by
            by_cases hj : j = i <;> simp [X, Z, hj]
          target' := by
            by_cases hj : j = i <;> simp [X, Z, hj] }
      mem := fun j s => ⟨by
          by_cases hj : j = i
          · simp only [Path.coe_mk_mk, X, if_pos hj]; exact (hF _).1
          · simp only [Path.coe_mk_mk, X, if_neg hj]; exact hc0 j s hj,
        hZ u _ (convex_Icc _ _) j s (c.mem j s).2 (c'.mem j s).2⟩
      height_mem := fun j s h0 h1 =>
        hZ u _ (convex_Ioo _ _) j s (c.height_mem j s h0 h1) (c'.height_mem j s h0 h1)
      path_ne := fun j l hjl s t e => by
        have e1 : X u j s = X u l t := congrArg Prod.fst e
        simp only [X] at e1
        split_ifs at e1 with hj hl hl
        · exact hjl (hj.trans hl.symm)
        · exact (hF (u, s)).2 ⟨l, hl, e1.symm⟩
        · exact (hF (u, t)).2 ⟨j, hj, e1⟩
        · exact hjl (hp e1) }
  have h0 : C 0 = c := Config.ext fun j s => by
    refine Prod.ext ?_ (by simp [C, Z])
    by_cases hj : j = i
    · subst hj; exact (if_pos rfl).trans (F.apply_zero s)
    · simp [C, X, hj, hs j hj s]
  have h1 : C 1 = c' := Config.ext fun j s => by
    refine Prod.ext ?_ (by simp [C, Z])
    by_cases hj : j = i
    · subst hj; exact (if_pos rfl).trans (F.apply_one s)
    · simp [C, X, hj, hs' j hj s]
  rw [← h0, ← h1]
  refine Config.homotopic_of_family C fun j => ?_
  refine Continuous.prodMk ?_ ?_
  · by_cases hj : j = i
    · simp only [X, if_pos hj]; exact F.continuous
    · simp only [X, if_neg hj]; exact continuous_const
  · have hu : Continuous fun z : I × I => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hu).smul (continuous_snd.comp
      ((c.path j).continuous.comp continuous_snd))).add (hu.smul
        (continuous_snd.comp ((c'.path j).continuous.comp continuous_snd)))

/-- The configuration of a string link whose other strands are straight: every configuration
whose other strands stand over their points is link-homotopic to one. -/
theorem Config.exists_discStringLink {p : Fin n ↪ openDisc}
    (c : Config (DiscStringLink.centres p)) {i : Fin n}
    (hs : ∀ j, j ≠ i → ∀ t, (c.path j t).1 = p j) :
    ∃ L : DiscStringLink p, (∀ j, j ≠ i → L.IsStraight j) ∧
      c.Homotopic (Config.ofDisc L) := by
  obtain ⟨L, hL, -, l', hl', h⟩ := exists_discStringLink_of_loop i (c.horizontal i)
    (c.horizontal_mem hs)
  refine ⟨L, hL, Config.homotopic_of_horizontal
    (fun a b e => p.injective (Subtype.ext e)) hs (fun j hj t => hL j hj t) ?_⟩
  rw [show (Config.ofDisc L).horizontal i = l' from Path.ext (funext fun t => (hl' t).symm)]
  exact h.symm

end LinkHomotopy

end
