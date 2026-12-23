/-
The walls of the new pieces in the chart of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.BirthOne.OldWalls
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Carried

/-!
# New walls in the chart

With a cut `h'` which is `h` off a core of the chart and the function with the pair in it, the walls
`h' + bν`, `h' - bν`, `c + (h' - h) - r (h' + bν)` are regular for every allowed factor `r` which is
a constant near one on the core, and all these are carried into each other.

## Main definitions and results

* `HandleCalculus.Trisect.birthWalls`: the three walls.
* `HandleCalculus.Trisect.IsBirthWallData`: what is assumed about the functions in them.
* `HandleCalculus.Trisect.IsBirthWallData.isRegular`: regularity.
* `HandleCalculus.Trisect.IsBirthWallData.isCarried`: the mixtures of two factors.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M]

/-- The walls after a birth, with `r` times the first taken from the third. -/
def birthWalls (ψ : OpenPartialHomeomorph M (Space 3)) (r : Space 3 → ℝ) (h h' ν c : M → ℝ)
    (b : ℝ) : WallTriple M :=
  ⟨fun x => h' x + b * ν x, fun x => h' x - b * ν x,
    fun x => c x + (h' x - h x) - chartFactor ψ r x * (h' x + b * ν x)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- A cut `h` which is `a` times the regular function in the chart, a cut `h'` which differs from it
only there and has the function with the pair in it, a side and a third wall `c` of the walls
`h + bν`, `h - bν` which is `h + 3bν` on the chart. -/
structure IsBirthWallData (ψ : OpenPartialHomeomorph M (Space 3)) (a ε b : ℝ)
    (h h' ν c : M → ℝ) : Prop where
  /-- The chart belongs to the manifold. -/
  mem_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M
  /-- It is wide. -/
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  /-- The scale of the functions is positive. -/
  scale_pos : 0 < a
  /-- The slope of the walls is positive. -/
  slope_pos : 0 < b
  /-- The old cut is smooth. -/
  contMDiff_old : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h
  /-- The new cut is smooth. -/
  contMDiff_new : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h'
  /-- The side is smooth. -/
  contMDiff_side : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν
  /-- The third wall is smooth. -/
  contMDiff_top : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c
  /-- The side in the chart. -/
  side_eq : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → ν x = ψ x 3 - ε
  /-- The old cut in the chart. -/
  old_eq : ∀ x ∈ ψ.source, h x = a * flat (morseSign 1) (ψ x)
  /-- The new cut in the chart. -/
  new_eq : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x)
  /-- Outside the chart the cuts agree. -/
  eq_off : ∀ x ∉ ψ.source, h' x = h x
  /-- The third wall on the chart. -/
  top_eq : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → c =ᶠ[𝓝 x] fun y => h y + 3 * b * ν y
  /-- The old walls are regular. -/
  regular : (WallTriple.mk (fun x => h x + b * ν x) (fun x => h x - b * ν x) c).IsRegular

namespace IsBirthWallData

variable {ψ : OpenPartialHomeomorph M (Space 3)} {a ε b : ℝ} {h h' ν c : M → ℝ}
  (hD : IsBirthWallData ψ a ε b h h' ν c) {r : Space 3 → ℝ}
include hD

theorem subset_target {R : ℝ} (hR : R ≤ 128) : closedBall 0 R ⊆ ψ.target :=
  (closedBall_subset_closedBall hR).trans hD.closedBall_subset

/-- Outside the core the two cuts agree nearby. -/
theorem new_eventuallyEq [T2Space M] {x : M} (hx : x ∉ ψ.symm '' closedBall 0 46) :
    h' =ᶠ[𝓝 x] h := by
  have hcl : IsClosed (ψ.symm '' closedBall 0 46) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono (hD.subset_target (by norm_num)))).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
  by_cases hys : y ∈ ψ.source
  · have h46 : 46 < ‖ψ y‖ := not_le.1 fun e =>
      hy ⟨ψ y, mem_closedBall_zero_iff.2 e, ψ.left_inv hys⟩
    rw [hD.new_eq y hys, hD.old_eq y hys, height_zero_eq_flat _ (by nlinarith)]
  · exact hD.eq_off y hys

/-- The third wall read in the chart. -/
theorem top_eventuallyEq {x : M} (hx : x ∈ ψ.source) (hn : ‖ψ x‖ < 121) :
    (birthWalls ψ r h h' ν c b).top =ᶠ[𝓝 x]
      (fun w => a * topForm r (height (morseSign 1) 0) (b / a) ε w) ∘ ψ := by
  filter_upwards [hD.top_eq x hx hn.le, ψ.open_source.mem_nhds hx,
    (ψ.continuousAt hx).norm.eventually (eventually_le_nhds hn)] with z hz hzs hzn
  show c z + (h' z - h z) - chartFactor ψ r z * (h' z + b * ν z) = _
  rw [comp_apply, ← top_eq_topForm hD.scale_pos.ne', hz, chartFactor_of_mem hzs,
    hD.side_eq z hzs hzn, hD.new_eq z hzs, hD.old_eq z hzs]
  ring

variable [T2Space M] (hr : IsTopShape r) (hr0 : ∀ y, 119 < ‖y‖ → r y = 0) {ρ C : ℝ}
  (hρ : ∀ y, ‖y‖ < 47 → r y = ρ)
  (hC : ∀ y ∈ closedBall (0 : Space 3) 47,
    |fderiv ℝ (height (morseSign 1) 0) y (basisVector 3)| ≤ C)
  (hleft : ∀ x, h' x + b * ν x = 0 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y + b * ν y) x ≠ 0)
  (hright : ∀ x, h' x - b * ν x = 0 →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y - b * ν y) x ≠ 0)
  (hindep : ∀ x, h' x + b * ν x = 0 → h' x - b * ν x = 0 → LinearIndependent ℝ
    ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y + b * ν y) x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y - b * ν y) x])
  (hμ : (1 - ρ) * C < 2 * (b / a))
include hr hr0

theorem contMDiff_birthTop :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (birthWalls ψ r h h' ν c b).top :=
  (hD.contMDiff_top.add (hD.contMDiff_new.sub hD.contMDiff_old)).sub
    ((contMDiff_chartExtend hD.mem_atlas hr.contDiff (hD.subset_target (by norm_num)) hr0).mul
      (hD.contMDiff_new.add (contMDiff_const.mul hD.contMDiff_side)))

include hρ hC hleft hright hindep hμ

/-- **The new walls are regular.** -/
theorem isRegular : (birthWalls ψ r h h' ν c b).IsRegular := by
  have hb := hD.slope_pos
  refine WallTriple.IsRegular.of_local
    (hD.contMDiff_new.add (contMDiff_const.mul hD.contMDiff_side))
    (hD.contMDiff_new.sub (contMDiff_const.mul hD.contMDiff_side))
    (hD.contMDiff_birthTop hr hr0) fun x => ?_
  by_cases hx : x ∈ ψ.symm '' closedBall 0 46
  · obtain ⟨y, hy, rfl⟩ := hx
    have hyt : y ∈ ψ.target := hD.subset_target (by norm_num) hy
    have hxs := ψ.map_target hyt
    have hy' : ‖ψ (ψ.symm y)‖ < 47 := by
      rw [ψ.right_inv hyt]
      linarith [mem_closedBall_zero_iff.1 hy]
    have hρI : ρ ∈ Icc (0 : ℝ) 1 := hρ _ hy' ▸ hr.mem_Icc _
    refine .inr ⟨⟨ρ, hρI, ?_⟩, hleft _, hright _, fun h0 => ?_, hindep _⟩
    · filter_upwards [hD.top_eq _ hxs (by linarith), ψ.open_source.mem_nhds hxs,
        (ψ.continuousAt hxs).norm.eventually (eventually_lt_nhds hy')] with z hz hzs hzn
      rw [hz, chartFactor_of_mem hzs, hρ _ hzn]
      ring
    · have hH := (contDiff_height (morseSign (n := 3) 1) 0).differentiable (by simp)
        (ψ (ψ.symm y))
      refine differential_ne_zero_chart hD.mem_atlas hxs ?_ (hD.top_eventuallyEq hxs
        (by linarith)) ?_
      · exact (((contDiff_topForm hr.contDiff (contDiff_height _ _) _ _).differentiable
          (by simp)) _).const_mul a
      rw [fderiv_const_mul (((contDiff_topForm hr.contDiff (contDiff_height _ _) _
        _).differentiable (by simp)) _)]
      exact smul_ne_zero hD.scale_pos.ne' (fderiv_topForm_height_ne_zero hH
        (hC _ (mem_closedBall_zero_iff.2 hy'.le)) (eventually_of_mem
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hy') fun z hz => hρ z hz)
        hρI.2 hμ (div_pos hb hD.scale_pos))
  · refine .inl ⟨_, isRegular_chartTop hD.mem_atlas hD.closedBall_subset hD.side_eq hD.old_eq
      hD.scale_pos hb hD.regular (fun _ => rfl) (fun _ => rfl) hD.top_eq hr hr0, ?_, ?_, ?_⟩ <;>
    · filter_upwards [hD.new_eventuallyEq hx] with z hz
      simp [hz]

end IsBirthWallData

variable [T2Space M] {ψ : OpenPartialHomeomorph M (Space 3)} {a ε b C μ : ℝ} {h h' ν c : M → ℝ}

/-- The mixtures of two factors. -/
def mixShape (μ u : ℝ) (y : Space 3) : ℝ :=
  (1 - u) * plateau 68 93 y + u * (1 - μ) * plateau 55 78 y

theorem isTopShape_mixShape (hμ : μ ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTopShape (mixShape μ u) :=
  (isTopShape_plateau (by norm_num) (by norm_num) le_rfl).add
    (isTopShape_plateau (by norm_num) (by norm_num) (by norm_num)) (by linarith [hu.2])
    (mul_nonneg hu.1 (by linarith [hμ.2])) (by nlinarith [hu.1, hμ.1])

theorem mixShape_eq_zero (μ u : ℝ) {y : Space 3} (hy : 119 < ‖y‖) : mixShape μ u y = 0 := by
  rw [mixShape, plateau_eq_zero_of_norm (R := 119) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy, plateau_eq_zero_of_norm (R := 119) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hy]
  ring

theorem mixShape_eq_core (μ u : ℝ) {y : Space 3} (hy : ‖y‖ < 47) :
    mixShape μ u y = 1 - u * μ := by
  have h := norm_sq_eq y
  have hlt := pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
  have h1 := transSq_nonneg y
  rw [mixShape, plateau_eq_one (by norm_num) (by norm_num) (by nlinarith) (by nlinarith),
    plateau_eq_one (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)]
  ring

/-- **The mixtures carry the pieces.** -/
theorem IsBirthWallData.isCarried [CompactSpace M] (hD : IsBirthWallData ψ a ε b h h' ν c)
    (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hC : ∀ y ∈ closedBall (0 : Space 3) 47,
      |fderiv ℝ (height (morseSign 1) 0) y (basisVector 3)| ≤ C)
    (hleft : ∀ x, h' x + b * ν x = 0 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y + b * ν y) x ≠ 0)
    (hright : ∀ x, h' x - b * ν x = 0 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y - b * ν y) x ≠ 0)
    (hindep : ∀ x, h' x + b * ν x = 0 → h' x - b * ν x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y + b * ν y) x,
        differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => h' y - b * ν y) x])
    (hμC : μ * C < 2 * (b / a)) (o : Manifold.Orientation (𝓡 4) M) :
    (∀ u ∈ Icc (0 : ℝ) 1, (birthWalls ψ (mixShape μ u) h h' ν c b).IsRegular) ∧
      IsCarried o (birthWalls ψ (mixShape μ 0) h h' ν c b).piece
        (birthWalls ψ (mixShape μ 1) h h' ν c b).piece := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  have hreg : ∀ u ∈ Icc (0 : ℝ) 1, (birthWalls ψ (mixShape μ u) h h' ν c b).IsRegular :=
    fun u hu => hD.isRegular (isTopShape_mixShape hμ hu) (fun _ => mixShape_eq_zero μ u)
      (fun _ => mixShape_eq_core μ u) hC hleft hright hindep
      (by nlinarith [mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hμ.1 hC0)])
  refine ⟨hreg, WallTriple.IsSmoothFamily.isCarried ⟨?_, ?_, ?_⟩ hreg o⟩
  · exact (hD.contMDiff_new.add (contMDiff_const.mul hD.contMDiff_side)).comp contMDiff_snd
  · exact (hD.contMDiff_new.sub (contMDiff_const.mul hD.contMDiff_side)).comp contMDiff_snd
  · have hext : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → (A + 2) ^ 2 + (B + 2) ^ 2 ≤ (119 : ℝ) ^ 2 →
        ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (chartFactor ψ (plateau A B)) := fun hA hB hAB =>
      contMDiff_chartExtend hD.mem_atlas (contDiff_plateau _ _) (hD.subset_target (by norm_num))
        fun _ => plateau_eq_zero_of_norm hA hB (by norm_num) hAB
    have e : (fun q : ℝ × M => (birthWalls ψ (mixShape μ q.1) h h' ν c b).top q.2) = fun q =>
        c q.2 + (h' q.2 - h q.2) - ((1 - q.1) * chartFactor ψ (plateau 68 93) q.2 +
          q.1 * (1 - μ) * chartFactor ψ (plateau 55 78) q.2) * (h' q.2 + b * ν q.2) := by
      funext q
      by_cases hq : q.2 ∈ ψ.source
      · simp [birthWalls, chartFactor_of_mem hq, mixShape]
      · simp [birthWalls, chartFactor_of_notMem hq]
    rw [e]
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => q.1 := contMDiff_fst
    refine ((hD.contMDiff_top.comp contMDiff_snd).add
      ((hD.contMDiff_new.comp contMDiff_snd).sub (hD.contMDiff_old.comp contMDiff_snd))).sub
      ((((contMDiff_const.sub h1).mul ((hext ?_ ?_ ?_).comp contMDiff_snd)).add
        ((h1.mul contMDiff_const).mul ((hext ?_ ?_ ?_).comp contMDiff_snd))).mul
        ((hD.contMDiff_new.comp contMDiff_snd).add
          (contMDiff_const.mul (hD.contMDiff_side.comp contMDiff_snd)))) <;> norm_num

/-- Taking the wide factor from the third old wall carries the old pieces. -/
theorem IsBirthWallData.isCarried_old [CompactSpace M] (hD : IsBirthWallData ψ a ε b h h' ν c)
    (o : Manifold.Orientation (𝓡 4) M) :
    IsCarried o (WallTriple.mk (fun x => h x + b * ν x) (fun x => h x - b * ν x) c).piece
      (WallTriple.mk (fun x => h x + b * ν x) (fun x => h x - b * ν x)
        fun x => c x - chartFactor ψ (plateau 68 93) x * (h x + b * ν x)).piece := by
  set P : Space 3 → ℝ := plateau 68 93
  have hP : IsTopShape P := isTopShape_plateau (by norm_num) (by norm_num) le_rfl
  have hP0 : ∀ y, 119 < ‖y‖ → P y = 0 := fun _ =>
    plateau_eq_zero_of_norm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun x => h x + b * ν x :=
    hD.contMDiff_old.add (contMDiff_const.mul hD.contMDiff_side)
  set W : ℝ → WallTriple M := fun u => ⟨fun x => h x + b * ν x, fun x => h x - b * ν x,
    fun x => c x - u * chartFactor ψ P x * (h x + b * ν x)⟩ with hW
  have hreg : ∀ u ∈ Icc (0 : ℝ) 1, (W u).IsRegular := fun u hu => by
    have e : chartFactor ψ (fun y => u * P y + 0 * P y) = fun x => u * chartFactor ψ P x := by
      funext x
      by_cases hx : x ∈ ψ.source
      · simp [chartFactor_of_mem hx]
      · simp [chartFactor_of_notMem hx]
    have := isRegular_chartTop hD.mem_atlas hD.closedBall_subset hD.side_eq hD.old_eq
      hD.scale_pos hD.slope_pos hD.regular (fun _ => rfl) (fun _ => rfl) hD.top_eq
      (hP.add hP hu.1 le_rfl (by linarith [hu.2])) (fun y hy => by simp [hP0 y hy])
    rw [e] at this
    exact this
  have hk := WallTriple.IsSmoothFamily.isCarried (W := W) ⟨hL.comp contMDiff_snd,
    (hD.contMDiff_old.sub (contMDiff_const.mul hD.contMDiff_side)).comp contMDiff_snd,
    (hD.contMDiff_top.comp contMDiff_snd).sub ((contMDiff_fst.mul ((contMDiff_chartExtend
      hD.mem_atlas hP.contDiff (hD.subset_target (by norm_num)) hP0).comp contMDiff_snd)).mul
        (hL.comp contMDiff_snd))⟩ hreg o
  simpa [hW] using hk

end HandleCalculus.Trisect

end
