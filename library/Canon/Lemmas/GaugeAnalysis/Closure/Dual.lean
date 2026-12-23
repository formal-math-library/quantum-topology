/-
The circle-valued function dual to the seam, and the closure.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.InclT
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.Manifold.OutwardMinimum

/-!
# The dual function of the seam and the closure

A height is `1 + u` near the level `u = 0` of the band, `0` below the band and `2` above it.
The function `-exp (π i height)` is `-1` off the band, smooth, and has the seam as regular fibre
over `1`.  With the two pieces it makes a closure of the sutured manifold.

## Main definitions

* `GaugeAnalysis.Closure.seamHeight`: the height on the band.
* `GaugeAnalysis.Closure.Seam.height`, `GaugeAnalysis.Closure.Seam.dual`: on the glued manifold.
* `GaugeAnalysis.Closure.Seam.closure`: the closure.

## Main results

* `GaugeAnalysis.Closure.Seam.dual_eq_one_iff`, `GaugeAnalysis.Closure.Seam.angularForm_dual_ne_zero`:
  the fibre over `1` is the seam, and it is regular.
-/

open Set Function Filter Topology Real Module
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The height on the band: `1 + u` for `|u| ≤ 1 / 2`, `0` for `u ≤ -1` and `2` for `u ≥ 1`. -/
def seamHeight (u : ℝ) : ℝ :=
  1 + (u * smoothTransition (2 - 4 * u ^ 2) +
    (1 - smoothTransition (2 - 4 * u ^ 2)) * (2 * smoothTransition (u + 1 / 2) - 1))

/-- The height is smooth. -/
theorem contDiff_seamHeight : ContDiff ℝ ∞ seamHeight := by
  have ha : ContDiff ℝ ∞ fun u : ℝ => smoothTransition (2 - 4 * u ^ 2) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  exact contDiff_const.add ((contDiff_id.mul ha).add ((contDiff_const.sub ha).mul
    ((contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_id.add contDiff_const))).sub contDiff_const)))

/-- Near the middle the height is `1 + u`. -/
theorem seamHeight_of_abs_le {u : ℝ} (h : |u| ≤ 1 / 2) : seamHeight u = 1 + u := by
  have hu := abs_le.1 h
  rw [seamHeight, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 4 * u ^ 2 by nlinarith)]
  ring

/-- Below the band the height is `0`. -/
theorem seamHeight_of_le {u : ℝ} (h : u ≤ -1) : seamHeight u = 0 := by
  rw [seamHeight, smoothTransition.zero_of_nonpos (show 2 - 4 * u ^ 2 ≤ 0 by nlinarith),
    smoothTransition.zero_of_nonpos (show u + 1 / 2 ≤ 0 by linarith)]
  ring

/-- Above the band the height is `2`. -/
theorem seamHeight_of_ge {u : ℝ} (h : 1 ≤ u) : seamHeight u = 2 := by
  rw [seamHeight, smoothTransition.zero_of_nonpos (show 2 - 4 * u ^ 2 ≤ 0 by nlinarith),
    smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith)]
  ring

/-- The height is on the side of `1` of the sign of `u`, within `[0, 2]`. -/
theorem seamHeight_sign (u : ℝ) :
    (u < 0 → seamHeight u ∈ Ico (0 : ℝ) 1) ∧ (0 < u → seamHeight u ∈ Ioc (1 : ℝ) 2) := by
  rcases le_or_gt |u| (1 / 2) with hu | hu
  · rw [seamHeight_of_abs_le hu]
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
  have h0 := smoothTransition.nonneg (2 - 4 * u ^ 2)
  have h1 := smoothTransition.le_one (2 - 4 * u ^ 2)
  constructor <;> intro h
  · rw [abs_of_neg h] at hu
    rcases le_or_gt u (-1) with hle | hlt
    · rw [seamHeight_of_le hle]
      simp
    rw [seamHeight, smoothTransition.zero_of_nonpos (show u + 1 / 2 ≤ 0 by linarith)]
    constructor <;> nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ u + 1 by linarith),
      mul_nonneg h0 (neg_nonneg.2 h.le), mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 h.le)]
  · rw [abs_of_pos h] at hu
    rcases le_or_gt 1 u with hge | hlt
    · rw [seamHeight_of_ge hge]
      simp
    rw [seamHeight, smoothTransition.one_of_one_le (show 1 ≤ u + 1 / 2 by linarith)]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 hlt.le), mul_nonneg h0 h.le,
      mul_nonneg (sub_nonneg.2 h1) h.le]

/-- The height is in `[0, 2]`. -/
theorem seamHeight_mem (u : ℝ) : seamHeight u ∈ Icc (0 : ℝ) 2 := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · exact ⟨((seamHeight_sign u).1 h).1, by linarith [((seamHeight_sign u).1 h).2]⟩
  · rw [seamHeight_of_abs_le (by norm_num)]
    norm_num
  · exact ⟨by linarith [((seamHeight_sign u).2 h).1], ((seamHeight_sign u).2 h).2⟩

/-- The height is `1` only in the middle. -/
theorem seamHeight_eq_one_iff {u : ℝ} : seamHeight u = 1 ↔ u = 0 := by
  refine ⟨fun e => ?_, fun e => by rw [e, seamHeight_of_abs_le (by norm_num), add_zero]⟩
  rcases lt_trichotomy u 0 with h | h | h
  · exact absurd e ((seamHeight_sign u).1 h).2.ne
  · exact h
  · exact absurd e ((seamHeight_sign u).2 h).1.ne'

/-- For `h` in `[0, 2]` the number `-exp (π i h)` is `1` only for `h = 1`. -/
theorem neg_exp_eq_one_iff {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 2) :
    -(Circle.exp (π * h) : ℂ) = 1 ↔ h = 1 := by
  have hπ : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  constructor
  · intro e
    have e' : Circle.exp (π * h) = Circle.exp π :=
      Circle.ext (by rw [hπ, ← e, neg_neg])
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e'
    have hk' : h = 1 + 2 * (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by rw [hk]; ring)
    have h1 : k < 1 := by
      have : (k : ℝ) < 1 := by linarith [hh.2]
      exact_mod_cast this
    have h2 : -1 < k := by
      have : (-1 : ℝ) < k := by linarith [hh.1]
      exact_mod_cast this
    rw [hk', show k = 0 by omega]
    simp
  · rintro rfl
    rw [mul_one, hπ, neg_neg]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M}

namespace BoundaryCollar

omit [CompactSpace M] [T2Space M] in
/-- Near a boundary point every point of `M` is read in the collar coordinates by a local
diffeomorphism, at nonnegative depth. -/
theorem eventually_exists_lift (K : BoundaryCollar M) {EN HN : Type}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    {Φ : N → ℝ × (𝓡∂ 3).boundary M} {w : N} {y : (𝓡∂ 3).boundary M}
    (hΦ : IsLocalDiffeomorphAt IN (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Φ w) (hw : Φ w = (0, y))
    {p : N → Prop} (hp : ∀ᶠ v in 𝓝 w, p v) :
    ∀ᶠ m in 𝓝 (y : M), ∃ v, p v ∧ 0 ≤ (Φ v).1 ∧ K.lift (Φ v) = m := by
  let q₀ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M := (Manifold.halfLineMk 0, y)
  have hdq : Φ w = depth q₀ :=
    hw.trans (Prod.ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm rfl)
  rw [← K.apply_zero y, ← K.isOpenEmbedding.map_nhds_eq, eventually_map]
  have hd : ContinuousAt (depth (B := (𝓡∂ 3).boundary M)) q₀ :=
    (contMDiff_depth q₀).continuousAt
  have hc : ContinuousAt (fun q => hΦ.localInverse (depth q)) q₀ :=
    (hdq ▸ hΦ.localInverse_contMDiffAt).continuousAt.comp hd
  have h1 : ∀ᶠ q in 𝓝 q₀, depth q ∈ hΦ.localInverse.source :=
    hd.eventually (hΦ.localInverse.open_source.mem_nhds (hdq ▸ hΦ.localInverse_mem_source))
  have h2 : ∀ᶠ q in 𝓝 q₀, p (hΦ.localInverse (depth q)) := hc.eventually (by
    show ∀ᶠ v in 𝓝 (hΦ.localInverse (depth q₀)), p v
    rw [← hdq, hΦ.localInverse_left_inv hΦ.localInverse_mem_target]
    exact hp)
  filter_upwards [h1, h2] with q hq hq'
  have hr : Φ (hΦ.localInverse (depth q)) = depth q := hΦ.localInverse_right_inv hq
  exact ⟨_, hq', by rw [hr]; exact Manifold.halfLineCoord_nonneg q.1,
    by rw [hr, K.lift_depth]⟩

end BoundaryCollar

namespace Seam

variable {B : Bulk K γ d} {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} (S : Seam B E E' h)

/-- The height on the glued manifold, `0` off the band. -/
def height : S.Y → ℝ :=
  extend (fun u : bandOpens E.S => S.jS u) (fun u => seamHeight (u : ℝ × E.S).1) fun _ => 0

/-- The circle-valued function dual to the seam. -/
def dual (y : S.Y) : ℂ := -(Circle.exp (π * S.height y) : ℂ)

/-- The height on the band. -/
theorem height_jS {u : ℝ × E.S} (hu : u ∈ bandOpens E.S) :
    S.height (S.jS u) = seamHeight u.1 :=
  Injective.extend_apply (f := fun u : bandOpens E.S => S.jS u)
    (fun a b e => Subtype.ext (S.injOn_jS a.2 b.2 e)) _ _ ⟨u, hu⟩

/-- The height is smooth on the band. -/
theorem contMDiffAt_height {u : ℝ × E.S} (hu : u ∈ bandOpens E.S) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.height (S.jS u) := by
  have hd := S.isLocalDiffeomorphAt_jS u hu
  have hl : hd.localInverse (S.jS u) = u :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun v : ℝ × E.S => seamHeight v.1) (hd.localInverse (S.jS u)) :=
    contDiff_seamHeight.contMDiff.contMDiffAt.comp _ contMDiffAt_fst
  refine (hg.comp _ hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
    hd.localInverse_contMDiffAt.continuousAt.eventually
      ((bandOpens E.S).isOpen.mem_nhds (show hd.localInverse (S.jS u) ∈ bandOpens E.S from
        hl.symm ▸ hu))] with y hy hy'
  conv_lhs => rw [← hd.localInverse_right_inv hy]
  exact S.height_jS hy'

/-- The dual function has values in the circle. -/
theorem norm_dual (y : S.Y) : ‖S.dual y‖ = 1 := (norm_neg _).trans (Circle.norm_coe _)

/-- The dual function is smooth. -/
theorem contMDiff_dual : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ S.dual := by
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun x : ℝ => -(Circle.exp (π * x) : ℂ) := by
    refine ContDiff.contMDiff ?_
    simp only [Circle.coe_exp]
    exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp).neg
  have := E.compactSpace γ.isSide_rPlus
  intro y
  by_cases hy : ∃ u ∈ bandOpens E.S, S.jS u = y
  · obtain ⟨u, hu, rfl⟩ := hy
    exact hexp.contMDiffAt.comp _ (S.contMDiffAt_height hu)
  let C : Set S.Y := S.jS '' (Icc (-1 : ℝ) 1 ×ˢ univ)
  have hsub : Icc (-1 : ℝ) 1 ×ˢ (univ : Set E.S) ⊆ bandOpens E.S := fun u hu =>
    mem_bandOpens.2 ⟨by linarith [hu.1.1, Real.pi_gt_three], by linarith [hu.1.2, Real.pi_gt_three]⟩
  have hC : IsClosed C := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn fun u hu =>
    (S.isLocalDiffeomorphAt_jS u (hsub hu)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [hC.isOpen_compl.mem_nhds (show y ∈ Cᶜ from
    fun ⟨u, hu, e⟩ => hy ⟨u, hsub hu, e⟩)] with z hz
  have h2 : S.height z = 0 ∨ S.height z = 2 := by
    by_cases hb : ∃ u ∈ bandOpens E.S, S.jS u = z
    · obtain ⟨u, hu, rfl⟩ := hb
      rw [S.height_jS hu]
      rcases le_or_gt u.1 (-1) with h1 | h1
      · exact Or.inl (seamHeight_of_le h1)
      · exact Or.inr (seamHeight_of_ge (not_lt.1 fun h3 =>
          hz ⟨u, ⟨⟨h1.le, h3.le⟩, trivial⟩, rfl⟩))
    · exact Or.inl (extend_apply' _ _ _ fun ⟨u, e⟩ => hb ⟨u, u.2, e⟩)
  show -(Circle.exp (π * S.height z) : ℂ) = -1
  rcases h2 with e | e <;> rw [e]
  · simp
  · simp [show π * 2 = 2 * π by ring]

/-- The height is in `[0, 2]`. -/
theorem height_mem (y : S.Y) : S.height y ∈ Icc (0 : ℝ) 2 := by
  by_cases hy : ∃ u ∈ bandOpens E.S, S.jS u = y
  · obtain ⟨u, hu, rfl⟩ := hy
    rw [S.height_jS hu]
    exact seamHeight_mem _
  · rw [show S.height y = 0 from extend_apply' _ _ _ fun ⟨u, e⟩ => hy ⟨u, u.2, e⟩]
    norm_num

/-- The fibre over `1` is the seam. -/
theorem dual_eq_one_iff {y : S.Y} : S.dual y = 1 ↔ y ∈ range fun x : E.S => S.jS (0, x) := by
  rw [dual, neg_exp_eq_one_iff (S.height_mem y)]
  have hmid : ∀ x : E.S, ((0, x) : ℝ × E.S) ∈ bandOpens E.S := fun x =>
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro e
    by_cases hy : ∃ u ∈ bandOpens E.S, S.jS u = y
    · obtain ⟨⟨u, x⟩, hu, rfl⟩ := hy
      rw [S.height_jS hu, seamHeight_eq_one_iff] at e
      exact ⟨x, by rw [show u = 0 from e]⟩
    · rw [show S.height y = 0 from extend_apply' _ _ _ fun ⟨u, e⟩ => hy ⟨u, u.2, e⟩] at e
      norm_num at e
  · rintro ⟨x, rfl⟩
    rw [S.height_jS (hmid x), seamHeight_eq_one_iff]

/-- The fibre over `1` is regular. -/
theorem angularForm_dual_ne_zero {y : S.Y} (hy : S.dual y = 1) :
    Manifold.angularForm (𝓡 3) S.dual y ≠ 0 := by
  obtain ⟨x, rfl⟩ := S.dual_eq_one_iff.1 hy
  have hs : ContinuousAt (fun s : ℝ => s / π) 0 := (continuous_id.div_const π).continuousAt
  have hmid : ((0, x) : ℝ × E.S) ∈ bandOpens E.S :=
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s : ℝ => S.jS (s / π, x)) 0 :=
    (S.isLocalDiffeomorphAt_jS _ hmid).contMDiffAt.comp_of_eq
      ((contDiff_id.div_const π).contMDiff.contMDiffAt.prodMk contMDiffAt_const) (by simp)
  have h0 : (fun s : ℝ => S.jS (s / π, x)) 0 = S.jS (0, x) := by simp
  show Manifold.angularForm (𝓡 3) S.dual (S.jS (0, x)) ≠ 0
  rw [← h0]
  refine KnotClosure.angularForm_ne_zero_of_curve (γ := fun s : ℝ => S.jS (s / π, x)) (c := 1)
    norm_one
    (hc.mdifferentiableAt (by simp)) ((S.contMDiff_dual _).mdifferentiableAt (by simp)) ?_
  filter_upwards [hs.eventually (Ioo_mem_nhds (show -(1 / 2) < (0 : ℝ) / π by norm_num)
    (show (0 : ℝ) / π < 1 / 2 by norm_num))] with s hs'
  have hsb : ((s / π, x) : ℝ × E.S) ∈ bandOpens E.S :=
    mem_bandOpens.2 ⟨by linarith [hs'.1, Real.pi_gt_three], by linarith [hs'.2, Real.pi_gt_three]⟩
  show -(Circle.exp (π * S.height (S.jS (s / π, x))) : ℂ) = 1 * (Circle.exp s : ℂ)
  rw [S.height_jS hsb, seamHeight_of_abs_le (abs_le.2 ⟨hs'.1.le, hs'.2.le⟩), mul_add, mul_one,
    mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π,
    Complex.exp_pi_mul_I]
  ring

/-- The dual function increases outwards through `R₊` off the annuli. -/
theorem angularForm_dual_outward {m : M} (hm : m ∈ γ.rPlus \ γ.annuli)
    {ν : TangentSpace (𝓡∂ 3) m} (hν : Manifold.IsOutwardPointing (𝓡∂ 3) m ν) :
    0 < Manifold.angularForm (𝓡 3) S.dual (S.inclM m)
      (fun _ => mfderiv (𝓡∂ 3) (𝓡 3) S.inclM m ν) := by
  have hP := γ.isSide_rPlus
  let y : (𝓡∂ 3).boundary M := ⟨m, hP.subset_boundary hm.1⟩
  have hy : y ∈ sideOpen γ γ.rPlus := hm
  obtain ⟨hs, hb⟩ : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ S.inclM m ∧
      Bijective (mfderiv (𝓡∂ 3) (𝓡 3) S.inclM m) := S.contMDiffAt_inclM_rPlus hy
  have hd := hs.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hband : ((0, E.ofSide y) : ℝ × E.S) ∈ bandOpens E.S :=
    mem_bandOpens.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have he : S.inclM m = S.jS (0, E.ofSide y) := S.inclM_rPlus (y := y) hm.1
  have hF := (S.contMDiff_dual (S.inclM m)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hh : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun p => S.height (S.inclM p)) m :=
    ((he ▸ S.contMDiffAt_height hband).comp m hs).mdifferentiableAt (by simp)
  have hform : ∀ v : TangentSpace (𝓡∂ 3) m,
      Manifold.angularForm (𝓡 3) S.dual (S.inclM m)
        (fun _ => mfderiv (𝓡∂ 3) (𝓡 3) S.inclM m v) =
      (1 / 2) * mvfderiv (𝓡∂ 3) (fun p => S.height (S.inclM p)) m v := fun v => by
    rw [← KnotClosure.angularForm_comp hF hd v]
    exact KnotClosure.angularForm_neg_exp hh v
  have hone : S.height (S.inclM m) = 1 := by
    rw [he, S.height_jS hband, seamHeight_eq_one_iff]
  have hne : mvfderiv (𝓡∂ 3) (fun p => S.height (S.inclM p)) m ≠ 0 := fun h0 => by
    refine S.angularForm_dual_ne_zero (y := S.inclM m) ?_ ?_
    · rw [dual, hone, mul_one, Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg]
    · ext u
      obtain ⟨v, hv⟩ := hb.2 (u 0)
      rw [show u = fun _ => u 0 from funext fun i => by rw [Fin.eq_zero i], ← hv, hform, h0]
      simp
  -- near `m` the height is at most `1`
  have hπ : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hle : ∀ᶠ p in 𝓝 m, S.height (S.inclM p) ≤ 1 := by
    filter_upwards [K.eventually_exists_lift (w := ((0 : ℝ), y))
      (isLocalDiffeomorphAt_sideCoord hP hy hπ) (sideCoord_fst hP hπ).2.2
      (((isOpen_Ioo.prod (isOpen_sideOpen hP))).mem_nhds
        (show ((0 : ℝ), y) ∈ Ioo (-(π / 2)) (π / 2) ×ˢ sideOpen γ γ.rPlus from ⟨hπ, hy⟩))]
      with p hp
    obtain ⟨⟨s, y'⟩, ⟨hs', hy'⟩, h0, rfl⟩ := hp
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · exact absurd h0 (not_le.2 ((sideCoord_fst hP hs').2.1 hneg))
    · rw [(sideCoord_fst hP hs').2.2, K.lift_zero, S.inclM_rPlus hy'.1,
        S.height_jS (mem_bandOpens.2 hπ)]
      exact (seamHeight_eq_one_iff.2 rfl).le
    · have hs1 : s ∈ Ioo 0 (π / 2) := ⟨hpos, hs'.2⟩
      rw [show K.lift (sideCoord γ 1 (s, y')) = sideMap K γ 1 (s, y') from rfl,
        S.inclM_interior (sideMap_mem_interior K hP hy' hs1), ← endMap_kA B E hy',
        ← S.jS_neg s hs1, S.height_jS (mem_bandOpens.2 (show -s ∈ Ioo (-(π / 2)) (π / 2) from
          ⟨by linarith [hs'.2], by linarith [hs'.1]⟩))]
      exact ((seamHeight_sign (-s)).1 (neg_neg_of_pos hpos)).2.le
  rw [hform]
  refine mul_pos one_half_pos ?_
  let f : M → ℝ := fun p => max (1 - S.height (S.inclM p)) 0
  have hfe : f =ᶠ[𝓝 m] (fun p => 1 - S.height (S.inclM p)) :=
    hle.mono fun p hp => max_eq_left (sub_nonneg.2 hp)
  have hg : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun p => 1 - S.height (S.inclM p)) m
      (-(mvfderiv (𝓡∂ 3) (fun p => S.height (S.inclM p)) m)) := by
    have h1 := (hasMFDerivAt_const (1 : ℝ) m (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))).sub hh.hasMFDerivAt
    exact h1.congr_mfderiv (zero_sub _)
  have hfd := hg.congr_of_eventuallyEq hfe
  have hneg := Manifold.IsOutwardPointing.mfderiv_neg (f := f) hfd.mdifferentiableAt
    (fun p => by
      show max (1 - S.height (S.inclM m)) 0 ≤ max (1 - S.height (S.inclM p)) 0
      rw [hone, sub_self, max_self]
      exact le_max_right _ _)
    (fun h0 => hne (neg_eq_zero.1 (hfd.mfderiv.symm.trans h0))) hν
  rw [hfd.mfderiv] at hneg
  exact neg_neg_iff_pos.1 hneg

/-- **The closure** made from the seam. -/
def closure [CompactSpace S.Y] (hT : γ.tori = ∅) : γ.Closure S.orientation where
  T := d.body
  genusT := g
  isOfType := d.isOfType_body
  edge := d.rim
  edge_isEmbedding := d.isEmbedding_rim
  edge_disjoint := d.pairwise_disjoint_rim
  boundary_eq := d.boundary_body
  inclM := ⟨S.inclM, S.continuous_inclM hT⟩
  inclT := ⟨S.inclT, S.continuous_inclT⟩
  glue := S.inclT_rim
  cover := S.range_inclM_union_range_inclT
  injOn_inclM_plus m hm m' hm' e := by
    rcases S.eq_or_ends_of_inclM_eq hT e with h' | ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h', absurd h' hm', absurd h' hm]
  injOn_inclM_minus m hm m' hm' e := by
    rcases S.eq_or_ends_of_inclM_eq hT e with h' | ⟨h', -⟩ | ⟨-, h'⟩
    exacts [h', absurd h' hm, absurd h' hm']
  injOn_inclT_plus p hp p' hp' e := by
    rcases S.eq_or_ends_of_inclT_eq e with h' | ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h', absurd h' hp', absurd h' hp]
  injOn_inclT_minus p hp p' hp' e := by
    rcases S.eq_or_ends_of_inclT_eq e with h' | ⟨h', -⟩ | ⟨-, h'⟩
    exacts [h', absurd h' hp, absurd h' hp']
  meet_plus m hm t ht q e := by
    rcases S.glued_or_ends_of_inclM_eq_inclT hT e with h' | ⟨-, h'⟩ | ⟨h', -⟩
    exacts [h', absurd h' ht, absurd h' hm]
  meet_minus m hm t ht q e := by
    rcases S.glued_or_ends_of_inclM_eq_inclT hT e with h' | ⟨h', -⟩ | ⟨-, h'⟩
    exacts [h', absurd h' hm, absurd h' ht]
  top_eq_bottom := S.image_top.trans S.image_bottom.symm
  contMDiffOn_inclM _ hm := (S.contMDiffAt_inclM hT hm).1.contMDiffWithinAt
  positive m hm := by
    obtain ⟨A, hA, hAo⟩ := S.preservesAt_inclM hT hm
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) m) :=
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation (o.toFun m)
    have hb : b.orientation = o.toFun m := Basis.orientation_adjustToOrientation _ _
    refine ⟨b, b.map A, hb, ?_, fun j => hA _⟩
    rw [Basis.orientation_map, hb]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  dual := S.dual
  contMDiff_dual := S.contMDiff_dual
  norm_dual := S.norm_dual
  dual_eq_one y := S.dual_eq_one_iff.trans (iff_of_eq (congrArg (y ∈ ·) S.image_top.symm))
  dual_regular _ hy := S.angularForm_dual_ne_zero hy
  dual_outward _ hm _ hν := S.angularForm_dual_outward hm hν

end Seam

end GaugeAnalysis.Closure
