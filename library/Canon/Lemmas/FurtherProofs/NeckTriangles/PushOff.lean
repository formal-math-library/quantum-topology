/-
Discs in the symmetric product pushed off a coordinate disc of the surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DivisorAvoid

/-!
# Pushing a disc off a coordinate disc

On a connected surface let a map of the closed disc into the tuples of two or more entries have its
boundary off a coordinate disc of radius more than one and wind zero times about the divisor of the
centre.  It can be moved off the divisor relative to the boundary, and then the radial push away
from the centre moves all its points out of the disc of radius one.

## Main definitions

* `FurtherProofs.NeckTriangles.radialPush`: the push.

## Main results

* `FurtherProofs.NeckTriangles.continuous_map_family`: families of maps of tuples.
* `FurtherProofs.NeckTriangles.exists_homotopicRel_notMem_disc`: the push off the disc.
-/

open Set Metric Filter Topology SymmetricProductSpace HeegaardFloer
open scoped unitInterval

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis

/-- A continuous family of maps of the points gives a continuous family of maps of the tuples. -/
theorem continuous_map_family {T S S' : Type*} [TopologicalSpace T] [TopologicalSpace S]
    [TopologicalSpace S'] {d : ℕ} {F : T → S → S'} (hF : Continuous fun q : T × S => F q.1 q.2) :
    Continuous fun q : T × SymmetricProductSpace S d => SymmetricProductSpace.map (F q.1) q.2 := by
  refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 ?_
  have h : ((fun q : T × SymmetricProductSpace S d => SymmetricProductSpace.map (F q.1) q.2) ∘
      Prod.map id SymmetricProductSpace.mk) =
      fun q : T × (Fin d → S) => SymmetricProductSpace.mk fun k => F q.1 (q.2 k) :=
    funext fun q => map_mk _ _
  rw [h]
  exact SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
    hF.comp (continuous_fst.prodMk ((continuous_apply k).comp continuous_snd)))

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The radial push in a coordinate by the time `t`: it moves the points of norm at least `δ` out
of the unit disc at time one, and no point outside it. -/
def radialPush (φ : OpenPartialHomeomorph X ℂ) (δ t : ℝ) (x : X) : X :=
  if x ∈ φ.source then φ.symm ((1 + t * (max 1 (max ‖φ x‖ δ)⁻¹ - 1) : ℝ) * φ x) else x

variable {φ : OpenPartialHomeomorph X ℂ} {δ : ℝ}

/-- The factor of the push. -/
theorem norm_radialFactor_le (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖((1 + t * (max 1 (max ‖w‖ δ)⁻¹ - 1) : ℝ) * w : ℂ)‖ ≤ max ‖w‖ 1 := by
  set r := max 1 (max ‖w‖ δ)⁻¹
  have hr : 1 ≤ r := le_max_left _ _
  have hm : 0 < max ‖w‖ δ := hδ.trans_le (le_max_right _ _)
  have h0 : 0 ≤ 1 + t * (r - 1) := by nlinarith [ht.1]
  have h1 : 1 + t * (r - 1) ≤ r := by nlinarith [ht.2]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg w)).trans ?_
  rw [max_mul_of_nonneg _ _ (norm_nonneg w), one_mul]
  refine max_le_max le_rfl ?_
  rw [inv_mul_le_iff₀ hm, mul_one]
  exact le_max_left _ _

/-- The push moves no point outside the open unit disc. -/
theorem radialPush_of_one_le (t : ℝ) {x : X} (hx : x ∈ φ.source → 1 ≤ ‖φ x‖) :
    radialPush φ δ t x = x := by
  rw [radialPush]
  split_ifs with h
  · rw [max_eq_left (inv_le_one_of_one_le₀ ((hx h).trans (le_max_left _ _))), sub_self, mul_zero,
      add_zero, Complex.ofReal_one, one_mul, φ.left_inv h]
  · rfl

variable [T2Space X] {R : ℝ} (hR : 1 < R) (hφ : φ.target = ball 0 R)

include hR hφ

/-- The push is continuous. -/
theorem continuous_radialPush (hδ : 0 < δ) :
    Continuous fun q : I × X => radialPush φ δ q.1 q.2 := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ φ.target := hφ ▸ closedBall_subset_ball hR
  have hK : IsClosed (φ.symm '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub)).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ φ.source
  · have hO : IsOpen {q : I × X | q.2 ∈ φ.source} := φ.open_source.preimage continuous_snd
    have hφc : ContinuousOn (fun q : I × X => φ q.2) {q | q.2 ∈ φ.source} :=
      φ.continuousOn.comp continuous_snd.continuousOn fun q hq => hq
    have hmax : ContinuousOn (fun q : I × X => (max ‖φ q.2‖ δ)⁻¹) {q | q.2 ∈ φ.source} :=
      (hφc.norm.sup continuousOn_const).inv₀ fun q _ => (hδ.trans_le (le_max_right _ _)).ne'
    have hfac : ContinuousOn (fun q : I × X =>
        (((1 + (q.1 : ℝ) * (max 1 (max ‖φ q.2‖ δ)⁻¹ - 1) : ℝ) : ℂ) * φ q.2))
        {q | q.2 ∈ φ.source} :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add
        ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
          ((continuousOn_const.sup hmax).sub continuousOn_const)))).mul hφc
    refine ((φ.continuousOn_symm.comp hfac fun q hq => ?_).congr
      fun q hq => if_pos hq).continuousAt (hO.mem_nhds hx)
    rw [hφ, mem_ball_zero_iff]
    refine (norm_radialFactor_le hδ q.1.2 _).trans_lt (max_lt ?_ hR)
    exact mem_ball_zero_iff.1 (hφ ▸ φ.map_source hq)
  · refine (continuous_snd.continuousAt (x := (t, x))).congr ?_
    have hO : IsOpen {q : I × X | q.2 ∈ (φ.symm '' closedBall (0 : ℂ) 1)ᶜ} :=
      hK.isOpen_compl.preimage continuous_snd
    filter_upwards [hO.mem_nhds (x := (t, x)) (by
      rintro ⟨w, hw, rfl⟩; exact hx (φ.map_target (hsub hw)))] with q hq
    exact (radialPush_of_one_le _ fun h => le_of_not_ge fun h1 => hq
      ⟨φ q.2, mem_closedBall_zero_iff.2 h1, φ.left_inv h⟩).symm

omit [T2Space X] in
/-- At time one the push moves every point of norm at least `δ` out of the open unit disc. -/
theorem radialPush_one_notMem (hδ : 0 < δ) {x : X} (hx : x ∈ φ.source → δ ≤ ‖φ x‖) :
    radialPush φ δ 1 x ∉ φ.symm '' ball 0 1 := by
  rintro ⟨w, hw, he⟩
  have hwt : w ∈ φ.target := hφ ▸ ball_subset_ball hR.le hw
  by_cases h : x ∈ φ.source
  · have hm : 0 < ‖φ x‖ := hδ.trans_le (hx h)
    rw [radialPush, if_pos h, max_eq_left (hx h)] at he
    set r : ℝ := max 1 ‖φ x‖⁻¹ with hr
    have hnorm : ‖((1 + 1 * (r - 1) : ℝ) * φ x : ℂ)‖ = max ‖φ x‖ 1 := by
      rw [one_mul, add_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (le_max_left _ _)), hr,
        max_mul_of_nonneg _ _ (norm_nonneg _), one_mul, inv_mul_cancel₀ hm.ne']
    have ht : ((1 + 1 * (r - 1) : ℝ) * φ x : ℂ) ∈ φ.target := by
      rw [hφ, mem_ball_zero_iff, hnorm]
      exact max_lt (mem_ball_zero_iff.1 (hφ ▸ φ.map_source h)) hR
    rw [φ.symm.injOn hwt ht he, mem_ball_zero_iff, hnorm] at hw
    exact hw.not_ge (le_max_right _ _)
  · rw [radialPush, if_neg h] at he
    exact h (he ▸ φ.map_target hwt)

/-- A compact set of tuples none of which has the centre among its points keeps a distance from
it. -/
theorem exists_le_norm_of_notMem {d : ℕ} {K : Set (SymmetricProductSpace X d)} (hK : IsCompact K)
    (h : ∀ s ∈ K, φ.symm 0 ∉ points s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ K, ∀ x ∈ points s, x ∈ φ.source → δ ≤ ‖φ x‖ := by
  have hsub : ∀ n : ℕ, closedBall (0 : ℂ) (1 / (n + 1)) ⊆ φ.target := fun n => hφ ▸
    closedBall_subset_ball (((div_le_one (by positivity)).2 (by simp)).trans_lt hR)
  set V : ℕ → Set X := fun n => (φ.symm '' closedBall (0 : ℂ) (1 / (n + 1)))ᶜ
  have hV : ∀ n, IsOpen (V n) := fun n =>
    ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
      (φ.continuousOn_symm.mono (hsub n))).isClosed.isOpen_compl
  have hmono : Monotone V := fun n m hnm => compl_subset_compl.2 (image_mono
    (closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hnm))))
  have hcov : K ⊆ ⋃ n, {s : SymmetricProductSpace X d | ∀ x ∈ points s, x ∈ V n} := by
    intro s hs
    obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
    have hP : ∀ k, ∀ᶠ n in atTop, P k ∈ V n := by
      intro k
      by_cases hk : P k ∈ φ.source
      · have h0 : 0 < ‖φ (P k)‖ := norm_pos_iff.2 fun h0 => h _ hs (mem_points_mk.2
          ⟨k, by rw [← h0, φ.left_inv hk]⟩)
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h0)]
          with n hn
        rintro ⟨w, hw, he⟩
        rw [← he, φ.right_inv (hsub n hw)] at hn
        exact hn.not_ge (mem_closedBall_zero_iff.1 hw)
      · refine Eventually.of_forall fun n => ?_
        rintro ⟨w, hw, he⟩
        exact hk (he ▸ φ.map_target (hsub n hw))
    obtain ⟨n, hn⟩ := (eventually_all.2 hP).exists
    refine mem_iUnion.2 ⟨n, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact hn k
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => isOpen_setOf_forall_mem (hV n)) hcov
    (directed_of_isDirected_le fun n m hnm s hs x hx => hmono hnm (hs x hx))
  refine ⟨1 / (n + 1), by positivity, fun s hs x hx hxs => le_of_not_gt fun hlt => ?_⟩
  exact hn hs x hx ⟨φ x, mem_closedBall_zero_iff.2 hlt.le, φ.left_inv hxs⟩

omit [T2Space X] in
/-- **Pushing a disc off a coordinate disc.**  A disc in the tuples of two or more entries whose
boundary is off a coordinate disc and that winds zero times about the divisor of the centre is
homotopic relative to the boundary to one whose points are off the unit disc. -/
theorem exists_homotopicRel_notMem_disc [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
    [ConnectedSpace X] {d : ℕ} (hd : 2 ≤ d)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∀ x ∈ points (u z), x ∉ φ.source)
    (hw : HasWindingAt (φ.symm 0) u 0) :
    ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ ∀ z, ∀ x ∈ points (v z), x ∉ φ.symm '' ball 0 1 := by
  have h0 : (0 : ℂ) ∈ φ.target := hφ ▸ mem_ball_self (zero_lt_one.trans hR)
  obtain ⟨v, huv, hv⟩ := exists_homotopicRel_avoid hd (p := φ.symm 0)
    (fun z hz h => hu z hz _ h (φ.map_target h0)) hw
  obtain ⟨δ, hδ, hδv⟩ := exists_le_norm_of_notMem hR hφ (isCompact_range v.continuous)
    (forall_mem_range.2 hv)
  have hF := continuous_map_family (d := d) (F := fun t : I => radialPush φ δ t)
    (continuous_radialPush hR hφ hδ)
  let w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d) :=
    ⟨fun z => SymmetricProductSpace.map (radialPush φ δ 1) (v z),
      hF.comp ((continuous_const (y := (1 : I))).prodMk v.continuous)⟩
  have hid : ∀ (t : ℝ) (s : SymmetricProductSpace X d), (∀ x ∈ points s, x ∉ φ.source) →
      SymmetricProductSpace.map (radialPush φ δ t) s = s := by
    intro t s hs
    obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
    rw [map_mk]
    exact congrArg _ (funext fun k => if_neg (hs _ (mem_points_mk.2 ⟨k, rfl⟩)))
  have hzero : ∀ x, radialPush φ δ 0 x = x := fun x => by
    rw [radialPush]
    split_ifs with h
    · rw [zero_mul, add_zero, Complex.ofReal_one, one_mul, φ.left_inv h]
    · rfl
  refine ⟨w, huv.trans ⟨⟨⟨⟨fun q => SymmetricProductSpace.map (radialPush φ δ q.1) (v q.2),
    hF.comp (continuous_fst.prodMk (v.continuous.comp continuous_snd))⟩, fun z => ?_, fun z => rfl⟩,
    fun t z hz => ?_⟩⟩, fun z x hx => ?_⟩
  · obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (v z)
    show SymmetricProductSpace.map (radialPush φ δ (0 : ℝ)) (v z) = v z
    rw [← hP, map_mk]
    exact congrArg _ (funext fun k => hzero _)
  · obtain ⟨H⟩ := huv
    have he : v z = u z := (H.eq_snd 0 hz).symm.trans (H.apply_zero z)
    exact hid t _ (he ▸ hu z hz)
  · obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (v z)
    have hx' : x ∈ points (SymmetricProductSpace.map (radialPush φ δ 1) (v z)) := hx
    rw [← hP, map_mk, mem_points_mk] at hx'
    obtain ⟨k, rfl⟩ := hx'
    exact radialPush_one_notMem hR hφ hδ fun hk =>
      hδv _ (mem_range_self z) _ (hP ▸ mem_points_mk.2 ⟨k, rfl⟩) hk

end FurtherProofs.NeckTriangles

end
