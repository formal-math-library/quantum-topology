/-
Straightening a family of local diffeomorphisms near the origin.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening near the origin

A family `G` of maps of `ℝ⁴` that fix the origin with bijective differentials there is blended,
over a small radius, with its linear parts.  The blend is linear near the origin, is `G` near the
rim, has no zero but the origin, and its differential and value together fill `ℝ⁴`, so that its
directions still submerse onto the sphere.

## Main definitions and results

* `Lasagna.GlTwo.exists_contDiff_pos_below`: small smooth positive functions of a parameter.
* `Lasagna.GlTwo.linearPart`, `Lasagna.GlTwo.straight`: the linear parts and the blend.
* `Lasagna.GlTwo.IsStraightRadius`, `Lasagna.GlTwo.exists_straightRadius`: radii that serve.
* `Lasagna.GlTwo.IsStraightRadius.exists_decomp`: differential and value fill the space.
-/

open scoped ContDiff Topology RealInnerProductSpace Manifold
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A property of small positive numbers that holds locally uniformly holds of a smooth positive
function. -/
theorem exists_contDiff_pos_below [FiniteDimensional ℝ P] {Q : P → ℝ → Prop}
    (hdown : ∀ p δ δ', Q p δ → 0 < δ' → δ' ≤ δ → Q p δ')
    (hloc : ∀ p₀, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p in 𝓝 p₀, Q p δ) :
    ∃ r : P → ℝ, ContDiff ℝ ∞ r ∧ (∀ p, 0 < r p) ∧ ∀ p, Q p (r p) := by
  have hconv : ∀ p, Convex ℝ {x : ℝ | 0 < x ∧ Q p x} := fun p =>
    (ordConnected_def.2 fun x hx y hy z hz =>
      ⟨hx.1.trans_le hz.1, hdown p y z hy.2 (hx.1.trans_le hz.1) hz.2⟩ :
        OrdConnected {x : ℝ | 0 < x ∧ Q p x}).convex
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, P) (n := ⊤) hconv
    fun p₀ => by
      obtain ⟨δ, hδ, h⟩ := hloc p₀
      exact ⟨δ, h.mono fun p hp => ⟨hδ, hp⟩⟩
  exact ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun p => (hg p).1, fun p => (hg p).2⟩

/-- The linear part at the origin of the map at a parameter. -/
def linearPart (G : P × E4 → E4) (p : P) : E4 →L[ℝ] E4 :=
  (fderiv ℝ G (p, 0)).comp (ContinuousLinearMap.inr ℝ P E4)

/-- The weight of the map in the blend. -/
def straightWeight (ρ : P → ℝ) (q : P × E4) : ℝ :=
  Real.smoothTransition (4 * ‖q.2‖ / ρ q.1 - 2)

/-- The blend of the map with its linear parts over the radius `ρ`. -/
def straight (G : P × E4 → E4) (ρ : P → ℝ) (q : P × E4) : E4 :=
  linearPart G q.1 q.2 + straightWeight ρ q • (G q - linearPart G q.1 q.2)

/-- A radius over which the map is near its linear parts. -/
structure IsStraightRadius (G : P × E4 → E4) (O : Set (P × E4)) (ρ : P → ℝ) : Prop where
  /-- The radius is positive. -/
  pos : ∀ p, 0 < ρ p
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ ρ
  /-- The closed balls lie in the domain. -/
  mem : ∀ p v, ‖v‖ ≤ ρ p → (p, v) ∈ O
  /-- Map and blend are below `1/4` there. -/
  small : ∀ p v, ‖v‖ ≤ ρ p → ‖G (p, v)‖ < 1 / 4 ∧ ‖linearPart G p v‖ < 1 / 4
  /-- The differentials are near the linear part. -/
  near : ∀ p, ∃ m : ℝ, 0 < m ∧ (∀ w, m * ‖w‖ ≤ ‖linearPart G p w‖) ∧ ∀ v, ‖v‖ ≤ ρ p → ∀ w,
    ‖fderiv ℝ G (p, v) (0, w) - linearPart G p w‖ ≤ m / 4 * ‖w‖

/-- **Small radii serve.** -/
theorem exists_straightRadius [FiniteDimensional ℝ P] {G : P × E4 → E4} {O : Set (P × E4)}
    (hO : IsOpen O) (hmem : ∀ p, (p, (0 : E4)) ∈ O) (hG : ContDiffOn ℝ ∞ G O)
    (h0 : ∀ p, G (p, 0) = 0) (hbij : ∀ p, Injective (linearPart G p)) :
    ∃ ρ, IsStraightRadius G O ρ := by
  set Q : P → ℝ → Prop := fun p δ => ∃ m : ℝ, 0 < m ∧ (∀ w, m * ‖w‖ ≤ ‖linearPart G p w‖) ∧
    ∀ v, ‖v‖ ≤ δ → (p, v) ∈ O ∧ (‖G (p, v)‖ < 1 / 4 ∧ ‖linearPart G p v‖ < 1 / 4) ∧
      ∀ w, ‖fderiv ℝ G (p, v) (0, w) - linearPart G p w‖ ≤ m / 4 * ‖w‖
  have hd : ContinuousOn (fderiv ℝ G) O := hG.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨ρ, hρ, hρ0, hQ⟩ := exists_contDiff_pos_below (Q := Q)
    (fun p δ δ' ⟨m, hm, hA, hv⟩ _ hle => ⟨m, hm, hA, fun v hv' => hv v (hv'.trans hle)⟩)
    fun p₀ => by
      obtain ⟨K, hK, hanti⟩ := (linearPart G p₀).toLinearMap.exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 (hbij p₀))
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      set m : ℝ := (K : ℝ)⁻¹ / 2
      have hm : 0 < m := by positivity
      have hl : ∀ w, 2 * m * ‖w‖ ≤ ‖linearPart G p₀ w‖ := fun w => by
        have h : ‖w‖ ≤ K * ‖linearPart G p₀ w‖ := by
          simpa using hanti.le_mul_dist w 0
        calc 2 * m * ‖w‖ = (K : ℝ)⁻¹ * ‖w‖ := by ring
          _ ≤ (K : ℝ)⁻¹ * (K * ‖linearPart G p₀ w‖) := by gcongr
          _ = ‖linearPart G p₀ w‖ := by field_simp
      have hL : ContinuousAt (linearPart G) p₀ :=
        ((hd.continuousAt (hO.mem_nhds (hmem p₀))).comp (x := p₀)
          (f := fun p : P => (p, (0 : E4))) (continuous_id.prodMk continuous_const).continuousAt)
            |>.clm_comp continuousAt_const
      have hA : ContinuousAt (fun q : P × E4 => linearPart G q.1) (p₀, 0) :=
        ContinuousAt.comp (x := (p₀, (0 : E4))) (g := linearPart G) hL continuousAt_fst
      have hD : ContinuousAt
          (fun q : P × E4 => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E4)) (p₀, 0) :=
        (hd.continuousAt (hO.mem_nhds (hmem p₀))).clm_comp continuousAt_const
      have hGc : ContinuousAt G (p₀, 0) := hG.continuousOn.continuousAt (hO.mem_nhds (hmem p₀))
      have hev : ∀ᶠ q : P × E4 in 𝓝 (p₀, 0), q ∈ O ∧ ‖G q‖ < 1 / 4 ∧
          ‖linearPart G q.1 q.2‖ < 1 / 4 ∧ ‖linearPart G q.1 - linearPart G p₀‖ < m / 8 ∧
          ‖(fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P E4) - linearPart G p₀‖ < m / 8 :=
        (Filter.eventually_of_mem (hO.mem_nhds (hmem p₀)) fun q hq => hq).and <|
          (hGc.norm.eventually_lt_const (by simp [h0])).and <|
            ((hA.clm_apply continuousAt_snd).norm.eventually_lt_const (by simp)).and <|
              ((hA.sub continuousAt_const).norm.eventually_lt_const (by simp [hm])).and
                ((hD.sub continuousAt_const).norm.eventually_lt_const
                  (by simp [linearPart, hm]))
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
      refine ⟨δ / 2, half_pos hδ, eventually_of_mem hU fun p hp => ⟨m, hm, fun w => ?_,
        fun v hv => ?_⟩⟩
      · have h := hUV (a := (p, 0)) ⟨hp, hδV (mem_ball_self hδ)⟩
        have h1 := ((linearPart G p - linearPart G p₀).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right h.2.2.2.1.le (norm_nonneg w))
        rw [sub_apply, norm_sub_rev] at h1
        nlinarith [hl w, norm_sub_norm_le (linearPart G p₀ w) (linearPart G p w), norm_nonneg w]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hUV (a := (p, v))
          ⟨hp, hδV (by rw [mem_ball_zero_iff]; exact hv.trans_lt (half_lt_self hδ))⟩
        refine ⟨h1, ⟨h2, h3⟩, fun w => ?_⟩
        have h6 : ‖(fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4) - linearPart G p‖
            ≤ m / 4 := (norm_sub_le_norm_sub_add_norm_sub _ (linearPart G p₀) _).trans (by
              rw [norm_sub_rev (linearPart G p₀)]; linarith [show ‖linearPart G p -
                linearPart G p₀‖ < m / 8 from h4])
        have h7 := ((fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4) -
          linearPart G p).le_of_opNorm_le h6 w
        rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h7
        exact h7
  exact ⟨ρ, hρ0, hρ, fun p v hv => let ⟨_, _, _, h⟩ := hQ p; (h v hv).1,
    fun p v hv => let ⟨_, _, _, h⟩ := hQ p; (h v hv).2.1,
    fun p => let ⟨m, hm, hA, h⟩ := hQ p; ⟨m, hm, hA, fun v hv => (h v hv).2.2⟩⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem straightWeight_mem (ρ : P → ℝ) (q : P × E4) : straightWeight ρ q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem straightWeight_of_le {ρ : P → ℝ} {q : P × E4} (hρ : 0 < ρ q.1) (h : 2 * ‖q.2‖ ≤ ρ q.1) :
    straightWeight ρ q = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [sub_nonpos, div_le_iff₀ hρ]
  linarith

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem straightWeight_of_ge {ρ : P → ℝ} {q : P × E4} (hρ : 0 < ρ q.1)
    (h : 3 * ρ q.1 ≤ 4 * ‖q.2‖) : straightWeight ρ q = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hρ]
  linarith

namespace IsStraightRadius

variable {G : P × E4 → E4} {O : Set (P × E4)} {ρ : P → ℝ} (h : IsStraightRadius G O ρ)
include h

/-- Near the origin the blend is linear. -/
theorem straight_of_le {p : P} {v : E4} (hv : 2 * ‖v‖ ≤ ρ p) :
    straight G ρ (p, v) = linearPart G p v := by
  rw [straight, straightWeight_of_le (q := (p, v)) (h.pos p) hv, zero_smul, add_zero]

/-- Near the rim it is the map. -/
theorem straight_of_ge {p : P} {v : E4} (hv : 3 * ρ p ≤ 4 * ‖v‖) :
    straight G ρ (p, v) = G (p, v) := by
  rw [straight, straightWeight_of_ge (q := (p, v)) (h.pos p) hv, one_smul, add_sub_cancel]

theorem norm_straight_lt {p : P} {v : E4} (hv : ‖v‖ ≤ ρ p) : ‖straight G ρ (p, v)‖ < 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.small p v hv
  set s := straightWeight ρ (p, v)
  obtain ⟨hs0, hs1⟩ := straightWeight_mem ρ (p, v)
  have e : straight G ρ (p, v) = (1 - s) • linearPart G p v + s • G (p, v) := by
    simp only [straight, s]
    module
  rw [← mem_ball_zero_iff, e]
  exact convex_ball (0 : E4) (1 / 4) (mem_ball_zero_iff.2 h2) (mem_ball_zero_iff.2 h1)
    (sub_nonneg.2 hs1) hs0 (sub_add_cancel _ _)

variable (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
include hO hG

theorem hasFDerivAt_slice {p : P} {v : E4} (hv : ‖v‖ ≤ ρ p) :
    HasFDerivAt (fun x => G (p, x))
      ((fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4)) v :=
  HasFDerivAt.comp (g := G) v
    ((hG.contDiffAt (hO.mem_nhds (h.mem p v hv))).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)

theorem norm_sub_le {p : P} {v : E4} (hv : ‖v‖ ≤ ρ p) (h0 : G (p, 0) = 0) {m : ℝ}
    (hm : ∀ x, ‖x‖ ≤ ρ p → ∀ w, ‖fderiv ℝ G (p, x) (0, w) - linearPart G p w‖ ≤ m * ‖w‖) :
    ‖G (p, v) - linearPart G p v‖ ≤ m * ‖v‖ := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • v‖ ≤ ρ p := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun t : ℝ => G (p, t • v) - t • linearPart G p v)
      (fderiv ℝ G (p, t • v) (0, v) - linearPart G p v) (Icc 0 1) t := fun t ht => by
    have h1 := (h.hasFDerivAt_slice hO hG (hb t ht)).comp_hasDerivAt t
      ((hasDerivAt_id' t).smul_const v)
    exact ((h1.congr_deriv (by simp)).sub
      (((hasDerivAt_id' t).smul_const _).congr_deriv (one_smul ℝ _))).hasDerivWithinAt
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hd
    fun t ht => hm _ (hb t (Ico_subset_Icc_self ht)) v
  simpa [h0] using this

/-- The blend has no zero but the origin. -/
theorem straight_ne_zero {p : P} {v : E4} (hv : ‖v‖ ≤ ρ p) (hv0 : v ≠ 0) (h0 : G (p, 0) = 0) :
    straight G ρ (p, v) ≠ 0 := by
  obtain ⟨m, hm, hA, hd⟩ := h.near p
  intro he
  have h1 := h.norm_sub_le hO hG hv h0 hd
  obtain ⟨hs0, hs1⟩ := straightWeight_mem ρ (p, v)
  have h2 : linearPart G p v = -(straightWeight ρ (p, v) • (G (p, v) - linearPart G p v)) :=
    eq_neg_of_add_eq_zero_left he
  have h3 := hA v
  rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hs0] at h3
  nlinarith [norm_pos_iff.2 hv0, norm_nonneg (G (p, v) - linearPart G p v)]

theorem contDiffAt_straight {p : P} {v : E4} (hv : ‖v‖ < ρ p) (hmem : ∀ p, (p, (0 : E4)) ∈ O) :
    ContDiffAt ℝ ∞ (straight G ρ) (p, v) := by
  have hL : ContDiffAt ℝ ∞ (fun q : P × E4 => linearPart G q.1 q.2) (p, v) :=
    (((hG.fderiv_of_isOpen hO (m := ∞) le_rfl).contDiffAt (hO.mem_nhds (hmem p))).comp
      (f := fun q : P × E4 => (q.1, (0 : E4))) (p, v)
        (contDiffAt_fst.prodMk contDiffAt_const)).clm_apply
      (contDiffAt_const.prodMk contDiffAt_snd)
  rcases eq_or_ne v 0 with rfl | hv0
  · refine hL.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const (y := (2 : ℝ))).mul continuous_snd.norm).continuousAt
      (x := (p, (0 : E4))) |>.eventually_lt (h.contDiff.continuous.comp continuous_fst).continuousAt
        (by simpa using h.pos p)] with q hq
    exact h.straight_of_le hq.le
  · have hs : ContDiffAt ℝ ∞ (straightWeight ρ) (p, v) :=
      Real.smoothTransition.contDiffAt.comp (p, v)
        (((contDiffAt_const.mul (contDiffAt_snd.norm ℝ hv0)).div
          (h.contDiff.contDiffAt.comp (p, v) contDiffAt_fst) (h.pos p).ne').sub contDiffAt_const)
    exact hL.add (hs.smul ((hG.contDiffAt (hO.mem_nhds (h.mem p v hv.le))).sub hL))

/-- **The differential of the blend and its value fill the space.** -/
theorem exists_decomp {p : P} {v : E4} (hv : ‖v‖ < ρ p) (hv0 : v ≠ 0) (h0 : G (p, 0) = 0)
    (u : E4) :
    ∃ (w : E4) (c : ℝ),
      fderiv ℝ (fun x => straight G ρ (p, x)) v w + c • straight G ρ (p, v) = u := by
  obtain ⟨m, hm, hA, hd⟩ := h.near p
  have h1 := h.norm_sub_le hO hG hv.le h0 hd
  set s := straightWeight ρ (p, v)
  obtain ⟨hs0, hs1⟩ := straightWeight_mem ρ (p, v)
  set A := linearPart G p
  set D := (fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4)
  -- the differential on vectors orthogonal to the ray
  have hn : DifferentiableAt ℝ (fun x : E4 => ‖x‖) v :=
    (contDiffAt_norm ℝ hv0 (n := 1)).differentiableAt (by simp)
  have hsw : HasFDerivAt (fun x => straightWeight ρ (p, x))
      ((deriv Real.smoothTransition (4 * ‖v‖ / ρ p - 2) * (4 / ρ p)) •
        fderiv ℝ (fun x : E4 => ‖x‖) v) v := by
    have ha : HasDerivAt (fun r : ℝ => 4 * r / ρ p - 2) (4 / ρ p) ‖v‖ := by
      simpa using (((hasDerivAt_id' ‖v‖).const_mul 4).div_const (ρ p)).sub_const 2
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp
      ‖v‖ ha).comp_hasFDerivAt v hn.hasFDerivAt
  have hst := (A.hasFDerivAt (x := v)).add
    (hsw.smul ((h.hasFDerivAt_slice hO hG hv.le).sub (A.hasFDerivAt (x := v))))
  have hperp : ∀ w, ⟪v, w⟫ = 0 → fderiv ℝ (fun x => straight G ρ (p, x)) v w =
      A w + s • (D w - A w) := fun w hw => by
    have hz : fderiv ℝ (fun x : E4 => ‖x‖) v w = 0 := by
      have hsq := (hn.hasFDerivAt.mul hn.hasFDerivAt).unique
        ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => (sq ‖x‖).symm))
      have hsq' := congrArg (fun L : E4 →L[ℝ] ℝ => L w) hsq
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, hw, mul_zero, ← two_mul] at hsq'
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hsq').resolve_left two_ne_zero)).resolve_left
        (norm_ne_zero_iff.2 hv0)
    rw [show fderiv ℝ (fun x => straight G ρ (p, x)) v = _ from hst.fderiv]
    simp [hz, A, D, s]
  -- a linear map near `A`
  set κ : E4 →L[ℝ] ℝ := ⟪v, v⟫⁻¹ • innerSL ℝ v
  set Z : E4 →L[ℝ] E4 := ContinuousLinearMap.id ℝ E4 - κ.smulRight v
  set L : E4 →L[ℝ] E4 := A + s • ((D - A).comp Z + κ.smulRight (G (p, v) - A v))
  have hLinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx => by_contra fun hx0 => ?_
    have hκ : |κ x| * ‖v‖ ≤ ‖x‖ := by
      simp only [κ, smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_inv,
        real_inner_self_eq_norm_sq, abs_pow, abs_norm]
      have := abs_real_inner_le_norm v x
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hZ : ‖Z x‖ ≤ 2 * ‖x‖ := by
      refine (_root_.norm_sub_le x (κ x • v)).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (add_le_add le_rfl hκ).trans_eq (two_mul _).symm
    have hE : ‖(D - A) (Z x) + κ x • (G (p, v) - A v)‖ ≤ 3 / 4 * m * ‖x‖ := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(D - A) (Z x)‖ ≤ m / 4 * ‖Z x‖ := by simpa [D] using hd v hv.le (Z x)
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (κ x))]
    have hAx : A x = -(s • ((D - A) (Z x) + κ x • (G (p, v) - A v))) :=
      eq_neg_of_add_eq_zero_left hx
    have h3 := hA x
    rw [hAx, norm_neg, norm_smul, Real.norm_of_nonneg hs0] at h3
    nlinarith [norm_pos_iff.2 hx0, norm_nonneg ((D - A) (Z x) + κ x • (G (p, v) - A v))]
  obtain ⟨x, rfl⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).1 hLinj u
  refine ⟨Z x, κ x, ?_⟩
  rw [hperp _ (by simp [Z, κ, inner_sub_right, real_inner_smul_right, mul_comm ⟪v, x⟫,
    mul_assoc, hv0])]
  simp [L, straight, Z, A, s]
  module

end IsStraightRadius

end Lasagna.GlTwo

end
