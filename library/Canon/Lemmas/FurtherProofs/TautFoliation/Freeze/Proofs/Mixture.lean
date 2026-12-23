/-
One-forms that are near to a contact form, read in a chart of a field.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.ReebField
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.VerticalSpace

/-!
# Forms near to a contact form in a chart of a field

Let a contact form `a` on three-space be positive in the vertical direction, and let the horizontal
part of `da` have the sign of the contact volume.  If a form `a'` is near to `a`, and `da'` near to
a convex combination of `da` and a horizontal two-form, then `a'` is a contact form too, and its
Reeb vectors are near to the cone spanned by the vertical direction and the Reeb vectors of `a`.

## Main definitions

* `FurtherProofs.TautFoliation.unitFrame`: the standard frame of three-space;
* `FurtherProofs.TautFoliation.volumeOf`: the contact volume of a one-form on three-space;
* `FurtherProofs.TautFoliation.mixVector`: the vectors between the kernel of `da` and the axis;
* `FurtherProofs.TautFoliation.IsMixed`: the relation between the two forms on three-space;
* `FurtherProofs.TautFoliation.IsNearAt`: the relation between two forms on a three-manifold.

## Main results

* `FurtherProofs.TautFoliation.exists_pos_forall_isMixed`
* `FurtherProofs.TautFoliation.IsMixed.isNearAt`
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 IsPositiveAt contactVolume frame)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The standard frame of three-space. -/
def unitFrame (i : Fin 3) : Space3 := EuclideanSpace.single i 1

theorem span_unitFrame : Submodule.span ℝ (range unitFrame) = ⊤ := by
  have h : unitFrame = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext i
    simp [unitFrame]
  rw [h]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq

/-- The contact volume of a one-form on three-space. -/
def volumeOf (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (y : Space3) : ℝ :=
  a y ![kernelVector unitFrame (extDeriv a y)]

/-- The kernel vector of a two-form between `da` at `y` and the horizontal part of `da` at `b`. -/
def mixVector (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (b y : Space3) (u : ℝ) : Space3 :=
  (1 - u) • kernelVector unitFrame (extDeriv a y) +
    (u * extDeriv a b ![unitFrame 0, unitFrame 1]) • unitFrame 2

/-- At `y` the form `a'` is near to `a`, positive in the vertical direction and contact with the
sign of `a`, and the kernel vector of `da'` is near to a vector between the one of `da` and a
vertical one. -/
structure IsMixed (a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) (N : Space3 → Space3 →L[ℝ] E) (ε : ℝ)
    (b y : Space3) (u : ℝ) : Prop where
  mem_Icc : u ∈ Icc (0 : ℝ) 1
  pos : 0 < volumeOf a y * volumeOf a' y
  pos_vertical : 0 < a' y ![unitFrame 2]
  pos_density : 0 < volumeOf a y * extDeriv a b ![unitFrame 0, unitFrame 1]
  abs_sub_le : ∀ v, |a' y ![v] - a y ![v]| ≤ ε * ‖N y v‖
  le : ‖N y (kernelVector unitFrame (extDeriv a' y) - mixVector a b y u)‖ ≤
    ε * ‖N y (kernelVector unitFrame (extDeriv a' y))‖

variable {a a' : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {N : Space3 → Space3 →L[ℝ] E} {ε u : ℝ}
  {V : Set Space3} {b y : Space3}

theorem continuous_extDeriv (ha : ContDiff ℝ ∞ a) : Continuous (extDeriv a) := by
  have h := ((Manifold.isSmoothForm_self_iff a).2 ha).extDeriv
  rw [Manifold.extDeriv_self] at h
  exact ((Manifold.isSmoothForm_self_iff _).1 h).continuous

theorem continuous_volumeOf (ha : ContDiff ℝ ∞ a) : Continuous (volumeOf a) := by
  have h : volumeOf a = fun y => toLinear (a y) (kernelVector unitFrame (extDeriv a y)) :=
    funext fun y => (toLinear_apply _ _).symm
  rw [h]
  exact (toLinear.continuous.comp ha.continuous).clm_apply
    ((kernelVector unitFrame).continuous.comp (continuous_extDeriv ha))

/-- Near a compact set the relations of `IsMixed` hold for all linear forms `p` near to `a` and all
vectors `k` near to the mixed one. -/
theorem exists_pos_forall_mixed (hV : IsOpen V) (ha : ContDiff ℝ ∞ a) (hN : ContinuousOn N V)
    (hNi : ∀ y ∈ V, Function.Injective (N y)) (hε : 0 < ε) {B : Set (Space3 × Space3)}
    (hB : IsCompact B) (hBV : ∀ z ∈ B, z.2 ∈ V) (h1 : ∀ z ∈ B, 0 < a z.2 ![unitFrame 2])
    (h2 : ∀ z ∈ B, 0 < volumeOf a z.2 * extDeriv a z.1 ![unitFrame 0, unitFrame 1]) :
    ∃ η > 0, ∀ z ∈ B, ∀ b y, dist b z.1 < η → dist y z.2 < η → ∀ u ∈ Icc (0 : ℝ) 1, ∀ p k,
      ‖p - toLinear (a y)‖ < η → ‖k - mixVector a b y u‖ < η → 0 < volumeOf a y * p k ∧
        0 < p (unitFrame 2) ∧ 0 < volumeOf a y * extDeriv a b ![unitFrame 0, unitFrame 1] ∧
          ‖N y (k - mixVector a b y u)‖ ≤ ε * ‖N y k‖ := by
  let Z := Space3 × Space3 × ℝ × (Space3 →L[ℝ] ℝ) × Space3
  have e1 := continuous_extDeriv ha
  have hg : Continuous fun z : Z => extDeriv a z.1 ![unitFrame 0, unitFrame 1] :=
    (ContinuousAlternatingMap.apply ℝ Space3 ℝ _).continuous.comp (e1.comp continuous_fst)
  have hv : Continuous fun z : Z => volumeOf a z.2.1 :=
    (continuous_volumeOf ha).comp continuous_snd.fst
  have hp : Continuous fun z : Z => toLinear (a z.2.1) + z.2.2.2.1 :=
    (toLinear.continuous.comp (ha.continuous.comp continuous_snd.fst)).add
      continuous_snd.snd.snd.fst
  have hk : Continuous fun z : Z => mixVector a z.1 z.2.1 z.2.2.1 + z.2.2.2.2 :=
    (((continuous_const.sub continuous_snd.snd.fst).smul ((kernelVector unitFrame).continuous.comp
      (e1.comp continuous_snd.fst))).add ((continuous_snd.snd.fst.mul hg).smul
        continuous_const)).add continuous_snd.snd.snd.snd
  -- the set where the inequalities hold
  let O : Set Z := {z | z.2.1 ∈ V ∧ 0 < volumeOf a z.2.1 *
    (toLinear (a z.2.1) + z.2.2.2.1) (mixVector a z.1 z.2.1 z.2.2.1 + z.2.2.2.2) ∧
    0 < (toLinear (a z.2.1) + z.2.2.2.1) (unitFrame 2) ∧
    0 < volumeOf a z.2.1 * extDeriv a z.1 ![unitFrame 0, unitFrame 1] ∧
    ‖N z.2.1 z.2.2.2.2‖ < ε * ‖N z.2.1 (mixVector a z.1 z.2.1 z.2.2.1 + z.2.2.2.2)‖}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, h3, h4, h5, h6⟩ => ?_
    have hy : ContinuousAt (fun z : Z => z.2.1) z := continuous_snd.fst.continuousAt
    have hN' : ContinuousAt (fun z : Z => N z.2.1) z :=
      ContinuousAt.comp (f := fun z : Z => z.2.1) (hN.continuousAt (hV.mem_nhds hz)) hy
    filter_upwards [hy.eventually_mem (hV.mem_nhds hz),
      continuousAt_const.eventually_lt (hv.mul (hp.clm_apply hk)).continuousAt h3,
      continuousAt_const.eventually_lt (hp.clm_apply continuous_const).continuousAt h4,
      continuousAt_const.eventually_lt (hv.mul hg).continuousAt h5,
      (hN'.clm_apply continuous_snd.snd.snd.snd.continuousAt).norm.eventually_lt
        (continuousAt_const.mul (hN'.clm_apply hk.continuousAt).norm) h6]
      with w h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  let G : (Space3 × Space3) × ℝ → Z := fun z => (z.1.1, z.1.2, z.2, 0, 0)
  have hG : Continuous G := by fun_prop
  obtain ⟨η, hη, hs⟩ := ((hB.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
    hG).exists_thickening_subset_open hO (by
      rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      have h3 : 0 < volumeOf a z.2 * toLinear (a z.2) (mixVector a z.1 z.2 u) := by
        rw [mixVector, map_add, map_smul, map_smul, toLinear_apply, toLinear_apply]
        change 0 < volumeOf a z.2 * ((1 - u) * volumeOf a z.2 +
          u * extDeriv a z.1 ![unitFrame 0, unitFrame 1] * a z.2 ![unitFrame 2])
        have h4 := mul_pos (h2 z hz) (h1 z hz)
        have h5 : 0 < volumeOf a z.2 ^ 2 := by
          have := left_ne_zero_of_mul (h2 z hz).ne'
          positivity
        rcases hu.1.eq_or_lt with rfl | h6
        · linarith
        · nlinarith [mul_pos h6 h4, mul_nonneg (sub_nonneg.2 hu.2) h5.le]
      have h4 : mixVector a z.1 z.2 u ≠ 0 := fun h4 => by
        rw [h4, map_zero, mul_zero] at h3
        exact h3.false
      have h5 : N z.2 (mixVector a z.1 z.2 u) ≠ 0 := fun h5 =>
        h4 (hNi _ (hBV _ hz) (h5.trans (map_zero _).symm))
      refine ⟨hBV _ hz, by simpa [G] using h3, by simpa [G, toLinear_apply] using h1 z hz,
        h2 z hz, ?_⟩
      change ‖N z.2 0‖ < ε * ‖N z.2 (mixVector a z.1 z.2 u + 0)‖
      rw [map_zero, norm_zero, add_zero]
      positivity)
  refine ⟨η, hη, fun z hz b y hb hy u hu p k hp hk => ?_⟩
  have h1 := hs (a := (b, y, u, p - toLinear (a y), k - mixVector a b y u))
    (Metric.mem_thickening_iff.2
      ⟨_, mem_image_of_mem G (show (z, u) ∈ B ×ˢ Icc (0 : ℝ) 1 from ⟨hz, hu⟩), ?_⟩)
  · simp only [O, mem_ofPred_eq, add_sub_cancel] at h1
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.le⟩
  · exact max_lt hb (max_lt hy (max_lt (by rwa [dist_self]) (max_lt (by rwa [dist_zero_right])
      (by rwa [dist_zero_right]))))

/-- The linear forms of a blend are near to those of the old form. -/
theorem IsBlend.norm_sub_le (h : IsBlend a a' ε b y u) (hε : 0 ≤ ε) :
    ‖toLinear (a' y) - toLinear (a y)‖ ≤ ε :=
  ContinuousLinearMap.opNorm_le_bound _ hε fun v => by
    rw [_root_.sub_apply, toLinear_apply, toLinear_apply]
    exact h.abs_sub_le v

/-- The kernel vectors of a blend are near to the mixed ones. -/
theorem IsBlend.norm_kernelVector_sub_le (h : IsBlend a a' ε b y u) :
    ‖kernelVector unitFrame (extDeriv a' y) - mixVector a b y u‖ ≤ 3 * ε := by
  have h1 : ∀ i, ‖unitFrame i‖ = 1 := fun i => by simp [unitFrame]
  have h2 : flat (unitFrame 2) = 0 := flat_vertical
  have h3 : ∀ i ≠ 2, flat (unitFrame i) = unitFrame i := fun i hi => by
    simp [flat_apply, unitFrame, hi.symm]
  have h4 : ∀ i j, |extDeriv a' y ![unitFrame i, unitFrame j] -
      ((1 - u) * extDeriv a y ![unitFrame i, unitFrame j] +
        u * extDeriv a b ![flat (unitFrame i), flat (unitFrame j)])| ≤ ε := fun i j =>
    (h.abs_extDeriv_sub_le _ _).trans_eq (by rw [h1, h1, mul_one, mul_one])
  have h5 : ∀ v, extDeriv a b ![v, 0] = 0 := fun v => (extDeriv a b).map_coord_zero 1 rfl
  have h6 : ∀ v, extDeriv a b ![0, v] = 0 := fun v => (extDeriv a b).map_coord_zero 0 rfl
  have h7 := h4 1 2
  have h8 := h4 2 0
  have h9 := h4 0 1
  rw [h2, h5, mul_zero, add_zero] at h7
  rw [h2, h6, mul_zero, add_zero] at h8
  rw [h3 0 (by decide), h3 1 (by decide)] at h9
  have h10 : kernelVector unitFrame (extDeriv a' y) - mixVector a b y u =
      (extDeriv a' y ![unitFrame 1, unitFrame 2] -
        (1 - u) * extDeriv a y ![unitFrame 1, unitFrame 2]) • unitFrame 0 +
      (extDeriv a' y ![unitFrame 2, unitFrame 0] -
        (1 - u) * extDeriv a y ![unitFrame 2, unitFrame 0]) • unitFrame 1 +
      (extDeriv a' y ![unitFrame 0, unitFrame 1] -
        ((1 - u) * extDeriv a y ![unitFrame 0, unitFrame 1] +
          u * extDeriv a b ![unitFrame 0, unitFrame 1])) • unitFrame 2 := by
    rw [mixVector, kernelVector_apply, kernelVector_apply]
    module
  rw [h10]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul, h1, h1, h1, mul_one, mul_one, mul_one]
  simp only [Real.norm_eq_abs]
  linarith

/-- Injective linear maps are bounded below near a compact set. -/
theorem exists_pos_forall_mul_norm_le {B : Set Space3} (hB : IsCompact B) (hV : IsOpen V)
    (hBV : B ⊆ V) (hN : ContinuousOn N V) (hNi : ∀ y ∈ V, Function.Injective (N y)) :
    ∃ c > 0, ∃ δ > 0, ∀ z ∈ B, ∀ y, dist y z < δ → ∀ v, c * ‖v‖ ≤ ‖N y v‖ := by
  obtain ⟨δ, hδ, hs⟩ := hB.exists_cthickening_subset_open hV hBV
  obtain ⟨c, hc, h⟩ := ((hB.cthickening (r := δ)).prod (isCompact_sphere (0 : Space3) 1))
    |>.exists_forall_le' (f := fun z => ‖N z.1 z.2‖) (a := 0)
    ((((hN.mono hs).comp continuousOn_fst fun z hz => hz.1).clm_apply continuousOn_snd).norm)
    fun z hz => norm_pos_iff.2 fun h0 => by
      have h1 := hNi _ (hs hz.1) (h0.trans (map_zero _).symm)
      have h2 : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.1 hz.2
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
  refine ⟨c, hc, δ, hδ, fun z hz y hy v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have h1 := h (y, ‖v‖⁻¹ • v) ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ hz hy.le,
      mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])⟩
    have h2 : c ≤ ‖v‖⁻¹ * ‖N y v‖ := by
      simpa [norm_smul] using h1
    rwa [le_inv_mul_iff₀ (norm_pos_iff.2 hv), mul_comm] at h2

/-- **Blends near a compact set are mixed**, if they are close enough. -/
theorem exists_pos_forall_isMixed (hV : IsOpen V) (ha : ContDiff ℝ ∞ a) (hN : ContinuousOn N V)
    (hNi : ∀ y ∈ V, Function.Injective (N y)) (hε : 0 < ε) {B : Set (Space3 × Space3)}
    (hB : IsCompact B) (hBV : ∀ z ∈ B, z.2 ∈ V) (h1 : ∀ z ∈ B, 0 < a z.2 ![unitFrame 2])
    (h2 : ∀ z ∈ B, 0 < volumeOf a z.2 * extDeriv a z.1 ![unitFrame 0, unitFrame 1]) :
    ∃ η > 0, ∀ z ∈ B, ∀ b y, dist b z.1 < η → dist y z.2 < η → ∀ a' u, IsBlend a a' η b y u →
      IsMixed a a' N ε b y u := by
  obtain ⟨η₁, hη₁, h⟩ := exists_pos_forall_mixed hV ha hN hNi hε hB hBV h1 h2
  obtain ⟨c, hc, η₂, hη₂, h'⟩ := exists_pos_forall_mul_norm_le (hB.image continuous_snd) hV
    (by rintro _ ⟨z, hz, rfl⟩; exact hBV z hz) hN hNi
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η > 0, 3 * η < η₁ ∧ η ≤ η₂ ∧ η ≤ ε * c :=
    ⟨min (η₁ / 4) (min η₂ (ε * c)), by positivity,
      by linarith [min_le_left (η₁ / 4) (min η₂ (ε * c))],
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η, hη, fun z hz b y hb hy a' u hu => ?_⟩
  obtain ⟨h3, h4, h5, h6⟩ := h z hz b y (by linarith) (by linarith) u hu.mem_Icc (toLinear (a' y))
    (kernelVector unitFrame (extDeriv a' y)) ((hu.norm_sub_le hη.le).trans_lt (by linarith))
    (hu.norm_kernelVector_sub_le.trans_lt (by linarith))
  rw [toLinear_apply] at h3 h4
  refine ⟨hu.mem_Icc, h3, h4, h5, fun v => (hu.abs_sub_le v).trans ?_, h6⟩
  calc η * ‖v‖ ≤ ε * (c * ‖v‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hη3 (norm_nonneg _)
    _ ≤ ε * ‖N y v‖ := mul_le_mul_of_nonneg_left
      (h' _ (mem_image_of_mem _ hz) y (hy.trans_le hη2) v) hε.le

section Manifold

open Module GaugeAnalysis.ContactExistence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {X : M → Space3} {e : M → E} {x : M}
  {l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : Space3 ≃L[ℝ] Space3}

/-- The form `l'` is at `x` a contact form that is positive on `X` and near to `l`, and its Reeb
vectors are near to the cone spanned by `X` and the Reeb vectors of `l`. -/
structure IsNearAt (o : Manifold.Orientation (𝓡 3) M) (e : M → E) (ε : ℝ) (X : M → Space3)
    (l l' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) : Prop where
  isPositiveAt : IsPositiveAt o (contactVolume l') x
  pos : 0 < l' x ![X x]
  abs_sub_le : ∀ v : Space3, |l' x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖
  exists_add : ∀ v : Space3, v ∈ reebAt l' x → ∃ a ≥ (0 : ℝ), ∃ u : Space3,
    (u = 0 ∨ u ∈ reebAt l x) ∧ ‖differential (𝓡 3) 𝓘(ℝ, E) e x (v - a • X x - u)‖ ≤
      ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖

/-- The contact volume of a form on the frame of a chart. -/
theorem exists_contactVolume_frame_eq (x : M) (D : Space3 ≃L[ℝ] Space3) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      ∀ (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ),
        (∀ v : Space3, l x ![v] = a y ![D v]) →
        (∀ v w : Space3, Manifold.extDeriv (𝓡 3) l x ![v, w] = extDeriv a y ![D v, D w]) →
        contactVolume l x (frame b) = volumeOf a y := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm : Fin 3 ≃ Fin (finrank ℝ Space3))
  let b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x) := b₀.map D.symm.toLinearEquiv
  refine ⟨b, fun l a h1 h2 => ?_⟩
  have h3 : ∀ i, frame b i = D.symm (unitFrame i) := fun i => by
    refine (Basis.map_apply b₀ D.symm.toLinearEquiv _).trans (congrArg D.symm ?_)
    simp [b₀, unitFrame]
  have key : ∀ (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (q : Space3 [⋀^Fin 2]→L[ℝ] ℝ) (f : Fin 3 → Space3),
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) p q f =
        p ![f 0] * q ![f 1, f 2] - p ![f 1] * q ![f 0, f 2] + p ![f 2] * q ![f 0, f 1] :=
    fun p q f => by
      have h4 : f = ![f 0, f 1, f 2] := by
        funext i
        fin_cases i <;> rfl
      conv_lhs => rw [h4]
      exact ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two (E := Space3) _ p q _ _ _
  have h5 : ∀ i, l x ![frame b i] = a y ![unitFrame i] := fun i => by
    refine (h1 _).trans ?_
    rw [h3, D.apply_symm_apply]
  have h6 : ∀ i j, Manifold.extDeriv (𝓡 3) l x ![frame b i, frame b j] =
      extDeriv a y ![unitFrame i, unitFrame j] := fun i j => by
    refine (h2 _ _).trans ?_
    rw [h3, h3, D.apply_symm_apply, D.apply_symm_apply]
  refine (key (l x) (Manifold.extDeriv (𝓡 3) l x) (frame b)).trans ?_
  rw [volumeOf, ← wedgeOneAt_eq, key]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· * ·) (h5 0) (h6 1 2))
    (congrArg₂ (· * ·) (h5 1) (h6 0 2))) (congrArg₂ (· * ·) (h5 2) (h6 0 1))

/-- A form whose reading in a chart is mixed is near to the old form. -/
theorem IsMixed.isNearAt (h : IsMixed a a' N ε b y u) (hl : IsPositiveAt o (contactVolume l) x)
    (h1 : ∀ v : Space3, l x ![v] = a y ![D v])
    (h2 : ∀ v w : Space3, Manifold.extDeriv (𝓡 3) l x ![v, w] = extDeriv a y ![D v, D w])
    (h1' : ∀ v : Space3, l' x ![v] = a' y ![D v])
    (h2' : ∀ v w : Space3, Manifold.extDeriv (𝓡 3) l' x ![v, w] = extDeriv a' y ![D v, D w]) {k : ℝ}
    (hk : 0 < k) (hX : D (X x) = k • unitFrame 2)
    (hN : ∀ v, differential (𝓡 3) 𝓘(ℝ, E) e x v = N y (D v)) : IsNearAt o e ε X l l' x := by
  have h4 := h.pos
  have hu := h.mem_Icc
  refine ⟨?_, ?_, fun v => ?_, fun v ⟨hv, hv'⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := exists_contactVolume_frame_eq (y := y) x D
    intro b' hb'
    have h5 := hl b' hb'
    rw [apply_frame_eq _ b' b, hb l a h1 h2] at h5
    rw [apply_frame_eq _ b' b, hb l' a' h1' h2']
    have h6 := mul_pos h5 h4
    rw [show (b.det b' * volumeOf a y) * (volumeOf a y * volumeOf a' y) =
      volumeOf a y ^ 2 * (b.det b' * volumeOf a' y) by ring] at h6
    exact pos_of_mul_pos_right h6 (sq_nonneg _)
  · refine lt_of_lt_of_eq ?_ (h1' (X x)).symm
    rw [hX, ← toLinear_apply, map_smul]
    exact mul_pos hk (h.pos_vertical.trans_eq (toLinear_apply _ _).symm)
  · refine (congrArg₂ (fun s t => |s - t|) (h1' v) (h1 v)).le.trans ((h.abs_sub_le _).trans_eq ?_)
    rw [hN]
  · set K := kernelVector unitFrame (extDeriv a' y)
    change 0 < volumeOf a y * a' y ![K] at h4
    have hv1 : 0 < a' y ![D v] := lt_of_lt_of_eq hv (h1' v)
    have hv2 : ∀ w, extDeriv a' y ![D v, w] = 0 := fun w => by
      have := (h2' v (D.symm w)).symm.trans (hv' _)
      rwa [D.apply_symm_apply] at this
    have h5 : Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a' y) (extDeriv a' y) ≠ 0 :=
      fun h5 => by
        have h6 := wedgeOneAt_eq (f := unitFrame) (extDeriv a' y) (a' y)
        rw [h5] at h6
        exact right_ne_zero_of_mul h4.ne' h6.symm
    have h6 := eq_smul_of_wedgeOneAt_ne_zero h5 hv2 (apply_kernelVector _ span_unitFrame)
      (right_ne_zero_of_mul h4.ne')
    obtain ⟨t, ht⟩ : ∃ t, t = a' y ![D v] / a' y ![K] := ⟨_, rfl⟩
    rw [← ht] at h6
    have h7 : 0 < t * a' y ![K] := by
      rwa [ht, div_mul_cancel₀ _ (right_ne_zero_of_mul h4.ne')]
    obtain ⟨g, hg⟩ : ∃ g, g = extDeriv a b ![unitFrame 0, unitFrame 1] := ⟨_, rfl⟩
    have hg0 := h.pos_density
    rw [← hg] at hg0
    have h8 : 0 < t * volumeOf a y := by
      refine pos_of_mul_pos_left (b := a' y ![K] ^ 2) ?_ (sq_nonneg _)
      calc 0 < (t * a' y ![K]) * (volumeOf a y * a' y ![K]) := mul_pos h7 h4
        _ = _ := by ring
    have h9 : 0 < t * g := by
      refine pos_of_mul_pos_left (b := volumeOf a y ^ 2) ?_ (sq_nonneg _)
      calc 0 < (t * volumeOf a y) * (volumeOf a y * g) := mul_pos h8 hg0
        _ = _ := by ring
    refine ⟨t * g * u / k, by have := hu.1; positivity,
      D.symm ((t * (1 - u)) • kernelVector unitFrame (extDeriv a y)), ?_, ?_⟩
    · rcases hu.2.eq_or_lt with rfl | hu1
      · left
        rw [sub_self, mul_zero, zero_smul, map_zero]
      · refine Or.inr ⟨?_, fun w => ?_⟩
        · refine lt_of_lt_of_eq ?_ (h1 _).symm
          rw [D.apply_symm_apply, ← toLinear_apply, map_smul, toLinear_apply]
          change 0 < t * (1 - u) * volumeOf a y
          nlinarith [sub_pos.2 hu1]
        · refine (h2 _ w).trans ?_
          rw [D.apply_symm_apply, twoForm_swap, ← secondSlot_apply, map_smul, secondSlot_apply,
            twoForm_swap, apply_kernelVector _ span_unitFrame]
          simp
    · have h10 : D (v - (t * g * u / k) • X x -
          D.symm ((t * (1 - u)) • kernelVector unitFrame (extDeriv a y))) =
            t • (K - mixVector a b y u) := by
        rw [map_sub, map_sub, map_smul, D.apply_symm_apply, h6, hX, mixVector, ← hg, smul_smul,
          div_mul_cancel₀ _ hk.ne']
        module
      rw [hN, hN, h10, h6, map_smul, map_smul, norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)

end Manifold

end FurtherProofs.TautFoliation
