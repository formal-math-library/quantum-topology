/-
Corner arcs of a surface as stated webs, and the corners of the model triangle.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.QuantumTrace.SLn.Classical.CornerArcValue
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.TriangleTorusCorners
import Canon.Skein.ReducedStated

/-!
# Corner arcs as stated webs

At every boundary puncture of an oriented surface there are corner arcs in both directions with any
two states.  In the model triangle every boundary puncture lies between a side `k + 2`, which
arrives there, and the side `k`, which leaves.

## Main definitions

* `FurtherTheorems.SLnQuantumTrace.archPath ψ b`: the standard curve of a chart in the two directions.
* `FurtherTheorems.SLnQuantumTrace.HasCornerEnds k i j W`: the ends of a corner arc of the triangle.

## Main statements

* `FurtherTheorems.SLnQuantumTrace.exists_isSimpleArc`: the two corner arcs of a chart.
* `FurtherTheorems.SLnQuantumTrace.exists_isOrientedCorner`: every corner has a chart.
* `FurtherTheorems.SLnQuantumTrace.exists_isSimpleArc_edgeSet`: every chart belongs to a corner.
* `FurtherTheorems.SLnQuantumTrace.cornerValue_two_ne_zero`: transport matrices for `n = 2`.
-/

open scoped Manifold ContDiff
open Set Surface Skein Skein.RiseArcs

noncomputable section

universe u

namespace FurtherTheorems.SLnQuantumTrace

/-- The standard curve around the origin is the arc of parabola over the unit interval. -/
theorem image_arch : arch (fun t => 2 * t - 1) '' Icc 0 1 = cornerCurve := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    change 4 * (arch (fun t => 2 * t - 1) t).val 0 = 1 - (arch (fun t => 2 * t - 1) t).val 1 ^ 2
    rw [arch_val_zero, arch_val_one, max_eq_left h0]
    ring
  · intro hx
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have h0 : 0 ≤ x.1 0 := x.2
    have h1 : x.1 1 ^ 2 ≤ 1 := by linarith
    have h2 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1)
    refine ⟨(x.1 1 + 1) / 2, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      PuncturedHalfPlane.ext_val ?_ ?_⟩
    · rw [arch_val_zero, max_eq_left (by nlinarith [h2.1, h2.2])]
      linarith
    · rw [arch_val_one]
      ring

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A family of arcs run backwards is a family of arcs. -/
theorem isArcs_reverse {m : ℕ} {γ : Fin m → ℝ → S} (h : IsArcs (𝓡∂ 2) γ) :
    IsArcs (𝓡∂ 2) fun j t => γ j (1 - t) := by
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 1 - t) (Icc 0 1) :=
    (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  have hc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => γ j (1 - t)) (Icc 0 1) := fun j =>
    (h.contMDiffOn j).comp hs hr
  refine ⟨hc, fun j t ht h0 => ?_, fun j t ht t' ht' e => ?_, fun j t ht => ?_⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = 1 - u := ⟨1 - t, by ring⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := by simpa using hr _ ht
    have hcomp := mfderivWithin_comp (g := fun t => γ j (1 - t)) (f := fun t : ℝ => 1 - t) u
      ((hc j _ ht).mdifferentiableWithinAt (by simp)) ((hs u hu).mdifferentiableWithinAt (by simp))
      (fun s hs => hr s hs)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one u hu))
    have key : @Eq (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((fun t => γ j (1 - t)) ∘ fun t : ℝ => 1 - t) (Icc 0 1) u)
        0 := by
      refine hcomp.trans (ContinuousLinearMap.ext fun v => ?_)
      exact congrArg
        (fun L => L (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 - t) (Icc 0 1) u v)) h0
    have he : (fun t => γ j (1 - t)) ∘ (fun t : ℝ => 1 - t) = γ j := funext fun s => by simp
    rw [he] at key
    exact h.velocity_ne_zero j u hu key
  · have := h.injOn j (hr t ht) (hr t' ht') e
    linarith
  · rw [h.mem_boundary_iff j _ (hr t ht)]
    constructor <;> rintro (h | h) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

/-- The standard curve of a chart at a boundary puncture is an arc. -/
theorem isArcs_arch {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) :
    IsArcs (𝓡∂ 2) fun (_ : Fin 1) t => ψ (arch (fun t => 2 * t - 1) t) where
  contMDiffOn _ := VerticalArcTangle.contMDiffOn_curve hψ.isTangleParam_arch
  velocity_ne_zero _ _ ht :=
    VerticalArcTangle.mfderivWithin_curve_ne_zero hψ.isTangleParam_arch ht
  injOn _ := hψ.injOn_arch
  mem_boundary_iff _ _ ht := VerticalArcTangle.curve_mem_boundary_iff hψ.isTangleParam_arch ht

/-- The standard curve of a chart at a boundary puncture, run through such that its end `b` lies on
the ray which arrives at the puncture. -/
def archPath (ψ : EuclideanHalfSpace 2 → S) (b : Bool) (t : ℝ) : S :=
  ψ (arch (fun t => 2 * t - 1) (bif b then t else 1 - t))

/-- The standard curve is an arc in both directions. -/
theorem isArcs_archPath {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) (b : Bool) :
    IsArcs (𝓡∂ 2) fun _ : Fin 1 => archPath ψ b := by
  cases b
  exacts [isArcs_reverse (isArcs_arch hψ), isArcs_arch hψ]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends of the standard curve. -/
theorem archPath_endTime (ψ : EuclideanHalfSpace 2 → S) (b : Bool) :
    archPath ψ b (endTime b) = ψ (halfPlanePt 0 1) ∧
      archPath ψ b (endTime !b) = ψ (halfPlanePt 0 (-1)) := by
  rw [← arch_one_eq_halfPlanePt, ← arch_zero_eq_halfPlanePt]
  cases b <;> simp [archPath, endTime]

/-- An upward arc over the standard curve lies over the image of the standard curve. -/
theorem image_carrier_riseWeb {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) (b : Bool)
    {η : Fin 1 → ℝ → ℝ} {above : Fin 1 → Fin 1 → Prop}
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => archPath ψ b) η above) (s : Fin 1 → Bool → Fin n) :
    Prod.fst '' (riseWeb (isArcs_archPath hψ b) hs s).carrier = ψ '' cornerCurve := by
  have h : archPath ψ b '' Icc 0 1 = ψ '' cornerCurve := by
    rw [← image_arch, ← image_comp]
    cases b
    · refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨t, ht, rfl⟩ <;>
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [archPath]⟩
    · rfl
  rw [← h]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, -⟩ | ⟨k, t, ht, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq rfl).1 hp
    exacts [i.elim0, ⟨t, ht, rfl⟩]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (FramedWeb.mem_carrier_iff_of_frames_eq rfl).2 (Or.inr ⟨0, t, ht, rfl⟩), rfl⟩

/-- A simple arc between two sets is one between larger sets. -/
theorem isSimpleArc_mono {W : FramedWeb (𝓡∂ 2) S n} {A A' B B' : Set S} {s t : Fin n}
    (hA : A ⊆ A') (hB : B ⊆ B') : W.IsSimpleArc A B s t → W.IsSimpleArc A' B' s t :=
  fun ⟨γ, h, h1, h2, h3, h4, h5, h6⟩ => ⟨γ, h, h1, h2, h3, hA h4, hB h5, h6⟩

/-- The standard curve starts at `(0, -1)` and ends at `(0, 1)`. -/
theorem sep_cornerCurve : {x ∈ cornerCurve | x.1 1 = -1} = {halfPlanePt 0 (-1)} ∧
    {x ∈ cornerCurve | x.1 1 = 1} = {halfPlanePt 0 1} := by
  have key : ∀ e : ℝ, e ^ 2 = 1 → {x ∈ cornerCurve | x.1 1 = e} = {halfPlanePt 0 e} := by
    refine fun e he => Set.ext fun x => ⟨fun ⟨hx, h1⟩ => ?_, ?_⟩
    · have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
      refine PuncturedHalfPlane.ext_val ?_ ?_
      · rw [halfPlanePt_val_zero, max_self]
        rw [h1, he] at hx'
        linarith
      · rw [halfPlanePt_val_one, h1]
    · rintro rfl
      refine ⟨?_, halfPlanePt_val_one 0 e⟩
      change 4 * (halfPlanePt 0 e).1 0 = 1 - (halfPlanePt 0 e).1 1 ^ 2
      rw [halfPlanePt_val_zero, halfPlanePt_val_one, he]
      norm_num
  exact ⟨key (-1) (by norm_num), key 1 (by norm_num)⟩

/-- **The corner arcs of a chart.**  At a boundary puncture there is a simple arc over the standard
curve with any two states in each direction, with either end as the higher one. -/
theorem exists_isSimpleArc {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ) (i j : Fin n)
    {c : ℝ} (hc : c ≠ 0) : ∃ W W' : FramedWeb (𝓡∂ 2) S n,
      Prod.fst '' W.carrier = ψ '' cornerCurve ∧
        W.IsSimpleArc {ψ (halfPlanePt 0 (-1))} {ψ (halfPlanePt 0 1)} i j ∧
      Prod.fst '' W'.carrier = ψ '' cornerCurve ∧
        W'.IsSimpleArc {ψ (halfPlanePt 0 1)} {ψ (halfPlanePt 0 (-1))} j i := by
  have hsep : ∀ γ : Fin 1 → ℝ → S,
      IsSeparated (𝓡∂ 2) γ (fun _ t => c * t) fun _ _ => False := fun γ =>
    ⟨fun _ => by fun_prop, fun j j' h => absurd (Subsingleton.elim j j') h, fun _ _ h => h.elim,
      fun p q hpq _ e => hpq (Prod.ext (Subsingleton.elim _ _) (by
        have := mul_left_cancel₀ hc e
        revert this
        cases p.2 <;> cases q.2 <;> simp [endTime]))⟩
  have h := archPath_endTime ψ
  exact ⟨_, _, image_carrier_riseWeb hψ true (hsep _) _,
    isSimpleArc_riseWeb (isArcs_archPath hψ true) (hsep _) (fun _ b => bif b then j else i)
      (h true).2 (h true).1, image_carrier_riseWeb hψ false (hsep _) _,
    isSimpleArc_riseWeb (isArcs_archPath hψ false) (hsep _) (fun _ b => bif b then i else j)
      (h false).1 (h false).2⟩

end

section Triangle

open IdealRealization IdealTriangulation

variable {ψ : EuclideanHalfSpace 2 → ModelTriangle.{u}} {k : Fin 3}

/-- The standard chart at the corner `k` of the model triangle has its lower boundary ray on the
side `k` and its upper one on the side `k + 2`. -/
theorem mem_edgeSet_of_isCuspCorner (h : IsCuspCorner PUnit.unit k (1 / 16) ψ) {s : ℝ}
    (hs : 0 < s) : ψ (halfPlanePt 0 (-s)) ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧
      ψ (halfPlanePt 0 s) ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) := by
  have hb : IsBoundarySide modelTriangleSide.{u} PUnit.unit k := fun p hp =>
    Prod.ext (Subsingleton.elim _ _) hp
  have hsurj := modelTriangleSide_surjective.{u}
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨x, hx0, hx1, hxe⟩ := h.isSidePoint_neg hb hc le_rfl hsurj hs
  obtain ⟨f', k', -, hpos⟩ := h.exists_isSidePoint_pos hb hc le_rfl hsurj
  obtain ⟨y, hy0, hy1, hye⟩ := hpos s hs
  have hpi := Real.pi_le_four
  have ha := Real.arctan_lt_pi_div_two s
  -- the coordinate `k` stays above `1 / 2`
  have hk : 1 / 2 < modelCoord k (ψ (halfPlanePt 0 (-s))) := by
    rw [← hxe]
    change 1 / 2 < (x : Fin 3 → ℝ) k
    have := idealTriangle_sum x.2 k
    linarith
  have hky : 1 / 2 < modelCoord k (ψ (halfPlanePt 0 s)) := by
    by_contra hle
    have hmem : ∀ e : ℝ, |e| = s → halfPlanePt 0 e ∈
        {x : EuclideanHalfSpace 2 | x ≠ 0 ∧ x.1 0 < s + 1 ∧ |x.1 1| < s + 1} := fun e he =>
      ⟨halfPlanePt_zero_ne_zero (abs_pos.1 (he ▸ hs)), by
        rw [halfPlanePt_val_zero, max_self]
        linarith, by
        rw [halfPlanePt_val_one, he]
        linarith⟩
    obtain ⟨t, ht, e⟩ := (PuncturedHalfPlane.isPreconnected_setOf_ne_zero_and_lt
      (by linarith : 0 < s + 1)).intermediate_value
      (hmem s (abs_of_pos hs)) (hmem (-s) (by rw [abs_neg, abs_of_pos hs]))
      ((continuous_modelCoord k).comp_continuousOn
        ((h.contMDiffOn hb hc.le).continuousOn.mono fun x hx => hx.1)) ⟨not_lt.1 hle, hk.le⟩
    exact modelCoord_ne_half k (h t ht.1).1 e
  have hk' : k' = k + 2 := by
    by_contra hne
    have hne' : k ≠ k' + 1 := fun e =>
      hne (by rw [e]; exact (by decide : ∀ j : Fin 3, j = j + 1 + 2) k')
    have h1 := coord_add_le_one y hne'
    rw [← hye] at hky
    change 1 / 2 < (y : Fin 3 → ℝ) k at hky
    linarith
  exact ⟨⟨(), k, x, rfl, hx0, hxe⟩, ⟨(), k + 2, y, rfl, by rw [← hk']; exact hy0, hye⟩⟩

/-- **Every corner has a chart.**  At every corner of the model triangle there is a boundary
puncture, which the side `k` leaves and at which the side `k + 2` arrives. -/
theorem exists_isOrientedCorner (k : Fin 3) : ∃ ψ : EuclideanHalfSpace 2 → ModelTriangle.{u},
    IsOrientedCorner ModelTriangle.orientation ψ ∧
      ψ (halfPlanePt 0 (-1)) ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧
      ψ (halfPlanePt 0 1) ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) := by
  have hb : IsBoundarySide modelTriangleSide.{u} PUnit.unit k := fun p hp =>
    Prod.ext (Subsingleton.elim _ _) hp
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨ψ, h⟩ := exists_isCuspCorner hb hc le_rfl
  exact ⟨ψ, h.isOrientedCorner modelTriangleSide_surjective hb hc le_rfl,
    mem_edgeSet_of_isCuspCorner h one_pos⟩

/-- **The boundary punctures of the model triangle are its corners.**  Every chart at a boundary
puncture has its lower boundary ray on a side `k` and its upper one on the side `k + 2`. -/
theorem exists_mem_edgeSet (hψ : IsOrientedCorner ModelTriangle.orientation ψ) :
    ∃ k, ψ (halfPlanePt 0 (-1)) ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧
      ψ (halfPlanePt 0 1) ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) := by
  obtain ⟨f, k, -, hdeep⟩ := exists_cusp_of_isOrientedCorner hψ
  have hb : IsBoundarySide modelTriangleSide.{u} f k := fun p hp =>
    Prod.ext (Subsingleton.elim _ _) hp
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨ψ₀, h⟩ := exists_isCuspCorner hb hc le_rfl
  obtain ⟨δ, hδ, hρ⟩ := hdeep (1 / 16) hc
  -- near the puncture `ψ` runs along the boundary as the standard chart does
  have key : ∀ b : ℝ, b ≠ 0 → |b| ≤ δ → ∃ s : ℝ, 0 < b * s ∧
      ψ (halfPlanePt 0 b) = ψ₀ (halfPlanePt 0 s) := by
    intro b hb0 hbδ
    have hx := halfPlanePt_zero_ne_zero hb0
    have h0 : (halfPlanePt 0 b).1 0 = 0 := by rw [halfPlanePt_val_zero, max_self]
    have h1 : (halfPlanePt 0 b).1 1 = b := halfPlanePt_val_one 0 b
    have hn : ‖(halfPlanePt 0 b).1‖ ≤ δ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1]
      simpa [Real.sqrt_sq_eq_abs] using hbδ
    obtain ⟨hz, hlt, hneg, hpos⟩ := hρ _ hx hn
    have hre := re_bCuspMapC_eq_zero hz ((hψ.2.2.2.1 _ hx).2 h0)
    have hre' := re_bCuspCentre_of_isMixed (Fact.out : SideLeTwo modelTriangleSide.{u})
      (isMixed_of_isBoundarySide Fact.out hb)
    set y := (bCuspMapC Fact.out (ψ (halfPlanePt 0 b))).im -
      (bCuspCentre (Fact.out : SideLeTwo modelTriangleSide.{u}) (Sum.inl f, k)).im with hy
    have hy1 : |y| < 1 / 16 := (Complex.abs_im_le_norm _).trans_lt hlt
    obtain ⟨hya, hyb⟩ := abs_lt.1 hy1
    have hpi := Real.pi_gt_three
    have hat : Real.arctan (Real.tan (16 * y)) = 16 * y :=
      Real.arctan_tan (by linarith) (by linarith)
    have hs0 : 0 < b * Real.tan (16 * y) := by
      rcases hb0.lt_or_gt with hb' | hb'
      · have := hneg h0 (h1 ▸ hb')
        exact mul_pos_of_neg_of_neg hb'
          (Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) (by linarith))
      · have := hpos h0 (h1 ▸ hb')
        exact mul_pos hb' (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
    refine ⟨_, hs0, injOn_bCuspMapC Fact.out hz
      (h _ (halfPlanePt_zero_ne_zero (right_ne_zero_of_mul hs0.ne'))).1 ?_⟩
    rw [(h _ (halfPlanePt_zero_ne_zero (right_ne_zero_of_mul hs0.ne'))).2, cuspSqueezeC_halfPlanePt,
      hat]
    refine Complex.ext ?_ ?_
    · simp [hre, hre']
    · simp [hy]
  have hbE : ∀ e, ModelTriangle.triangulation.{u}.IsBoundaryEdge e := fun e =>
    ⟨((), e), rfl, fun q hq => Prod.ext rfl hq⟩
  have hmem : ∀ a : ℝ, a ≠ 0 → ψ (halfPlanePt 0 a) ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    fun a ha => (hψ.2.2.2.1 _ (halfPlanePt_zero_ne_zero ha)).2
      (by rw [halfPlanePt_val_zero, max_self])
  refine ⟨k, ?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := key (-δ) (neg_ne_zero.2 hδ.ne') (by rw [abs_neg, abs_of_pos hδ])
    have h1 := (mem_edgeSet_of_isCuspCorner h (s := -s) (by nlinarith)).1
    rw [neg_neg, ← e] at h1
    rw [← connectedComponentIn_boundary_eq (hbE k) h1, hψ.connectedComponentIn_boundary_eq
      (J := Iio 0) isPreconnected_Iio (by simp) (a := -δ) (b := -1) (by simpa) (by simp)]
    exact mem_connectedComponentIn (hmem _ (by norm_num))
  · obtain ⟨s, hs, e⟩ := key δ hδ.ne' (abs_of_pos hδ).le
    have h1 := (mem_edgeSet_of_isCuspCorner h (s := s) (by nlinarith)).2
    rw [← e] at h1
    rw [← connectedComponentIn_boundary_eq (hbE (k + 2)) h1, hψ.connectedComponentIn_boundary_eq
      (J := Ioi 0) isPreconnected_Ioi (by simp) (a := δ) (b := 1) (by simpa) (by simp)]
    exact mem_connectedComponentIn (hmem _ (by norm_num))

variable {n : ℕ} {i j i' j' : Fin n} {W : FramedWeb (𝓡∂ 2) ModelTriangle.{u} n}

/-- The web `W` has two ends, one over the side `k` with the state `i` and one over the side `k + 2`
with the state `j`. -/
def HasCornerEnds (k : Fin 3) (i j : Fin n) (W : FramedWeb (𝓡∂ 2) ModelTriangle.{u} n) : Prop :=
  (∃ p ∈ W.states i, p.1 ∈ ModelTriangle.triangulation.{u}.edgeSet k) ∧
    (∃ p ∈ W.states j, p.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2)) ∧
    ∀ l, ∀ p ∈ W.states l, p.1 ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧ l = i ∨
      p.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) ∧ l = j

/-- The sides of the model triangle lie in its boundary. -/
theorem edgeSet_subset_boundary (k : Fin 3) :
    ModelTriangle.triangulation.{u}.edgeSet k ⊆ (𝓡∂ 2).boundary ModelTriangle.{u} := fun _ hx =>
  ModelTriangle.triangulation.{u}.mem_boundary_iff.2
    ⟨k, ⟨((), k), rfl, fun _ hq => Prod.ext rfl hq⟩, hx⟩

/-- A simple arc around the corner `k`, in either direction, has its two ends there. -/
theorem hasCornerEnds_of_isSimpleArc
    (h : W.IsSimpleArc (ModelTriangle.triangulation.{u}.edgeSet k)
        (ModelTriangle.triangulation.{u}.edgeSet (k + 2)) i j ∨
      W.IsSimpleArc (ModelTriangle.triangulation.{u}.edgeSet (k + 2))
        (ModelTriangle.triangulation.{u}.edgeSet k) j i) : HasCornerEnds k i j W := by
  rcases h with ⟨γ, -, -, -, hst, h0, h1, -⟩ | ⟨γ, -, -, -, hst, h0, h1, -⟩
  · refine ⟨⟨(γ 0).proj, ?_, h0⟩, ⟨(γ 1).proj, ?_, h1⟩, fun l p hp => ?_⟩
    · rw [hst]
      exact ⟨edgeSet_subset_boundary _ h0, (0, false), rfl, rfl⟩
    · rw [hst]
      exact ⟨edgeSet_subset_boundary _ h1, (0, true), rfl, rfl⟩
    · rw [hst] at hp
      obtain ⟨-, ⟨x, b⟩, rfl, rfl⟩ := hp
      cases b
      exacts [Or.inl ⟨h0, rfl⟩, Or.inr ⟨h1, rfl⟩]
  · refine ⟨⟨(γ 1).proj, ?_, h1⟩, ⟨(γ 0).proj, ?_, h0⟩, fun l p hp => ?_⟩
    · rw [hst]
      exact ⟨edgeSet_subset_boundary _ h1, (0, true), rfl, rfl⟩
    · rw [hst]
      exact ⟨edgeSet_subset_boundary _ h0, (0, false), rfl, rfl⟩
    · rw [hst] at hp
      obtain ⟨-, ⟨x, b⟩, rfl, rfl⟩ := hp
      cases b
      exacts [Or.inr ⟨h0, rfl⟩, Or.inl ⟨h1, rfl⟩]

/-- The corner and the states are read off the ends. -/
theorem HasCornerEnds.unique {k' : Fin 3} (h : HasCornerEnds k i j W)
    (h' : HasCornerEnds k' i' j' W) : k = k' ∧ i = i' ∧ j = j' := by
  obtain ⟨⟨p, hp, hpk⟩, ⟨q, hq, hqk⟩, -⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  have hd : ∀ {a b : Fin 3} {x}, x ∈ ModelTriangle.triangulation.{u}.edgeSet a →
      x ∈ ModelTriangle.triangulation.{u}.edgeSet b → a = b := fun ha hb =>
    IdealTriangulation.eq_of_mem_edgeSet ha hb
  rcases h' i p hp with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases h' j q hq with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · have := hd hpk h1
    have := hd hqk h2
    omega
  · exact ⟨hd hpk h1, e1, e2⟩
  · have := hd hpk h1
    have := hd hqk h2
    omega
  · have := hd hpk h1
    have := hd hqk h2
    omega

/-- **Corner arcs go around corners.**  A simple arc between the two ends of the standard curve of a
chart of the model triangle is a simple arc around a corner. -/
theorem exists_isSimpleArc_edgeSet (hψ : IsOrientedCorner ModelTriangle.orientation ψ)
    (h : W.IsSimpleArc {ψ (halfPlanePt 0 (-1))} {ψ (halfPlanePt 0 1)} i j ∨
      W.IsSimpleArc {ψ (halfPlanePt 0 1)} {ψ (halfPlanePt 0 (-1))} j i) :
    ∃ k, W.IsSimpleArc (ModelTriangle.triangulation.{u}.edgeSet k)
        (ModelTriangle.triangulation.{u}.edgeSet (k + 2)) i j ∨
      W.IsSimpleArc (ModelTriangle.triangulation.{u}.edgeSet (k + 2))
        (ModelTriangle.triangulation.{u}.edgeSet k) j i := by
  obtain ⟨k, h0, h1⟩ := exists_mem_edgeSet hψ
  exact ⟨k, h.imp (isSimpleArc_mono (singleton_subset_iff.2 h0) (singleton_subset_iff.2 h1))
    (isSimpleArc_mono (singleton_subset_iff.2 h1) (singleton_subset_iff.2 h0))⟩

end Triangle

/-- For `n = 2` the entries of the two transport matrices of a corner for the states `1` and `0` are
monomials. -/
theorem cornerValue_two_ne_zero {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F]
    {R : Type*} [CommRing R] [Nontrivial R] (w : Rˣ) (τ : IdealTriangulation D F E) (f : F)
    (a : Fin 3) : slnCornerValue (n := 2) w τ f a 1 0 ≠ 0 ∧
      slnReverseCornerValue (n := 2) w τ f a 1 0 ≠ 0 := by
  have h : ∀ dec, climbingPaths (n := 2) 1 2 dec = {![0, 1]} := fun dec => by
    ext p
    simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    cases dec <;> simp only [cond_true, cond_false] <;> revert p <;> decide
  constructor
  · rw [slnCornerValue, if_pos (by decide)]
    refine ne_of_eq_of_ne (congrArg (Finset.sum · _) (h true)) ?_
    rw [Finset.sum_singleton]
    exact QuantumTorus.e_ne_zero _
  · rw [slnReverseCornerValue, if_pos (by decide)]
    refine ne_of_eq_of_ne (congrArg (Finset.sum · _) (h false)) ?_
    rw [Finset.sum_singleton]
    exact QuantumTorus.e_ne_zero _

end FurtherTheorems.SLnQuantumTrace
