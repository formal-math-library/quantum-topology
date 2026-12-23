/-
The tube of a handle slide near the spheres of the cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CrossingFeet

/-!
# The tube of a handle slide near the spheres of the cut

Every point of the tube of a handle slide that lies near a sphere of the cut belongs to one of the
crossings, and its place and its distance from the centre are those of the crossing.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_eq_mirror`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.Crossings.exists_zone`: the tube near
  the spheres.
-/

open Set Filter Topology FurtherNotions.KirbySlide
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- Two points of collars of feet that give the same point of the front boundary. -/
theorem Region.eq_of_mem_trace {R : Region} {x : R.Front} {φ ψ : AttachingMap} (hψ : ψ ∈ R.feet)
    (hφ : φ ∈ R.feet) {e f : Bool} {v w : Space} (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (h : ψ e v ∈ R.trace {x}) (h' : φ f w ∈ R.trace {x}) :
    ψ = φ ∧ v = if e = f then w else invert w := by
  have hv := mem_closedBall_zero_iff.2 hv
  have hw := mem_closedBall_zero_iff.2 hw
  obtain h1 | ⟨χ, hχ, b, u, hu, h1, h2⟩ := toFront_eq_toFront_iff.1
    ((mem_singleton_iff.1 h.2).trans (mem_singleton_iff.1 h'.2).symm)
  · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective ψ hψ φ hφ e f v hv w hw h1
    exact ⟨rfl, (if_pos rfl).symm⟩
  · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective ψ hψ χ hχ e b v hv u
      (mem_closedBall_of_mem_shell hu) h1
    obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective φ hφ ψ hψ f (!e) w hw (invert v)
      (mem_closedBall_of_mem_shell (invert_mem_shell hu)) h2
    exact ⟨rfl, by simp [invert_invert]⟩

/-- The distance of a mirrored point from the centre is its radius. -/
theorem norm_mirror_boxDirection (e top : Bool) {r : ℝ} (hr : 0 < r) (q : ℝ × ℝ) :
    ‖mirror e (r • boxDirection top q)‖ = r := by
  rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr.le]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t}

/-- A compact set off the page of radius `c` is off the pages of the radii near `c`. -/
theorem exists_forall_notMem_pages {K : Set V.region.Front} (hK : IsCompact K) {c : ℝ}
    (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (h : ∀ x ∈ K, x ∉ V.region.pages {c}) :
    ∃ η > 0, ∀ x ∈ K, x ∉ V.region.pages (Icc (c - η) (c + η)) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 <| hK.mem_nhdsSet_prod_of_forall (l := 𝓝[>] 0)
    (s := {p : V.region.Front × ℝ | p.1 ∉ V.region.pages (Icc (c - p.2) (c + p.2))}) fun x hx => by
      obtain ⟨η, hη, h1, h2, hη'⟩ := Region.exists_notMem_pages hc (h x hx)
      filter_upwards [prod_mem_prod ((Region.isClosed_pages h1 h2).isOpen_compl.mem_nhds hη')
        (Ioo_mem_nhdsGT hη)] with p ⟨h3, h4⟩ ⟨φ, hφ, v, hv, h5⟩
      exact h3 ⟨φ, hφ, v, ⟨by linarith [hv.1, h4.2], by linarith [hv.2, h4.2]⟩, h5⟩
  obtain ⟨η, hη, hη0⟩ := (Filter.Eventually.and hB self_mem_nhdsWithin).exists
  exact ⟨η, hη0, fun x hx => hAB (mk_mem_prod (subset_of_mem_nhdsSet hA hx) hη)⟩

namespace StraightSlide.Crossings

variable {S : V.StraightSlide} (C : S.Crossings)

/-- The points of the tube at depth zero depend continuously on place and parameter. -/
theorem continuous_tube_zero : Continuous fun p : ℝ × ℝ => S.tube (0, p.1, p.2) :=
  S.isPiece.contMDiffOn.continuousOn.comp_continuous
    (f := fun p : ℝ × ℝ => (slideTube (p.2, 3 / 4 - p.1), (0 : ℝ)))
    ((contDiff_slideTube.continuous.comp (by fun_prop)).prodMk continuous_const)
    fun p => mem_wideThick.2 ⟨slideTube_mem _, by simp⟩

/-- Between the crossings the tube does not meet the spheres of the cut. -/
theorem tube_notMem_pages {y x : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : ∀ i, x ∉ Ioo (C.lower i) (C.upper i)) : S.tube (0, y, x) ∉ V.region.pages {S.radius} := by
  intro h1
  by_cases hx' : x ∈ Ioo (0 : ℝ) 1
  · obtain ⟨i, hi⟩ := C.exists_mem y hy x hx' h1
    exact h i hi
  have h2 : slideTube (x, 3 / 4 - y) = slideTube (0, 3 / 4 - y) := by
    obtain rfl | rfl : x = 0 ∨ x = 1 := by
      by_contra! h3
      exact hx' ⟨lt_of_le_of_ne hx.1 h3.1.symm, lt_of_le_of_ne hx.2 h3.2⟩
    · rfl
    · exact (congrArg (fun x => slideTube (x, 3 / 4 - y)) (zero_add 1).symm).trans
        (slideTube_add_one 0 _)
  have h3 : (slideTube (0, 3 / 4 - y), (0 : ℝ)) ∈ slideBox := by
    rw [slideTube_of_abs_le (by norm_num) (by linarith [hy.2]) (by linarith [hy.1])]
    refine ⟨?_, ?_, by simp⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero]
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · norm_num
  have h4 := S.mem_trace _ h3
  rw [tube, h2] at h1
  have h5 : S.piece (slideTube (0, 3 / 4 - y), 0) ∈ (V.region.pages {S.radius})ᶜ := by
    rw [← image_cut (x₀ := S.tube 0) S.radius_mem]
    exact ⟨_, S.mem_cut _ h3, (Region.point_coe ⟨_, h4.1⟩).trans h4.2⟩
  exact h5 h1

/-- **The tube near the spheres of the cut** belongs to the crossings. -/
theorem exists_eq_mirror (C : S.Crossings) : ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
    ∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ∈ Ico (cutRadius (fun _ => S.radius) φ e)
      (cutRadius (fun _ => S.radius) φ e + δ) → φ e v ∈ V.region.trace {S.tube (0, y, x)} →
      ∃ i, x ∈ Ioo (C.lower i) (C.upper i) ∧ C.handle i = φ ∧
        v = mirror e (radiusAt (C.foot i) (C.dist i) e (0, y, x) • boxDirection (V.legSide φ)
          (1 / 2, placeAt (C.foot i) (C.place i) (C.width i) e y)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 \ ⋃ i, Ioo (C.lower i) (C.upper i))) :=
    isCompact_Icc.prod (isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo))
  obtain ⟨η, hη, h1⟩ := exists_forall_notMem_pages (hK.image continuous_tube_zero) S.radius_mem (by
    rintro _ ⟨p, hp, rfl⟩
    exact C.tube_notMem_pages hp.1 hp.2.1 fun i hi => hp.2.2 (mem_iUnion.2 ⟨i, hi⟩))
  obtain ⟨δ, h2, hδ⟩ := ((eventually_radius_mem S.radius_mem (inter_mem (Icc_mem_nhds
    (sub_lt_self _ hη) (lt_add_of_pos_right _ hη)) (isOpen_Ioo.mem_nhds S.radius_mem))).and
      self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun y hy x hx φ hφ e v hv h => ?_⟩
  have hδ' : 0 < δ := hδ
  have h3 := h2 φ e ‖v‖ (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  obtain ⟨i, hi⟩ : ∃ i, x ∈ Ioo (C.lower i) (C.upper i) := by
    by_contra! h4
    exact h1 _ ⟨(y, x), ⟨hy, hx, by simpa using h4⟩, rfl⟩ (Region.mem_pages_of_mem_trace hφ h3.1 h)
  obtain ⟨-, h4, h5⟩ :=
    ((C.isCrossing i).eventually_foot e hy (Ioo_subset_Icc_self hi)).self_of_nhds
  have h6 : ‖v‖ ≤ 2 := by
    have h7 := h3.2
    cases e
    · exact h7.2.le
    · have h8 := cutRadius_mem (c := fun _ => ‖v‖⁻¹) (φ := φ) h7 true
      rw [cutRadius, if_pos rfl, inv_inv] at h8
      exact h8.2.le
  obtain ⟨rfl, h7⟩ := Region.eq_of_mem_trace hφ (C.isCrossing i).mem_feet h6 (by
    rw [norm_mirror_boxDirection _ _ (by linarith [h4.1])]
    exact h4.2.le) h h5
  refine ⟨i, hi, rfl, ?_⟩
  rw [h7, if_pos rfl, zero_div, add_zero]

/-- The distance of the tube from the centres of the feet near the spheres of the cut. -/
theorem exists_zone (C : S.Crossings) : ∃ δ > 0, ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
    ∀ φ ∈ V.region.feet, ∀ e v, ‖v‖ ∈ Ico (cutRadius (fun _ => S.radius) φ e)
      (cutRadius (fun _ => S.radius) φ e + δ) → φ e v ∈ V.region.trace {S.tube (0, y, x)} →
      ∃ i, x ∈ Ioo (C.lower i) (C.upper i) ∧ C.handle i = φ ∧
        ‖v‖ = if e = C.foot i then C.dist i (0, y, x) else (C.dist i (0, y, x))⁻¹ := by
  obtain ⟨δ, hδ, h⟩ := C.exists_eq_mirror
  refine ⟨δ, hδ, fun y hy x hx φ hφ e v hv h1 => ?_⟩
  obtain ⟨i, hi, rfl, h2⟩ := h y hy x hx φ hφ e v hv h1
  have h3 := ((C.isCrossing i).eventually_foot e hy (Ioo_subset_Icc_self hi)).self_of_nhds.2.1
  refine ⟨i, hi, rfl, ?_⟩
  rw [h2, norm_mirror_boxDirection _ _ (by linarith [h3.1]), radiusAt]
  split_ifs <;> rfl

end StraightSlide.Crossings

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
