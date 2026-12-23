/-
Jordan curves in a compact plane with one point added.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Jordan curves in a sphere seen from a marker

An embedded plane with one point `q` added to a compact set reads the side of a curve away from
`q` as the closed cell of a plane curve.  Near a point of a Jordan curve the plane is a product of
the curve and an interval.

## Main results

* `Jordan.IsJordanCurve.punctured_sdiff_component`: the side away from the added point is the cell.
* `Jordan.IsJordanCurve.exists_isEmbedding_disc`: the closed cell is a disc.
* `Jordan.IsJordanCurve.exists_product_chart`: the product near a point of the curve.
-/

open Set Metric Topology

namespace Jordan

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ψ : ℂ → X} {q : X} {J : Set ℂ}

/-- The added point is in the closure of the outside of a curve. -/
theorem mem_closure_image_outside (hψ : IsEmbedding ψ) (hR : IsCompact (insert q (range ψ)))
    (hJ : IsCompact J) : q ∈ closure (ψ '' outside J) := by
  by_contra hq
  have hK : IsCompact (closure (ψ '' outside J)) :=
    hR.of_isClosed_subset isClosed_closure
      (closure_minimal ((image_subset_range _ _).trans (subset_insert _ _)) hR.isClosed)
  have hsub : closure (ψ '' outside J) ⊆ range ψ := fun w hw =>
    ((closure_minimal ((image_subset_range _ _).trans (subset_insert _ _)) hR.isClosed) hw).elim
      (fun h => absurd (h ▸ hw) hq) id
  refine not_isBounded_outside hJ ((hψ.isCompact_iff.2 ?_).isBounded.subset
    (show outside J ⊆ ψ ⁻¹' closure (ψ '' outside J) from
      fun z hz => subset_closure (mem_image_of_mem ψ hz)))
  rwa [image_preimage_eq_of_subset hsub]

/-- **The side away from the added point** of a curve is its closed cell. -/
theorem IsJordanCurve.punctured_sdiff_component (hJ : IsJordanCurve J) (hψ : IsEmbedding ψ)
    (hq : q ∉ range ψ) (hR : IsCompact (insert q (range ψ))) :
    connectedComponentIn (insert q (range ψ) \ ψ '' J) q = insert q (ψ '' outside J) ∧
      insert q (range ψ) \ connectedComponentIn (insert q (range ψ) \ ψ '' J) q = ψ '' cell J := by
  have hqJ : q ∉ ψ '' J := fun h => hq (image_subset_range _ _ h)
  have hout : IsPreconnected (insert q (ψ '' outside J)) :=
    ((isPreconnected_outside hJ.isCompact).image ψ hψ.continuous.continuousOn).subset_closure
      (subset_insert _ _)
      (insert_subset (mem_closure_image_outside hψ hR hJ.isCompact) subset_closure)
  have hsub : insert q (ψ '' outside J) ⊆ insert q (range ψ) \ ψ '' J := by
    rintro y (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨mem_insert _ _, hqJ⟩
    · exact ⟨mem_insert_of_mem _ (mem_range_self z),
        fun h => outside_subset_compl hz (hψ.injective.mem_set_image.1 h)⟩
  have hcomp : connectedComponentIn (insert q (range ψ) \ ψ '' J) q = insert q (ψ '' outside J) := by
    refine Subset.antisymm ?_ (hout.subset_connectedComponentIn (mem_insert _ _) hsub)
    set K := connectedComponentIn (insert q (range ψ) \ ψ '' J) q
    have hKs : K ⊆ insert q (range ψ) \ ψ '' J := connectedComponentIn_subset _ _
    have hcov : K ⊆ ψ '' cell J ∪ insert q (closure (ψ '' outside J)) := fun y hy => by
      rcases (hKs hy).1 with rfl | ⟨z, rfl⟩
      · exact Or.inr (mem_insert _ _)
      · have hzJ : z ∉ J := fun h => (hKs hy).2 (mem_image_of_mem ψ h)
        rcases mem_inside_or_mem_outside hzJ with h | h
        · exact Or.inl (mem_image_of_mem ψ (Or.inl h))
        · exact Or.inr (mem_insert_of_mem _ (subset_closure (mem_image_of_mem ψ h)))
    have hmeet : K ∩ (ψ '' cell J ∩ insert q (closure (ψ '' outside J))) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y ⟨hy, ⟨z, hz, hzy⟩, hy'⟩ => by
        subst hzy
        rcases hy' with h | h
        · exact hq (h ▸ mem_range_self z)
        · have hzc : z ∈ closure (outside J) := by rwa [hψ.closure_eq_preimage_closure_image]
          rw [hJ.closure_outside] at hzc
          rcases hz with hz | hz
          · rcases hzc with hzc | hzc
            exacts [disjoint_left.1 (disjoint_inside_outside J) hz hzc,
              disjoint_left.1 (disjoint_inside J) hz hzc]
          · exact (hKs hy).2 (mem_image_of_mem ψ hz)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
      (ψ '' cell J) _ (hJ.isCompact_cell.image hψ.continuous).isClosed
      (isClosed_singleton.union isClosed_closure) hcov hmeet with h | h
    · exact absurd (h (mem_connectedComponentIn ⟨mem_insert _ _, hqJ⟩))
        fun ⟨z, _, hz⟩ => hq ⟨z, hz⟩
    · intro y hy
      rcases (hKs hy).1 with rfl | ⟨z, rfl⟩
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ (mem_image_of_mem ψ ?_)
        have hzJ : z ∉ J := fun h' => (hKs hy).2 (mem_image_of_mem ψ h')
        refine (mem_inside_or_mem_outside hzJ).resolve_left fun h' => ?_
        exact eq_empty_iff_forall_notMem.1 hmeet _ ⟨hy, mem_image_of_mem ψ (Or.inl h'), h hy⟩
  refine ⟨hcomp, ?_⟩
  rw [hcomp]
  ext y
  constructor
  · rintro ⟨rfl | ⟨z, rfl⟩, hy⟩
    · exact absurd (mem_insert _ _) hy
    · refine mem_image_of_mem ψ ?_
      by_cases hzJ : z ∈ J
      · exact Or.inr hzJ
      · exact Or.inl ((mem_inside_or_mem_outside hzJ).resolve_right fun h =>
          hy (mem_insert_of_mem _ (mem_image_of_mem ψ h)))
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_insert_of_mem _ (mem_range_self z), ?_⟩
    rintro (h | ⟨z', hz', h⟩)
    · exact hq ⟨z, h⟩
    · exact disjoint_left.1 (disjoint_cell_outside J) hz (hψ.injective h ▸ hz')

/-- The closed cell of a Jordan curve is a closed disc with the curve as its circle. -/
theorem IsJordanCurve.exists_isEmbedding_disc (hJ : IsJordanCurve J) :
    ∃ d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ, IsEmbedding d ∧ range d = cell J ∧
      d '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = J := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨H, hHc, hHi, hHimg, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hinj
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell] at hHc hHi hHimg
  set r := Complex.orthonormalBasisOneI.repr.symm
  have hr : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, r p.1 ∈ closedBall (0 : ℂ) 1 :=
    fun p => by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.1 p.2
  refine ⟨fun p => H (r p.1), ?_, ?_, ?_⟩
  · exact ((hHc.comp_continuous (r.continuous.comp continuous_subtype_val) hr).isClosedEmbedding
      fun a b h => Subtype.ext (r.injective (hHi (hr a) (hr b) h))).isEmbedding
  · rw [← hHimg]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_image_of_mem H (hr p)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨r.symm z, by simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.1 hz⟩,
        by simp⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨r p.1, mem_sphere_zero_iff_norm.2 (by simpa using hp)⟩, (hHγ _).symm⟩
    · rintro ⟨ζ, rfl⟩
      refine ⟨⟨r.symm (ζ : ℂ), by simp [Circle.norm_coe]⟩, by simp [Circle.norm_coe], ?_⟩
      simpa using hHγ ζ

/-- **The product near a point of a Jordan curve.** -/
theorem IsJordanCurve.exists_product_chart (hJ : IsJordanCurve J) {z : ℂ} (hz : z ∈ J) {U : Set ℂ}
    (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ φ : ℝ × ℝ → ℂ, IsOpenEmbedding φ ∧ φ 0 = z ∧ range φ ⊆ U ∧ ∀ p, φ p ∈ J ↔ p.2 = 0 := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  set w₀ := Ψ z
  have hw₀ : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.1 (hΨ ▸ mem_image_of_mem Ψ hz)
  -- polar coordinates around the image of the point
  let g : ℝ × ℝ → ℂ := fun p => w₀ * Complex.exp (⟨p.2, p.1⟩ : ℂ)
  have hg : Continuous g := by
    have : g = fun p => w₀ * Complex.exp ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I) :=
      funext fun p => by simp [g, Complex.mk_eq_add_mul_I]
    rw [this]
    fun_prop
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 ((Ψ.symm.continuous.comp hg).isOpen_preimage U hU) 0
    (by
      have h0 : g 0 = w₀ := by
        simp [g, show (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 from rfl]
      simpa [h0, w₀] using hzU)
  set η := min δ 1 / 2
  have hη : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 ∧ η < δ := ⟨by
    simp only [η]; linarith [min_le_right δ 1],
    by simp only [η]; linarith [min_le_left δ 1]⟩
  -- the plane as a small square
  let σ : ℝ → ℝ := fun x => η * (Real.arctan x / (Real.pi / 2))
  have hσlt : ∀ x, |σ x| < η := fun x => by
    have hpi := Real.pi_pos
    have h := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    rw [show σ x = η * (Real.arctan x / (Real.pi / 2)) from rfl, abs_mul, abs_of_pos hη, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    exact mul_lt_of_lt_one_right hη ((div_lt_one (by positivity)).2 h)
  have hσc : Continuous σ := by fun_prop
  have hσm : StrictMono σ := fun x y h => by
    have hpi := Real.pi_pos
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (Real.arctan_strictMono h) (by positivity)) hη
  have hσ0 : σ 0 = 0 := by simp [σ]
  refine ⟨fun p => Ψ.symm (g (σ p.1, σ p.2)),
    .of_continuous_injective_isOpenMap (Ψ.symm.continuous.comp
      (hg.comp ((hσc.comp continuous_fst).prodMk (hσc.comp continuous_snd)))) ?_ ?_,
    by simp [hσ0, g, w₀, show (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 from rfl], ?_, fun p => ?_⟩
  · intro p p' h
    have h' := mul_left_cancel₀ (norm_ne_zero_iff.1 (hw₀ ▸ one_ne_zero)) (Ψ.symm.injective h)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, mul_one] at him
    have hre := congrArg Complex.re hn
    simp at hre
    have hn0 : n = 0 := by
      by_contra hn0
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have := hσlt p.1
      have := hσlt p'.1
      have : |(n : ℝ)| * (2 * Real.pi) < 1 := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul,
          show (n : ℝ) * (2 * Real.pi) = σ p.1 - σ p'.1 by linarith]
        linarith [abs_sub (σ p.1) (σ p'.1), hη2.1]
      nlinarith [Real.pi_gt_three]
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at him
    exact Prod.ext (hσm.injective him) (hσm.injective hre)
  · refine Ψ.symm.isOpenMap.comp ((Homeomorph.mulLeft₀ w₀
      (norm_ne_zero_iff.1 (hw₀ ▸ one_ne_zero))).isOpenMap.comp (Complex.isOpenMap_exp.comp ?_))
    have hσo : IsOpenEmbedding σ := by
      refine ⟨hσm.isEmbedding_of_ordConnected ?_, ?_⟩
      · exact (isPreconnected_range hσc).ordConnected
      · rw [show range σ = Ioo (-η) η from Subset.antisymm
          (range_subset_iff.2 fun x => abs_lt.1 (hσlt x)) fun y hy => by
            refine ⟨Real.tan (y / η * (Real.pi / 2)), ?_⟩
            have h1 : |y / η| < 1 := by
              rw [abs_div, abs_of_pos hη, div_lt_one hη]
              exact abs_lt.2 hy
            have hpi := Real.pi_pos
            simp only [σ]
            rw [Real.arctan_tan (by nlinarith [(abs_lt.1 h1).1]) (by nlinarith [(abs_lt.1 h1).2])]
            field_simp]
        exact isOpen_Ioo
    exact (Complex.equivRealProdCLM.toHomeomorph.symm.isOpenMap.comp
      ((hσo.isOpenMap.prodMap hσo.isOpenMap).comp (Homeomorph.prodComm ℝ ℝ).isOpenMap))
  · rintro _ ⟨p, rfl⟩
    refine hδU (Metric.mem_ball.2 ?_)
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(hσlt _).trans hη2.2, (hσlt _).trans hη2.2⟩
  · rw [← Ψ.injective.mem_set_image, hΨ, Homeomorph.apply_symm_apply, mem_sphere_zero_iff_norm]
    simp only [g, norm_mul, hw₀, one_mul, Complex.norm_exp, Real.exp_eq_one_iff]
    exact ⟨fun h => hσm.injective (h.trans hσ0.symm), fun h => by rw [h, hσ0]⟩

end Jordan
