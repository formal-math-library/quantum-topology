/-
Opening a closed surface along a curve.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.FurtherTheory.CutSystem.CurveSurgery
import Canon.Lemmas.FurtherNotions.CutComplex.CrossingSides
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Order.ExtendFrom

/-!
# Opening a surface along a curve

A closed surface without a curve that does not separate it is a closed surface without two points,
one for each side of the curve.  A curve that crosses the first one once becomes an arc between
these points.

## Main results

* `FurtherNotions.CutComplex.exists_openedArc`: a curve becomes an arc.
* `FurtherNotions.CutComplex.exists_opening`: the closed surface with its two points and the arcs.
-/

open Set Topology Surface Function FurtherTheory.CurveSurgery

noncomputable section

namespace FurtherNotions.CutComplex

universe u

section Arc

variable {S : Type*} {T : Type*} [TopologicalSpace T] {A : Circle × ℝ → S}
  {j : ↥(A '' (univ ×ˢ {0}))ᶜ → T} {d : Bool → ℂ → T}

/-- Points of a side of the annulus that approach the middle curve approach the centre of the disc
of this side. -/
theorem tendsto_opened (hd : ∀ b, Continuous (d b))
    (hjd : ∀ b (z : ({0}ᶜ : Set ℂ)) (h : A (bandSide b z) ∈ (A '' (univ ×ˢ {0}))ᶜ),
      d b z = j ⟨A (bandSide b z), h⟩) {α : Type*} {l : Filter α} {f : α → T} {u : α → Circle × ℝ}
    {b : Bool} (hu : ∀ᶠ t in l, ∃ h : A (u t) ∈ (A '' (univ ×ˢ {0}))ᶜ, j ⟨A (u t), h⟩ = f t)
    (hb : ∀ᶠ t in l, 0 < sideSign b * (u t).2) (hl : Filter.Tendsto (fun t => (u t).2) l (𝓝 0)) :
    Filter.Tendsto f l (𝓝 (d b 0)) := by
  refine fun V hV => ?_
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 ((hd b).continuousAt.preimage_mem_nhds hV)
  change ∀ᶠ t in l, f t ∈ V
  filter_upwards [hu, hb, hl (Metric.ball_mem_nhds 0 hr)] with t ⟨h, ht⟩ htb htr
  obtain ⟨z, hz, hzu⟩ := exists_bandSide_eq htb
  have h2 : d b z = f t := by
    rw [← ht, hjd b z (hzu.symm ▸ h)]
    simp only [hzu]
  refine h2 ▸ hrV ?_
  rw [mem_ball_zero_iff, hz]
  refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 htr)
  cases b <;> simp [sideSign, neg_le_abs, le_abs_self]

variable [TopologicalSpace S]

/-- A curve that crosses the middle curve of the annulus once becomes an arc between the centres. -/
theorem exists_openedArc [T2Space T] [RegularSpace T] (hj : IsOpenEmbedding j)
    (hd : ∀ b, Continuous (d b)) (hA : IsOpenEmbedding A)
    (hjd : ∀ b (z : ({0}ᶜ : Set ℂ)) (h : A (bandSide b z) ∈ (A '' (univ ×ˢ {0}))ᶜ),
      d b z = j ⟨A (bandSide b z), h⟩) (hcov : (range j)ᶜ = {d true 0, d false 0})
    (hne : d true 0 ≠ d false 0) {c : Set S} (hc : IsSimpleClosedCurve c)
    (h : CrossOnce (A '' (univ ×ˢ {0})) c) :
    ∃ δ : ℝ → T, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ δ 0 = d true 0 ∧
      δ 1 = d false 0 ∧ δ '' Ioo 0 1 = j '' {x | (x : S) ∈ c} := by
  classical
  obtain ⟨γ₀, hγ₀, rfl⟩ := hc
  obtain ⟨φ, -, hx, -, -⟩ := id h
  obtain ⟨z₀, hz₀⟩ : φ (0, 0) ∈ range γ₀ := (hx.ge rfl).2
  suffices key : ∀ γ : Circle → S, IsEmbedding γ → range γ = range γ₀ → γ 1 = φ (0, 0) →
      ∀ (ε : ℝ) (u : ℝ → Circle × ℝ), 0 < ε → ContinuousOn u (Ioo (-ε) ε) →
        (∀ t ∈ Ioo (-ε) ε, A (u t) = γ (Circle.exp t)) → (u 0).2 = 0 →
        (∀ t ∈ Ioo 0 ε, 0 < (u t).2 ∧ (u (-t)).2 < 0) →
      ∃ δ : ℝ → T, ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ δ 0 = d true 0 ∧
        δ 1 = d false 0 ∧ δ '' Ioo 0 1 = j '' {x | (x : S) ∈ range γ₀} by
    have h1 : γ₀ (z₀ * 1) ∈ A '' (univ ×ˢ {0}) := by
      rw [mul_one, hz₀]
      exact (hx.ge rfl).1
    have hr : range (fun z => γ₀ (z₀ * z)) = range γ₀ :=
      (Equiv.mulLeft z₀).surjective.range_comp γ₀
    have hγ : IsEmbedding fun z => γ₀ (z₀ * z) := hγ₀.comp (Homeomorph.mulLeft z₀).isEmbedding
    obtain ⟨ε, u, hε, hu, hAu, hu0, hs | hs⟩ := exists_heights hA hγ (hr.symm ▸ h) h1
    · exact key _ hγ hr (by simp only [mul_one, hz₀]) ε u hε hu hAu hu0 hs
    · have hneg : ∀ t ∈ Ioo (-ε) ε, -t ∈ Ioo (-ε) ε := fun t ht =>
        ⟨neg_lt_neg ht.2, by linarith [ht.1]⟩
      refine key (fun z => γ₀ (z₀ * z⁻¹)) (hγ.comp (Homeomorph.inv Circle).isEmbedding)
        (((Equiv.inv Circle).surjective.range_comp fun z => γ₀ (z₀ * z)).trans hr)
        (by simp only [inv_one, mul_one, hz₀]) ε (fun t => u (-t)) hε
        (hu.comp continuous_neg.continuousOn hneg) (fun t ht => ?_) (by simpa using hu0)
        fun t ht => ⟨(hs t ht).2, by simpa using (hs t ht).1⟩
      rw [hAu _ (hneg t ht), Circle.exp_neg]
  intro γ hγ hr h1 ε u hε hu hAu hu0 hs
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, γ (Circle.exp (2 * Real.pi * t)) ∈ (A '' (univ ×ˢ {0}))ᶜ := by
    intro t ht hmem
    have h2 := hγ.injective ((hx.le ⟨hmem, hr ▸ mem_range_self _⟩).trans h1.symm)
    rw [← Circle.exp_zero] at h2
    have h3 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
      ⟨le_rfl, by positivity⟩ h2
    exact (mul_pos Real.two_pi_pos ht.1).ne' h3
  let J : S → T := fun x => if h : x ∈ (A '' (univ ×ˢ {0}))ᶜ then j ⟨x, h⟩ else d true 0
  have hJ : ∀ x : ↥(A '' (univ ×ˢ {0}))ᶜ, J x = j x := fun x => dif_pos x.2
  have hJc : ContinuousOn J (A '' (univ ×ˢ {0}))ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hj.continuous.congr fun x => (hJ x).symm
  let f : ℝ → T := fun t => J (γ (Circle.exp (2 * Real.pi * t)))
  have hf : ContinuousOn f (Ioo 0 1) := hJc.comp (hγ.continuous.comp
    (Circle.exp.continuous.comp (continuous_const_mul _))).continuousOn hoff
  have hu' : ∀ (v : ℝ → ℝ) (l : Filter ℝ), Filter.Tendsto v l (𝓝 0) →
      (∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1) →
      (∀ t, Circle.exp (v t) = Circle.exp (2 * Real.pi * t)) →
      (∀ᶠ t in l, ∃ h : A (u (v t)) ∈ (A '' (univ ×ˢ {0}))ᶜ, j ⟨A (u (v t)), h⟩ = f t) ∧
        Filter.Tendsto (fun t => (u (v t)).2) l (𝓝 0) := by
    intro v l hv hl he
    have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hε) hε
    constructor
    · filter_upwards [hl, hv hmem] with t ht htv
      have h2 : A (u (v t)) = γ (Circle.exp (2 * Real.pi * t)) := (hAu _ htv).trans (by rw [he])
      exact ⟨h2 ▸ hoff t ht, (hJ _).symm.trans (congrArg J h2)⟩
    · have h2 := (continuous_snd.continuousAt.comp (hu.continuousAt hmem)).tendsto.comp hv
      simpa [hu0, comp_def] using h2
  have hπ := Real.two_pi_pos
  have h0 : Filter.Tendsto f (𝓝[>] 0) (𝓝 (d true 0)) := by
    have hv : Filter.Tendsto (fun t => 2 * Real.pi * t) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    obtain ⟨h2, h3⟩ := hu' _ _ hv (Ioo_mem_nhdsGT one_pos) fun t => rfl
    refine tendsto_opened (b := true) hd hjd h2 ?_ h3
    filter_upwards [hv (Iio_mem_nhds hε), self_mem_nhdsWithin] with t ht ht0
    simpa [sideSign] using (hs _ ⟨mul_pos hπ ht0, ht⟩).1
  have h2 : Filter.Tendsto f (𝓝[<] 1) (𝓝 (d false 0)) := by
    have hv : Filter.Tendsto (fun t => 2 * Real.pi * t - 2 * Real.pi) (𝓝[<] 1) (𝓝 0) :=
      (((continuous_const_mul _).sub continuous_const).tendsto' 1 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨h2, h3⟩ := hu' _ _ hv (Ioo_mem_nhdsLT one_pos) fun t => Circle.exp_sub_two_pi _
    refine tendsto_opened (b := false) hd hjd h2 ?_ h3
    filter_upwards [hv (Ioi_mem_nhds (neg_neg_of_pos hε)), self_mem_nhdsWithin] with t ht ht1
    have h4 := (hs (-(2 * Real.pi * t - 2 * Real.pi)) ⟨by nlinarith [mem_Iio.1 ht1],
      neg_lt.1 ht⟩).2
    rw [neg_neg] at h4
    simpa [sideSign] using h4
  have hfe : ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t = f t := extendFrom_extends hf
  have hfj : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), f t = j ⟨_, hoff t ht⟩ := fun t ht => hJ ⟨_, hoff t ht⟩
  have e0 := eq_lim_at_left_extendFrom_Ioo one_pos h0
  have e1 := eq_lim_at_right_extendFrom_Ioo one_pos h2
  have hp : ∀ b, d b 0 ∉ range j := fun b => hcov.ge (by cases b <;> simp)
  have hnot : ∀ b, ∀ t ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f t ≠ d b 0 := fun b t ht h =>
    hp b (h ▸ hfe t ht ▸ hfj t ht ▸ mem_range_self _)
  refine ⟨extendFrom (Ioo 0 1) f, continuousOn_Icc_extendFrom_Ioo hf h0 h2, ?_, e0, e1, ?_⟩
  · intro s hs t ht hst
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · rfl
    · exact (hne (e0.symm.trans (hst.trans e1))).elim
    · exact (hnot _ t ht (hst.symm.trans e0)).elim
    · exact (hne (e0.symm.trans (hst.symm.trans e1))).elim
    · rfl
    · exact (hnot _ t ht (hst.symm.trans e1)).elim
    · exact (hnot _ s hs (hst.trans e0)).elim
    · exact (hnot _ s hs (hst.trans e1)).elim
    · rw [hfe s hs, hfe t ht, hfj s hs, hfj t ht] at hst
      have h3 := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        (hγ.injective (congrArg Subtype.val (hj.injective hst)))
      exact mul_left_cancel₀ hπ.ne' h3
  · rw [image_congr hfe]
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hr ▸ mem_range_self _, (hfj t ht).symm⟩
    · rintro ⟨x, hxc, rfl⟩
      obtain ⟨w, hw⟩ : (x : S) ∈ range γ := hr ▸ hxc
      obtain ⟨y, hy, hye⟩ := Circle.periodic_exp.exists_mem_Ico₀ hπ (Complex.arg w)
      rw [Circle.exp_arg] at hye
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [Circle.exp_zero] at hye
        exact x.2 (hw ▸ hye ▸ h1 ▸ (hx.ge rfl).1)
      have ht : y / (2 * Real.pi) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (lt_of_le_of_ne hy.1 hy0.symm) hπ, (div_lt_one hπ).2 hy.2⟩
      refine ⟨_, ht, (hfj _ ht).trans (congrArg j (Subtype.ext ?_))⟩
      simp only [mul_div_cancel₀ _ hπ.ne', ← hye, hw]

end Arc

/-- **Opening a closed surface along a curve.** Let the curve `e` not separate the closed surface
`S`.  Then `S` without `e` is a closed surface `T` without two points `p`, `q`, and each curve that
crosses `e` once becomes an arc from `p` to `q`. -/
theorem exists_opening {S : Type u} [TopologicalSpace S] {g : ℕ} (hS : IsOfType S g 0 0) {e : Set S}
    (he : IsSimpleClosedCurve e) (hconn : IsConnected eᶜ) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (h : ℕ) (j : ↥eᶜ → T) (p q : T), IsOfType T h 0 0 ∧
      IsOpenEmbedding j ∧ p ≠ q ∧ (range j)ᶜ = {p, q} ∧
      ∀ c, IsSimpleClosedCurve c → CrossOnce e c → ∃ δ : ℝ → T, ContinuousOn δ (Icc 0 1) ∧
        InjOn δ (Icc 0 1) ∧ δ 0 = p ∧ δ 1 = q ∧ δ '' Ioo 0 1 = j '' {x | (x : S) ∈ c} := by
  have := hS.t2Space
  have := hS.compactSpace
  obtain ⟨A, hA, -, hAe⟩ := FurtherTheory.CutPieces.exists_annuli hS (fun _ : Unit => he)
    Subsingleton.pairwise
  obtain rfl : A () '' (univ ×ˢ {0}) = e := by
    rw [← hAe ()]
    ext
    simp
  obtain ⟨i, hi, -, -, T, _, j, d', _, _, hj, hd', hjd, hdd, hcov'⟩ :=
    exists_opened hA Subsingleton.pairwise (C := A () '' (univ ×ˢ {0})) (iUnion_const _).symm
  let d : Bool → ℂ → T := fun b => d' ((), b)
  have hd : ∀ b, IsOpenEmbedding (d b) := fun b => hd' _
  have hcov : (range j)ᶜ = {d true 0, d false 0} := by
    rw [hcov']
    ext x
    simp [d, Unique.exists_iff, eq_comm, or_comm]
  have hne : d true 0 ≠ d false 0 := fun h =>
    disjoint_left.1 (hdd (i := ((), true)) (j := ((), false)) (by simp)) (mem_range_self 0)
      ⟨0, h.symm⟩
  obtain ⟨h, -, D, P, -, -, -, -, ⟨k⟩⟩ := FurtherTheory.CutPieces.exists_isOfType_compl hS
    (fun _ : Unit => he) Subsingleton.pairwise (by rwa [iUnion_const])
  refine ⟨T, _, h, j, d true 0, d false 0, ?_, hj, hne, hcov, fun c hc hec =>
    exists_openedArc hj (fun b => (hd b).continuous) (hA ())
      (fun b z h => (hjd _ z).trans (congrArg j (Subtype.ext (hi _ z)))) hcov hne hc hec⟩
  have : CompactSpace (standard h) :=
    isCompact_iff_compactSpace.1 (StandardModel.isCompact_carrier h)
  have hpl : ∀ x : standard h, IsPlanarAt x := StandardModel.exists_chart h
  let k' : ↥({d true 0, d false 0} : Set T)ᶜ ≃ₜ ↥(P : Set (standard h))ᶜ :=
    (Homeomorph.setCongr (by rw [← hcov, compl_compl])).trans <|
      hj.isEmbedding.toHomeomorph.symm.trans <|
        (Homeomorph.setCongr (by rw [iUnion_const])).trans <|
          k.trans (Homeomorph.setCongr (by simp))
  obtain ⟨K, -, -⟩ := PunctureExtension.exists_homeomorph_extending_of_charts (E := ℂ)
    (F := EuclideanSpace ℝ (Fin 2)) (by rw [← Module.finrank_eq_rank]; simp)
    (by rw [← Module.finrank_eq_rank]; simp) (toFinite _) P.finite_toSet (by
      rintro _ (rfl | rfl)
      exacts [⟨((hd true).toOpenPartialHomeomorph _).symm, by simp⟩,
        ⟨((hd false).toOpenPartialHomeomorph _).symm, by simp⟩])
    (fun x _ => hpl x) k'
  exact isOfType_of_homeomorph_standard K

end FurtherNotions.CutComplex
