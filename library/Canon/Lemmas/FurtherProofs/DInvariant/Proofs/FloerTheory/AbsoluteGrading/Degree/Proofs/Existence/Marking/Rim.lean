import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutSurface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Surface
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Bijective
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.FiniteOrderSimple.CoverHomology
import Canon.Lemmas.StableMappingClass.Closing.Proofs.RelatorCentraliser

/-!
# The rim in a layout on a line

A small rim round the basepoint of a layout is drawn beyond the far circle, so along a path off
the circles it is a power of the far circle.  A map of the free group of a surface with one hole
that reads the far circle as the surface word, sides in loops of the plane and circles as the
circles of the layout, is then, followed by a side marking at the rim, an endomorphism that fixes
the surface word and carries circles to circles.  So it is bijective, its inverse is a side marking
and the power is one or minus one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_lift_smallRim`: small rims
  are drawn beyond the far circle.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_path_eq_zpow`: loops there
  are powers of it.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_rimMarking`: the marking.
  -/

open Set Function Filter Metric Topology FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} [NeZero n]
  {z : S} {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

omit [NeZero n] in
include L in
/-- The circles with the basepoint are a pointed system. -/
theorem isPointedSystem (hS : Surface.IsOfType S n 0 0) : IsPointedSystem z a where
  isOfType := hS
  isSmoothEmbedding := L.circle_attaching.1
  disjoint := L.circle_attaching.2.1
  notMem := L.base_notMem
  isConnected_compl := ⟨⟨z, L.circle_attaching.2.2.2⟩, L.circle_attaching.2.2.1⟩

omit [NeZero n] in
/-- **Small rims are drawn beyond the far circle.** -/
theorem exists_lift_smallRim :
    ∃ δ > 0, closedBall (chartAt ℂ z z) δ ⊆ (chartAt ℂ z).target ∧
      (∀ i, Disjoint (range (a i) ∪ range (b i))
        ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ)) ∧
      ∀ r, 0 < r → r ≤ δ → ∀ rim : C(Circle, ↥({z}ᶜ : Set S)),
        (∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) →
        ∃ R : C(Circle, ↥L.widePlane),
          (∀ u, L.outer ≤ ‖(R u : ℂ)‖) ∧ L.surfaceMap.comp R = rim := by
  set c := chartAt ℂ z
  set K : Set S := ⋃ i, range (a i) ∪ range (b i) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (L.circle_continuous i)).isClosed.union
      (isCompact_range (L.dual_attaching.1 i).isEmbedding.continuous).isClosed
  have hzK : z ∉ K := fun h => by
    obtain ⟨i, hi | hi⟩ := mem_iUnion.1 h
    exacts [L.base_notMem i hi, L.dual_attaching.2.2.2 (mem_iUnion.2 ⟨i, hi⟩)]
  have hfar : ∀ᶠ x in 𝓝 z, x ∉ K ∧ (x ≠ z → L.outer ≤ ‖L.draw x‖) :=
    (hKc.isOpen_compl.eventually_mem hzK).and
      (eventually_nhdsWithin_iff.1 (L.tendsto_draw.eventually_ge_atTop L.outer))
  have hev : ∀ᶠ y in 𝓝 (c z), y ∈ c.target ∧ c.symm y ∉ K ∧
      (c.symm y ≠ z → L.outer ≤ ‖L.draw (c.symm y)‖) :=
    (c.open_target.eventually_mem (mem_chart_target ℂ z)).and
      (((c.continuousAt_symm (mem_chart_target ℂ z)).tendsto.mono_right
        (by rw [c.left_inv (mem_chart_source ℂ z)])).eventually hfar)
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  refine ⟨δ, hδ, fun y hy => (hball hy).1, fun i => disjoint_right.2 ?_,
    fun r hr hrδ rim hrim => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ h
    exact (hball hy).2.1 (mem_iUnion.2 ⟨i, h⟩)
  have hu : ∀ u : Circle, c z + r * u ∈ closedBall (c z) δ := fun u => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrδ
  have hcut : ∀ u, (rim u : S) ∈ cutDomain z a := fun u => by
    rintro (h | h)
    · exact (rim u).2 h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (hball (hu u)).2.1 (mem_iUnion.2 ⟨i, Or.inl (hrim u ▸ hi)⟩)
  have hout : ∀ u, L.outer ≤ ‖L.draw (rim u)‖ := fun u => by
    have h := (hball (hu u)).2.2
    rw [← hrim u] at h
    exact h (rim u).2
  refine ⟨⟨fun u => ⟨L.draw (rim u), L.mem_widePlane_of_outer_le (hout u)⟩,
    (L.smooth.continuousOn.comp_continuous (continuous_subtype_val.comp rim.continuous)
      hcut).subtype_mk _⟩, hout, ?_⟩
  refine ContinuousMap.ext fun u => Subtype.ext ?_
  obtain ⟨hm, he⟩ := L.surfaceMap_mem ⟨L.draw (rim u), L.mem_widePlane_of_outer_le (hout u)⟩
  exact L.injOn hm (hcut u) he

/-- **A loop beyond the far circle** is, along some path, a power of it. -/
theorem exists_path_eq_zpow (R : C(Circle, ↥L.widePlane)) (hR : ∀ u, L.outer ≤ ‖(R u : ℂ)‖) :
    ∃ (p : Path (R 1) (L.summit : ↥L.widePlane)) (m : ℤ),
      fundamentalGroupMulEquivOfPath p (circleClass R) = L.outerSpan ^ m := by
  have hpos := L.outer_pos
  have hR0 : ∀ u, (R u : ℂ) ≠ 0 := fun u h => by
    have := hR u
    rw [h, norm_zero] at this
    exact hpos.not_ge this
  let far : C(Circle, ↥L.widePlane) :=
    ⟨fun u => ⟨(L.outer : ℂ) * Complex.I * u, L.mem_widePlane_of_outer_le (by
      rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hpos.le])⟩, by fun_prop⟩
  let η : C(Circle, Circle) :=
    ⟨fun u => ⟨(R u : ℂ) / ((‖(R u : ℂ)‖ : ℂ) * Complex.I), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_norm,
        div_self (norm_ne_zero_iff.2 (hR0 u))])⟩,
      Continuous.subtype_mk ((continuous_subtype_val.comp R.continuous).div
        (by fun_prop) fun u => mul_ne_zero
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hR0 u))) Complex.I_ne_zero) _⟩
  have hscale : ∀ (t : I) u, 0 ≤ 1 - (t : ℝ) + t * (L.outer / ‖(R u : ℂ)‖) :=
    fun t u => add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 (by positivity))
  have hmem : ∀ p : I × Circle, ((1 - (p.1 : ℝ) + p.1 * (L.outer / ‖(R p.2 : ℂ)‖) : ℝ) : ℂ) *
      (R p.2 : ℂ) ∈ L.widePlane := fun p => by
    refine L.mem_widePlane_of_outer_le ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hscale p.1 p.2), add_mul, mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hR0 p.2))]
    nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 (hR p.2))]
  have hhom : R.Homotopic (far.comp η) := ⟨{
    toFun := fun p => ⟨_, hmem p⟩
    continuous_toFun := by
      have hc : Continuous fun p : I × Circle => (R p.2 : ℂ) :=
        continuous_subtype_val.comp (R.continuous.comp continuous_snd)
      refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul hc) _
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.div hc.norm
          fun p => norm_ne_zero_iff.2 (hR0 p.2)))
    map_zero_left := fun u => Subtype.ext (by simp)
    map_one_left := fun u => Subtype.ext (by
      have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hR0 u))
      show ((1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * (L.outer / ‖(R u : ℂ)‖) : ℝ) : ℂ) * (R u : ℂ) =
        (L.outer : ℂ) * Complex.I * ((R u : ℂ) / ((‖(R u : ℂ)‖ : ℂ) * Complex.I))
      simp only [Icc.coe_one, sub_self, zero_add, one_mul, Complex.ofReal_div]
      field_simp) }⟩
  have hfar : RepresentsLoop L.outerSpan far := by
    rw [← L.farLoop_eq]
    refine representsLoop_fromPath _ _ fun t => Subtype.ext ?_
    show (L.outer : ℂ) * Complex.I * _ = (L.outer : ℂ) * Complex.exp _
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    exact mul_assoc _ _ _
  obtain ⟨y, hy, hyR⟩ := Surface.FiniteOrderSimple.exists_eq_zpow_of_representsLoop_comp far η
    ((representsLoop_circleClass R).of_homotopic hhom)
  have hfar1 : far 1 = (L.summit : ↥L.widePlane) := Subtype.ext (by
    show (L.outer : ℂ) * Complex.I * ((1 : Circle) : ℂ) = _
    rw [Circle.coe_one, mul_one]
    rfl)
  obtain ⟨q₀, -⟩ := id hy
  let p := q₀.cast rfl hfar1.symm
  obtain ⟨x, hx⟩ := isConj_iff.1 (((representsLoop_mulEquivOfPath_iff p).2 hy).isConj hfar)
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x)
  refine ⟨p.trans l, Circle.degree η, ?_⟩
  rw [hyR, map_zpow, fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_loop,
    hl, MulAut.conj_apply]
  exact congrArg (· ^ Circle.degree η) hx

/-- **The rim marking of a layout.**  A small rim is a loop beyond the far circle, and along the
image of a path from it to the summit there is a side marking with the circles of the layout that
inverts a map reading the far circle as the surface word, sides in loops of the plane and circles
as circles. -/
theorem exists_rimMarking (hS : Surface.IsOfType S n 0 0)
    (Φ : FreeGroup (Fin n ⊕ Fin n) →* FundamentalGroup ↥({z}ᶜ : Set S) L.origin)
    (hrel : Φ (Surface.surfaceRelator n) =
      FundamentalGroup.map L.surfaceMap L.summit L.outerSpan)
    (hside : ∀ k, ∃ w, FundamentalGroup.map L.surfaceMap L.summit w = Φ (sideWord k))
    (C : Fin n → C(Circle, ↥({z}ᶜ : Set S))) (hinj : ∀ i, Injective (C i))
    (hC : ∀ i, Subtype.val '' range (C i) = range (a i))
    (hA : ∀ i, RepresentsLoop (Φ (genA i)) (C i)) :
    ∃ δ > 0, closedBall (chartAt ℂ z z) δ ⊆ (chartAt ℂ z).target ∧
      (∀ i, Disjoint (range (a i) ∪ range (b i))
        ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ)) ∧
      ∀ r, 0 < r → r ≤ δ → ∀ rim : C(Circle, ↥({z}ᶜ : Set S)),
        (∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) →
        ∃ R : C(Circle, ↥L.widePlane), (∀ u, L.outer ≤ ‖(R u : ℂ)‖) ∧
          L.surfaceMap.comp R = rim ∧ ∃ (p : Path (R 1) (L.summit : ↥L.widePlane)) (k : ℤ)
            (E : FundamentalGroup ↥({z}ᶜ : Set S) (L.surfaceMap (R 1)) ≃*
              FreeGroup (Fin n ⊕ Fin n)),
            (k = 1 ∨ k = -1) ∧
            (∀ w, E ((fundamentalGroupMulEquivOfPath (p.map L.surfaceMap.continuous)).symm
              (Φ w)) = w) ∧
            E (circleClass (L.surfaceMap.comp R)) = Surface.surfaceRelator n ^ k ∧
            IsSideMarking E C := by
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨δ₁, hδ₁, -, -, hmark⟩ :=
    (L.isPointedSystem hS).exists_sideMarking (Nat.pos_of_ne_zero hn)
  obtain ⟨δ₂, hδ₂, htgt, hdisj, hlift⟩ := L.exists_lift_smallRim
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (closedBall_subset_closedBall (min_le_right _ _)).trans htgt,
    fun i => (hdisj i).mono_right
      (image_mono (closedBall_subset_closedBall (min_le_right _ _))),
    fun r hr hrδ rim hrim => ?_⟩
  obtain ⟨C₀, E₀, hC₀, hE₀, hrel₀⟩ := hmark r hr (hrδ.trans (min_le_left _ _)) rim hrim
  obtain ⟨R, hR, rfl⟩ := hlift r hr (hrδ.trans (min_le_right _ _)) rim hrim
  by_contra hgoal
  obtain ⟨p, m, hp⟩ := L.exists_path_eq_zpow R hR
  let q : Path (L.surfaceMap.comp R 1) L.origin := p.map L.surfaceMap.continuous
  have hq : fundamentalGroupMulEquivOfPath q (circleClass (L.surfaceMap.comp R)) =
      Φ (Surface.surfaceRelator n) ^ m := by
    refine Eq.trans ?_ (congrArg (· ^ m) hrel).symm
    refine Eq.trans ?_ ((congrArg (FundamentalGroup.map L.surfaceMap L.summit) hp).trans
      (map_zpow (FundamentalGroup.map L.surfaceMap L.summit) _ m))
    exact (map_fundamentalGroupMulEquivOfPath L.surfaceMap p (circleClass R)).symm
  have hCC : ∀ i, range (C i) = range (C₀ i) := fun i =>
    Subtype.val_injective.image_injective ((hC i).trans (hC₀ i).symm)
  have hU : (⋃ i, range (C i)) = ⋃ i, range (C₀ i) := iUnion_congr hCC
  have hoff : ∀ w, L.surfaceMap w ∉ ⋃ i, range (C i) := fun w h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact L.surfaceMap_notMem w i (hC i ▸ mem_image_of_mem _ hi)
  -- the marking carried to the origin, turned to read the relator as it stands
  obtain ⟨E₁, C₁, hm, hE₁, hh, perm, hperm⟩ :
      ∃ (E₁ : FundamentalGroup ↥({z}ᶜ : Set S) L.origin ≃* FreeGroup (Fin n ⊕ Fin n))
        (C₁ : Fin n → C(Circle, ↥({z}ᶜ : Set S))), (m = 1 ∨ m = -1) ∧ IsSideMarking E₁ C₁ ∧
        E₁ (Φ (Surface.surfaceRelator n)) = Surface.surfaceRelator n ∧
        ∃ perm : Equiv.Perm (Fin n), ∀ i, range (C₁ (perm i)) = range (C i) := by
    have h₁ := hE₀.rebase q fun t => hU ▸ hoff _
    set E₁ := (fundamentalGroupMulEquivOfPath q).symm.trans E₀
    have hz : E₁ (Φ (Surface.surfaceRelator n)) ^ m = Surface.surfaceRelator n := by
      rw [← map_zpow, ← hq]
      show E₀ ((fundamentalGroupMulEquivOfPath q).symm
        (fundamentalGroupMulEquivOfPath q (circleClass (L.surfaceMap.comp R)))) = _
      rw [MulEquiv.symm_apply_apply, hrel₀]
    rcases StableMappingClass.Closing.eq_one_or_neg_one_of_zpow_eq_surfaceRelator hn hz with
      rfl | rfl
    · exact ⟨E₁, C₀, .inl rfl, h₁, by rwa [zpow_one] at hz, 1, fun i => (hCC i).symm⟩
    · refine ⟨E₁.trans (sideMirror n), fun i => C₀ i.rev, .inr rfl, h₁.mirror, ?_, Fin.revPerm,
        fun i => ?_⟩
      · rw [zpow_neg_one, inv_eq_iff_eq_inv] at hz
        show sideMirror n (E₁ (Φ (Surface.surfaceRelator n))) = _
        rw [hz, map_inv, sideMirror_surfaceRelator, inv_inv]
      · simp [hCC]
  have hU₁ : (⋃ i, range (C₁ i)) = ⋃ i, range (C i) := by
    rw [← perm.surjective.iUnion_comp fun i => range (C₁ i)]
    exact iUnion_congr hperm
  -- the map read in it
  set h : FreeGroup (Fin n ⊕ Fin n) →* FreeGroup (Fin n ⊕ Fin n) := E₁.toMonoidHom.comp Φ
  have hsides : ∀ k, ∃ l : Path L.origin L.origin, (∀ t, l t ∉ ⋃ i, range (C i)) ∧
      fromPath (Path.Homotopic.Quotient.mk l) = Φ (sideWord k) := fun k => by
    obtain ⟨w, hw⟩ := hside k
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath w)
    refine ⟨l.map L.surfaceMap.continuous, fun t => hoff _, ?_⟩
    rw [← hw, ← show fromPath (Path.Homotopic.Quotient.mk l) = w from congrArg fromPath hl]
    rfl
  have hP : ∀ k, h (sideWord k) ∈ (sideHom n).range := fun k => by
    obtain ⟨l, hl, hk⟩ := hsides k
    show E₁ (Φ (sideWord k)) ∈ _
    rw [← hk]
    exact hE₁.off_mem l fun t => hU₁ ▸ hl t
  have hA' : ∀ i, ∃ (w : FreeGroup (Fin n ⊕ Fin n)) (j : Fin n) (e : ℤ), (e = 1 ∨ e = -1) ∧
      h (genA i) = w * genA j ^ e * w⁻¹ := fun i => by
    obtain h' | h' :=
      (hE₁.representsLoop (perm i)).of_range_eq (hE₁.injective (perm i)) (hinj i) (hperm i)
    all_goals obtain ⟨c, hc⟩ := isConj_iff.1 (h'.isConj (hA i))
    · exact ⟨E₁ c, perm i, 1, .inl rfl, by
        show E₁ (Φ (genA i)) = _
        rw [← hc, map_mul, map_mul, map_inv, E₁.apply_symm_apply, zpow_one]⟩
    · exact ⟨E₁ c, perm i, -1, .inr rfl, by
        show E₁ (Φ (genA i)) = _
        rw [← hc, map_mul, map_mul, map_inv, map_inv, E₁.apply_symm_apply, zpow_neg_one]⟩
  obtain ⟨β', hβ⟩ := exists_braid_of_classes hh hP hA'
  let H := MulEquiv.ofBijective h (bijective_of_classes hh hP hA')
  let G : FundamentalGroup ↥({z}ᶜ : Set S) L.origin ≃* FreeGroup (Fin n ⊕ Fin n) :=
    E₁.trans H.symm
  have hG : ∀ w, G (Φ w) = w := fun w => H.symm_apply_apply w
  have hGC : IsSideMarking G C := by
    refine ⟨hinj, fun l hl => ?_, fun k => ?_, fun i => ?_⟩
    · obtain ⟨v, hv⟩ := hE₁.off_mem l fun t => hU₁ ▸ hl t
      refine ⟨Braid.artinRepresentation (n * 2) β'⁻¹ v, H.injective ?_⟩
      show h (sideHom n _) = H (H.symm (E₁ _))
      rw [hβ, map_inv, MulAut.apply_inv_self, hv, H.apply_symm_apply]
    · obtain ⟨l, hl, hk⟩ := hsides k
      exact ⟨l, hl, by rw [hk, hG]⟩
    · rw [show G.symm (genA i) = Φ (genA i) from G.symm_apply_eq.2 (hG _).symm]
      exact hA i
  have hflip : ∀ x, (fundamentalGroupMulEquivOfPath q.symm).symm x =
      fundamentalGroupMulEquivOfPath q x := fun x => by
    rw [MulEquiv.symm_apply_eq, fundamentalGroupMulEquivOfPath_symm_apply]
  refine hgoal ⟨R, hR, rfl, p, m, (fundamentalGroupMulEquivOfPath q.symm).symm.trans G, hm,
    fun w => ?_, ?_,
    hGC.rebase q.symm fun t => hoff _⟩
  · show G ((fundamentalGroupMulEquivOfPath q.symm).symm _) = w
    rw [hflip]
    exact (congrArg G ((fundamentalGroupMulEquivOfPath q).apply_symm_apply _)).trans (hG w)
  · show G ((fundamentalGroupMulEquivOfPath q.symm).symm _) = _
    rw [hflip, hq, map_zpow, hG]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
