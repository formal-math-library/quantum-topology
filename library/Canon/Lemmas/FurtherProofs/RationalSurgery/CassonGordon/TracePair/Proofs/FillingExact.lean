/-
Exact classes on the filled cover.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.HandleAction
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Exactness on the filled cover

The part of the cover of a collar where the time is below `-1` is a deformation retract of the
cover, and the handle meets the cover in a set on which the root is a homotopy equivalence to the
circle.  So a 2-cocycle of the filled cover which is exact on that part is exact.

## Main definitions and results

* `Knot.CassonGordon.Collar.earlyPart`.
* `Knot.CassonGordon.Collar.mem_coboundariesOn_univ_of_earlyPart`.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.Collar

open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface (pairEquiv)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  (p : ℕ) [NeZero p] {β : Belt N} (col : Collar β W) (q : ℤ)

/-- The part of the cover of the collar before the time `-1`. -/
def earlyPart : TopologicalSpace.Opens (RootSpace p col.angle) :=
  ⟨(col.lift p '' (univ ×ˢ Ici (-1)))ᶜ,
    ((col.isCylinderEnd_lift p).isClosed_tail (-1)).isOpen_compl⟩

/-- The times pushed below `-2`. -/
def pushedTime (s : ℝ) (t : ℝ) : ℝ := (1 - s) * t + s * min t (-2)

/-- The cover is pushed into its early part. -/
theorem exists_homotopic_mapsTo_earlyPart :
    ∃ h : C(RootSpace p col.angle, RootSpace p col.angle),
      h.Homotopic (ContinuousMap.id _) ∧ MapsTo h univ (col.earlyPart p) := by
  have hc := col.isCylinderEnd_lift p
  let f : ℝ → RootSpace p col.angle → RootSpace p col.angle := fun s =>
    extend (col.lift p) (fun x => col.lift p (x.1, pushedTime s x.2)) id
  have hf : ∀ s x, f s (col.lift p x) = col.lift p (x.1, pushedTime s x.2) := fun s x =>
    (col.lift_injective p).extend_apply _ _ x
  have hcont : Continuous fun z : I × RootSpace p col.angle => f z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
    by_cases hy : y ∈ range (col.lift p)
    · obtain ⟨x, rfl⟩ := hy
      refine ((IsOpenEmbedding.id.prodMap hc.isOpenEmbedding).continuousAt_iff
        (x := ((s, x) : I × (RootSpace p β.angle × ℝ)))).1 ?_
      simp only [comp_def, Prod.map, id, hf]
      refine (hc.isOpenEmbedding.continuous.comp ?_).continuousAt
      unfold pushedTime
      fun_prop
    · refine (continuous_snd.continuousAt).congr ?_
      filter_upwards [((hc.isClosed_tail (-2)).isOpen_compl.preimage continuous_snd).mem_nhds
        (show (s, y) ∈ Prod.snd ⁻¹' (col.lift p '' (univ ×ˢ Ici (-2)))ᶜ from
          fun h => hy (image_subset_range _ _ h))] with z hz
      by_cases hz' : z.2 ∈ range (col.lift p)
      · obtain ⟨x, hx⟩ := hz'
        have hx2 : x.2 < -2 := not_le.1 fun h => hz ⟨x, ⟨mem_univ _, h⟩, hx⟩
        show z.2 = f z.1 z.2
        rw [← hx, hf]
        refine congrArg (col.lift p) (Prod.ext rfl ?_)
        show x.2 = pushedTime (z.1 : ℝ) x.2
        rw [pushedTime, min_eq_left hx2.le]
        ring
      · exact (show f z.1 z.2 = z.2 from extend_apply' _ _ _ hz').symm
  refine ⟨⟨f 1, hcont.comp (Continuous.prodMk_right (1 : I))⟩,
    ⟨ContinuousMap.Homotopy.symm
      { toFun := fun z => f z.1 z.2
        continuous_toFun := hcont
        map_zero_left := fun y => ?_
        map_one_left := fun y => rfl }⟩, fun y _ => ?_⟩
  · show f 0 y = y
    by_cases hy : y ∈ range (col.lift p)
    · obtain ⟨x, rfl⟩ := hy
      rw [hf]
      exact congrArg (col.lift p) (Prod.ext rfl (by rw [pushedTime]; ring))
    · exact extend_apply' _ _ _ hy
  · show f 1 y ∈ (col.lift p '' (univ ×ˢ Ici (-1)))ᶜ
    by_cases hy : y ∈ range (col.lift p)
    · obtain ⟨x, rfl⟩ := hy
      rw [hf, mem_compl_iff, (col.lift_injective p).mem_set_image]
      rintro ⟨-, h⟩
      have h' : -1 ≤ pushedTime 1 x.2 := h
      rw [pushedTime] at h'
      linarith [min_le_right x.2 (-2)]
    · rw [show f 1 y = y from extend_apply' _ _ _ hy]
      exact fun h => hy (image_subset_range _ _ h)

omit [T2Space W] in
/-- Every degree-one class on the overlap of the handle and the cover comes from the cover. -/
theorem exists_map_eq_overlap
    (g : singularCohomologyB ℚ
      ↥(range (col.handle p q).inl ∩ range (col.handle p q).inr) ℚ 1) :
    ∃ b : singularCohomologyB ℚ ↥(range (col.handle p q).inr) ℚ 1,
      singularCohomologyB.map ℚ ℚ 1 (inclusionMap inter_subset_right) b = g := by
  let D := col.handle p q
  have hmem : ∀ z : EuclideanSpace ℝ (Fin 4), (pairEquiv.symm z).1 ≠ 0 →
      D.inl z ∈ range D.inl ∩ range D.inr := fun z hz =>
    ⟨mem_range_self _, _, D.inr_σ (by rw [col.handle_U p q]; exact hz)⟩
  -- the point of the handle and of the cover of a point of the overlap
  let a : ↥(range D.inl ∩ range D.inr) → EuclideanSpace ℝ (Fin 4) := fun x =>
    D.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm ⟨x.1, x.2.1⟩
  have hac : Continuous a := D.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have ha : ∀ x, D.inl (a x) = x.1 := fun x => congrArg Subtype.val
    (D.isOpenEmbedding_inl.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1, x.2.1⟩)
  let e : ↥(range D.inr) → RootSpace p col.angle :=
    D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm
  have he : ∀ x, D.inr (e x) = x.1 := fun x => congrArg Subtype.val
    (D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.apply_symm_apply x)
  have hU : ∀ x, (pairEquiv.symm (a x)).1 ≠ 0 := fun x => by
    obtain ⟨y, hy⟩ := x.2.2
    have h := (D.inl_eq_inr_iff.1 ((ha x).trans hy.symm)).1
    rwa [col.handle_U p q] at h
  let r : C(↥(range D.inr), Circle) := ⟨fun x => (e x).root, RootSpace.continuous_root.comp
    D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm.continuous⟩
  have hr : ∀ x, r (inclusionMap inter_subset_right x) =
      Complex.circleArg (pairEquiv.symm (a x)).1 := fun x => by
    have hx : a x ∈ D.U := by rw [col.handle_U p q]; exact hU x
    have h : e (inclusionMap inter_subset_right x) = D.σ (a x) :=
      D.inr_injective ((he _).trans ((ha x).symm.trans (D.inr_σ hx).symm))
    show (e (inclusionMap inter_subset_right x)).root = _
    rw [h, col.handle_σ p q]
    rfl
  have hs₀ : ∀ u : Circle, (pairEquiv.symm (pairEquiv ((u : ℂ), (0 : ℂ)))).1 ≠ 0 := fun u => by
    rw [pairEquiv.symm_apply_apply]
    exact Circle.coe_ne_zero u
  let s : C(Circle, ↥(range D.inl ∩ range D.inr)) :=
    ⟨fun u => ⟨D.inl (pairEquiv ((u : ℂ), (0 : ℂ))), hmem _ (hs₀ u)⟩,
      (D.continuous_inl.comp (pairEquiv.continuous.comp
        (continuous_subtype_val.prodMk continuous_const))).subtype_mk _⟩
  -- the overlap shrinks onto the circle
  let z : ↥(range D.inl ∩ range D.inr) → ℂ × ℂ := fun x => pairEquiv.symm (a x)
  let w : I × ↥(range D.inl ∩ range D.inr) → ℂ × ℂ := fun y =>
    ((((1 - (y.1 : ℝ)) * ‖(z y.2).1‖ + y.1 : ℝ) : ℂ) *
      (Complex.circleArg (z y.2).1 : ℂ), ((1 - (y.1 : ℝ) : ℝ) : ℂ) * (z y.2).2)
  have hw : ∀ y, (w y).1 ≠ 0 := fun y => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Circle.coe_ne_zero _)
    have h1 : 0 < ‖(z y.2).1‖ := norm_pos_iff.2 (hU y.2)
    have h2 : (0 : ℝ) ≤ y.1 := y.1.2.1
    have h3 : (y.1 : ℝ) ≤ 1 := y.1.2.2
    rcases h2.eq_or_lt with h | h
    · rw [← h]
      linarith
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) h).ne'
  have hzc : Continuous z := pairEquiv.symm.continuous.comp hac
  have hargc : Continuous fun x => Complex.circleArg (z x).1 :=
    continuous_iff_continuousAt.2 fun x => (Complex.continuousAt_circleArg (hU x)).comp
      (f := fun x => (z x).1) (continuous_fst.comp hzc).continuousAt
  have hwc : Continuous w := by
    refine Continuous.prodMk (Continuous.mul ?_ (continuous_subtype_val.comp
      (hargc.comp continuous_snd))) (Continuous.mul ?_ ((continuous_snd.comp hzc).comp
      continuous_snd))
    · exact Complex.continuous_ofReal.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_fst.comp hzc).norm.comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst))
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hH : (ContinuousMap.id _).Homotopic
      (s.comp (r.comp (inclusionMap inter_subset_right))) :=
    ⟨{ toFun := fun y => ⟨D.inl (pairEquiv (w y)),
          hmem _ (by rw [pairEquiv.symm_apply_apply]; exact hw y)⟩
       continuous_toFun := (D.continuous_inl.comp (pairEquiv.continuous.comp hwc)).subtype_mk _
       map_zero_left := fun x => Subtype.ext (by
        show D.inl (pairEquiv (w (0, x))) = x.1
        rw [← ha x]
        refine congrArg D.inl ((congrArg pairEquiv ?_).trans (pairEquiv.apply_symm_apply (a x)))
        refine Prod.ext ?_ ?_
        · show (((1 - ((0 : I) : ℝ)) * ‖(z x).1‖ + (0 : I) : ℝ) : ℂ) * _ = (z x).1
          rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero, Complex.norm_mul_circleArg]
        · show ((1 - ((0 : I) : ℝ) : ℝ) : ℂ) * _ = (z x).2
          rw [Set.Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul])
       map_one_left := fun x => Subtype.ext (by
        show D.inl (pairEquiv (w (1, x))) =
          D.inl (pairEquiv ((r (inclusionMap inter_subset_right x) : ℂ), (0 : ℂ)))
        rw [hr]
        refine congrArg (fun v => D.inl (pairEquiv v)) (Prod.ext ?_ ?_)
        · show (((1 - ((1 : I) : ℝ)) * ‖(z x).1‖ + (1 : I) : ℝ) : ℂ) * _ = _
          rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, Complex.ofReal_one, one_mul]
        · show ((1 - ((1 : I) : ℝ) : ℝ) : ℂ) * _ = 0
          rw [Set.Icc.coe_one, sub_self, Complex.ofReal_zero, zero_mul]) }⟩
  refine ⟨singularCohomologyB.map ℚ ℚ 1 r (singularCohomologyB.map ℚ ℚ 1 s g), ?_⟩
  have h := LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hH) g
  rw [singularCohomologyB.map_id, singularCohomologyB.map_comp, singularCohomologyB.map_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
  exact h.symm

/-- **A cocycle exact on the early part is exact on the filled cover.** -/
theorem mem_coboundariesOn_univ_of_earlyPart {φ : singularCochain (col.Filled p q) ℚ 2}
    (hφ : φ ∈ singularCocyclesB ℚ (col.Filled p q) ℚ 2)
    (he : φ ∈ coboundariesOn ((col.handle p q).inr '' col.earlyPart p) 2) :
    φ ∈ coboundariesOn univ 2 := by
  let D := col.handle p q
  let ι : C(RootSpace p col.angle, col.Filled p q) := ⟨D.inr, D.continuous_inr⟩
  -- exact on the cover
  obtain ⟨h, hh, hN⟩ := col.exists_homotopic_mapsTo_earlyPart p
  have hψ : singularCochainMap ℚ ℚ 2 ι φ ∈
      singularCocyclesB ℚ (RootSpace p col.angle) ℚ 2 :=
    (singularCocycleMap ℚ ℚ 2 ι ⟨φ, hφ⟩).2
  have hψe : singularCochainMap ℚ ℚ 2 ι φ ∈ coboundariesOn (col.earlyPart p : Set _) 2 := by
    obtain ⟨b, hb⟩ := mem_coboundariesOn_succ.1 he
    refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ 1 ι b, ?_⟩
    rw [← singularCochainMap_singularCoboundary, ← map_sub]
    exact IsVanishingOn.mono (IsVanishingOn.singularCochainMap ℚ ι hb)
      fun y hy => mem_image_of_mem _ hy
  obtain ⟨c, hc⟩ := mem_coboundariesOn_succ.1 (mem_coboundariesOn_of_homotopic hψ hψe hh hN)
  rw [isVanishingOn_univ_iff, sub_eq_zero] at hc
  -- exact on the filled cover
  let γ : singularCohomologyB ℚ (col.Filled p q) ℚ 2 := Submodule.Quotient.mk ⟨φ, hφ⟩
  have hι : singularCohomologyB.map ℚ ℚ 2 ι γ = 0 := by
    rw [singularCohomologyB.map_mk]
    exact singularCohomologyB.mk_eq_zero_iff.2
      (mem_singularCoboundaries_succ_iff.2 ⟨c, hc.symm⟩)
  have hγ : γ = 0 := by
    refine singularCohomologyB.eq_zero_of_openCover D.isOpenEmbedding_inl.isOpen_range
      D.isOpenEmbedding_inr.isOpen_range ?_ (fun g => ?_) γ ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨y | y, rfl⟩ := D.surjective_proj x
      exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨y, rfl⟩]
    · obtain ⟨b, hb⟩ := col.exists_map_eq_overlap p q g
      exact ⟨0, b, by rw [map_zero, zero_add, hb]⟩
    · have : ContractibleSpace ↥(range D.inl) :=
        D.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm.contractibleSpace
      exact (subsingleton_singularCohomology_of_contractibleSpace (R := ℚ) (A := ℚ) ↥(range D.inl)
        two_ne_zero).elim _ _
    · let e : C(↥(range D.inr), RootSpace p col.angle) :=
        ⟨D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm,
          D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm.continuous⟩
      have hie : ι.comp e = subsetInclusion (range D.inr) := ContinuousMap.ext fun x =>
        congrArg Subtype.val (D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.apply_symm_apply x)
      rw [← hie, singularCohomologyB.map_comp, LinearMap.comp_apply, hι, map_zero]
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hγ)
  exact mem_coboundariesOn_succ.2 ⟨b, by rw [hb, sub_self]; exact isVanishingOn_zero _ _⟩

end FurtherProofs.RationalSurgery.Knot.CassonGordon.Collar
