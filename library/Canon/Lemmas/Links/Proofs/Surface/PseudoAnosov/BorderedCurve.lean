import Canon.Bridge.Proofs.Surface.CappedCurves
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Lemmas.Checks.Surface.EssentialCurve
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.NielsenThurston
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.Surface.PlaneChartsDomain
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov

/-!
# Essential curves of a surface with boundary

`Canon.SimpleClosedCurve.IsEssentialRel` asks that every disc bounded by a smooth curve contain at
least two marked points, and every annulus from it to the boundary at least one.
`Surface.IsEssentialCurveSystem` asks that the curve be neither contractible nor peripheral in the
interior without the marked points. On a compact surface with finitely many marked points in its
interior the two agree.

For the proof the boundary circles are capped by discs. A peripheral curve bounds a disc of the
closed surface with one puncture, a marked point or the centre of a cap; in the second case the
region between the curve and the boundary of the cap is an annulus.

## Main results

* `exists_isEmbedding_annulus`: the annulus between a disc and a smaller one.
* `isEssentialCurveSystem_range_iff_of_capping`: the two notions of essential curves.
-/

noncomputable section

open Set Function Topology Metric Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

/-- The region between the unit circle and an embedded closed disc in the open unit disc is an
annulus. -/
theorem exists_homeomorph_annulus {γ : ℂ → ℂ} (hγ : ContinuousOn γ (closedBall 0 1))
    (hγi : InjOn γ (closedBall 0 1)) (hγ1 : MapsTo γ (closedBall 0 1) (ball 0 1)) :
    ∃ g : Circle × unitInterval ≃ₜ ↥(closedBall (0 : ℂ) 1 \ γ '' ball 0 1),
      (∀ x, x.2 = 0 ↔ (g x : ℂ) ∈ sphere (0 : ℂ) 1) ∧
        ∀ x, x.2 = 1 ↔ (g x : ℂ) ∈ γ '' sphere 0 1 := by
  have hcb (ζ : Circle) : (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le
  have hin := Jordan.inside_image_sphere hγ hγi
  have hopen : IsOpen (γ '' ball 0 1) := hin ▸ Jordan.isOpen_inside
    ((isCompact_sphere 0 1).image_of_continuousOn (hγ.mono sphere_subset_closedBall)).isClosed
  -- the centre of the disc is moved to the origin
  let e : ℂ ≃ₜ ℂ := Homeomorph.subRight (γ 0)
  have hr : range (fun ζ : Circle => e (γ ζ)) = e '' (γ '' sphere 0 1) := by
    rw [← Jordan.range_coe_circle, ← range_comp, ← range_comp]
    rfl
  obtain ⟨G, hGc, hGi, hG, hG0, hG1⟩ := Jordan.exists_annulus_map_nested
    (γ := fun ζ : Circle => e (γ ζ))
    (e.continuous.comp (hγ.comp_continuous continuous_subtype_val hcb))
    (fun ζ ζ' h => Circle.coe_injective (hγi (hcb ζ) (hcb ζ') (e.injective h)))
    (by
      rw [hr, Jordan.inside_image, hin]
      exact ⟨γ 0, ⟨0, mem_ball_self one_pos, rfl⟩, sub_self _⟩)
    ((Jordan.isJordanCurve_sphere one_pos).image e) (by
      rw [hr, Jordan.inside_image, Jordan.inside_sphere one_pos]
      exact image_mono (hγ1.mono_left sphere_subset_closedBall).image_subset)
  rw [hr, Jordan.inside_image, Jordan.inside_image, Jordan.inside_sphere one_pos, hin,
    ← image_union, ball_union_sphere, ← image_sdiff e.injective] at hGc hGi hG
  set R := closedBall (0 : ℂ) 1 \ γ '' ball 0 1 with hR
  have hmem (w : R) : G (e w) ∈ univ ×ˢ Icc (0 : ℝ) 1 :=
    hG ▸ mem_image_of_mem G (mem_image_of_mem e w.2)
  have hinj {w w' : ℂ} (hw : w ∈ R) (hw' : w' ∈ R) (h : G (e w) = G (e w')) : w = w' :=
    e.injective (hGi (mem_image_of_mem e hw) (mem_image_of_mem e hw') h)
  have hGR : Continuous fun w : R => G (e w) :=
    hGc.comp_continuous (by fun_prop) fun w => mem_image_of_mem e w.2
  let g : R → Circle × unitInterval := fun w =>
    ((G (e w)).1, unitInterval.symm ⟨(G (e w)).2, (hmem w).2⟩)
  have hgc : Continuous g := (continuous_fst.comp hGR).prodMk
    (unitInterval.continuous_symm.comp ((continuous_snd.comp hGR).subtype_mk _))
  have hg1 (w : R) : ((g w).2 : ℝ) = 1 - (G (e w)).2 := rfl
  have hgb : Bijective g := by
    refine ⟨fun w w' h => Subtype.ext (hinj w.2 w'.2 (Prod.ext (Prod.ext_iff.1 h).1 ?_)),
      fun ⟨ζ, t⟩ => ?_⟩
    · linarith [hg1 w, hg1 w', congrArg (fun x => (x.2 : ℝ)) h]
    · obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := hG.superset
        (show (ζ, 1 - (t : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 from
          ⟨mem_univ _, (unitInterval.symm t).2⟩)
      exact ⟨⟨w, hw⟩, Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (by rw [hg1, h]; simp))⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 1).diff hopen)
  let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc
  have hsphere : sphere (0 : ℂ) 1 ⊆ R := fun w hw => ⟨sphere_subset_closedBall hw, fun h => by
    obtain ⟨z, hz, rfl⟩ := h
    exact ((mem_ball_zero_iff.1 (hγ1 (ball_subset_closedBall hz))).ne
      (mem_sphere_zero_iff_norm.1 hw))⟩
  have hγR : γ '' sphere 0 1 ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨ball_subset_closedBall (hγ1 (sphere_subset_closedBall hz)), fun ⟨w, hw, h⟩ => ?_⟩
    rw [hγi (ball_subset_closedBall hw) (sphere_subset_closedBall hz) h] at hw
    exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz)
  refine ⟨φ.symm, fun x => ?_, fun x => ?_⟩ <;> obtain ⟨w, rfl⟩ := φ.surjective x <;>
    rw [φ.symm_apply_apply, Subtype.ext_iff, show ((φ w).2 : ℝ) = _ from hg1 w]
  · constructor
    · intro h
      obtain ⟨_, ⟨w', hw', rfl⟩, h'⟩ := hG1.superset
        (show G (e w) ∈ univ ×ˢ {1} from ⟨mem_univ _, by simpa using (sub_eq_zero.1 h).symm⟩)
      exact hinj (hsphere hw') w.2 h' ▸ hw'
    · intro h
      have : G (e w) ∈ univ ×ˢ {1} := hG1 ▸ mem_image_of_mem G (mem_image_of_mem e h)
      simp [show (G (e w)).2 = 1 from this.2]
  · constructor
    · intro h
      have h0 : G (e w) = ((G (e w)).1, 0) := Prod.ext rfl (by simpa using h)
      rw [← hG0] at h0
      have hs := mem_image_of_mem γ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe (G (e w)).1))
      rwa [← hinj w.2 (hγR hs) h0] at hs
    · rintro ⟨z, hz, h⟩
      have := hG0 ⟨z, hz⟩
      rw [show γ ((⟨z, hz⟩ : Circle) : ℂ) = w from h] at this
      simp [this]

/-- The region between the boundary circle of an embedded closed disc and that of a disc in its
interior is an embedded annulus. -/
theorem exists_isEmbedding_annulus {X : Type*} [TopologicalSpace X]
    {f d : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) (hd : IsEmbedding d)
    (hdf : range d ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    ∃ a : Circle × unitInterval → X, IsEmbedding a ∧
      a '' {x | x.2 = 0} = f '' {z | ‖(z : ℂ)‖ = 1} ∧
      a '' {x | x.2 = 1} = d '' {z | ‖(z : ℂ)‖ = 1} ∧
      range a = range f \ d '' {z | ‖(z : ℂ)‖ < 1} := by
  -- the inner disc in the parameter of the outer one
  choose δ hδ1 hδ using fun z => hdf (mem_range_self z)
  have hδc : Continuous δ := hf.isInducing.continuous_iff.2 (by
    rw [show f ∘ δ = d from funext hδ]
    exact hd.continuous)
  have hδi : Injective δ := fun z w h => hd.injective (by rw [← hδ, ← hδ, h])
  let γ : ℂ → ℂ := extend Subtype.val (fun z => (δ z : ℂ)) 0
  have hγ (z : closedBall (0 : ℂ) 1) : γ z = δ z := Subtype.val_injective.extend_apply _ _ z
  obtain ⟨g, hg0, hg1⟩ := exists_homeomorph_annulus (γ := γ)
    (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hδc).congr fun z => (hγ z).symm))
    (fun z hz w hw h => congrArg Subtype.val (hδi (Subtype.ext
      ((hγ ⟨z, hz⟩).symm.trans (h.trans (hγ ⟨w, hw⟩))))))
    fun z hz => mem_ball_zero_iff.2 ((congrArg norm (hγ ⟨z, hz⟩)).trans_lt (hδ1 _))
  have hd' {s : Set ℂ} (hs : s ⊆ closedBall 0 1) (w : closedBall (0 : ℂ) 1) :
      (w : ℂ) ∈ γ '' s ↔ f w ∈ d '' ((↑) ⁻¹' s) := by
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨⟨z, hs hz⟩, hz, ?_⟩
      rw [← hδ, show δ ⟨z, hs hz⟩ = w from Subtype.ext ((hγ ⟨z, hs hz⟩).symm.trans h)]
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, (hγ z).trans (congrArg Subtype.val (hf.injective ((hδ z).trans h)))⟩
  have hball : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} = (↑) ⁻¹' ball (0 : ℂ) 1 := by
    ext z
    simp
  have hsphere : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = (↑) ⁻¹' sphere (0 : ℂ) 1 := by
    ext z
    simp
  rw [hball, hsphere]
  have hj (w : closedBall (0 : ℂ) 1) : (∃ x, inclusion sdiff_subset (g x) = w) ↔
      f w ∉ d '' ((↑) ⁻¹' ball (0 : ℂ) 1) := by
    rw [← hd' ball_subset_closedBall]
    constructor
    · rintro ⟨x, rfl⟩
      exact (g x).2.2
    · exact fun h => ⟨g.symm ⟨w, w.2, h⟩, by simp⟩
  refine ⟨f ∘ inclusion sdiff_subset ∘ g,
    hf.comp ((IsEmbedding.inclusion sdiff_subset).comp g.isEmbedding), ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hg0 x).1 hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, rfl⟩ := (hj w).2 fun ⟨z, _, h⟩ => by
        rw [← hδ, hf.injective.eq_iff] at h
        exact (h ▸ hδ1 z : ‖(w : ℂ)‖ < 1).ne (mem_sphere_zero_iff_norm.1 hw)
      exact ⟨x, (hg0 x).2 hw, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hd' sphere_subset_closedBall _).1 ((hg1 x).1 hx)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx⟩ := (hj (δ z)).2 fun ⟨z', hz', h⟩ => by
        rw [hδ, hd.injective.eq_iff] at h
        exact (mem_ball_zero_iff.1 (h ▸ hz')).ne (mem_sphere_zero_iff_norm.1 hz)
      refine ⟨x, (hg1 x).2 ⟨z, hz, (hγ z).trans (congrArg Subtype.val hx.symm)⟩, ?_⟩
      exact (congrArg f hx).trans (hδ z)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_range_self _, (hj _).1 ⟨x, rfl⟩⟩
    · rintro ⟨⟨w, rfl⟩, h⟩
      obtain ⟨x, rfl⟩ := (hj w).2 h
      exact ⟨x, rfl⟩

/-- An embedding into the image of another one factors through it. -/
theorem exists_isEmbedding_comp_eq {A S X : Type*} [TopologicalSpace A] [TopologicalSpace S]
    [TopologicalSpace X] {j : S → X} (hj : IsEmbedding j) {g : A → X} (hg : IsEmbedding g)
    (hr : range g ⊆ range j) : ∃ g' : A → S, IsEmbedding g' ∧ ∀ a, j (g' a) = g a := by
  choose g' hg' using fun a => hr (mem_range_self a)
  exact ⟨g', (hj.of_comp_iff (f := g')).1 ((funext hg' : j ∘ g' = g) ▸ hg), hg'⟩

/-- An injective map from an open set of the plane to a surface has open image. -/
theorem isOpen_range_of_injective {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {W : Set ℂ} (hW : IsOpen W) {F : W → X}
    (hF : Continuous F) (hi : Injective F) : IsOpen (range F) := by
  rw [← image_univ]
  refine Brouwer.isOpen_image_of_injOn_of_charts (E := ℂ) (F := EuclideanSpace ℝ (Fin 2))
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]) (fun x => ?_)
    (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) isOpen_univ hF.continuousOn hi.injOn
  have : Nonempty W := ⟨x⟩
  exact ⟨hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, by simp⟩

/-- A connected set of a surface which misses the boundary circle of an embedded closed disc lies
in the open disc or misses the closed one. -/
theorem subset_or_disjoint_of_isPreconnected {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {f : closedBall (0 : ℂ) 1 → X}
    (hf : IsEmbedding f) {K : Set X} (hK : IsPreconnected K)
    (hd : Disjoint K (f '' {z | ‖(z : ℂ)‖ = 1})) :
    K ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∨ Disjoint K (range f) := by
  have hopen : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
    convert isOpen_range_of_injective isOpen_ball
      (hf.continuous.comp (continuous_inclusion ball_subset_closedBall))
      (hf.injective.comp (inclusion_injective _)) using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  rw [← subset_compl_iff_disjoint_right]
  refine hK.subset_or_subset hopen hclosed.isOpen_compl ?_ fun x hx => ?_
  · exact disjoint_compl_right_iff_subset.2 (image_subset_range _ _)
  · by_cases h : x ∈ range f
    · obtain ⟨z, rfl⟩ := h
      exact .inl ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h =>
        disjoint_left.1 hd hx ⟨z, h, rfl⟩, rfl⟩
    · exact .inr h

variable {S X : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {n : ℕ} (κ : QuantumRep.Capping S X n) {P : Set S}

/-- The interior of a bordered surface without finitely many points is open in the capped surface,
with finite complement: the points and the centres of the discs. On a given compact set it is
placed as by the capping. -/
theorem exists_isOpenEmbedding_of_capping (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    {C : Set S} (hC : IsCompact C) (hCi : C ⊆ (𝓡∂ 2).interior S) :
    ∃ ι : ↥((𝓡∂ 2).interior S \ P) → X, IsOpenEmbedding ι ∧
      (range ι)ᶜ = κ.centres ∪ κ.map '' P ∧
        ∀ x : ↥((𝓡∂ 2).interior S \ P), (x : S) ∈ C → ι x = κ.map x := by
  have hsub : (𝓡∂ 2).interior S \ P ⊆ (𝓡∂ 2).interior S \ ∅ :=
    sdiff_subset_sdiff_right (empty_subset P)
  obtain ⟨h, hh⟩ := κ.exists_homeomorph_interior (K := (↑) ⁻¹' (C ∪ P))
    ((IsInducing.subtypeVal.isCompact_preimage_iff (by
      rw [Subtype.range_coe, sdiff_empty]
      exact union_subset hCi hPi)).2 (hC.union hP.isCompact))
  refine ⟨fun x => h (inclusion hsub x), ?_, ?_, fun x hx => hh _ (.inl hx)⟩
  · refine (finite_range _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      (h.isOpenEmbedding.comp (.inclusion hsub ?_))
    convert hP.isClosed.isOpen_compl.preimage continuous_subtype_val using 1
    ext x
    exact and_iff_right x.2.1
  · ext y
    constructor
    · refine fun hy => or_iff_not_imp_left.2 fun hyc => by_contra fun hyP => hy ?_
      have hx : h (h.symm ⟨y, hyc⟩) = ⟨y, hyc⟩ := h.apply_symm_apply _
      refine ⟨⟨h.symm ⟨y, hyc⟩, (h.symm ⟨y, hyc⟩).2.1, fun hxP => hyP ⟨_, hxP, ?_⟩⟩,
        congrArg Subtype.val hx⟩
      rw [← hh _ (.inr hxP), hx]
    · rintro (hy | ⟨p, hp, rfl⟩) ⟨x, hx⟩
      · exact (h (inclusion hsub x)).2 ((show (h (inclusion hsub x) : X) = y from hx) ▸ hy)
      · have := hh ⟨p, hPi hp, notMem_empty p⟩ (.inr hp)
        rw [← hx, ← Subtype.ext_iff, h.injective.eq_iff] at this
        exact x.2.2 (congrArg Subtype.val this ▸ hp)

omit [T2Space S] [CompactSpace S] [T2Space X] in
/-- The boundary of a bordered surface lies on the frontier of its image in the capped surface. -/
theorem isInteriorPoint_of_map_mem_interior {x : S} (hx : κ.map x ∈ interior (range κ.map)) :
    x ∈ (𝓡∂ 2).interior S := by
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 (κ.image_boundary ▸ mem_image_of_mem κ.map hb)
  have hmem : κ.disc i ⁻¹' interior (range κ.map) ∈ 𝓝 z :=
    (isOpen_interior.preimage (κ.contMDiff_disc i).continuous).mem_nhds (by rwa [mem_preimage, hzx])
  obtain ⟨w, hw, hwb⟩ := mem_closure_iff_nhds.1
    (closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero ▸ sphere_subset_closedBall hz) _ hmem
  exact (κ.range_map.subset (interior_subset hw)) (mem_iUnion.2 ⟨i, w, hwb, rfl⟩)

/-- The punctured closed disc is a half-open annulus. -/
theorem exists_homeomorph_punctured :
    ∃ φ : ↥(closedBall (0 : ℂ) 1 \ {0}) ≃ₜ ↥{x : Circle × unitInterval | x.2 ≠ 1},
      ∀ z, (φ z).1.2 = 0 ↔ ‖(z : ℂ)‖ = 1 := by
  have hn (x : Circle × unitInterval) :
      ‖((unitInterval.symm x.2 : ℝ) : ℂ) * x.1‖ = 1 - x.2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (unitInterval.symm x.2).2.1]
    rfl
  have hpos {x : Circle × unitInterval} (hx : x.2 ≠ 1) : 0 < 1 - (x.2 : ℝ) :=
    sub_pos.2 (lt_of_le_of_ne x.2.2.2 fun h => hx (Subtype.ext h))
  refine ⟨{
    toFun := fun z => ⟨(Jordan.dir z, unitInterval.symm
      ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2.1⟩), fun h => z.2.2 ?_⟩
    invFun := fun x => ⟨((unitInterval.symm x.1.2 : ℝ) : ℂ) * x.1.1,
      mem_closedBall_zero_iff.2 (by rw [hn]; linarith [x.1.2.2.1]), fun h => ?_⟩
    left_inv := fun z => Subtype.ext ?_
    right_inv := fun x => Subtype.ext ?_
    continuous_toFun := ?_
    continuous_invFun := by fun_prop }, fun z => ?_⟩
  · simpa using congrArg Subtype.val h
  · have := hn x.1
    rw [h, norm_zero] at this
    exact (hpos x.2).ne this
  · simp [Jordan.norm_mul_dir z.2.2]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · exact Jordan.dir_ofReal_mul (hpos x.2) _
    · exact (congrArg (1 - ·) (hn x.1)).trans (sub_sub_cancel 1 _)
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact Jordan.continuousOn_dir.comp_continuous continuous_subtype_val fun z => z.2.2
  · rw [Subtype.ext_iff]
    exact sub_eq_zero.trans eq_comm

omit [CompactSpace S] [T2Space X] in
include κ in
/-- An annulus without marked points that runs from a curve in the interior to the boundary makes
the curve peripheral. -/
theorem isPeripheralLoop_of_annulus {C : Set S} (hC : C ⊆ (𝓡∂ 2).interior S)
    {f : Circle × unitInterval → S} (hf : IsEmbedding f) (h0 : f '' {x | x.2 = 0} = C)
    (h1 : f '' {x | x.2 = 1} ⊆ (𝓡∂ 2).boundary S) (hP : Disjoint (range f) P) :
    Surface.IsPeripheralLoop ((↑) ⁻¹' C : Set ↥((𝓡∂ 2).interior S \ P)) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_punctured
  have hint (x : Circle × unitInterval) (hx : x.2 ≠ 1) : f x ∈ (𝓡∂ 2).interior S := by
    by_cases h : x.2 = 0
    · exact hC (h0 ▸ mem_image_of_mem f h)
    · have hsub : ball (0 : ℂ) 1 \ {0} ⊆ closedBall 0 1 \ {0} :=
        sdiff_subset_sdiff_left ball_subset_closedBall
      have hF := isOpen_range_of_injective (isOpen_ball.sdiff isClosed_singleton)
        (F := fun z : ↥(ball (0 : ℂ) 1 \ {0}) => κ.map (f (φ (inclusion hsub z))))
        (κ.contMDiff_map.continuous.comp (hf.continuous.comp (continuous_subtype_val.comp
          (φ.continuous.comp (continuous_inclusion hsub)))))
        (κ.injective_map.comp (hf.injective.comp (Subtype.val_injective.comp
          (φ.injective.comp (inclusion_injective hsub)))))
      have hx' := φ.apply_symm_apply ⟨x, hx⟩
      refine isInteriorPoint_of_map_mem_interior κ (interior_maximal
        (range_subset_iff.2 fun z => mem_range_self _) hF
        ⟨⟨φ.symm ⟨x, hx⟩, mem_ball_zero_iff.2 ?_, (φ.symm ⟨x, hx⟩).2.2⟩, ?_⟩)
      · refine (mem_closedBall_zero_iff.1 (φ.symm ⟨x, hx⟩).2.1).lt_of_ne fun h' => h ?_
        rw [← hφ, hx'] at h'
        exact h'
      · exact congrArg (fun x => κ.map (f x.1)) hx'
  have hset : {x : Circle × unitInterval | x.2 ≠ 1} = f ⁻¹' ((𝓡∂ 2).interior S \ P) := by
    ext x
    refine ⟨fun hx => ⟨hint x hx, disjoint_left.1 hP (mem_range_self x)⟩, fun hx h => ?_⟩
    have := hx.1
    rw [← ModelWithCorners.compl_boundary] at this
    exact this (h1 (mem_image_of_mem f h))
  refine ⟨((𝓡∂ 2).interior S \ P).restrictPreimage f ∘ Homeomorph.setCongr hset ∘ φ,
    ((hf.continuous.isClosedEmbedding hf.injective).restrictPreimage _).comp
      ((Homeomorph.setCongr hset).isClosedEmbedding.comp φ.isClosedEmbedding), ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact h0 ▸ mem_image_of_mem f ((hφ z).2 hz)
  · intro hy
    obtain ⟨x, hx, hxy⟩ := h0.superset hy
    have hx' := φ.apply_symm_apply ⟨x, fun h => zero_ne_one (hx.symm.trans h)⟩
    exact ⟨φ.symm ⟨x, _⟩, (hφ _).1 (by rw [hx']; exact hx),
      Subtype.ext ((congrArg (f ∘ Subtype.val) hx').trans hxy)⟩

include κ in
/-- On a compact surface with finitely many marked points in its interior a smooth curve is an
essential system by itself exactly when it is essential relative to the marked points: every disc
that it bounds contains at least two of them, and every annulus between it and the boundary at least
one. -/
theorem isEssentialCurveSystem_range_iff_of_capping [CompactSpace X] (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) (c : Canon.SimpleClosedCurve (𝓡∂ 2) S) :
    IsEssentialCurveSystem (𝓡∂ 2) P c.range ↔ c.IsEssentialRel P := by
  have hsc : IsSimpleClosedCurve c.range := isSimpleClosedCurve_range_of_periodic
    c.contMDiff_toFun.continuous c.periodic c.injective_mod
  have hκ := κ.isClosedEmbedding_map.isEmbedding
  have hcentre (x : S) : κ.map x ∉ κ.centres := fun ⟨i, hi⟩ => by
    have := κ.one_le_norm_of_eq hi.symm
    norm_num at this
  have him {ι : ↥((𝓡∂ 2).interior S \ P) → X} (hcP : c.range ⊆ (𝓡∂ 2).interior S \ P)
      (hι : ∀ x : ↥((𝓡∂ 2).interior S \ P), (x : S) ∈ c.range → ι x = κ.map x) :
      ι '' ((↑) ⁻¹' c.range) = κ.map '' c.range := by
    refine (image_congr (s := Subtype.val ⁻¹' c.range) fun x hx => hι x hx).trans ?_
    rw [← image_image κ.map, Subtype.image_preimage_coe, inter_eq_right.2 hcP]
  constructor
  · intro h
    have hcP := h.subset
    obtain ⟨hnc, hnp⟩ := h.essential_of_isSimpleClosedCurve hsc
    obtain ⟨ι, hι, hιr, hιc⟩ := exists_isOpenEmbedding_of_capping κ hP hPi hsc.isCompact
      (hcP.trans sdiff_subset)
    refine ⟨disjoint_left.2 fun x hx h => ?_, fun f hf hfc hs => ?_, fun f hf h0 h1 hd =>
      hnp (isPeripheralLoop_of_annulus κ (hcP.trans sdiff_subset) hf h0 h1 hd)⟩
    · obtain h | h := h
      · exact (hcP hx).2 h
      · have := (hcP hx).1
        rw [← ModelWithCorners.compl_boundary] at this
        exact this h
    -- a disc with at most one marked point, in the capped surface
    · have hfC : (κ.map ∘ f) '' {z | ‖(z : ℂ)‖ = 1} = ι '' ((↑) ⁻¹' c.range) := by
        rw [image_comp, hfc, him hcP hιc]
      have hr : range (κ.map ∘ f) ∩ (range ι)ᶜ = κ.map '' (range f ∩ P) := by
        rw [hιr, image_inter κ.injective_map, range_comp, inter_union_distrib_left]
        refine union_eq_right.2 ?_
        rintro _ ⟨⟨x, -, rfl⟩, hx⟩
        exact (hcentre x hx).elim
      obtain h0 | ⟨v, hv⟩ := hs.eq_empty_or_singleton
      · refine hnc (boundsDisk_of_isEmbedding hι.isEmbedding (hκ.comp hf) ?_
          hfC).isContractibleCurve
        rw [h0, image_empty] at hr
        exact fun x hx => by_contra fun h => hr.subset ⟨hx, h⟩
      · refine hnp (IsPeripheralLoopAround.isPeripheralLoop (v := κ.map v) hι.isEmbedding
          (isPeripheralLoopAround_iff.2 ⟨?_, _, hκ.comp hf, hfC, by rw [hr, hv, image_singleton]⟩))
        rw [him hcP hιc, κ.injective_map.mem_set_image]
        exact fun h => (hcP h).2 (hv.superset rfl).2
  · rintro ⟨hd, hdisc, hann⟩
    have hcP : c.range ⊆ (𝓡∂ 2).interior S \ P := fun x hx => by
      rw [← ModelWithCorners.compl_boundary]
      exact ⟨fun h => disjoint_left.1 hd hx (.inr h), fun h => disjoint_left.1 hd hx (.inl h)⟩
    obtain ⟨ι, hι, hιr, hιc⟩ := exists_isOpenEmbedding_of_capping κ hP hPi hsc.isCompact
      (hcP.trans sdiff_subset)
    refine isEssentialCurveSystem_of_essential hcP ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [← EssentialCurve.isSimpleClosedCurve_image_val_iff, Subtype.image_preimage_coe,
        inter_eq_right.2 hcP]
      exact hsc
    · obtain ⟨f, hf, hfc⟩ := h.boundsDisk_of_hasPlaneCharts
        (Checks.EssentialCurve.hasPlaneCharts_of_isOpenEmbedding hι)
      refine hdisc (fun z => f z) (IsEmbedding.subtypeVal.comp hf) ?_ ?_
      · rw [← image_image, hfc, Subtype.image_preimage_coe, inter_eq_right.2 hcP]
      · rintro _ ⟨⟨z, rfl⟩, hz⟩
        exact ((f z).2.2 hz).elim
    · obtain ⟨v, hv, hloop⟩ := h.exists_isPeripheralLoopAround hι (by
        rw [hιr]
        exact (finite_range _).union (hP.image _))
      rw [him hcP hιc] at hloop
      obtain ⟨-, f, hf, hfc, hfv⟩ := isPeripheralLoopAround_iff.1 hloop
      -- the discs of the capping lie inside or outside of this disc
      have hD (i : Fin n) : κ.disc i '' closedBall 0 1 ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∨
          Disjoint (κ.disc i '' closedBall 0 1) (range f) := by
        refine subset_or_disjoint_of_isPreconnected hf ((convex_closedBall 0 1).isPreconnected.image
          _ (κ.contMDiff_disc i).continuous.continuousOn) ?_
        have := image_mono (f := κ.map) (hcP.trans sdiff_subset)
        rw [κ.image_interior] at this
        exact disjoint_left.2 fun y hy hyc => this (hfc ▸ hyc) (mem_iUnion.2 ⟨i, hy⟩)
      have h0 (i : Fin n) : κ.disc i 0 ∈ κ.disc i '' closedBall 0 1 :=
        mem_image_of_mem _ (mem_closedBall_self zero_le_one)
      have hout {i : Fin n} (hi : κ.disc i 0 ∉ range f) {y : X} (hy : y ∈ range f) :
          y ∉ κ.disc i '' ball 0 1 := fun hyi =>
        disjoint_left.1 ((hD i).resolve_left fun h => hi (image_subset_range _ _ (h (h0 i))))
          (image_mono ball_subset_closedBall hyi) hy
      have hfv' {y : X} (hy : y ∈ range f) (h : y ∈ κ.centres ∪ κ.map '' P) : y = v :=
        hfv.subset ⟨hy, hιr ▸ h⟩
      by_cases hi : ∃ i, κ.disc i 0 ∈ range f
      · obtain ⟨i, hi⟩ := hi
        have hv : κ.disc i 0 = v := hfv' hi (.inl ⟨i, rfl⟩)
        -- the disc of the capping, in complex coordinates
        let r : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
        let d : closedBall (0 : ℂ) 1 → X := fun z => κ.disc i (r z)
        have hdball : κ.disc i '' ball 0 1 ⊆ d '' {z | ‖(z : ℂ)‖ < 1} := by
          rintro _ ⟨w, hw, rfl⟩
          have : ‖r.symm w‖ < 1 := by simpa using hw
          exact ⟨⟨r.symm w, mem_closedBall_zero_iff.2 this.le⟩, this, by simp [d]⟩
        obtain ⟨a, ha, ha0, ha1, har⟩ := exists_isEmbedding_annulus hf (d := d)
          ((κ.isOpenEmbedding_disc i).isEmbedding.comp
            (r.toHomeomorph.isEmbedding.comp .subtypeVal)) (by
          rintro _ ⟨z, rfl⟩
          exact (hD i).resolve_right (fun h => disjoint_left.1 h (h0 i) hi)
            ⟨r z, by simpa using mem_closedBall_zero_iff.1 z.2, rfl⟩)
        have haf {y : X} (hy : y ∈ range a) : y ∈ range f ∧ y ∉ κ.disc i '' ball 0 1 :=
          ⟨(har.subset hy).1, fun h => (har.subset hy).2 (hdball h)⟩
        obtain ⟨a', ha', haa'⟩ := exists_isEmbedding_comp_eq hκ ha (by
          rw [κ.range_map, subset_compl_comm]
          refine iUnion_subset fun j y hy hya => ?_
          by_cases hj : κ.disc j 0 ∈ range f
          · obtain rfl := (κ.eq_of_disc_eq ((hfv' hj (.inl ⟨j, rfl⟩)).trans hv.symm)).1
            exact (haf hya).2 hy
          · exact hout hj (haf hya).1 hy)
        refine hann a' ha' (κ.injective_map.image_injective ?_) ?_ (disjoint_left.2 ?_)
        · rw [image_image, ← hfc, ← ha0]
          exact image_congr fun x _ => haa' x
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨z, hz, hzx⟩ := ha1.subset (mem_image_of_mem a hx)
          rw [← κ.injective_map.mem_set_image, κ.image_boundary, haa', ← hzx]
          exact mem_iUnion.2 ⟨i, r z, by simpa using hz, rfl⟩
        · rintro _ ⟨x, rfl⟩ hx
          have := haf (mem_range_self x)
          rw [← haa'] at this
          refine this.2 ?_
          rw [hfv' this.1 (.inr (mem_image_of_mem _ hx)), ← hv]
          exact mem_image_of_mem _ (mem_ball_self one_pos)
      · rw [not_exists] at hi
        obtain ⟨f', hf', hff'⟩ := exists_isEmbedding_comp_eq hκ hf (by
          rw [κ.range_map, subset_compl_comm]
          exact iUnion_subset fun i y hy hyf => hout (hi i) hyf hy)
        refine hdisc f' hf' (κ.injective_map.image_injective ?_) ?_
        · rw [image_image, ← hfc]
          exact image_congr fun z _ => hff' z
        · have key (z : closedBall (0 : ℂ) 1) (hz : f' z ∈ P) : κ.map (f' z) = v :=
            hfv' ⟨z, (hff' z).symm⟩ (.inr (mem_image_of_mem _ hz))
          rintro _ ⟨⟨z, rfl⟩, hz⟩ _ ⟨⟨w, rfl⟩, hw⟩
          exact κ.injective_map ((key z hz).trans (key w hw).symm)

end Published.Links.PseudoAnosov

end
