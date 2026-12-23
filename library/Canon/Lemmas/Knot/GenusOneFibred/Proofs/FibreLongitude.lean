/-
The longitude of a fibred knot as the boundary word of the fibre.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Surface.DiscComplementGroup
import Canon.Lemmas.Surface.OneBoundaryType

/-!
# The longitude of a fibred knot

A Seifert surface can be pushed off the knot inside itself, by an arbitrarily small motion.  If it
is a fibre surface of a knot of the 3-sphere, its group is the commutator subgroup of the group
of the knot, and the pushed knot, read in a zero-framed tube, is the longitude.  So in free
generators of the commutator subgroup the longitude is the product of commutators.

## Main results

* `Knot.GenusOneFibred.exists_push`: the motion of a Seifert surface off its boundary.
* `Knot.GenusOneFibred.exists_isPeripheralPair_surfaceRelator`: the longitude in the free
  generators.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Topology FundamentalGroup

namespace Knot.GenusOneFibred

/-- A Seifert surface moves off its boundary inside itself: there is a motion of the surface that
starts at the identity and has carried every point off the knot at every positive time, and keeps
the points off the knot there at every time. -/
theorem exists_push {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Link (𝓡 3) M 1} {F : Set M} (hF : IsSeifertSurface K F) :
    ∃ P : C(I × ↥F, ↥F), (∀ x, P (0, x) = x) ∧
      ∀ (s : I) (x : ↥F), (0 < (s : ℝ) ∨ (x : M) ∉ K.carrier) → (P (s, x) : M) ∉ K.carrier := by
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := id hg
  have hP0 : (P : Set (Surface.standard g)) = ∅ := by
    rw [Finset.card_eq_zero.1 hP]
    simp
  let D₀ : EuclideanSpace ℝ (Fin 2) → Surface.standard g := D 0
  -- the disc of three quarters of the radius, so that the boundary circle lies where the push moves
  let D₂ : EuclideanSpace ℝ (Fin 2) → Surface.standard g := fun v => D₀ ((3 / 4 : ℝ) • v)
  have hD₂ : IsOpenEmbedding D₂ :=
    (hD 0).comp (Homeomorph.smulOfNeZero (3 / 4 : ℝ) (by norm_num)).isOpenEmbedding
  have hA : ∀ y : Surface.standard g,
      y ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ ↔ y ∉ D₀ '' ball 0 1 := by
    intro y
    simp only [hP0, union_empty, mem_compl_iff, mem_iUnion, Fin.exists_fin_one, D₀]
  -- the points of the knot are the points of the boundary circle
  have hK : ∀ x : ↥F, (x : M) ∈ K.carrier ↔ (e x : Surface.standard g) ∈ D₀ '' sphere 0 1 := by
    intro x
    have hpl : ∀ y : Surface.standard g, Surface.IsPlanarAt y := fun y =>
      Surface.StandardModel.exists_chart g y
    have h := Surface.not_isPlanarAt_compl_discs_iff D (P : Set (Surface.standard g))
      hpl (fun j => (hD j).continuous) P.finite_toSet (e x)
    rw [← not_not (a := (x : M) ∈ K.carrier), ← hF.isPlanarAt_iff x,
      ← Surface.isPlanarAt_homeomorph_iff e]
    refine h.trans ?_
    simp [D₀, Fin.exists_fin_one]
  have hsmall : ∀ y : Surface.standard g, y ∉ D₀ '' ball 0 1 → y ∉ D₂ '' closedBall 0 1 := by
    rintro y hy ⟨v, hv, rfl⟩
    refine hy ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul]
    have := mem_closedBall_zero_iff.1 hv
    norm_num
    linarith
  -- the push keeps the piece and leaves the circle at once
  have hnorm : ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)), 0 ≤ s → s ≤ 1 → 4 / 3 ≤ ‖v‖ →
      4 / 3 ≤ ‖Surface.radialPush s v‖ ∧
        ((0 < s ∨ 4 / 3 < ‖v‖) → 4 / 3 < ‖Surface.radialPush s v‖) := by
    intro s v hs0 hs1 hv
    have hv0 : v ≠ 0 := fun h => by norm_num [h] at hv
    have hle := Surface.norm_le_norm_radialPush hs0 hv0
    refine ⟨hv.trans hle, fun h => ?_⟩
    rcases h with h | h
    · rcases le_or_gt 2 ‖v‖ with h2 | h2
      · linarith
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
        rw [Surface.radialPush, norm_smul, max_eq_left h2.le, Real.norm_eq_abs,
          abs_of_nonneg (by positivity [sub_nonneg.2 hs1]), add_mul, mul_assoc,
          div_mul_cancel₀ _ hvpos.ne']
        nlinarith
    · exact h.trans_le hle
  have hkeep : ∀ (s : I) (y : Surface.standard g), y ∉ D₀ '' ball 0 1 →
      Surface.discPush D₂ s y ∉ D₀ '' ball 0 1 ∧
        ((0 < (s : ℝ) ∨ y ∉ D₀ '' sphere 0 1) →
          Surface.discPush D₂ s y ∉ D₀ '' sphere 0 1) := by
    intro s y hy
    by_cases hr : y ∈ range D₂
    · obtain ⟨v, rfl⟩ := hr
      have hv : 4 / 3 ≤ ‖v‖ := by
        by_contra hlt
        refine hy ⟨(3 / 4 : ℝ) • v, ?_, rfl⟩
        rw [mem_ball_zero_iff, norm_smul]
        norm_num
        linarith [not_le.1 hlt]
      obtain ⟨h1, h2⟩ := hnorm s v s.2.1 s.2.2 hv
      rw [Surface.discPush_apply hD₂.injective]
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨w, hw, hwv⟩
        rw [(hD 0).injective hwv, mem_ball_zero_iff, norm_smul] at hw
        norm_num at hw
        linarith
      · rintro ⟨w, hw, hwv⟩
        rw [(hD 0).injective hwv, mem_sphere_zero_iff_norm, norm_smul] at hw
        norm_num at hw
        have h3 : 4 / 3 < ‖Surface.radialPush s v‖ := by
          refine h2 (h.imp_right fun h' => lt_of_le_of_ne hv fun heq => h' ⟨_, ?_, rfl⟩)
          rw [mem_sphere_zero_iff_norm, norm_smul, ← heq]
          norm_num
        linarith
    · rw [Surface.discPush_of_notMem hr]
      refine ⟨hy, fun _ ⟨w, hw, hwy⟩ => hr ⟨(4 / 3 : ℝ) • w, ?_⟩⟩
      show D₀ _ = y
      rw [← hwy, smul_smul]
      norm_num [D₀]
  have hc : Continuous fun q : I × ↥F => Surface.discPush D₂ q.1 (e q.2 : Surface.standard g) :=
    (Surface.continuousOn_discPush hD₂).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (e.continuous.comp continuous_snd)))
      fun q => hsmall _ ((hA _).1 (e q.2).2)
  refine ⟨⟨fun q => e.symm ⟨Surface.discPush D₂ q.1 (e q.2 : Surface.standard g),
    (hA _).2 (hkeep q.1 _ ((hA _).1 (e q.2).2)).1⟩,
    e.symm.continuous.comp (hc.subtype_mk _)⟩, fun x => ?_, fun s x h hmem => ?_⟩
  · show e.symm _ = x
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (Surface.discPush_zero hD₂.injective _)
  · rw [hK] at hmem
    simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at hmem
    exact (hkeep s _ ((hA _).1 (e x).2)).2 (h.imp_right fun h' => fun h'' => h' ((hK x).2 h'')) hmem

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ}

/-- **The longitude of a fibred knot is the boundary word.**  For a fibre surface of genus `g` of
a knot of the 3-sphere there are free generators of the commutator subgroup of the group of the
knot in which the longitude of some peripheral pair is the product of commutators. -/
theorem exists_isPeripheralPair_surfaceRelator (hF : IsFibreSurface K F)
    (hg : Surface.IsOfType F g 1 0) :
    ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x)
      (ι : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup K.complement x),
      IsPeripheralPair K μ ℓ ∧ Function.Injective ι ∧
        ι.range = commutator (FundamentalGroup K.complement x) ∧
        ι (Surface.surfaceRelator g) = ℓ := by
  have hS := hF.isSeifertSurface
  obtain ⟨T, hz, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
  obtain ⟨P, hP0, hP⟩ := exists_push hS
  -- the knot as a circle of the surface
  have hcar : ∀ z : Circle, K.toCircle 0 z ∈ K.carrier := fun z =>
    mem_iUnion.2 ⟨0, K.range_toCircle 0 ▸ mem_range_self z⟩
  let γ : C(Circle, ↥F) := ⟨fun z => ⟨K.toCircle 0 z, hS.carrier_subset (hcar z)⟩,
    (K.contMDiff_toCircle 0).continuous.subtype_mk _⟩
  -- a time at which the pushed knot still lies in the tube
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : I, 0 < (δ : ℝ) ∧
      ∀ (r : I) (z : Circle), (r : ℝ) ≤ δ → (P (r, γ z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T 0) := by
    let W : Set (I × Circle) :=
      (fun q => (P (q.1, γ q.2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⁻¹' range (T 0)
    have hW : IsOpen W := (T.isOpenMap 0).isOpen_range.preimage (by fun_prop)
    have hsub : ({0} : Set I) ×ˢ (univ : Set Circle) ⊆ W := by
      rintro ⟨r, z⟩ ⟨rfl, -⟩
      show (P (0, γ z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T 0)
      rw [hP0]
      obtain ⟨t, ht⟩ := (K.range_toCircle 0).subset (mem_range_self z)
      exact ⟨(t, 0), (T.core 0 t).trans ht⟩
    obtain ⟨U, V, hU, -, h0U, hV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hW hsub
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
    refine ⟨⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩, by positivity, fun r z hr => ?_⟩
    refine hUV (show ((r, z) : I × Circle) ∈ U ×ˢ V from ⟨hεU ?_, hV (mem_univ z)⟩)
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg r.2.1]
    linarith [min_le_left (ε / 2) 1, show (r : ℝ) ≤ min (ε / 2) 1 from hr]
  -- the push at that time is a homotopy equivalence of the surface with its part off the knot
  let Q : C(↥F, ↥(F \ K.carrier)) := ⟨fun x => ⟨P (δ, x), (P (δ, x)).2, hP δ x (Or.inl hδ0)⟩,
    (continuous_subtype_val.comp (P.continuous.comp (Continuous.prodMk_right δ))).subtype_mk _⟩
  let j : C(↥(F \ K.carrier), ↥F) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let sc : C(I, I) := ⟨fun q => ⟨(q : ℝ) * δ, mul_nonneg q.2.1 δ.2.1,
    mul_le_one₀ q.2.2 δ.2.1 δ.2.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hsc0 : sc 0 = 0 := Subtype.ext (by simp [sc])
  have hsc1 : sc 1 = δ := Subtype.ext (by simp [sc])
  let P' : C(I × ↥F, ↥F) := P.comp (sc.prodMap (ContinuousMap.id ↥F))
  have hP'0 : ∀ x, P' (0, x) = x := fun x => by
    show P (sc 0, x) = x
    rw [hsc0, hP0]
  have hP'1 : ∀ x, P' (1, x) = P (δ, x) := fun x => congrArg (fun t => P (t, x)) hsc1
  have hleft : (ContinuousMap.id ↥F).Homotopic (j.comp Q) :=
    ⟨{ toContinuousMap := P'
       map_zero_left := hP'0
       map_one_left := hP'1 }⟩
  have hright : (ContinuousMap.id ↥(F \ K.carrier)).Homotopic (Q.comp j) :=
    ⟨{ toFun := fun q => ⟨P' (q.1, j q.2), (P' (q.1, j q.2)).2, hP _ _ (Or.inr q.2.2.2)⟩
       continuous_toFun := (continuous_subtype_val.comp (P'.continuous.comp
         (continuous_fst.prodMk (j.continuous.comp continuous_snd)))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (congrArg Subtype.val (hP'0 (j x)) :)
       map_one_left := fun x => Subtype.ext (congrArg Subtype.val (hP'1 (j x)) :) }⟩
  let he : ContinuousMap.HomotopyEquiv ↥F ↥(F \ K.carrier) := ⟨Q, j, hleft.symm, hright.symm⟩
  -- the free generators
  obtain ⟨e, hey⟩ := hg.exists_mulEquiv_circleClass γ
    (fun z w h => K.injective_toCircle 0 (congrArg Subtype.val h))
    fun z h => (hS.isPlanarAt_iff (γ z)).1 h (hcar z)
  let i : C(↥(F \ K.carrier), K.complement) :=
    ⟨Set.inclusion (sdiff_subset_compl F K.carrier), continuous_inclusion _⟩
  have hbij := FundamentalGroup.map_bijective_of_homotopyEquiv he (γ 1)
  have hiinj : Function.Injective (FundamentalGroup.map i (Q (γ 1))) :=
    hF.injective_fundamentalGroup_map_inclusion _
  set y : K.complement := i (Q (γ 1)) with hy
  let cℓ : Path y y := ((circleLoop γ).map Q.continuous).map i.continuous
  let ι : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup K.complement y :=
    ((FundamentalGroup.map i (Q (γ 1))).comp (FundamentalGroup.map Q (γ 1))).comp
      e.symm.toMonoidHom
  have hι : ι (Surface.surfaceRelator g) = fromPath (Path.Homotopic.Quotient.mk cℓ) := by
    show FundamentalGroup.map i _ (FundamentalGroup.map Q (γ 1) (e.symm _)) = _
    rw [← hey, e.symm_apply_apply]
    rfl
  have hιrange : ι.range = commutator (FundamentalGroup K.complement y) := by
    have h1 : Function.Surjective ((FundamentalGroup.map Q (γ 1)).comp e.symm.toMonoidHom) :=
      hbij.2.comp e.symm.surjective
    have h2 : ι.range = (FundamentalGroup.map i (Q (γ 1))).range := by
      show ((FundamentalGroup.map i (Q (γ 1))).comp ((FundamentalGroup.map Q (γ 1)).comp
        e.symm.toMonoidHom)).range = _
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h1, ← MonoidHom.range_eq_map]
    exact h2.trans (hF.range_map_inclusion_eq_commutator (Q (γ 1)))
  -- the pushed knot is freely homotopic to the knot inside the tube
  have hyT : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (T 0) := hδ δ 1 le_rfl
  obtain ⟨p, -, hp⟩ := T.exists_path_forall_transport_eq_zpow 0 hyT
  obtain ⟨n, hn⟩ := hp cℓ
    ⟨fun q => ⟨P' (q.1, γ (Circle.exp (2 * Real.pi * q.2))),
        hδ _ _ (mul_le_of_le_one_left δ.2.1 q.1.2.2)⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (P'.continuous.comp
        (continuous_fst.prodMk (γ.continuous.comp (by fun_prop))))) _⟩
    ⟨fun s => 2 * Real.pi * s, by fun_prop⟩ (by simp)
    (fun r => Subtype.ext (by simp))
    (fun s => (congrArg Subtype.val (hP'0 _)).trans (K.toCircle_exp 0 _))
    (fun s => congrArg Subtype.val (hP'1 _))
  -- it is null-homologous, so no meridians are added
  have hab : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk cℓ)) = 1 := by
    rw [← hι]
    have h2 : ι (Surface.surfaceRelator g) ∈ commutator (FundamentalGroup K.complement y) :=
      hιrange ▸ ⟨_, rfl⟩
    rw [← Abelianization.ker_of] at h2
    exact MonoidHom.mem_ker.1 h2
  have hpar : fundamentalGroupMulEquivOfPath p (fromPath (Path.Homotopic.Quotient.mk cℓ)) =
      T.parallelClass 0 := by
    have h1 := congrArg Abelianization.of hn
    have h2 : Abelianization.of (T.parallelClass 0) = 1 :=
      (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
        (T.coe_torusLoop_zero_one 0)).1 hz
    rw [← abelianizationCongr_of, hab, map_one, map_mul, map_zpow, h2, one_mul] at h1
    obtain rfl : n = 0 := T.of_meridianClass_zpow_injective (by simpa using h1.symm)
    rw [hn, zpow_zero, mul_one]
  refine ⟨y, (fundamentalGroupMulEquivOfPath p).symm (T.meridianClass 0),
    fromPath (Path.Homotopic.Quotient.mk cℓ), ι, ⟨T, hz, hT, p.symm, ?_, ?_⟩,
    (hiinj.comp hbij.1).comp e.symm.injective, hιrange, hι⟩
  · obtain ⟨f, hf⟩ := (fundamentalGroupMulEquivOfPath p).surjective (T.meridianClass 0)
    rw [← hf, fundamentalGroupMulEquivOfPath_symm_apply, MulEquiv.symm_apply_apply]
  · rw [← hpar]
    exact fundamentalGroupMulEquivOfPath_symm_apply p _

end Knot.GenusOneFibred
