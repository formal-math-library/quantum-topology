/-
A compact surface whose interior is an open disc.
-/
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ConformalParametrisation
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.TopManifold.NhdsChart
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.Topology.BallGluing

/-!
# A compact surface whose interior is an open disc

Along a collar of its boundary a compact surface is pushed into its interior.  So a compact surface
whose interior is an open disc is a domain of the plane, and the conformal map of the interior onto
the unit disc extends to the boundary: the surface is a closed disc.

## Main results

* `FurtherProofs.ContactClass.exists_homeomorph_closedBall`: the closed disc.
-/

open Set Function Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} [TopologicalSpace X]

/-- Inside an embedded closed disc the space is a surface, whose boundary is the circle. -/
theorem exists_chart_of_closedDisc [T2Space X] {φ : closedBall (0 : ℂ) 1 → X} (hφ : Continuous φ)
    (hi : Injective φ) {b : closedBall (0 : ℂ) 1} (hb : range φ ∈ 𝓝 (φ b)) :
    (∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2), φ b ∈ Φ.source) ∧
      (φ b ∈ boundary 2 X ↔ ‖(b : ℂ)‖ = 1) := by
  let e := (hφ.isClosedEmbedding hi).isEmbedding.toHomeomorph
  obtain ⟨Φ, hΦ, -, he⟩ := exists_chart_of_nhds_homeomorph hb isOpen_univ
    (e.symm.trans (Homeomorph.Set.univ _).symm)
  have hΦb : Φ (φ b) = b := (he _ ⟨b, rfl⟩ hΦ).trans (e.symm_apply_apply b)
  obtain ⟨Ψ, hΨ⟩ := Manifold3.exists_complexClosedBall_chart b
  have h : φ b ∈ (Φ.trans Ψ).source := ⟨hΦ, show Φ (φ b) ∈ Ψ.source by rwa [hΦb]⟩
  refine ⟨⟨_, h⟩, ?_⟩
  rw [mem_boundary_iff_of_mem_source _ h, OpenPartialHomeomorph.coe_trans, comp_apply, hΦb,
    ← mem_boundary_iff_of_mem_source Ψ hΨ, boundary_complexClosedBall]
  rfl

/-- The closed disc is a square, and one side lies in the circle. -/
theorem exists_homeomorph_square :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ I × I, ∀ s, ‖(e.symm (s, 0) : ℂ)‖ = 1 := by
  have hi : interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Ioo 0 1 ×ˢ Ioo 0 1 := by
    rw [interior_prod_eq, interior_Icc]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℝ × ℝ) (by simp)
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
    (by rw [hi]; exact ⟨(1 / 2, 1 / 2), by norm_num⟩)
  let E := e.trans (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
  refine ⟨E, fun s => ?_⟩
  rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : ℂ) one_ne_zero, he]
  have h1 : (e (E.symm (s, 0)) : ℝ × ℝ) = ((s : ℝ), (0 : ℝ)) :=
    congrArg (fun q : I × I => ((q.1 : ℝ), (q.2 : ℝ))) (E.apply_symm_apply (s, 0))
  rw [h1, (isClosed_Icc.prod isClosed_Icc).frontier_eq, hi]
  exact ⟨⟨s.2, by norm_num⟩, fun h => lt_irrefl _ h.2.1⟩

/-- **A compact surface whose interior is a plane is a closed disc.** -/
theorem exists_homeomorph_closedBall [CompactSpace X] [T2Space X] {U : Set X} (hU : IsOpen U)
    (ψ : ball (0 : ℂ) 1 ≃ₜ U)
    (h' : ∀ p ∉ U, ∃ φ : I × I → X, Continuous φ ∧ Injective φ ∧ range φ ∈ 𝓝 p ∧
      ∃ s, φ (s, 0) = p) :
    ∃ e : closedBall (0 : ℂ) 1 ≃ₜ X, ∀ z, e z ∈ U ↔ ‖(z : ℂ)‖ < 1 := by
  have h : ∀ p ∉ U, ∃ φ : closedBall (0 : ℂ) 1 → X, Continuous φ ∧ Injective φ ∧ range φ ∈ 𝓝 p ∧
      ∃ a, φ a = p ∧ ‖(a : ℂ)‖ = 1 := fun p hp => by
    obtain ⟨φ, hφ, hi, hn, s, hs⟩ := h' p hp
    obtain ⟨e, he⟩ := exists_homeomorph_square
    exact ⟨φ ∘ e, hφ.comp e.continuous, hi.comp e.injective, by rwa [e.surjective.range_comp],
      e.symm (s, 0), (congrArg φ (e.apply_symm_apply _)).trans hs, he s⟩
  -- the surface and its boundary
  let L := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans (Homeomorph.unitBall (E := ℂ))
  let f : EuclideanSpace ℝ (Fin 2) → X := fun v => ψ (L v)
  have hf : IsOpenEmbedding f := hU.isOpenEmbedding_subtypeVal.comp
    (L.trans ψ).isOpenEmbedding
  have hfU : ∀ x ∈ U, ∃ v, f v = x := fun x hx =>
    ⟨L.symm (ψ.symm ⟨x, hx⟩), by simp only [f, Homeomorph.apply_symm_apply]⟩
  have hX : IsTopologicalManifold 2 X := isTopologicalManifold_of_compactSpace fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨v, rfl⟩ := hfU x hx
      exact isTopologicalManifold_euclideanSpace.exists_halfSpace_chart_apply hf v
    · obtain ⟨φ, hφ, hi, hn, a, rfl, -⟩ := h x hx
      exact (exists_chart_of_closedDisc hφ hi hn).1
  have hb : ∀ x, x ∈ boundary 2 X ↔ x ∉ U := fun x => by
    constructor
    · intro hx hxU
      obtain ⟨v, rfl⟩ := hfU x hxU
      rw [mem_boundary_iff_of_isOpenEmbedding hf, boundary_euclideanSpace] at hx
      exact hx
    · intro hx
      obtain ⟨φ, hφ, hi, hn, a, rfl, ha⟩ := h x hx
      exact (exists_chart_of_closedDisc hφ hi hn).2.2 ha
  have hint : ∀ {φ : closedBall (0 : ℂ) 1 → X}, Continuous φ → Injective φ →
      ∀ b : closedBall (0 : ℂ) 1, ‖(b : ℂ)‖ < 1 → φ b ∈ U := fun {φ} hφ hi b hbn => by
    have hk := (continuous_inclusion ball_subset_closedBall).comp L.continuous
    obtain ⟨Ψ, hΨ⟩ := (isOpen_image_and_exists_chart_of_injOn hX isOpen_univ
      (hφ.comp hk).continuousOn (hi.comp ((inclusion_injective _).comp L.injective)).injOn).2 (φ b)
      ⟨L.symm ⟨b, mem_ball_zero_iff.2 hbn⟩, trivial, congrArg φ (Subtype.ext (by simp))⟩
    exact not_not.1 fun hc => notMem_boundary_of_mem_source Ψ hΨ ((hb _).2 hc)
  -- the surface in the plane
  obtain ⟨e, he⟩ := exists_homeomorph_underGraph hX (f := fun _ => -1) continuous_const
    (fun _ => by norm_num)
  have hin : ∀ x, e ⟨(x, 0), Or.inl rfl⟩ ∈ U := fun x => by
    by_contra hx
    rw [← hb] at hx
    have h1 := he ⟨(_, -1), Or.inr ⟨hx, le_rfl, by norm_num⟩⟩ hx rfl
    have h2 := congrArg (fun q => q.1.2) (e.injective h1)
    norm_num at h2
  let j : X → ℂ := fun x => ψ.symm ⟨_, hin x⟩
  have hj : IsClosedEmbedding j := by
    refine Continuous.isClosedEmbedding ?_ fun x y hxy => ?_
    · exact continuous_subtype_val.comp (ψ.symm.continuous.comp ((e.continuous.comp
        ((continuous_id.prodMk continuous_const).subtype_mk _)).subtype_mk _))
    · exact congrArg (fun q => q.1.1)
        (e.injective (Subtype.ext_iff.1 (ψ.symm.injective (Subtype.ext hxy))))
  let g : ℂ → ℂ := fun z => j (ψ (Homeomorph.unitBall z))
  have hgc : Continuous g := by fun_prop
  have hgi : Injective g := hj.injective.comp (Subtype.val_injective.comp
    (ψ.injective.comp Homeomorph.unitBall.injective))
  have hg : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hgc hgi
    (Brouwer.isOpenMap_of_charted (E := ℂ) (F := ℂ) rfl hgc hgi)
  have hgU : range g = j '' U := by
    rw [show g = j ∘ Subtype.val ∘ (Homeomorph.unitBall.trans ψ) from rfl, range_comp, range_comp,
      (Homeomorph.unitBall.trans ψ).range_coe, image_univ, Subtype.range_coe]
  -- its interior is dense
  have hd : closure U = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ U
    · exact subset_closure hx
    obtain ⟨φ, hφ, hi, -, a, rfl, -⟩ := h x hx
    refine map_mem_closure hφ (s := {b : closedBall (0 : ℂ) 1 | ‖(b : ℂ)‖ < 1})
      (closure_subtype.2 ?_) (hint hφ hi)
    rw [show Subtype.val '' {b : closedBall (0 : ℂ) 1 | ‖(b : ℂ)‖ < 1} = ball 0 1 from
      Set.ext fun z => ⟨fun ⟨b, hb, h⟩ => h ▸ mem_ball_zero_iff.2 hb, fun hz =>
        ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩⟩, closure_ball _ one_ne_zero]
    exact a.2
  have hcl : closure (j '' U) = range j := by
    rw [hj.closure_image_eq, hd, image_univ]
  -- the discs at its boundary
  have hloc : FloerAnalysis.HasBoundaryDiscs (j '' U) := fun z hz => by
    rw [(hgU ▸ hg.isOpen_range : IsOpen (j '' U)).frontier_eq, hcl] at hz
    obtain ⟨⟨x, rfl⟩, hx⟩ := hz
    rw [hj.injective.mem_set_image] at hx
    obtain ⟨φ, hφ, hi, hn, a, rfl, ha⟩ := h x hx
    let ε : ℂ → ℂ := extend Subtype.val (j ∘ φ) 0
    have hε : ∀ b : closedBall (0 : ℂ) 1, ε b = j (φ b) := Subtype.val_injective.extend_apply _ _
    have hεc : ContinuousOn ε (closedBall 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hj.continuous.comp hφ).congr fun b => (hε b).symm
    have hεi : InjOn ε (closedBall 0 1) := fun v hv w hw h =>
      congrArg Subtype.val (hi (hj.injective ((hε ⟨v, hv⟩).symm.trans (h.trans (hε ⟨w, hw⟩)))))
    -- near the point the image of the disc is everything
    obtain ⟨N, hN, hNφ⟩ := hj.isInducing.isOpen_iff.1 (isOpen_interior (s := range φ))
    have hNx : N ∈ 𝓝 (j (φ a)) := hN.mem_nhds (show φ a ∈ j ⁻¹' N from
      hNφ ▸ mem_interior_iff_mem_nhds.2 hn)
    have hNU : ∀ b : closedBall (0 : ℂ) 1, j (φ b) ∈ N → (φ b ∈ U ↔ ‖(b : ℂ)‖ < 1) := by
      intro b hb'
      have hb2 := (exists_chart_of_closedDisc hφ hi (b := b) (mem_interior_iff_mem_nhds.1
        (hNφ ▸ hb'))).2
      rw [hb, not_iff_comm] at hb2
      rw [← hb2, lt_iff_le_and_ne, and_iff_right (mem_closedBall_zero_iff.1 b.2)]
    refine ⟨ε, a, hεc, hεi, Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl isOpen_ball
      (hεc.mono ball_subset_closedBall) (hεi.mono ball_subset_closedBall),
      mem_sphere_zero_iff_norm.2 ha, hε a, ?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hint hφ hi ⟨w, ball_subset_closedBall hw⟩ (mem_ball_zero_iff.1 hw), (hε _).symm⟩
    · filter_upwards [hNx] with _ hy
      rintro ⟨y, hyU, rfl⟩
      obtain ⟨b, rfl⟩ := interior_subset (hNφ.le hy)
      exact ⟨b, mem_ball_zero_iff.2 ((hNU b hy).1 hyU), hε b⟩
    · filter_upwards [hNx] with _ hy
      rintro ⟨w, hw, rfl⟩
      have h1 := hε ⟨w, sphere_subset_closedBall hw⟩
      rw [(hgU ▸ hg.isOpen_range : IsOpen (j '' U)).frontier_eq, hcl, h1]
      refine ⟨mem_range_self _, fun h2 => ?_⟩
      rw [hj.injective.mem_set_image, hNU _ (h1 ▸ hy)] at h2
      exact h2.ne (mem_sphere_zero_iff_norm.1 hw)
  obtain ⟨G, F, -, hF, hFG, hGF, hK, hV, -⟩ :=
    FloerAnalysis.exists_conformal_parametrisation_closure hg hgU
      (hcl ▸ isCompact_range hj.continuous) (hcl ▸ (isCompact_range hj.continuous).ne_univ) hloc
  rw [hcl] at hF hGF hK
  have hm : ∀ x, F (j x) ∈ closedBall (0 : ℂ) 1 := fun x => by
    obtain ⟨w, hw, h⟩ := hK.surjOn (mem_range_self x)
    rwa [← h, hFG w hw]
  let k : X → closedBall (0 : ℂ) 1 := fun x => ⟨F (j x), hm x⟩
  have hk : Bijective k := by
    refine ⟨fun x y hxy => hj.injective ?_, fun w => ?_⟩
    · rw [← hGF _ (mem_range_self x), ← hGF _ (mem_range_self y)]
      exact congrArg G (congrArg Subtype.val hxy)
    · obtain ⟨x, hx⟩ := hK.mapsTo w.2
      exact ⟨x, Subtype.ext (by simp only [k, hx, hFG w w.2])⟩
  let K := ((hF.comp_continuous hj.continuous mem_range_self).subtype_mk
    hm).homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hk)
  refine ⟨K.symm, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := K.surjective z
  rw [K.symm_apply_apply, ← hj.injective.mem_set_image]
  constructor
  · intro h1
    obtain ⟨w, hw, h⟩ := hV.surjOn h1
    show ‖F (j x)‖ < 1
    rw [← h, hFG w (ball_subset_closedBall hw)]
    exact mem_ball_zero_iff.1 hw
  · intro h1
    have h2 : G (F (j x)) ∈ j '' U := hV.mapsTo (mem_ball_zero_iff.2 h1)
    rwa [hGF _ (mem_range_self x)] at h2

end FurtherProofs.ContactClass
