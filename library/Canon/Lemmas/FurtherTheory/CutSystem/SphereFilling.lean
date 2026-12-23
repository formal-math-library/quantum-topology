/-
Planar surfaces with finitely many points filled in.
-/
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Surface.PlanarPieces

/-!
# Filling the punctures of a planar surface

A curve of the sphere bounds a disc on the side away from any connected set that it misses.  So an
embedding in the sphere of a surface without a closed disc, or without one of its points, can be
changed near it to one of the whole surface, and a closed connected surface that is planar off
finitely many points is a sphere.

## Main results

* `FurtherTheory.CurveSurgery.exists_disc_disjoint`: the disc.
* `FurtherTheory.CurveSurgery.exists_isEmbedding_sphere_of_compl_closedDisc`: one hole.
* `FurtherTheory.CurveSurgery.exists_isEmbedding_sphere_of_compl_singleton`: one puncture.
* `FurtherTheory.CurveSurgery.nonempty_homeomorph_sphere_of_compl_finite`: closed surfaces.
-/

open Set Metric Topology Surface

noncomputable section

namespace FurtherTheory.CurveSurgery

/-- **A curve of the sphere bounds a disc on the side away from a connected set.** -/
theorem exists_disc_disjoint {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : IsEmbedding γ) {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hR : IsConnected R) (hRγ : Disjoint R (range γ)) :
    ∃ d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ContinuousOn d (closedBall 0 1) ∧
      InjOn d (closedBall 0 1) ∧ (∀ z : Circle, d z = γ z) ∧
      Disjoint R (d '' closedBall 0 1) := by
  obtain ⟨p, hp⟩ := hR.nonempty
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 p
  let ψ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
    s.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph
  have hs : ψ.source = {p}ᶜ := by simp [ψ, s]
  have ht : ψ.target = univ := by simp [ψ, s]
  have hsrc : ∀ z, γ z ∈ ψ.source := fun z => by
    rw [hs]
    rintro rfl
    exact disjoint_left.1 hRγ hp (mem_range_self z)
  let δ : Circle → ℂ := fun z => ψ (γ z)
  have hδ : Continuous δ := ψ.continuousOn.comp_continuous hγ.continuous hsrc
  have hδi : Function.Injective δ := fun a b e => hγ.injective (ψ.injOn (hsrc a) (hsrc b) e)
  have hγδ : ∀ z, ψ.symm (δ z) = γ z := fun z => ψ.left_inv (hsrc z)
  obtain ⟨H, hHc, hHi, hHimg, hHδ⟩ := Jordan.schoenflies (γ := fun z : Circle => (z : ℂ))
    (γ' := δ) (by fun_prop) Circle.coe_injective hδ hδi
  have hcirc : range (fun z : Circle => (z : ℂ)) = sphere (0 : ℂ) 1 := by
    ext w
    exact ⟨fun ⟨z, hz⟩ => hz ▸ mem_sphere_zero_iff_norm.2 (Circle.norm_coe z),
      fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  rw [hcirc, Jordan.cell_sphere one_pos] at hHc hHi hHimg
  have hsym : ContinuousOn ψ.symm univ := by simpa [ht] using ψ.symm.continuousOn
  have hsymi : InjOn ψ.symm univ := by simpa [ht] using ψ.symm.injOn
  have himg : (ψ.symm ∘ H) '' closedBall 0 1 = ψ.symm '' Jordan.cell (range δ) := by
    rw [image_comp, hHimg]
  refine ⟨ψ.symm ∘ H, hsym.comp hHc (mapsTo_univ _ _), hsymi.comp hHi (mapsTo_univ _ _),
    fun z => by simp [hHδ, hγδ], ?_⟩
  rw [himg]
  obtain ⟨hio, -, hib, -, -, -, -, -, hfi, -⟩ := Jordan.jordan_curve_theorem hδ hδi
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ψ.symm '' Jordan.inside (range δ) with hA
  have hclo : closure (Jordan.inside (range δ)) = Jordan.cell (range δ) := by
    rw [closure_eq_self_union_frontier, hfi]
    rfl
  have hAo : IsOpen A := ψ.symm.isOpen_image_of_subset_source hio (by simp [ht])
  have hBo : IsOpen (ψ.symm '' Jordan.cell (range δ))ᶜ := by
    rw [← hclo]
    exact (hib.isCompact_closure.image_of_continuousOn
      (hsym.mono (subset_univ _))).isClosed.isOpen_compl
  rw [disjoint_left]
  rintro x hx ⟨w, hw | ⟨z, rfl⟩, rfl⟩
  · obtain ⟨y, -, hyA, hyB⟩ := hR.isPreconnected A _ hAo hBo (fun y hy => by
      by_cases hyB : y ∈ ψ.symm '' Jordan.cell (range δ)
      · obtain ⟨v, hv | ⟨z, rfl⟩, rfl⟩ := hyB
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact (disjoint_left.1 hRγ hy ⟨z, (hγδ z).symm⟩).elim
      · exact Or.inr hyB) ⟨_, hx, w, hw, rfl⟩ ⟨p, hp, by
        rintro ⟨v, -, hv⟩
        have := ψ.symm.map_source (x := v) (by simp [ht])
        rw [hv] at this
        simp [hs] at this⟩
    exact hyB (image_mono (fun v hv => Or.inl hv) hyA)
  · rw [hγδ] at hx
    exact disjoint_left.1 hRγ hx (mem_range_self z)

/-- The complement of a closed disc of a connected surface is connected. -/
theorem isPreconnected_compl_closedDisc {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] {ι : EuclideanSpace ℝ (Fin 2) → X} (hι : IsOpenEmbedding ι) :
    IsPreconnected (ι '' closedBall 0 1)ᶜ := by
  have hU : (ι '' closedBall 0 1)ᶜ = ⋃₀ ((fun r : ℝ => (ι '' ball 0 r)ᶜ) '' Ioi 1) := by
    ext y
    simp only [mem_compl_iff, mem_image, mem_closedBall_zero_iff, not_exists, not_and, sUnion_image,
      mem_Ioi, mem_iUnion, exists_prop, mem_ball_zero_iff]
    constructor
    · intro h
      by_cases hy : ∃ v, ι v = y
      · obtain ⟨v, rfl⟩ := hy
        have hv : 1 < ‖v‖ := not_le.1 fun hv => h v hv rfl
        exact ⟨‖v‖, hv, fun w hw e => by rw [hι.injective e] at hw; exact lt_irrefl _ hw⟩
      · exact ⟨2, one_lt_two, fun w _ e => hy ⟨w, e⟩⟩
    · rintro ⟨r, hr, h⟩ v hv rfl
      exact h v (hv.trans_lt hr) rfl
  rw [hU]
  refine IsPreconnected.sUnion_directed ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨min r s, mem_Ioi.2 (lt_min hr hs), rfl⟩,
      compl_subset_compl.2 (image_mono (ball_subset_ball (min_le_left _ _))),
      compl_subset_compl.2 (image_mono (ball_subset_ball (min_le_right _ _)))⟩
  · rintro _ ⟨r, hr, rfl⟩
    have hr0 : (0 : ℝ) < r := one_pos.trans hr
    have h := isConnected_compl_discs (n := 1) (fun _ v => ι (r • v))
      (fun _ => hι.comp (Homeomorph.smulOfNeZero r hr0.ne').isOpenEmbedding)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    have himg : (fun v => ι (r • v)) '' ball 0 1 = ι '' ball 0 r := by
      rw [← Set.image_image ι (fun v => r • v), image_smul, smul_unitBall_of_pos hr0]
    rw [iUnion_const, himg] at h
    exact h.isPreconnected

/-- **Filling a hole.**  A connected surface that embeds in the sphere off a closed disc embeds in
the sphere. -/
theorem exists_isEmbedding_sphere_of_compl_closedDisc {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hX : ∀ x : X, IsPlanarAt x) {ι₀ : EuclideanSpace ℝ (Fin 2) → X}
    (hι₀ : IsOpenEmbedding ι₀) (h : ∃ f : ↥(ι₀ '' closedBall 0 1)ᶜ →
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ f : X → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  classical
  obtain ⟨φ, hφ⟩ := h
  -- a larger disc
  let b := Complex.orthonormalBasisOneI.repr
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := .smulOfNeZero (2 : ℝ) two_ne_zero
  let ι : ℂ → X := fun z => ι₀ (e (b z))
  have hι : IsOpenEmbedding ι :=
    hι₀.comp (e.isOpenEmbedding.comp b.toHomeomorph.isOpenEmbedding)
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → ι z ∈ (ι₀ '' closedBall 0 1)ᶜ := by
    rintro z hz ⟨v, hv, hvz⟩
    rw [hι₀.injective hvz, mem_closedBall_zero_iff, show e (b z) = (2 : ℝ) • b z from rfl,
      norm_smul, b.norm_map, Real.norm_two] at hv
    linarith
  set K : Set X := ι '' closedBall 0 1 with hK
  have hK₀ : K = (ι₀ ∘ e) '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨b z, by simpa using hz, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨b.symm v, by simpa using hv, by simp [ι]⟩
  have hne : ∀ y ∉ K, y ∈ (ι₀ '' closedBall 0 1)ᶜ := by
    rintro _ hy ⟨v, hv, rfl⟩
    refine hy (hK₀ ▸ ⟨e.symm v, ?_, congrArg ι₀ (e.apply_symm_apply v)⟩)
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [show e.symm v = (2 : ℝ)⁻¹ • v from rfl, norm_smul, norm_inv, Real.norm_two]
    linarith
  have hne' : ∀ z : Circle, ι z ∈ (ι₀ '' closedBall 0 1)ᶜ := fun z => hout z (Circle.norm_coe z).ge
  -- the curve round the disc and the rest of the surface
  let γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => φ ⟨ι z, hne' z⟩
  have hγ : IsEmbedding γ := by
    refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact hφ.continuous.comp ((hι.continuous.comp (by fun_prop)).subtype_mk _)
    · exact fun z w e => Circle.coe_injective (hι.injective
        (congrArg Subtype.val (hφ.injective e)))
  set R : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := range fun y : ↥Kᶜ =>
    φ ⟨y, hne y y.2⟩ with hR
  have hRc : IsConnected R := by
    have h1 : IsPreconnected Kᶜ :=
      hK₀ ▸ isPreconnected_compl_closedDisc (hι₀.comp e.isOpenEmbedding)
    have h2 : ι 2 ∈ Kᶜ := by
      rintro ⟨z, hz, e⟩
      rw [hι.injective e] at hz
      norm_num at hz
    have : ConnectedSpace ↥Kᶜ := isConnected_iff_connectedSpace.1 ⟨⟨_, h2⟩, h1⟩
    exact isConnected_range (hφ.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hRγ : Disjoint R (range γ) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact y.2 ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le,
      congrArg Subtype.val (hφ.injective hz)⟩
  obtain ⟨d, hdc, hdi, hdγ, hdR⟩ := exists_disc_disjoint hγ hRc hRγ
  -- the new disc fills the hole
  let F : X → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y =>
    if hy : y ∈ K then d (Function.invFun ι y) else φ ⟨y, hne y hy⟩
  have hFι : ∀ z ∈ closedBall (0 : ℂ) 1, F (ι z) = d z := fun z hz => by
    have : ι z ∈ K := mem_image_of_mem ι hz
    simp only [F, dif_pos this]
    rw [Function.leftInverse_invFun hι.injective z]
  have hFφ : ∀ y (hy : y ∉ ι '' ball 0 1) (hyx : y ∈ (ι₀ '' closedBall 0 1)ᶜ),
      F y = φ ⟨y, hyx⟩ := by
    intro y hy hyx
    by_cases hyK : y ∈ K
    · obtain ⟨z, hz, rfl⟩ := id hyK
      have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
      rw [hFι z hz]
      exact hdγ ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩
    · simp only [F, dif_neg hyK]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, show (univ : Set X) = K ∪ (ι '' ball 0 1)ᶜ from
      (eq_univ_of_forall fun y => (em (y ∈ ι '' ball 0 1)).imp
        (fun h => image_mono ball_subset_closedBall h) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_closedBall _ _).image hι.continuous).isClosed
      (hι.isOpenMap _ isOpen_ball).isClosed_compl
    · rintro _ ⟨z, hz, rfl⟩
      rw [ContinuousWithinAt, hK, ← hι.isEmbedding.map_nhdsWithin_eq, Filter.tendsto_map'_iff]
      exact (hdc z hz).congr (fun w hw => hFι w hw) (hFι z hz)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hx' : ∀ y : ↥(ι '' ball 0 1)ᶜ, (y : X) ∈ (ι₀ '' closedBall 0 1)ᶜ := fun y => by
        by_cases hy : (y : X) ∈ K
        · obtain ⟨z, hz, hzy⟩ := hy
          exact hzy ▸ hout z (not_lt.1 fun h => y.2 ⟨z, mem_ball_zero_iff.2 h, hzy⟩)
        · exact hne y hy
      exact (hφ.continuous.comp (continuous_subtype_val.subtype_mk hx')).congr fun y =>
        (hFφ y y.2 (hx' y)).symm
  have hFi : Function.Injective F := by
    have hmix : ∀ y ∈ K, ∀ y' ∉ K, F y ≠ F y' := by
      rintro _ ⟨z, hz, rfl⟩ y' hy' e
      rw [hFι z hz, hFφ y' (fun h => hy' (image_mono ball_subset_closedBall h)) (hne y' hy')] at e
      exact disjoint_left.1 hdR ⟨⟨y', hy'⟩, e.symm⟩ ⟨z, hz, rfl⟩
    intro y y' e
    by_cases hy : y ∈ K <;> by_cases hy' : y' ∈ K
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hy'
      rw [hFι z hz, hFι w hw] at e
      rw [hdi hz hw e]
    · exact (hmix y hy y' hy' e).elim
    · exact (hmix y' hy' y hy e.symm).elim
    · simp only [F, dif_neg hy, dif_neg hy'] at e
      exact congrArg Subtype.val (hφ.injective e)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact ⟨F, (IsOpenEmbedding.of_continuous_injective_isOpenMap hFc hFi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id Function.injective_id hX
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩) hFc
      hFi)).isEmbedding⟩

/-- **Filling a puncture.**  A connected surface that embeds in the sphere off one of its points
embeds in the sphere. -/
theorem exists_isEmbedding_sphere_of_compl_singleton {X : Type*} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hX : ∀ x : X, IsPlanarAt x) (x : X)
    (h : ∃ f : ({x}ᶜ : Set X) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ f : X → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ι, hι, rfl⟩ := (hX x).exists_isOpenEmbedding
  exact exists_isEmbedding_sphere_of_compl_closedDisc hX hι
    ⟨_, hφ.comp (IsEmbedding.inclusion (compl_subset_compl.2 (singleton_subset_iff.2
      (mem_image_of_mem ι (mem_closedBall_self zero_le_one)))))⟩

/-- **Closed surfaces that are planar off finitely many points.**  A compact connected surface
that embeds in the sphere off a finite set is a sphere. -/
theorem nonempty_homeomorph_sphere_of_compl_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] (hX : ∀ x : X, IsPlanarAt x) {Q : Set X} (hQ : Q.Finite)
    (h : ∃ f : ↥Qᶜ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have key : ∃ f : ↥(∅ᶜ : Set X) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
    induction Q, hQ using Set.Finite.induction_on with
    | empty => exact h
    | @insert a Q ha hQ ih =>
      refine ih ?_
      have ho : IsOpen Qᶜ := hQ.isClosed.isOpen_compl
      have : ConnectedSpace ↥Qᶜ :=
        isConnected_iff_connectedSpace.1 ⟨⟨a, ha⟩, isPreconnected_compl_of_finite hX hQ⟩
      refine exists_isEmbedding_sphere_of_compl_singleton
        (fun y => (isPlanarAt_subtype_iff ho).1 (hX y)) ⟨a, ha⟩ ?_
      obtain ⟨f, hf⟩ := h
      exact ⟨_, hf.comp ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict
        (insert a Q)ᶜ fun y hy => by
          rcases hy with e | hy
          exacts [y.2 (Subtype.ext e), y.1.2 hy])⟩
  obtain ⟨f, hf⟩ := key
  let F : X → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => f ⟨x, id⟩
  have hF : IsEmbedding F := hf.comp (IsEmbedding.id.codRestrict _ fun _ => id)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hFo : IsOpenMap F := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2)) rfl (ι := id) continuous_id
    Function.injective_id hX (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) q, mem_chart_source _ q⟩)
    hF.continuous hF.injective
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    simp
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  have hs : range F = univ := IsClopen.eq_univ
    ⟨(isCompact_range hF.continuous).isClosed, hFo.isOpen_range⟩ (range_nonempty F)
  exact ⟨hF.toHomeomorphOfSurjective (range_eq_univ.1 hs)⟩

end FurtherTheory.CurveSurgery
