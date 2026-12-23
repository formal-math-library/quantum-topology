/-
The ends of the slabs in a 3-manifold that they cut into balls.
-/
import Canon.Lemmas.Links2.DiscSlabs.Components
import Canon.Lemmas.Links2.TopManifold.BoundaryOpen
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Published2.DiscSlabs

/-!
# The ends of slabs

Let slabs around disjoint discs cut a 3-manifold into balls. The sphere of such a ball consists of
ends of slabs and of a part of the boundary surface of the manifold, which is connected. If the
boundary circle of a disc bounds a disc in the boundary surface, it separates the surface, and so
the two ends of its slab lie in different balls.

## Main results

* `Published2.DiscSlabs.isOpen_openSlab`: the open slabs are open.
* `Published2.DiscSlabs.notMem_component_of_not_isEssentialDisc`: the two ends of the slab around an
  inessential disc lie in different pieces.
-/

open Set Topology Metric Function TopManifold

namespace Published2.DiscSlabs

/-- The line has a chart into `ℝ¹`. -/
theorem exists_chart_real (t : ℝ) :
    ∃ φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), t ∈ φ.source :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ t⟩

/-- The boundary of the cylinder `D² × ℝ` is its side. -/
theorem boundary_openCylinder :
    boundary 3 (closedBall (0 : ℂ) 1 × ℝ) = {p | ‖(p.1 : ℂ)‖ = 1} := by
  ext ⟨z, t⟩
  have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := t)
    (Manifold3.exists_complexClosedBall_chart z) (exists_chart_real t)
  change (z, t) ∈ boundary 3 (closedBall (0 : ℂ) 1 × ℝ) ↔ _ at h
  rw [h, boundary_complexClosedBall]
  rfl

/-- The open disc has an open image under every injective map of the closed disc into a surface
without boundary. -/
theorem isOpen_image_disc {S : Type*} [TopologicalSpace S]
    (hS : ∀ y : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source)
    {f : closedBall (0 : ℂ) 1 → S} (hf : Continuous f) (hi : Injective f) :
    IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := by
  let g (z : ball (0 : ℂ) 1) : S := f ⟨z, ball_subset_closedBall z.2⟩
  have hN (z : ball (0 : ℂ) 1) : ∃ φ : OpenPartialHomeomorph (ball (0 : ℂ) 1) ℂ, z ∈ φ.source :=
    have : Nonempty (ball (0 : ℂ) 1) := ⟨z⟩
    ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ z⟩
  have hg : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective (by simp) continuous_id
    injective_id hN hS (hf.comp (by fun_prop)) fun z w h =>
      Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hi h))
  convert hg.isOpen_range
  ext y
  exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, mem_ball_zero_iff.2 hz⟩, h⟩,
    fun ⟨z, h⟩ => ⟨⟨z, ball_subset_closedBall z.2⟩, mem_ball_zero_iff.1 z.2, h⟩⟩

/-- The open ball is dense in the closed ball. -/
theorem mem_closure_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : closedBall (0 : E) 1) : v ∈ closure {w : closedBall (0 : E) 1 | ‖(w : E)‖ < 1} := by
  have h : Subtype.val '' {w : closedBall (0 : E) 1 | ‖(w : E)‖ < 1} = ball 0 1 := by
    ext w
    exact ⟨fun ⟨u, hu, hw⟩ => hw ▸ mem_ball_zero_iff.2 hu, fun hw =>
      ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩⟩
  rw [closure_subtype, h, closure_ball _ one_ne_zero]
  exact v.2

/-- The edge of the disc is connected. -/
theorem isPreconnected_edge : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert isPreconnected_sphere (by simp) (0 : ℂ) 1
  ext z
  exact ⟨fun ⟨w, hw, hz⟩ => hz ▸ mem_sphere_zero_iff_norm.2 hw, fun hz =>
    ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- A ball in a 3-manifold is a neighbourhood of the points off its sphere, and these do not lie on
the boundary of the manifold. -/
theorem mem_nhds_of_norm_lt (hX : IsTopologicalManifold 3 X) {K : Set X}
    (ψ : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {y : K}
    (hy : ‖(ψ y : EuclideanSpace ℝ (Fin 3))‖ < 1) : K ∈ 𝓝 (y : X) ∧ (y : X) ∉ boundary 3 X := by
  classical
  let f (v : EuclideanSpace ℝ (Fin 3)) : X :=
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then ψ.symm ⟨v, hv⟩ else y
  have hf {v} (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      f v = ψ.symm ⟨v, ball_subset_closedBall hv⟩ := dif_pos _
  have hc : ContinuousOn f (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (ψ.symm.continuous.comp
      (continuous_inclusion ball_subset_closedBall))).congr fun v => (hf v.2).symm
  have hi : InjOn f (ball 0 1) := fun v hv w hw h => by
    rw [hf hv, hf hw] at h
    exact congrArg Subtype.val (ψ.symm.injective (Subtype.ext h))
  obtain ⟨ho, hch⟩ := isOpen_image_and_exists_chart_of_injOn hX isOpen_ball hc hi
  have hm : (y : X) ∈ f '' ball 0 1 := ⟨ψ y, mem_ball_zero_iff.2 hy, by
    rw [hf (mem_ball_zero_iff.2 hy)]
    exact congrArg Subtype.val (ψ.symm_apply_apply y)⟩
  obtain ⟨Ψ, hΨ⟩ := hch _ hm
  refine ⟨Filter.mem_of_superset (ho.mem_nhds hm) ?_, notMem_boundary_of_mem_source Ψ hΨ⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [hf hv]
  exact Subtype.coe_prop _

variable {ι : Type*} {h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X}

/-- In a 3-manifold the open slabs are open. -/
theorem isOpen_openSlab (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) (i : ι) :
    IsOpen (h i '' {p | |(p.2 : ℝ)| < 1}) := by
  let u := orderIsoIooNegOneOne ℝ
  let v : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨u t, Ioo_subset_Icc_self (u t).2⟩
  have hv : Continuous v := (continuous_subtype_val.comp u.toHomeomorph.continuous).subtype_mk _
  have hvi : Injective v := fun s t hst =>
    u.injective (Subtype.ext (congrArg (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) hst))
  have hr : h i '' {p | |(p.2 : ℝ)| < 1} =
      range fun p : closedBall (0 : ℂ) 1 × ℝ => h i (p.1, v p.2) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      refine ⟨(z, u.symm ⟨t, abs_lt.1 ht⟩), ?_⟩
      simp [v]
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact ⟨_, abs_lt.2 (u t).2, rfl⟩
  rw [hr]
  refine (isOpenMap_of_preimage_boundary (n := 3) (fun p => ?_) hX
    ((hs.isEmbedding i).continuous.comp (by fun_prop)) (fun p q hpq => ?_) ?_).isOpen_range
  · by_cases hp : p ∈ boundary 3 (closedBall (0 : ℂ) 1 × ℝ)
    · exact Or.inr hp
    · refine Or.inl (exists_chart_prod (k := 2) (m := 1) ?_ (exists_chart_real p.2))
      rw [boundary_openCylinder] at hp
      refine ⟨Manifold3.complexClosedBallHomeomorph.transOpenPartialHomeomorph
        (closedBallInteriorChart 2), ?_⟩
      change Manifold3.complexClosedBallHomeomorph p.1 ∈ (closedBallInteriorChart 2).source
      rw [closedBallInteriorChart_source]
      change ‖Complex.orthonormalBasisOneI.repr (p.1 : ℂ)‖ < 1
      rw [LinearIsometryEquiv.norm_map]
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.1.2) hp
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hs.isEmbedding i).injective hpq)
    exact Prod.ext h1 (hvi h2)
  · rw [boundary_openCylinder]
    ext p
    exact Set.ext_iff.1 (hs.preimage_boundary i) (p.1, v p.2)

/-- The sphere of a piece that is a ball lies on the boundary of the manifold and in the slabs. -/
theorem mem_of_norm_eq_one (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) {x : X}
    (φ : connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {y : connectedComponentIn (cut h) x} (hy : ‖(φ y : EuclideanSpace ℝ (Fin 3))‖ = 1) :
    (y : X) ∈ boundary 3 X ∨ ∃ i, (y : X) ∈ range (h i) := by
  have := hX.t2Space
  have := hs.finite
  by_contra! hn
  obtain ⟨hyF, hyR⟩ := hn
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), (y : X) ∈ Φ.source :=
    (hX.2.2 y).resolve_right fun ⟨_, Φ, hΦ⟩ => hyF ⟨Φ, hΦ⟩
  have hR : IsOpen (⋃ i, range (h i))ᶜ := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hs.isEmbedding i).continuous).isClosed).isOpen_compl
  have hU : IsOpen (Φ.target ∩ Φ.symm ⁻¹' (⋃ i, range (h i))ᶜ) := Φ.symm.isOpen_inter_preimage hR
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU (Φ y) ⟨Φ.map_source hΦ, by
    rw [mem_preimage, Φ.left_inv hΦ]
    simpa using hyR⟩
  have hyb : (y : X) ∈ Φ.symm '' ball (Φ y) r := ⟨Φ y, mem_ball_self hr, Φ.left_inv hΦ⟩
  have hcut : Φ.symm '' ball (Φ y) r ⊆ cut h := by
    rintro _ ⟨v, hv, rfl⟩ hv'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv'
    exact (hrU hv).2 (mem_iUnion.2 ⟨i, image_subset_range _ _ hi⟩)
  have hsub : Φ.symm '' ball (Φ y) r ⊆ connectedComponentIn (cut h) x :=
    (((convex_ball _ _).isPreconnected.image _ (Φ.continuousOn_symm.mono fun v hv =>
      (hrU hv).1)).subset_connectedComponentIn hyb hcut).trans (connectedComponentIn_eq y.2).ge
  classical
  let g (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    if hv : Φ.symm v ∈ connectedComponentIn (cut h) x then φ ⟨Φ.symm v, hv⟩ else 0
  have hg {v} (hv : v ∈ ball (Φ y) r) : g v = φ ⟨Φ.symm v, hsub (mem_image_of_mem _ hv)⟩ :=
    dif_pos _
  have hgc : ContinuousOn g (ball (Φ y) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun v : ball (Φ y) r => Φ.symm v :=
      (Φ.continuousOn_symm.mono fun v hv => (hrU hv).1).domRestrict
    exact (continuous_subtype_val.comp (φ.continuous.comp (hc.subtype_mk fun v =>
      hsub (mem_image_of_mem _ v.2)))).congr fun v => (hg v.2).symm
  have hgi : InjOn g (ball (Φ y) r) := fun v hv w hw hvw => by
    rw [hg hv, hg hw] at hvw
    exact Φ.symm.injOn (hrU hv).1 (hrU hw).1
      (congrArg Subtype.val (φ.injective (Subtype.ext hvw)))
  have ho : IsOpen (g '' ball (Φ y) r) := Brouwer.isOpen_image_of_injOn isOpen_ball hgc hgi
  have hgy : (φ y : EuclideanSpace ℝ (Fin 3)) ∈ g '' ball (Φ y) r := by
    refine ⟨Φ y, mem_ball_self hr, ?_⟩
    rw [hg (mem_ball_self hr)]
    exact congrArg (fun z => (φ z : EuclideanSpace ℝ (Fin 3))) (Subtype.ext (Φ.left_inv hΦ))
  have hint : (φ y : EuclideanSpace ℝ (Fin 3)) ∈ interior (closedBall 0 1) :=
    interior_maximal (by
      rintro _ ⟨v, hv, rfl⟩
      rw [hg hv]
      exact Subtype.coe_prop _) ho hgy
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hy] at hint
  exact lt_irrefl _ hint

/-- The disc in the middle of a slab is properly embedded. -/
theorem isProperDisc_middle (hs : IsSlabSystem h) (i : ι) :
    Manifold3.IsProperDisc (h i '' {p | (p.2 : ℝ) = 0}) := by
  have h0 : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  refine ⟨fun z => h i (z, ⟨0, h0⟩), (hs.isEmbedding i).comp
    (IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop)),
    ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨(z, ⟨0, h0⟩), rfl, hz⟩,
      fun ⟨p, hp, hx⟩ => ⟨p.1, hx ▸ congrArg (h i) (Prod.ext rfl (Subtype.ext hp.symm))⟩⟩
  · ext z
    exact Set.ext_iff.1 (hs.preimage_boundary i) (z, ⟨0, h0⟩)

/-- The circle of an inessential disc separates its two sides on the boundary surface. -/
theorem notMem_of_not_isEssentialDisc (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) {i : ι}
    (hi : ¬ Manifold3.IsEssentialDisc (h i '' {p | (p.2 : ℝ) = 0})) {K : Set X}
    (hK : IsPreconnected K) (hKF : K ⊆ boundary 3 X) (hKi : Disjoint K (h i '' {p | (p.2 : ℝ) = 0}))
    {p q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} (hp : 0 < (p.2 : ℝ)) (hpK : h i p ∈ K)
    (hq : (q.2 : ℝ) < 0) : h i q ∉ K := by
  intro hqK
  have := hX.t2Space
  obtain ⟨f, hf, hfc⟩ := not_not.1 fun hn => hi ⟨isProperDisc_middle hs i, hn⟩
  have hch (y : boundary 3 X) : ∃ ψ : OpenPartialHomeomorph (boundary 3 X)
      (EuclideanSpace ℝ (Fin 2)), y ∈ ψ.source := exists_chart_boundary (n := 2) y
  -- the side of the slab, without its middle
  let c : Set (boundary 3 X) := Subtype.val ⁻¹' (h i '' {p | (p.2 : ℝ) = 0})
  replace hfc : f '' {z | ‖(z : ℂ)‖ = 1} = c := hfc
  let A (T : Set ℝ) : Set X := h i '' {p | ‖(p.1 : ℂ)‖ = 1 ∧ (p.2 : ℝ) ∈ T}
  have hside {p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} :
      h i p ∈ boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1 := Set.ext_iff.1 (hs.preimage_boundary i) p
  have hA {T : Set ℝ} (hT : Convex ℝ T) : IsPreconnected (A T) := by
    refine IsPreconnected.image (s := {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ×ˢ
      (Subtype.val ⁻¹' T)) ?_ _
      (hs.isEmbedding i).continuous.continuousOn
    refine isPreconnected_edge.prod ?_
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact ((convex_Icc _ _).inter hT).isPreconnected
  let L : Set X := K ∪ A (Ioi 0) ∪ A (Iio 0)
  have hL : IsPreconnected L :=
    .union _ (Or.inl hqK) ⟨q, ⟨hside.1 (hKF hqK), hq⟩, rfl⟩
      (.union _ hpK ⟨p, ⟨hside.1 (hKF hpK), hp⟩, rfl⟩ hK (hA (convex_Ioi 0))) (hA (convex_Iio 0))
  have hLF : L ⊆ boundary 3 X := by
    rintro _ ((hx | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    exacts [hKF hx, hside.2 hp.1, hside.2 hp.1]
  have hLi : Disjoint L (h i '' {p | (p.2 : ℝ) = 0}) := by
    have key {p q : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} (hp : (p.2 : ℝ) = 0) (hq : (q.2 : ℝ) ≠ 0)
        (h' : h i p = h i q) : False := hq ((hs.isEmbedding i).injective h' ▸ hp)
    rw [disjoint_left]
    rintro _ ((hx | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) hx'
    · exact disjoint_left.1 hKi hx hx'
    · obtain ⟨q, hq, hqp⟩ := hx'
      exact key hq (ne_of_gt hp.2) hqp
    · obtain ⟨q, hq, hqp⟩ := hx'
      exact key hq (ne_of_lt hp.2) hqp
  have hL' : IsPreconnected (Subtype.val ⁻¹' L : Set (boundary 3 X)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hLF]
    exact hL
  -- the disc on the boundary surface
  have hE0 : IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) := isOpen_image_disc hch hf.continuous hf.injective
  have hE : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsplit : range f = f '' {z | ‖(z : ℂ)‖ < 1} ∪ c := by
    rw [← hfc, ← image_union, ← image_univ]
    congr 1
    ext z
    simpa using (mem_closedBall_zero_iff.1 z.2).lt_or_eq
  -- the open slab meets the boundary surface in an open set around the circle
  let N : Set (boundary 3 X) := Subtype.val ⁻¹' (h i '' {p | |(p.2 : ℝ)| < 1})
  have hN : IsOpen N := (isOpen_openSlab hX hs i).preimage continuous_subtype_val
  have hcN : c ⊆ N := by
    rintro y ⟨p, hp, hy⟩
    refine ⟨p, ?_, hy⟩
    rw [mem_ofPred_eq] at hp ⊢
    rw [hp]
    norm_num
  have hNL : N ⊆ c ∪ Subtype.val ⁻¹' L := by
    rintro y ⟨p, hp, hy⟩
    have h1 : ‖(p.1 : ℂ)‖ = 1 := hside.1 (hy ▸ y.2)
    rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
    · exact Or.inr (Or.inr ⟨p, ⟨h1, h⟩, hy⟩)
    · exact Or.inl ⟨p, h, hy⟩
    · exact Or.inr (Or.inl (Or.inr ⟨p, ⟨h1, h⟩, hy⟩))
  let e : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have he1 : ‖(e : ℂ)‖ = 1 := norm_one
  have he : f e ∈ c := hfc.le ⟨e, he1, rfl⟩
  have hLE : Subtype.val ⁻¹' L ⊆ f '' {z | ‖(z : ℂ)‖ < 1} ∨ Subtype.val ⁻¹' L ⊆ (range f)ᶜ := by
    refine isPreconnected_iff_subset_of_disjoint.1 hL' _ _ hE0 hE.isOpen_compl (fun y hy => ?_) ?_
    · by_cases hy' : y ∈ range f
      · exact (hsplit.le hy').imp id fun h => (disjoint_left.1 hLi hy h).elim
      · exact Or.inr hy'
    · rw [← subset_empty_iff]
      rintro y ⟨-, ⟨z, -, hz⟩, hy⟩
      exact hy ⟨z, hz⟩
  rcases hLE with hLE | hLE
  · -- the disc contains a neighbourhood of its circle
    have ho : IsOpen (range f) := by
      have : range f = f '' {z | ‖(z : ℂ)‖ < 1} ∪ N := by
        refine Subset.antisymm (hsplit.le.trans (union_subset_union_right _ hcN)) ?_
        rw [hsplit]
        exact union_subset subset_union_left (hNL.trans (union_subset subset_union_right
          (hLE.trans subset_union_left)))
      rw [this]
      exact hE0.union hN
    have hb := mem_boundary_iff_of_isOpenEmbedding (n := 2) ⟨hf, ho⟩ e
    rw [boundary_complexClosedBall, boundary_eq_empty_of_forall_exists_chart hch] at hb
    exact hb.2 he1
  · -- the disc meets a neighbourhood of its circle in the circle alone
    have hz : f ⁻¹' N ∈ 𝓝 e := (hN.preimage hf.continuous).mem_nhds (hcN he)
    obtain ⟨z, hzN, hz1⟩ := mem_closure_iff_nhds.1 (mem_closure_norm_lt e) _ hz
    have hzc : f z ∈ c := (hNL hzN).resolve_right fun h => hLE h ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hfc.ge hzc
    rw [hf.injective hwz] at hw
    exact (ne_of_lt hz1) hw

/-- The slabs lie in the closure of the open slabs. -/
theorem mem_closure_openSlab (hs : IsSlabSystem h) (i : ι)
    (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) :
    h i p ∈ closure (h i '' {p | |(p.2 : ℝ)| < 1}) := by
  refine image_closure_subset_closure_image (hs.isEmbedding i).continuous (mem_image_of_mem _ ?_)
  have h1 : {p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 | |(p.2 : ℝ)| < 1} =
      univ ×ˢ {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| < 1} := by
    ext
    simp
  have h2 : Subtype.val '' {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| < 1} = Ioo (-1) 1 := by
    ext t
    exact ⟨fun ⟨s, hs, ht⟩ => ht ▸ abs_lt.1 hs, fun ht => ⟨⟨t, ht.1.le, ht.2.le⟩, abs_lt.2 ht, rfl⟩⟩
  rw [h1, closure_prod_eq, closure_univ]
  refine ⟨mem_univ _, ?_⟩
  rw [closure_subtype, h2, closure_Ioo (by norm_num)]
  exact p.2.2

/-- A piece that is a ball meets the slabs in its sphere. -/
theorem norm_eq_one_of_mem_range (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) {K : Set X}
    (hK : K ⊆ cut h) (φ : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {y : K} {i : ι}
    (hy : (y : X) ∈ range (h i)) : ‖(φ y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  refine ((mem_closedBall_zero_iff.1 (φ y).2).lt_or_eq).resolve_left fun hlt => ?_
  obtain ⟨p, hp⟩ := hy
  obtain ⟨z, hz, hzi⟩ := mem_closure_iff_nhds.1 (mem_closure_openSlab hs i p) K
    (hp ▸ (mem_nhds_of_norm_lt hX φ hlt).1)
  exact hK hz (mem_iUnion.2 ⟨i, hzi⟩)

/-- The ends of a slab. -/
def endMap (h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) (p : ι × Bool)
    (z : closedBall (0 : ℂ) 1) : X :=
  h p.1 (z, if p.2 then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩)

/-- The ends of the slabs are embedded and disjoint. -/
theorem endMap_injective (hs : IsSlabSystem h) {p q : ι × Bool} {z w : closedBall (0 : ℂ) 1}
    (hzw : endMap h p z = endMap h q w) : p = q ∧ z = w := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := q
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hs.disjoint hij) ⟨_, rfl⟩ ⟨_, hzw.symm⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hs.isEmbedding i).injective hzw)
  refine ⟨Prod.ext rfl ?_, h1⟩
  have h2 := congrArg Subtype.val h2
  cases b <;> cases c <;> first | rfl | norm_num at h2

/-- The ends of the slabs belong to the cut manifold. -/
theorem endMap_mem_cut (hs : IsSlabSystem h) (p : ι × Bool) (z : closedBall (0 : ℂ) 1) :
    endMap h p z ∈ cut h := by
  intro hc
  obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hc
  obtain rfl : j = p.1 := by
    by_contra hij
    exact disjoint_left.1 (hs.disjoint hij) (mem_range_self q) (hqp ▸ mem_range_self _)
  obtain rfl := (hs.isEmbedding p.1).injective hqp
  obtain ⟨i, b⟩ := p
  cases b <;> simp at hq

omit [TopologicalSpace X] in
/-- A point of a slab that belongs to the cut manifold lies in one of the ends. -/
theorem exists_endMap_eq {p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1} {i : ι} (hp : h i p ∈ cut h) :
    ∃ b, endMap h (i, b) p.1 = h i p := by
  have h1 : 1 ≤ |(p.2 : ℝ)| := not_lt.1 fun hlt => hp (mem_iUnion.2 ⟨i, p, hlt, rfl⟩)
  rcases le_abs.1 h1 with h1 | h1
  · exact ⟨true, congrArg (h i) (Prod.ext rfl (Subtype.ext (le_antisymm h1 p.2.2.2)))⟩
  · exact ⟨false, congrArg (h i) (Prod.ext rfl (Subtype.ext
      (le_antisymm p.2.2.1 (le_neg.1 h1))))⟩

/-- The ends of the slabs are continuous discs. -/
theorem continuous_endMap (hs : IsSlabSystem h) (p : ι × Bool) : Continuous (endMap h p) :=
  (hs.isEmbedding p.1).continuous.comp (by fun_prop)

/-- An end that meets a piece lies in it. -/
theorem range_endMap_subset (hs : IsSlabSystem h) {p : ι × Bool} {x y : X}
    (hy : y ∈ range (endMap h p)) (hyx : y ∈ connectedComponentIn (cut h) x) :
    range (endMap h p) ⊆ connectedComponentIn (cut h) x := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact ((isPreconnected_range (continuous_endMap hs p)).subset_connectedComponentIn hy
    (range_subset_iff.2 fun z => endMap_mem_cut hs p z)).trans (connectedComponentIn_eq hyx).ge

/-- The two ends of the slab around an inessential disc lie in different pieces. -/
theorem notMem_component_of_not_isEssentialDisc (hX : IsTopologicalManifold 3 X)
    (hs : IsSlabSystem h) {i : ι} (hi : ¬ Manifold3.IsEssentialDisc (h i '' {p | (p.2 : ℝ) = 0}))
    {x : X} (φ : connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {z w : closedBall (0 : ℂ) 1} (hzB : endMap h (i, true) z ∈ connectedComponentIn (cut h) x) :
    endMap h (i, false) w ∉ connectedComponentIn (cut h) x := by
  intro hwB
  have := hX.t2Space
  have := hs.finite
  set B := connectedComponentIn (cut h) x with hBdef
  have hBc : B ⊆ cut h := connectedComponentIn_subset _ _
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let g (v : S) : X := φ.symm ⟨v, sphere_subset_closedBall v.2⟩
  have hg : Continuous g := continuous_subtype_val.comp (φ.symm.continuous.comp (by fun_prop))
  let one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  -- an end that meets the piece is a disc in its sphere
  have key (p : ι × Bool) (hp : (range (endMap h p) ∩ B).Nonempty) :
      ∃ f : closedBall (0 : ℂ) 1 → S, Continuous f ∧ ∀ z, g (f z) = endMap h p z := by
    obtain ⟨y, hy, hyB⟩ := hp
    have hsub : range (endMap h p) ⊆ B := range_endMap_subset hs hy hyB
    let k (z : closedBall (0 : ℂ) 1) : B := ⟨endMap h p z, hsub (mem_range_self z)⟩
    refine ⟨fun z => ⟨φ (k z), mem_sphere_zero_iff_norm.2 (norm_eq_one_of_mem_range hX hs hBc φ
      (mem_range_self (f := h p.1) _))⟩, ?_, fun z => ?_⟩
    · exact (continuous_subtype_val.comp (φ.continuous.comp
        ((continuous_endMap hs p).subtype_mk _))).subtype_mk _
    · exact congrArg Subtype.val (φ.symm_apply_apply (k z))
  have hgi : Injective g := fun v w hvw => Subtype.ext (congrArg
    (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => (v : EuclideanSpace ℝ (Fin 3)))
    (φ.symm.injective (Subtype.ext hvw)))
  let D (p : ι × Bool) : Set S := g ⁻¹' range (endMap h p)
  let C (p : ι × Bool) : Set S := g ⁻¹' (endMap h p '' {z | ‖(z : ℂ)‖ = 1})
  have hgB (v : S) : g v ∈ B := Subtype.coe_prop _
  have hd : Pairwise (Disjoint on D) := fun p q hpq => disjoint_left.2 fun v ⟨z, hz⟩ ⟨w, hw⟩ =>
    hpq (endMap_injective hs (hz.trans hw.symm)).1
  have hS : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 <|
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      _ _
  have hCD (p : ι × Bool) : C p ⊆ D p := preimage_mono (image_subset_range _ _)
  have hP : IsPreconnected (⋃ p, D p \ C p)ᶜ := by
    have h0 {p : ι × Bool} (hp : ¬ (range (endMap h p) ∩ B).Nonempty) : D p = ∅ :=
      eq_empty_of_forall_notMem fun v hv => hp ⟨g v, hv, hgB v⟩
    refine isPreconnected_compl_iUnion_sdiff
      (fun p => (isCompact_range (continuous_endMap hs p)).isClosed.preimage hg) hd hCD
      (fun p => ?_) fun p => ?_
    all_goals by_cases hp : (range (endMap h p) ∩ B).Nonempty
    · obtain ⟨f, hfc, hfe⟩ := key p hp
      have hC : C p = f '' {z | ‖(z : ℂ)‖ = 1} := by
        ext v
        exact ⟨fun ⟨z, hz, hv⟩ => ⟨z, hz, hgi ((hfe z).trans hv)⟩, fun ⟨z, hz, hv⟩ =>
          ⟨z, hz, (hfe z).symm.trans (congrArg g hv)⟩⟩
      exact hC ▸ isPreconnected_edge.image f hfc.continuousOn
    · rw [subset_empty_iff.1 ((hCD p).trans (h0 hp).subset)]
      exact isPreconnected_empty
    · obtain ⟨f, hfc, hfe⟩ := key p hp
      have hfi : Injective f := fun z w hzw =>
        (endMap_injective hs ((hfe z).symm.trans ((congrArg g hzw).trans (hfe w)))).2
      convert isOpen_image_disc (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hfc hfi
      ext v
      constructor
      · rintro ⟨⟨z, hz⟩, hv⟩
        exact ⟨z, (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => hv ⟨z, h1, hz⟩,
          hgi ((hfe z).trans hz)⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, (hfe z).symm⟩, fun ⟨w, hw, hwz⟩ => (mem_ofPred.1 hz).ne ?_⟩
        rw [← (endMap_injective hs (hwz.trans (hfe z))).2]
        exact hw
    · rw [h0 hp, empty_sdiff]
      exact isOpen_empty
  have hCP {p : ι × Bool} {v : S} (hv : v ∈ C p) : v ∈ (⋃ p, D p \ C p)ᶜ := fun hn => by
    obtain ⟨q, hq, hqC⟩ := mem_iUnion.1 hn
    obtain rfl | hpq := eq_or_ne p q
    · exact hqC hv
    · exact disjoint_left.1 (hd hpq) (hCD p hv) hq
  have hmem (p : ι × Bool) (hp : (range (endMap h p) ∩ B).Nonempty) :
      endMap h p one ∈ g '' (⋃ p, D p \ C p)ᶜ := by
    obtain ⟨f, -, hfe⟩ := key p hp
    exact ⟨f one, hCP ⟨one, norm_one, (hfe one).symm⟩, hfe one⟩
  refine notMem_of_not_isEssentialDisc hX hs hi (hP.image g hg.continuousOn) ?_ ?_ ?_
    (hmem (i, true) ⟨_, ⟨z, rfl⟩, hzB⟩) ?_ (hmem (i, false) ⟨_, ⟨w, rfl⟩, hwB⟩)
  · rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖(φ (φ.symm ⟨v, sphere_subset_closedBall v.2⟩) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [φ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 v.2
    refine (mem_of_norm_eq_one hX hs φ hv1).elim id fun ⟨j, q, hq⟩ => ?_
    replace hq : h j q = g v := hq
    obtain ⟨b, hb⟩ := exists_endMap_eq (i := j) (p := q) (hq ▸ hBc (hgB v))
    have hvC : v ∈ C (j, b) := by
      by_contra hn
      exact hv (mem_iUnion.2 ⟨(j, b), ⟨q.1, hb.trans hq⟩, hn⟩)
    obtain ⟨z, hz, hzv⟩ := hvC
    rw [← hzv]
    exact (Set.ext_iff.1 (hs.preimage_boundary j) _).2 hz
  · rw [disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨q, hq, hqv⟩
    refine hBc (hgB v) (mem_iUnion.2 ⟨i, q, ?_, hqv⟩)
    rw [mem_ofPred_eq] at hq ⊢
    rw [hq]
    norm_num
  · norm_num
  · norm_num

end Published2.DiscSlabs
