/-
Slabs that cut a 3-manifold into balls contain a complete system of meridian discs.
-/
import Canon.Lemmas.Links2.DiscSlabs.Ends
import Canon.Lemmas.SkeinStructure.Guts.BallSplit

/-!
# Systems of meridian discs

If slabs cut a compact 3-manifold into balls, the discs that are not essential can be left out: the
two ends of such a slab lie in different balls, and these and the slab together are a ball.

## Main results

* `Published2.DiscSlabs.exists_isComplete`: some of the discs are a complete system of meridian
  discs.
-/

open Set Topology Metric Function TopManifold BallCut

namespace Published2.DiscSlabs

variable {X : Type*} [TopologicalSpace X]

/-- The round ball is the ball of `ℂ × ℝ`, and so are their spheres. -/
theorem exists_homeomorph_ball : ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : ℂ × ℝ) 1, ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ‖(e v : ℂ × ℝ)‖ = 1 := by
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ × ℝ) (by simp) (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) (by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin 3))])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ)])
  refine ⟨e, fun v => ?_⟩
  have h := he v
  rwa [frontier_closedBall _ one_ne_zero, frontier_closedBall _ one_ne_zero,
    mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm] at h

/-- A ball with its sphere. -/
theorem isBallPair {K : Set X} (φ : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsBallPair (ℂ × ℝ) K
      (Subtype.val '' {y : K | ‖(φ y : EuclideanSpace ℝ (Fin 3))‖ = 1}) := by
  obtain ⟨e, he⟩ := exists_homeomorph_ball
  refine ⟨φ.trans e, fun y => ?_⟩
  rw [Subtype.val_injective.mem_set_image]
  exact he (φ y)

variable {ι : Type*} {h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X}

/-- A slab is a ball. -/
theorem isBallPair_slab (hs : IsSlabSystem h) (i : ι) :
    IsBallPair (ℂ × ℝ) (range (h i)) (h i '' {p | ‖(p.1 : ℂ)‖ = 1 ∨ |(p.2 : ℝ)| = 1}) := by
  let E : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1 :=
    { toFun := fun p => ⟨(p.1, p.2), mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
        ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2⟩)⟩
      invFun := fun q => (⟨q.1.1, mem_closedBall_zero_iff.2
          (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 q.2)).1⟩,
        ⟨q.1.2, abs_le.1 (norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 q.2)).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(hs.isEmbedding i).toHomeomorph.symm.trans E, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := (hs.isEmbedding i).toHomeomorph.surjective y
  change h i p ∈ _ ↔ ‖(E ((hs.isEmbedding i).toHomeomorph.symm _) : ℂ × ℝ)‖ = 1
  rw [Homeomorph.symm_apply_apply, (hs.isEmbedding i).injective.mem_set_image,
    ← mem_sphere_zero_iff_norm, SkeinStructure.Guts.mem_sphere_cylinder]
  exact ⟨fun hp => ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2, hp⟩, fun hp => hp.2.2⟩

/-- Two balls joined by a slab are a ball. -/
theorem nonempty_homeomorph_join (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) {i : ι}
    {K L : Set X} (hK : K ⊆ cut h) (hL : L ⊆ cut h) (hKL : Disjoint K L)
    (φ : K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (ψ : L ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hKi : range (endMap h (i, false)) ⊆ K) (hLi : range (endMap h (i, true)) ⊆ L) :
    Nonempty (↥(K ∪ range (h i) ∪ L) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hX.t2Space
  have hend (b : Bool) : range (endMap h (i, b)) ⊆ range (h i) :=
    range_subset_iff.2 fun z => mem_range_self _
  -- `K` and `L` meet the slab in its ends
  have hKS : K ∩ range (h i) = range (endMap h (i, false)) := by
    refine Subset.antisymm ?_ (subset_inter hKi (hend _))
    rintro _ ⟨hp, p, rfl⟩
    obtain ⟨b, hb⟩ := exists_endMap_eq (hK hp)
    cases b
    · exact ⟨_, hb⟩
    · exact (disjoint_left.1 hKL hp (hb ▸ hLi ⟨_, rfl⟩)).elim
  have hLS : (K ∪ range (h i)) ∩ L = range (endMap h (i, true)) := by
    refine Subset.antisymm ?_ (subset_inter ((hend _).trans subset_union_right) hLi)
    rintro _ ⟨hp | ⟨p, rfl⟩, hpL⟩
    · exact (disjoint_left.1 hKL hp hpL).elim
    obtain ⟨b, hb⟩ := exists_endMap_eq (hL hpL)
    cases b
    · exact (disjoint_left.1 hKL (hb ▸ hKi ⟨_, rfl⟩) hpL).elim
    · exact ⟨_, hb⟩
  -- the ends as maps of the plane
  obtain ⟨e, he, heb⟩ : ∃ e : Bool → ℂ → X, (∀ b, ContinuousOn (e b) (closedBall 0 1)) ∧
      ∀ b (z : closedBall (0 : ℂ) 1), e b z = endMap h (i, b) z := by
    classical
    let e (b : Bool) (z : ℂ) : X := if hz : z ∈ closedBall (0 : ℂ) 1 then endMap h (i, b) ⟨z, hz⟩
      else endMap h (i, b) ⟨0, mem_closedBall_self zero_le_one⟩
    have he (b : Bool) (z : closedBall (0 : ℂ) 1) : e b z = endMap h (i, b) z := dif_pos z.2
    refine ⟨e, fun b => ?_, he⟩
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_endMap hs (i, b)).congr fun z => (he b z).symm
  have hei (b : Bool) : InjOn (e b) (closedBall 0 1) := fun z hz w hw hzw =>
    congrArg Subtype.val (endMap_injective hs
      ((heb b ⟨z, hz⟩).symm.trans (hzw.trans (heb b ⟨w, hw⟩)))).2
  have her (b : Bool) : range (endMap h (i, b)) = e b '' closedBall 0 1 := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, z.2, (heb b z).trans hz⟩,
      fun ⟨z, hz, hy⟩ => ⟨⟨z, hz⟩, (heb b ⟨z, hz⟩).symm.trans hy⟩⟩
  obtain ⟨E, -⟩ := exists_homeomorph_ball
  obtain ⟨a⟩ := SkeinStructure.Guts.nonempty_homeomorph_union (isBallPair φ) (isBallPair_slab hs i)
    (he false) (hei false) (hKS.trans (her false))
    (fun y hy => ⟨⟨y, hy.1⟩, norm_eq_one_of_mem_range hX hs hK φ hy.2, rfl⟩) (by
      rw [hKS]
      rintro _ ⟨z, rfl⟩
      exact ⟨_, Or.inr (by norm_num), rfl⟩)
  let χ := a.trans E.symm
  -- the other end lies in the sphere of the union, as `L` is no neighbourhood of it
  have hχ (y : ↥(K ∪ range (h i))) (hy : (y : X) ∈ L) :
      ‖(χ y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    refine ((mem_closedBall_zero_iff.1 (χ y).2).lt_or_eq).resolve_left fun hlt => ?_
    have hN := (continuous_subtype_val.comp ψ.symm.continuous).continuousAt.preimage_mem_nhds
      (x := ψ ⟨y, hy⟩) (t := K ∪ range (h i)) (by
        rw [comp_apply, ψ.symm_apply_apply]
        exact (mem_nhds_of_norm_lt hX χ hlt).1)
    obtain ⟨w, hw, hw1⟩ := mem_closure_iff_nhds.1 (mem_closure_norm_lt _) _ hN
    refine (mem_ofPred.1 hw1).ne ?_
    rw [← ψ.apply_symm_apply w]
    exact norm_eq_one_of_mem_range hX hs hL ψ (hend true (hLS.subset ⟨hw, (ψ.symm w).2⟩))
  obtain ⟨b⟩ := SkeinStructure.Guts.nonempty_homeomorph_union (isBallPair χ) (isBallPair ψ)
    (he true) (hei true) (hLS.trans (her true)) (fun y hy => ⟨⟨y, hy.1⟩, hχ _ hy.2, rfl⟩)
    fun y hy => ⟨⟨y, hy.2⟩, norm_eq_one_of_mem_range hX hs hL ψ (hend true (hLS.subset hy)), rfl⟩
  exact ⟨b.trans E.symm⟩

/-- **Leaving out an inessential disc.** If slabs cut a compact 3-manifold into balls, so do the
slabs without one around a disc that is not essential. -/
theorem nonempty_homeomorph_of_not_isEssentialDisc [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    (hs : IsSlabSystem h) (hb : ∀ x ∈ cut h, Nonempty
      (connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) {i : ι}
    (hi : ¬ Manifold3.IsEssentialDisc (h i '' {p | (p.2 : ℝ) = 0})) {x : X}
    (hx : x ∈ cut h ∪ range (h i)) : Nonempty (connectedComponentIn (cut h ∪ range (h i)) x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hX.t2Space
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let P (b : Bool) : Set X := connectedComponentIn (cut h) (endMap h (i, b) o)
  have hP (b : Bool) : range (endMap h (i, b)) ⊆ P b :=
    range_endMap_subset hs ⟨o, rfl⟩ (mem_connectedComponentIn (endMap_mem_cut hs _ o))
  have hPc (b : Bool) : P b ⊆ cut h := connectedComponentIn_subset _ _
  obtain ⟨φ⟩ := hb _ (endMap_mem_cut hs (i, false) o)
  obtain ⟨ψ⟩ := hb _ (endMap_mem_cut hs (i, true) o)
  have hd : Disjoint (P false) (P true) := disjoint_left.2 fun z hz hz' =>
    notMem_component_of_not_isEssentialDisc hX hs hi ψ (hP true ⟨o, rfl⟩)
      (((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm).subset
        (hP false ⟨o, rfl⟩))
  obtain ⟨e⟩ := nonempty_homeomorph_join hX hs (hPc false) (hPc true) hd φ ψ (hP false) (hP true)
  set J := P false ∪ range (h i) ∪ P true with hJ
  have hQ : IsCompact (cut h) :=
    (isOpen_iUnion fun j => isOpen_openSlab hX hs j).isClosed_compl.isCompact
  have hJc : CompactSpace J := e.symm.compactSpace
  have hJp : IsPreconnected J := by
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have hU : cut h ∪ range (h i) = cut h ∪ J := by
    refine Subset.antisymm (union_subset_union_right _ fun y hy => Or.inl (Or.inr hy)) ?_
    refine union_subset subset_union_left (union_subset (union_subset ?_ subset_union_right) ?_)
    exacts [(hPc false).trans subset_union_left, (hPc true).trans subset_union_left]
  have hQJ : ∀ y ∈ cut h ∩ J, connectedComponentIn (cut h) y ⊆ J := by
    have key {y : X} {b : Bool} (hy : y ∈ P b) : connectedComponentIn (cut h) y ⊆ J := by
      rw [← connectedComponentIn_eq hy]
      cases b
      exacts [fun z hz => Or.inl (Or.inl hz), fun z hz => Or.inr hz]
    rintro y ⟨hyc, (hy | ⟨p, rfl⟩) | hy⟩
    · exact key hy
    · obtain ⟨b, hb⟩ := exists_endMap_eq hyc
      exact key (hb ▸ hP b ⟨_, rfl⟩)
    · exact key hy
  have hcomp {y : X} (hy : y ∈ J) : connectedComponentIn (cut h ∪ J) y = J :=
    connectedComponentIn_union hQ hJp (isCompact_iff_compactSpace.2 hJc).isClosed hQJ hy
  rw [hU] at hx ⊢
  by_cases hxJ : x ∈ J
  · exact ⟨(Homeomorph.setCongr (hcomp hxJ)).trans e⟩
  · have hxc : x ∈ cut h := hx.resolve_right hxJ
    have : connectedComponentIn (cut h ∪ J) x = connectedComponentIn (cut h) x := by
      refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun y hy => ?_
      refine (connectedComponentIn_subset _ _ hy).resolve_right fun hyJ => hxJ ?_
      rw [← hcomp hyJ, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hx
    obtain ⟨f⟩ := hb x hxc
    exact ⟨(Homeomorph.setCongr this).trans f⟩

/-- Some of the slabs form a slab system. -/
theorem IsSlabSystem.comp (hs : IsSlabSystem h) {κ : Type*} {f : κ → ι} (hf : Injective f) :
    IsSlabSystem fun k => h (f k) :=
  have := hs.finite
  ⟨Finite.of_injective f hf, fun k => hs.isEmbedding (f k), fun _ _ hkl => hs.disjoint (hf.ne hkl),
    fun k => hs.preimage_boundary (f k)⟩

/-- A complete system may be indexed in another way. -/
theorem IsComplete.comp_equiv (hh : IsComplete h) {κ : Type*} (σ : κ ≃ ι) :
    IsComplete fun k => h (σ k) := by
  have hcut : cut (fun k => h (σ k)) = cut h :=
    congrArg compl (σ.surjective.iUnion_comp fun i => h i '' {p | |(p.2 : ℝ)| < 1})
  refine ⟨hh.1.comp σ.injective, fun k => hh.2.1 (σ k), ?_⟩
  rw [hcut]
  exact hh.2.2

/-- **Systems of meridian discs.** If slabs cut a compact 3-manifold into balls, then some of their
discs are a complete system of meridian discs. -/
theorem exists_isComplete [CompactSpace X] (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h)
    (hb : ∀ x ∈ cut h, Nonempty
      (connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ s : Set ι, IsComplete fun i : s => h i := by
  have := hs.finite
  have hsub (s : Set ι) : IsSlabSystem fun i : s => h i := hs.comp Subtype.val_injective
  let P (A : Set X) : Prop := ∀ x ∈ A, Nonempty
    (connectedComponentIn A x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have huniv : cut (fun i : (univ : Set ι) => h i) = cut h := by
    ext x
    simp [cut]
  obtain ⟨s, hsb, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun s : Set ι => P (cut fun i : s => h i)) ⟨univ, huniv ▸ hb⟩
  refine ⟨s, hsub s, fun i => ?_, hsb⟩
  by_contra hi
  -- leaving out the slab `i` gives it back to the cut manifold
  have hcut : cut (fun j : ↥(s \ {↑i}) => h j) = cut (fun j : s => h j) ∪ range (h i) := by
    ext x
    simp only [cut, mem_union, mem_compl_iff, mem_iUnion, Subtype.exists, not_exists]
    constructor
    · intro hx
      by_cases hxi : x ∈ range (h i)
      · exact Or.inr hxi
      · refine Or.inl fun j hj hxj => hx j ⟨hj, fun hji => hxi ?_⟩ hxj
        exact image_subset_range _ _ (mem_singleton_iff.1 hji ▸ hxj)
    · rintro (hx | hx) j hj hxj
      · exact hx j hj.1 hxj
      · exact disjoint_left.1 (hs.disjoint (mt mem_singleton_iff.2 hj.2))
          (image_subset_range _ _ hxj) hx
  refine (hmin (y := s \ {↑i}) ?_ sdiff_subset i.2).2 rfl
  change P _
  rw [hcut]
  exact fun x hx => nonempty_homeomorph_of_not_isEssentialDisc hX (hsub s) hsb hi hx

end Published2.DiscSlabs
