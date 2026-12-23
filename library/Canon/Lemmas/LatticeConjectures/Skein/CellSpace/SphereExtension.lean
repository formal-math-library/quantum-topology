import Canon.Lemmas.Jordan.SchoenfliesTheorem
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Extending an embedding of a region of the sphere

A closed region of the two-sphere with connected dense interior, bounded by finitely many
disjoint simple closed curves, has closed discs as the closures of the components of its
complement, and so has its image under a continuous injective map into a sphere. By the
Schoenflies theorem such a map is the restriction of a homeomorphism.

## Main results

* `LatticeConjectures.SphereExtension.isOpen_image`: invariance of domain on the sphere.
* `LatticeConjectures.SphereExtension.complement_eq_insides`: the complementary discs.
* `LatticeConjectures.SphereExtension.exists_homeomorph_eqOn`: the extension.
-/

open Set Topology Metric Function

open Jordan (cell inside outside IsJordanCurve)

namespace LatticeConjectures.SphereExtension

variable {S S' κ : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The complement of a point in a sphere is a copy of the plane. -/
theorem exists_isOpenEmbedding_range_eq_compl (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (q : S) :
    ∃ j : ℂ → S, IsOpenEmbedding j ∧ range j = {q}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 (e q)
  have e₁ : ({e q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ s.source :=
    Homeomorph.setCongr (stereographic'_source (e q)).symm
  have e₂ : s.target ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr (stereographic'_target (e q))).trans (Homeomorph.Set.univ _)
  let ψ : ({e q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
    ((e₁.trans s.toHomeomorphSourceTarget).trans e₂).trans
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm
  refine ⟨fun z => e.symm (ψ.symm z), e.symm.isOpenEmbedding.comp
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp ψ.symm.isOpenEmbedding), ?_⟩
  ext x
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hx => ⟨ψ ⟨e x, fun h => hx (e.injective h)⟩, by simp⟩⟩
  rintro ⟨z, rfl⟩ h
  exact (ψ.symm z).2 (by simp [← h])

/-- On a sphere every point differs from some point. -/
theorem exists_ne (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : S) : ∃ q, q ≠ x := by
  obtain ⟨v, hv⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  by_cases h : e.symm ⟨v, hv⟩ = x
  · refine ⟨e.symm ⟨-v, by simpa using hv⟩, fun h' => ?_⟩
    have h0 := congrArg (fun w => (e w : EuclideanSpace ℝ (Fin 3))) (h'.trans h.symm)
    simp only [Homeomorph.apply_symm_apply] at h0
    have h1 : v = 0 := by
      have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h0]; exact neg_add_cancel v
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    simp [h1] at hv
  · exact ⟨_, h⟩

/-- The partial inverse of an embedding is continuous on its range. -/
theorem continuousOn_invFun [Nonempty S] {j : S → S'} (hj : IsEmbedding j) :
    ContinuousOn (invFun j) (range j) :=
  hj.isInducing.continuousOn_iff.2
    (continuousOn_id.congr fun _ hx => invFun_eq hx)

/-- **Invariance of domain** between two spheres. -/
theorem isOpen_image (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e' : S' ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {U : Set S} {g : S → S'} (hU : IsOpen U)
    (hc : ContinuousOn g U) (hinj : InjOn g U) : IsOpen (g '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨q, hq⟩ := exists_ne e x
  obtain ⟨q', hq'⟩ := exists_ne e' (g x)
  obtain ⟨j, hj, hjr⟩ := exists_isOpenEmbedding_range_eq_compl e q
  obtain ⟨j', hj', hj'r⟩ := exists_isOpenEmbedding_range_eq_compl e' q'
  set V := j ⁻¹' (U ∩ g ⁻¹' range j')
  have hV : IsOpen V := (hc.isOpen_inter_preimage hU hj'.isOpen_range).preimage hj.continuous
  have hjf : ∀ z ∈ V, j' (invFun j' (g (j z))) = g (j z) := fun z hz => invFun_eq hz.2
  have hf : ContinuousOn (fun z => invFun j' (g (j z))) V :=
    hj'.isInducing.continuousOn_iff.2
      ((hc.comp hj.continuous.continuousOn fun z hz => hz.1).congr hjf)
  have hfinj : InjOn (fun z => invFun j' (g (j z))) V := fun z hz w hw h =>
    hj.injective (hinj hz.1 hw.1 (by rw [← hjf z hz, ← hjf w hw]; exact congrArg j' h))
  refine ⟨j' '' ((fun z => invFun j' (g (j z))) '' V), ?_,
    hj'.isOpenMap _ (Complex.isOpen_image_of_continuousOn_of_injOn hV hf hfinj), ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨j z, hz.1, (hjf z hz).symm⟩
  · obtain ⟨z, rfl⟩ : x ∈ range j := hjr ▸ Ne.symm hq
    have hz : z ∈ V := ⟨hx, hj'r ▸ Ne.symm hq'⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hjf z hz⟩

/-- A simple closed curve in the range of an embedding of the plane is a Jordan curve there. -/
theorem isJordanCurve_preimage {j : ℂ → S} (hj : IsEmbedding j) {C : Set S}
    (hC : Surface.IsSimpleClosedCurve C) (hsub : C ⊆ range j) : IsJordanCurve (j ⁻¹' C) := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  have hjγ : ∀ t, j (invFun j (γ t)) = γ t := fun t => invFun_eq (hsub (mem_range_self t))
  refine ⟨fun t => invFun j (γ t), hj.isInducing.continuous_iff.2
    (by simpa only [comp_def, hjγ] using hγ.continuous),
    fun t u h => hγ.injective (by rw [← hjγ t, ← hjγ u]; exact congrArg j h), ?_⟩
  ext z
  refine ⟨?_, fun ⟨t, ht⟩ => ⟨t, hj.injective ((hjγ t).trans ht)⟩⟩
  rintro ⟨t, rfl⟩
  exact ⟨t, (hjγ t).symm⟩

/-- Seen from an interior point of a region with connected dense interior, the inside of a curve
in the frontier of the region misses it. -/
theorem disjoint_inside [T2Space S] {j : ℂ → S} {q : S} (hj : IsOpenEmbedding j)
    (hjr : range j = {q}ᶜ) {M C : Set S} (hq : q ∈ interior M) (hJ : IsJordanCurve (j ⁻¹' C))
    (hCfr : C ⊆ frontier M) (hint : IsConnected (interior M)) (hden : M ⊆ closure (interior M)) :
    Disjoint (j '' inside (j ⁻¹' C)) M := by
  set v := j '' inside (j ⁻¹' C)
  have hv : IsOpen v := hj.isOpenMap _ hJ.isOpen_inside
  have hu : IsOpen (j '' cell (j ⁻¹' C))ᶜ :=
    (hJ.isCompact_cell.image hj.continuous).isClosed.isOpen_compl
  have hsub : interior M ⊆ (j '' cell (j ⁻¹' C))ᶜ ∪ v := by
    intro x hx
    by_cases h : x ∈ j '' cell (j ⁻¹' C)
    · obtain ⟨z, hz | hz, rfl⟩ := h
      · exact Or.inr ⟨z, hz, rfl⟩
      · exact absurd hx (hCfr hz).2
    · exact Or.inl h
  have hd : Disjoint (interior M) v := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨x, -, hxu, hxv⟩ := hint.isPreconnected _ v hu hv hsub
      ⟨q, hq, fun ⟨z, _, hz⟩ => (hjr.subset (mem_range_self z) : j z ∈ ({q}ᶜ : Set S)) hz⟩ hne
    exact hxu (image_mono (Jordan.inside_subset_cell _) hxv)
  exact ((hd.closure_left hv).mono_left hden).symm

/-- Two disjoint Jordan curves in a set that their insides miss bound disjoint discs. -/
theorem disjoint_cell {N K L : Set ℂ} (hK : IsJordanCurve K) (hL : IsJordanCurve L)
    (hKL : Disjoint K L) (hKN : K ⊆ N) (hLN : L ⊆ N) (hiK : Disjoint (inside K) N)
    (hiL : Disjoint (inside L) N) : Disjoint (cell K) (cell L) := by
  have hcc : Disjoint (inside K) (inside L) := by
    rw [disjoint_left]
    intro z hzk hzl
    have h1 : inside K ⊆ inside L :=
      (hK.isConnected_inside.isPreconnected.subset_connectedComponentIn hzk
        fun w hw hwl => disjoint_left.1 (hiK) hw (hLN hwl)).trans
        (Jordan.connectedComponentIn_subset_inside hzl)
    obtain ⟨w, hw⟩ := hK.nonempty
    have h2 : w ∈ cell L := by
      rw [hL.cell_eq_closure]
      exact closure_mono h1 (hK.closure_inside.symm.subset (Or.inr hw))
    rcases h2 with h2 | h2
    · exact disjoint_left.1 (hiL) h2 (hKN hw)
    · exact disjoint_left.1 hKL hw h2
  exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hcc, (hiK).mono_right (hLN)⟩,
    disjoint_union_right.2 ⟨((hiL).mono_right (hKN)).symm, hKL⟩⟩

/-- A point of the plane outside a region is inside one of the curves that bound the region. -/
theorem exists_mem_inside [Finite κ] [T2Space S] [PreconnectedSpace S] {j : ℂ → S} {q : S}
    (hj : IsOpenEmbedding j) (hjr : range j = {q}ᶜ) {M : Set S} {C : κ → Set S}
    (hq : q ∈ interior M) (hJ : ∀ k, IsJordanCurve (j ⁻¹' C k))
    (hdisj : Pairwise fun k l => Disjoint (C k) (C l)) (hfr : frontier M = ⋃ k, C k)
    (hM : IsClosed M) (hden : M ⊆ closure (interior M))
    (hinN : ∀ k, Disjoint (inside (j ⁻¹' C k)) (j ⁻¹' M)) {x : ℂ} (hx : j x ∉ M) :
    ∃ k, x ∈ inside (j ⁻¹' C k) := by
  set K : κ → Set ℂ := fun k => j ⁻¹' C k with hKdef
  set N : Set ℂ := j ⁻¹' M with hN
  have hCfr : ∀ k, C k ⊆ frontier M := fun k => hfr ▸ subset_iUnion C k
  have hKN : ∀ k, K k ⊆ N := fun k z hz => hM.frontier_subset (hCfr k hz)
  by_contra hne
  rw [not_exists] at hne
  have hNc : IsClosed N := hM.preimage hj.continuous
  set W := connectedComponentIn Nᶜ x
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hWN : W ⊆ Nᶜ := connectedComponentIn_subset _ _
  obtain ⟨z, hz⟩ : (frontier W).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨x, hxW⟩, fun hW => ?_⟩
    have hsing : interior M = {q} := Subset.antisymm (fun y hy => by
      by_contra hy'
      obtain ⟨w, rfl⟩ : y ∈ range j := hjr ▸ hy'
      exact hWN (hW ▸ mem_univ w) (show j w ∈ M from interior_subset hy))
      (singleton_subset_iff.2 hq)
    have huniv := IsClopen.eq_univ ⟨isClosed_singleton, hsing ▸ isOpen_interior⟩
      (singleton_nonempty q)
    exact (hjr.subset (mem_range_self x) : j x ∈ ({q}ᶜ : Set S)) (huniv ▸ mem_univ (j x))
  have hzN : z ∈ N := Jordan.frontier_connectedComponentIn_compl_subset hNc x hz
  have hzF : z ∈ frontier N := by
    rw [frontier, hNc.closure_eq]
    refine ⟨hzN, fun hzi => ?_⟩
    obtain ⟨w, hw, hwW⟩ := mem_closure_iff.1 hz.1 _ isOpen_interior hzi
    exact hWN hwW (interior_subset hw)
  rw [hN, ← hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous, hfr,
    preimage_iUnion, mem_iUnion] at hzF
  obtain ⟨k, hzk⟩ := hzF
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ l, l ≠ k → Disjoint (ball z ε) (K l) := by
    have hcl : IsClosed (⋃ l : {l // l ≠ k}, K l.1) :=
      isClosed_iUnion_of_finite fun l => (hJ l.1).isCompact.isClosed
    have hz' : z ∈ (⋃ l : {l // l ≠ k}, K l.1)ᶜ := by
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨l, hl⟩
      exact disjoint_left.1 ((hdisj l.2).preimage j) hl hzk
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hz'
    exact ⟨ε, hε, fun l hl => disjoint_left.2 fun w hw hwl =>
      hsub hw (mem_iUnion.2 ⟨⟨l, hl⟩, hwl⟩)⟩
  obtain ⟨γ, hγ, hγi, hγr⟩ := hJ k
  obtain ⟨δ, hδ, hulc⟩ := Jordan.exists_forall_mem_connectedComponentIn_outside_inter_ball
    hγ hγi (c := z) (hγr.symm ▸ hzk) hε
  rw [hγr] at hulc
  obtain ⟨y, hy, hyint⟩ : (ball z δ ∩ interior N).Nonempty := by
    refine mem_closure_iff.1 ?_ _ isOpen_ball (mem_ball_self hδ)
    rw [hN, ← hj.isOpenMap.preimage_interior_eq_interior_preimage hj.continuous,
      ← hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous]
    exact hden hzN
  obtain ⟨w, hw, hwW⟩ := mem_closure_iff.1 hz.1 _ isOpen_ball (mem_ball_self hδ)
  have hyK : y ∉ K k := fun h => by
    rw [hN, ← hj.isOpenMap.preimage_interior_eq_interior_preimage hj.continuous] at hyint
    exact (hCfr k h).2 hyint
  have hyo : y ∈ outside (K k) := (Jordan.mem_inside_or_mem_outside hyK).resolve_left
    fun h => disjoint_left.1 (hinN k) h (interior_subset hyint)
  have hWK : Disjoint W (K k) := disjoint_left.2 fun v hv hvk => hWN hv (hKN k hvk)
  have hwo : w ∈ outside (K k) := Jordan.subset_outside_of_isPreconnected
    isPreconnected_connectedComponentIn hWK hxW
    ((Jordan.mem_inside_or_mem_outside fun h => hx (hKN k h)).resolve_left (hne k)) hwW
  have hcomp := hulc y ⟨hyo, hy⟩ w ⟨hwo, hw⟩
  have hsub : connectedComponentIn (outside (K k) ∩ ball z ε) y ⊆ interior N ∪ Nᶜ := by
    intro v hv
    obtain ⟨hvo, hvb⟩ := connectedComponentIn_subset _ _ hv
    by_cases hvN : v ∈ N
    · refine Or.inl (by_contra fun hvi => ?_)
      have hvF : v ∈ frontier N := ⟨subset_closure hvN, hvi⟩
      rw [hN, ← hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous, hfr,
        preimage_iUnion, mem_iUnion] at hvF
      obtain ⟨l, hl⟩ := hvF
      rcases eq_or_ne l k with rfl | hlk
      · exact (Jordan.outside_subset_compl hvo) hl
      · exact disjoint_left.1 (hεK l hlk) hvb hl
    · exact Or.inr hvN
  obtain ⟨v, -, hvi, hvc⟩ := isPreconnected_connectedComponentIn (interior N) Nᶜ isOpen_interior
    hNc.isOpen_compl hsub
    ⟨y, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hcomp⟩), hyint⟩
    ⟨w, hcomp, hWN hwW⟩
  exact hvc (interior_subset hvi)

/-- A closed region with connected dense interior that is bounded by finitely many disjoint
simple closed curves: seen from a point of its interior, the insides of the curves are disjoint
and make up the complement of the region. -/
theorem complement_eq_insides [Finite κ] [T2Space S] [PreconnectedSpace S] {j : ℂ → S} {q : S}
    (hj : IsOpenEmbedding j) (hjr : range j = {q}ᶜ) {M : Set S} {C : κ → Set S}
    (hq : q ∈ interior M) (hC : ∀ k, Surface.IsSimpleClosedCurve (C k))
    (hdisj : Pairwise fun k l => Disjoint (C k) (C l)) (hfr : frontier M = ⋃ k, C k)
    (hint : IsConnected (interior M)) (hM : IsClosed M) (hden : M ⊆ closure (interior M)) :
    (∀ k, IsJordanCurve (j ⁻¹' C k)) ∧
      (∀ k, Disjoint (j '' inside (j ⁻¹' C k)) M) ∧
      (Pairwise fun k l => Disjoint (j '' cell (j ⁻¹' C k)) (j '' cell (j ⁻¹' C l))) ∧
      ∀ x ∉ M, ∃ k, x ∈ j '' inside (j ⁻¹' C k) := by
  set K : κ → Set ℂ := fun k => j ⁻¹' C k with hKdef
  have hCfr : ∀ k, C k ⊆ frontier M := fun k => hfr ▸ subset_iUnion C k
  have hCr : ∀ k, C k ⊆ range j := by
    intro k x hx
    rw [hjr, mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact (hCfr k hx).2 hq
  have hJ : ∀ k, IsJordanCurve (K k) := fun k => isJordanCurve_preimage hj.isEmbedding (hC k)
    (hCr k)
  have hins := fun k => disjoint_inside hj hjr hq (hJ k) (hCfr k) hint hden
  have hinN : ∀ k, Disjoint (inside (K k)) (j ⁻¹' M) := fun k =>
    disjoint_left.2 fun z hz hzN => disjoint_left.1 (hins k) ⟨z, hz, rfl⟩ hzN
  have hKN : ∀ k, K k ⊆ j ⁻¹' M := fun k z hz => hM.frontier_subset (hCfr k hz)
  refine ⟨hJ, hins, fun k l hkl => ?_, fun x hx => ?_⟩
  · exact (disjoint_image_iff hj.injective).2
      (disjoint_cell (hJ k) (hJ l) ((hdisj hkl).preimage j) (hKN k) (hKN l) (hinN k) (hinN l))
  · obtain ⟨z, rfl⟩ : x ∈ range j := by
      rw [hjr, mem_compl_iff, mem_singleton_iff]
      rintro rfl
      exact hx (interior_subset hq)
    obtain ⟨k, hk⟩ := exists_mem_inside hj hjr hq hJ hdisj hfr hM hden hinN hx
    exact ⟨k, z, hk, rfl⟩

/-- Between spheres a continuous injective map of a compact set maps its interior onto the
interior of the image. -/
theorem interior_image_eq [T2Space S'] (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (e' : S' ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {M : Set S} {g : S → S'}
    (hM : IsCompact M) (hg : ContinuousOn g M) (hinj : InjOn g M) :
    interior (g '' M) = g '' interior M := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨q, -⟩
  · simp
  have : Nonempty S := ⟨q⟩
  have hkc : ContinuousOn (invFunOn g M) (g '' M) := by
    refine continuousOn_iff_isClosed.2 fun F hF => ⟨g '' (F ∩ M),
      ((hM.inter_left hF).image_of_continuousOn (hg.mono inter_subset_right)).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨hyF, hy⟩
      exact ⟨⟨_, ⟨hyF, invFunOn_mem hy⟩, invFunOn_eq hy⟩, hy⟩
    · rintro ⟨⟨x, ⟨hxF, hxM⟩, rfl⟩, hy⟩
      exact ⟨by rwa [mem_preimage, hinj.leftInvOn_invFunOn hxM], hy⟩
  refine Subset.antisymm (fun y hy => ?_) (interior_maximal (image_mono interior_subset)
    (isOpen_image e e' isOpen_interior (hg.mono interior_subset) (hinj.mono interior_subset)))
  obtain ⟨x, hx, rfl⟩ := interior_subset hy
  refine ⟨x, interior_maximal ?_ (isOpen_image e' e isOpen_interior
    (hkc.mono interior_subset) ((invFunOn_injOn_image g M).mono interior_subset))
    ⟨g x, hy, hinj.leftInvOn_invFunOn hx⟩, rfl⟩
  rintro _ ⟨y, hy', rfl⟩
  exact invFunOn_mem (show y ∈ g '' M from interior_subset hy')

/-- A continuous injective map of the boundary of a disc onto that of another disc, both discs in
given copies of the plane, extends to the discs. -/
theorem exists_map_disc {j : ℂ → S} {j' : ℂ → S'} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') {C : Set S} {g : S → S'} (hJ : IsJordanCurve (j ⁻¹' C))
    (hJ' : IsJordanCurve (j' ⁻¹' (g '' C))) (hC : C ⊆ range j) (hgC : g '' C ⊆ range j')
    (hg : ContinuousOn g C) (hinj : InjOn g C) :
    ∃ H : S → S', ContinuousOn H (j '' cell (j ⁻¹' C)) ∧ InjOn H (j '' cell (j ⁻¹' C)) ∧
      H '' (j '' cell (j ⁻¹' C)) = j' '' cell (j' ⁻¹' (g '' C)) ∧ EqOn H g C := by
  have hj'j' : ∀ x ∈ C, j' (invFun j' (g x)) = g x := fun x hx =>
    invFun_eq (hgC (mem_image_of_mem g hx))
  obtain ⟨H, hHc, hHi, hHimg, hHe⟩ := Jordan.exists_homeomorph_cell hJ hJ'
    (h₀ := fun z => invFun j' (g (j z)))
    (hj'.isInducing.continuousOn_iff.2
      ((hg.comp hj.continuous.continuousOn fun _ hz => hz).congr fun z hz => hj'j' _ hz))
    (fun z hz w hw h => hj.injective (hinj hz hw
      (by rw [← hj'j' _ hz, ← hj'j' _ hw]; exact congrArg j' h)))
    (by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨j z, hz, (hj'j' _ hz).symm⟩
      · rintro ⟨x, hx, hxw⟩
        obtain ⟨z, rfl⟩ := hC hx
        exact ⟨z, hx, hj'.injective ((hj'j' _ hx).trans hxw)⟩)
  have hl : ∀ z, invFun j (j z) = z := leftInverse_invFun hj.injective
  refine ⟨fun x => j' (H (invFun j x)), hj'.continuous.comp_continuousOn
    (hHc.comp ((continuousOn_invFun hj.isEmbedding).mono (image_subset_range _ _))
      fun x hx => ?_), ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    rwa [hl]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    simp only [hl] at h
    rw [hHi hz hw (hj'.injective h)]
  · rw [← hHimg, image_image, image_image]
    exact image_congr' fun z => by simp only [hl]
  · intro x hx
    obtain ⟨z, rfl⟩ := hC hx
    change j' (H (invFun j (j z))) = g (j z)
    rw [hl, hHe hx]
    exact hj'j' _ hx

/-- A continuous injective map of a closed set and continuous injective maps of finitely many
disjoint closed sets that agree with it where they meet it glue to a homeomorphism, when the
images meet only there and the sets and their images cover both spaces. -/
theorem exists_homeomorph_glue [Finite κ] [CompactSpace S] [T2Space S'] {M : Set S}
    {Δ : κ → Set S} {Δ' : κ → Set S'} {g : S → S'} {H : κ → S → S'} (hM : IsClosed M)
    (hΔ : ∀ k, IsClosed (Δ k)) (hg : ContinuousOn g M) (hinj : InjOn g M)
    (hHc : ∀ k, ContinuousOn (H k) (Δ k)) (hHi : ∀ k, InjOn (H k) (Δ k))
    (hHimg : ∀ k, H k '' Δ k = Δ' k) (heq : ∀ k, EqOn (H k) g (Δ k ∩ M))
    (hd : Pairwise fun k l => Disjoint (Δ k) (Δ l))
    (hd' : Pairwise fun k l => Disjoint (Δ' k) (Δ' l))
    (hmeet : ∀ k, Δ' k ∩ g '' M ⊆ g '' (Δ k ∩ M)) (hcov : ∀ x ∉ M, ∃ k, x ∈ Δ k)
    (hcov' : ∀ y ∉ g '' M, ∃ k, y ∈ Δ' k) : ∃ h : S ≃ₜ S', EqOn h g M := by
  classical
  let h : S → S' := fun x => if hx : ∃ k, x ∈ Δ k then H hx.choose x else g x
  have hhΔ : ∀ k, EqOn h (H k) (Δ k) := fun k x hx => by
    have hx' : ∃ l, x ∈ Δ l := ⟨k, hx⟩
    obtain rfl : k = hx'.choose :=
      by_contra fun hne => disjoint_left.1 (hd hne) hx hx'.choose_spec
    exact dif_pos hx'
  have hhM : EqOn h g M := fun x hx => by
    by_cases hx' : ∃ k, x ∈ Δ k
    · obtain ⟨k, hk⟩ := hx'
      rw [hhΔ k hk]
      exact heq k ⟨hk, hx⟩
    · exact dif_neg hx'
  have hcont : Continuous h := by
    refine (locallyFinite_of_finite fun o : Option κ => o.elim M Δ).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : x ∈ M
      · exact ⟨none, hx⟩
      · obtain ⟨k, hk⟩ := hcov x hx
        exact ⟨some k, hk⟩
    · rintro (_ | k)
      · exact hM
      · exact hΔ k
    · rintro (_ | k)
      · exact hg.congr hhM
      · exact (hHc k).congr (hhΔ k)
  have hout : ∀ x, x ∈ M ∨ ∃ k, x ∈ Δ k ∧ h x ∈ Δ' k ∧ h x ∉ g '' M := by
    intro x
    refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨k, hk⟩ := hcov x hx
    have himg : h x ∈ Δ' k := by
      rw [hhΔ k hk]
      exact (hHimg k).subset (mem_image_of_mem _ hk)
    refine ⟨k, hk, himg, fun hxT => hx ?_⟩
    obtain ⟨x', hx', hxx'⟩ := hmeet k ⟨himg, hxT⟩
    rw [hHi k hk hx'.1 (by rw [← hhΔ k hk, heq k hx', hxx'])]
    exact hx'.2
  have hbij : Bijective h := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rcases hout x with hx | ⟨k, hxk, hxk', hxn⟩ <;> rcases hout y with hy | ⟨l, hyl, hyl', hyn⟩
      · rw [hhM hx, hhM hy] at hxy
        exact hinj hx hy hxy
      · exact absurd ⟨x, hx, (hhM hx).symm.trans hxy⟩ hyn
      · exact absurd ⟨y, hy, (hhM hy).symm.trans hxy.symm⟩ hxn
      · obtain rfl : k = l := by
          by_contra hne
          exact disjoint_left.1 (hd' hne) hxk' (hxy ▸ hyl')
        rw [hhΔ k hxk, hhΔ k hyl] at hxy
        exact hHi k hxk hyl hxy
    · by_cases hy : y ∈ g '' M
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hhM hx⟩
      · obtain ⟨k, hk⟩ := hcov' y hy
        rw [← hHimg k] at hk
        obtain ⟨x, hx, rfl⟩ := hk
        exact ⟨x, hhΔ k hx⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hbij), hhM⟩

/-- **Extension of an embedding of a region of the sphere.** A continuous injective map on a
closed region with connected dense interior, bounded by finitely many disjoint simple closed
curves, from one sphere into another is the restriction of a homeomorphism. -/
theorem exists_homeomorph_eqOn [Finite κ]
    (hS : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hS' : Nonempty (S' ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {M : Set S} {C : κ → Set S} {g : S → S'} (hM : IsClosed M)
    (hC : ∀ k, Surface.IsSimpleClosedCurve (C k))
    (hdisj : Pairwise fun k l => Disjoint (C k) (C l)) (hfr : frontier M = ⋃ k, C k)
    (hint : IsConnected (interior M)) (hden : M ⊆ closure (interior M))
    (hg : ContinuousOn g M) (hinj : InjOn g M) : ∃ h : S ≃ₜ S', EqOn h g M := by
  obtain ⟨e⟩ := hS
  obtain ⟨e'⟩ := hS'
  have : T2Space S := e.symm.t2Space
  have : T2Space S' := e'.symm.t2Space
  have : CompactSpace S := e.symm.compactSpace
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : PreconnectedSpace S :=
    ⟨by simpa using isPreconnected_range e.symm.continuous⟩
  have : PreconnectedSpace S' :=
    ⟨by simpa using isPreconnected_range e'.symm.continuous⟩
  have hT : IsClosed (g '' M) := (hM.isCompact.image_of_continuousOn hg).isClosed
  obtain ⟨q, hq⟩ := hint.nonempty
  have : Nonempty S := ⟨q⟩
  have hintT := interior_image_eq e e' hM.isCompact hg hinj
  have hfrT : frontier (g '' M) = ⋃ k, g '' C k := by
    rw [frontier, hT.closure_eq, hintT, ← hinj.image_sdiff_subset interior_subset, ← image_iUnion,
      ← hfr, frontier, hM.closure_eq]
  have hCM : ∀ k, C k ⊆ M := fun k => ((subset_iUnion C k).trans hfr.symm.subset).trans
    hM.frontier_subset
  have hgq : g q ∈ interior (g '' M) := hintT ▸ mem_image_of_mem g hq
  obtain ⟨j, hj, hjr⟩ := exists_isOpenEmbedding_range_eq_compl e q
  obtain ⟨j', hj', hj'r⟩ := exists_isOpenEmbedding_range_eq_compl e' (g q)
  obtain ⟨hJ, hins, hd, hcov⟩ := complement_eq_insides hj hjr hq hC hdisj hfr hint hM hden
  obtain ⟨hJ', hins', hd', hcov'⟩ := complement_eq_insides (C := fun k => g '' C k) hj' hj'r hgq
    (fun k => by
      obtain ⟨γ, hγ, hγr⟩ := hC k
      have hγM : ∀ t, γ t ∈ M := fun t => hCM k (hγr ▸ mem_range_self t)
      exact ⟨fun t => g (γ t), ((hg.comp_continuous hγ.continuous hγM).isClosedEmbedding
        fun t u h => hγ.injective (hinj (hγM t) (hγM u) h)).isEmbedding,
        by rw [← hγr, ← range_comp]; rfl⟩)
    (fun k l hkl => (disjoint_image_image fun x hx y hy h =>
      disjoint_left.1 (hdisj hkl) hx (hinj (hCM k hx) (hCM l hy) h ▸ hy)))
    hfrT (hintT ▸ hint.image g (hg.mono interior_subset)) hT (by
      rw [hintT]
      refine (image_mono hden).trans
        ((hg.mono ?_).image_closure)
      exact hM.closure_subset_iff.2 interior_subset)
  have hjj : ∀ k, j '' (j ⁻¹' C k) = C k := fun k => image_preimage_eq_of_subset fun x hx => by
    rw [hjr, mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact ((hfr.symm.subset (mem_iUnion_of_mem k hx) : x ∈ frontier M)).2 hq
  have hj'j' : ∀ k, ∀ x ∈ C k, j' (invFun j' (g x)) = g x := fun k x hx => invFun_eq <| by
    change g x ∈ range j'
    rw [hj'r, mem_compl_iff, mem_singleton_iff]
    intro h
    have hf : g x ∈ frontier (g '' M) := hfrT ▸ mem_iUnion_of_mem k (mem_image_of_mem g hx)
    exact hf.2 (h ▸ hgq)
  have hex := fun k => exists_map_disc hj hj' (hJ k) (hJ' k)
    ((hjj k).symm.subset.trans (image_subset_range _ _))
    (fun y ⟨x, hx, hxy⟩ => hxy ▸ ⟨_, hj'j' k x hx⟩)
    (hg.mono (hCM k)) (hinj.mono (hCM k))
  choose H hHc hHi hHimg hHe using hex
  refine exists_homeomorph_glue hM (fun k => ((hJ k).isCompact_cell.image hj.continuous).isClosed)
    hg hinj hHc hHi hHimg (fun k x hx => ?_) hd hd' (fun k y hy => ?_)
    (fun x hx => (hcov x hx).imp fun k hk => image_mono (Jordan.inside_subset_cell _) hk)
    (fun y hy => (hcov' y hy).imp fun k hk => image_mono (Jordan.inside_subset_cell _) hk)
  · obtain ⟨⟨z, hz | hz, rfl⟩, hzM⟩ := hx
    · exact absurd hzM (disjoint_left.1 (hins k) ⟨z, hz, rfl⟩)
    · exact hHe k hz
  · obtain ⟨⟨w, hw | hw, rfl⟩, hyT⟩ := hy
    · exact absurd hyT (disjoint_left.1 (hins' k) ⟨w, hw, rfl⟩)
    · obtain ⟨x, hx, hxw⟩ := hw
      obtain ⟨z, hz, rfl⟩ := (hjj k).symm.subset hx
      exact ⟨j z, ⟨⟨z, Or.inr hz, rfl⟩, hCM k hx⟩, hxw⟩

end LatticeConjectures.SphereExtension
