/-
Links of a marked surface under inclusions of marked surfaces.
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Skein.MullerFunctoriality
import Canon.Skein.ReducedSkein

/-!
# Links of a marked surface under inclusions

An inclusion of marked surfaces that keeps the marked boundary components on the boundary, without
further marked points, carries links to links and respects isotopy, the skein relations, stacking
and arcs parallel to the boundary.

The skein relations and stacking keep the ends of the links, so the skein algebra projects onto the
subalgebra of the links without ends.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Published2.MarkedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'} {B : Set F} {B' : Set F'}
  {j : F → F'} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An end of a rectangle lies over one component of the boundary. -/
theorem fst_mem_connectedComponentIn (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (k : Fin m)
    {p q : ℝ × ℝ} (hp : p ∈ bandRect) (hq : q ∈ bandRect) (h : p.1 = q.1)
    (h01 : p.1 = 0 ∨ p.1 = 1) :
    (a k q).1 ∈ connectedComponentIn (I.boundary F) (a k p).1 := by
  have hr {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (p.1, s) ∈ bandRect := ⟨hp.1, hs⟩
  have hU : IsPreconnected ((fun s => (a k (p.1, s)).1) '' Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn
      ((hc.2.1 k).continuousOn.comp (by fun_prop) fun s hs => hr hs))
  refine hU.subset_connectedComponentIn ⟨p.2, hp.2, rfl⟩ ?_ ⟨q.2, hq.2, by rw [h]⟩
  rintro _ ⟨s, hs, rfl⟩
  exact TangleStack.mem_boundary_prod_real_iff.1 ((hc.2.2.2.2.1 k _ (hr hs)).2 h01)

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The projection of the skein algebra that keeps the links without ends and drops the others. It
drops the links with an arc parallel to the boundary. -/
theorem exists_algHom_closedPart (o : Manifold.Orientation I F) (B : Set F) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ π : MarkedSkeinModule o B R A →ₐ[R] MarkedSkeinModule o B R A,
      (∀ L : MarkedLink I B, π (MarkedSkeinModule.mk o R A L) =
        if Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) then MarkedSkeinModule.mk o R A L
        else 0) ∧ ∀ x ∈ boundaryParallelIdeal o B R A, π x = 0 := by
  obtain ⟨π, hπ⟩ := MarkedSkeinModule.exists_lift o R A
    (fun L : MarkedLink I B => if Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ))
      then MarkedSkeinModule.mk o R A L else 0)
    (fun L K hLK => by
      simp only [hLK.disjoint_boundary_iff]
      exact if_congr Iff.rfl (congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q (1 : R)))
        (Quot.sound hLK)) rfl)
    (fun Lp L0 Li h => by
      obtain ⟨e0, ei⟩ := h.inter_boundary_eq
      simp only [disjoint_iff_inter_eq_empty, e0, ei]
      split_ifs
      · exact MarkedSkeinModule.mk_skeinTriple o R A h
      · simp)
    (fun L K h => by
      simp only [disjoint_iff_inter_eq_empty, h.inter_boundary_eq]
      split_ifs
      · exact (MarkedSkeinModule.mk_trivialUnion o R A h).trans (neg_smul _ _).symm
      · simp)
  have hmul : ∀ x y, π (x * y) = π x * π y := by
    refine (LinearMap.map_mul_iff π).2 (LinearMap.ext_on_range
      (MarkedSkeinModule.span_range_mk o R A) fun L => LinearMap.ext_on_range
        (MarkedSkeinModule.span_range_mk o R A) fun K => ?_)
    change π (MarkedSkeinModule.mk o R A L * MarkedSkeinModule.mk o R A K) =
      π (MarkedSkeinModule.mk o R A L) * π (MarkedSkeinModule.mk o R A K)
    have key : Disjoint (L.stack K).1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) ↔
        Disjoint L.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) ∧
          Disjoint K.1 ((I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) := by
      simp only [disjoint_left, TangleStack.mem_boundary_prod_real_iff]
      refine ⟨fun h => ⟨fun p hp => @h (Prod.map id _ p) (Or.inr ⟨p, hp, rfl⟩),
        fun p hp => @h (Prod.map id _ p) (Or.inl ⟨p, hp, rfl⟩)⟩, ?_⟩
      rintro ⟨h1, h2⟩ _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [@h2 p hp, @h1 p hp]
    rw [MarkedSkeinModule.mk_mul_mk, hπ, hπ, hπ]
    simp only [key]
    split_ifs <;> simp_all [MarkedSkeinModule.mk_mul_mk]
  refine ⟨AlgHom.ofLinearMap π ((hπ _).trans (if_pos (empty_disjoint _))) hmul, hπ, fun x hx => ?_⟩
  exact (Submodule.span_le (p := LinearMap.ker π)).2 (by
    rintro _ ⟨L, hL, rfl⟩
    exact (hπ L).trans (if_neg fun h => hL.inter_boundary_nonempty.ne_empty
      (disjoint_iff_inter_eq_empty.1 h))) hx

variable (h : IsMarkedInclusion o o' B B' j)

include h

/-- The thickened inclusion preserves the orientations. -/
theorem preserves_prodMap : (thickenedOrientation o).Preserves (thickenedOrientation o')
    (Prod.map j (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap h.preserves
    (fun x => Manifold.Orientation.preservesAt_id _ x)
    (h.contMDiff.mdifferentiable (by simp)) mdifferentiable_id

/-- A system of bands whose ends stay on the boundary goes to a system of bands. -/
theorem isBandSystem_comp (hc : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hj : ∀ k, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → j (a k p).1 ∈ I'.boundary F') :
    IsBandSystem (I'.prod 𝓘(ℝ, ℝ)) (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    h.contMDiff.prodMap contMDiff_id
  have hi : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    h.injective.prodMap Function.injective_id
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1.comp_of_preserves hs hi (preserves_prodMap h), fun k => hs.comp_contMDiffOn (h2 k),
    fun k p hp => ?_, fun k k' p hp p' hp' e => h4 k k' p hp p' hp' (hi e), fun k p hp =>
    ⟨fun hpb => (h5 k p hp).1 (mem_boundary_of_prodMap_mem_boundary h.contMDiff h.preserves hpb),
      fun h01 => TangleStack.mem_boundary_prod_real_iff.2 (hj k p hp h01)⟩, ?_⟩
  · rw [mfderiv_comp_mfderivWithin p (hs.mdifferentiableAt (by simp))
      (((h2 k).mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_of_preserves (preserves_prodMap h) _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff hi).2 h6

variable (hb : ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b,
  j x ∈ I'.boundary F' ∧ (j x ∈ B' → x ∈ B))

include hb

/-- A parametrised link goes to a parametrised link. -/
theorem isMarkedLinkParam_comp (hc : IsMarkedLinkParam I B c a) :
    IsMarkedLinkParam I' B' (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hend : ∀ k, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
      j (a k p).1 ∈ I'.boundary F' ∧ (j (a k p).1 ∈ B' → (a k p).1 ∈ B) := fun k p hp h01 => by
    obtain ⟨q, ⟨hq, hqp, hqB⟩, -⟩ := h3 k p.1 h01
    exact hb _ hqB _ (fst_mem_connectedComponentIn h1 k hq hp hqp (hqp ▸ h01))
  refine ⟨isBandSystem_comp h h1 fun k p hp h01 => (hend k p hp h01).1,
    fun k p hp q hq hpq ht => h2 k p hp q hq hpq ht, fun k t ht => ?_, fun k => ?_⟩
  · obtain ⟨p, ⟨hp, rfl, hpB⟩, hu⟩ := h3 k t ht
    exact ⟨p, ⟨hp, rfl, h.mapsTo _ hpB⟩, fun q hq => hu q ⟨hq.1, hq.2.1,
      (hend k q hq.1 (hq.2.1 ▸ ht)).2 hq.2.2⟩⟩
  · obtain ⟨G, hG, hsys, hends, hzero, hflat⟩ := h4 k
    have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
      h.contMDiff.prodMap contMDiff_id
    refine ⟨fun u l => Prod.map j (id : ℝ → ℝ) ∘ G u l, ⟨fun i => i.elim0,
      fun l => hs.comp_contMDiffOn (hG.2 l)⟩, fun u hu => ?_,
      fun u hu p hp hp' => congrArg (Prod.map j (id : ℝ → ℝ)) (hends u hu p hp hp'),
      fun p hp => congrArg (Prod.map j (id : ℝ → ℝ)) (hzero p hp), fun p hp => ?_⟩
    · convert isBandSystem_comp h (hsys u hu) fun l p hp h01 => ?_
      rw [Subsingleton.elim l 0, hends u hu p hp h01]
      exact (hend k p hp h01).1
    · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => (G 1 0 q).1) bandRect :=
        contMDiff_fst.comp_contMDiffOn ((hsys 1 ⟨zero_le_one, le_rfl⟩).2.1 0)
      change Function.Injective (mfderivWithin _ _ (j ∘ fun q => (G 1 0 q).1) bandRect p)
      rw [mfderiv_comp_mfderivWithin p (h.contMDiff.mdifferentiableAt (by simp))
        ((hsm.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
      exact (injective_mfderiv_of_preserves h.preserves _).comp (hflat p hp)

/-- The image of a link is a link. -/
theorem isMarkedLink_image {L : Set (F × ℝ)} (hL : IsMarkedLink I B L) :
    IsMarkedLink I' B' (Prod.map j (id : ℝ → ℝ) '' L) := by
  obtain ⟨n, m, c, a, hc, rfl⟩ := hL
  exact ⟨n, m, _, _, isMarkedLinkParam_comp h hb hc, (TangleStack.bandSystemSet_comp _ c a).symm⟩

/-- Isotopic links have isotopic images. -/
theorem isotopicB_image {L K : MarkedLink I B} (hLK : L.IsotopicB K) {L' K' : MarkedLink I' B'}
    (hL : L'.1 = Prod.map j (id : ℝ → ℝ) '' L.1) (hK : K'.1 = Prod.map j (id : ℝ → ℝ) '' K.1) :
    L'.IsotopicB K' := by
  have hs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    h.contMDiff.prodMap contMDiff_id
  obtain ⟨n, m, c, a, hsm, hpar, h0, h1⟩ := hLK
  exact ⟨n, m, fun u i => Prod.map j (id : ℝ → ℝ) ∘ c u i,
    fun u k => Prod.map j (id : ℝ → ℝ) ∘ a u k,
    ⟨fun i => hs.comp (hsm.1 i), fun k => hs.comp_contMDiffOn (hsm.2 k)⟩,
    fun u hu => isMarkedLinkParam_comp h hb (hpar u hu),
    by rw [hL, h0, TangleStack.bandSystemSet_comp], by rw [hK, h1, TangleStack.bandSystemSet_comp]⟩

/-- A skein triple goes to a skein triple. -/
theorem isSkeinTriple_image {Lp L0 Li : MarkedLink I B} (hL : MarkedLink.IsSkeinTriple o Lp L0 Li)
    {Kp K0 Ki : MarkedLink I' B'} (hp : Kp.1 = Prod.map j (id : ℝ → ℝ) '' Lp.1)
    (h0 : K0.1 = Prod.map j (id : ℝ → ℝ) '' L0.1) (hi : Ki.1 = Prod.map j (id : ℝ → ℝ) '' Li.1) :
    MarkedLink.IsSkeinTriple o' Kp K0 Ki := by
  have hinj : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    h.injective.prodMap Function.injective_id
  obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hLp, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := hL
  have himg : (Prod.map j (id : ℝ → ℝ) ∘ φ) '' standardBall =
      Prod.map j (id : ℝ → ℝ) '' (φ '' standardBall) := image_comp _ _ _
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ,
    hφ.comp (h.contMDiff.prodMap contMDiff_id) hinj (preserves_prodMap h),
    ⟨n, m, _, _, isMarkedLinkParam_comp h hb hc, by rw [hp, hLp, TangleStack.bandSystemSet_comp],
      ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hover.imp (fun ⟨i, t, r, e, hr, he, hs⟩ => ⟨i, t, r, e, hr, he, fun t ht s hs' =>
        congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs')⟩)
      fun ⟨k, t, r, e, hr, he, hs⟩ => ⟨k, t, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs').2.2⟩⟩
  · exact hunder.imp (fun ⟨i, t, r, e, hr, he, hs⟩ => ⟨i, t, r, e, hr, he, fun t ht s hs' =>
        congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs')⟩)
      fun ⟨k, t, r, e, hr, he, hs⟩ => ⟨k, t, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1,
          congrArg (Prod.map j (id : ℝ → ℝ)) (hs t ht s hs').2.2⟩⟩
  · rw [hp, himg, ← image_inter hinj, h1, image_comp]
  · rw [h0, himg, ← image_inter hinj, h2, image_comp]
  · rw [hi, himg, ← image_inter hinj, h3, image_comp]
  · rw [hp, h0, himg, ← image_sdiff hinj, ← image_sdiff hinj, h4]
  · rw [hp, hi, himg, ← image_sdiff hinj, ← image_sdiff hinj, h5]

omit hb in
/-- The union with a trivial framed knot goes to a union with a trivial framed knot. -/
theorem isTrivialUnion_image {L K : MarkedLink I B} (hLK : MarkedLink.IsTrivialUnion o L K)
    {L' K' : MarkedLink I' B'} (hL : L'.1 = Prod.map j (id : ℝ → ℝ) '' L.1)
    (hK : K'.1 = Prod.map j (id : ℝ → ℝ) '' K.1) : MarkedLink.IsTrivialUnion o' L' K' := by
  have hinj : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    h.injective.prodMap Function.injective_id
  obtain ⟨φ, hφ, hd, e⟩ := hLK
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ φ,
    hφ.comp (h.contMDiff.prodMap contMDiff_id) hinj (preserves_prodMap h), ?_, ?_⟩
  · rw [hL, image_comp]
    exact (disjoint_image_iff hinj).2 hd
  · rw [hK, hL, e, image_union, image_comp]

/-- An arc parallel to the boundary goes to an arc parallel to the boundary. -/
theorem hasBoundaryParallelArc_image {L : MarkedLink I B} (hL : L.HasBoundaryParallelArc)
    {K : MarkedLink I' B'} (hK : K.1 = Prod.map j (id : ℝ → ℝ) '' L.1) :
    K.HasBoundaryParallelArc := by
  have hinj : Function.Injective (Prod.map j (id : ℝ → ℝ)) :=
    h.injective.prodMap Function.injective_id
  obtain ⟨n, m, c, a, hc, hLc, k, e, g, he, hcont, hg, hedge, hwall, hmeet⟩ := hL
  refine ⟨n, m, _, _, isMarkedLinkParam_comp h hb hc,
    by rw [hK, hLc, TangleStack.bandSystemSet_comp], k, e, Prod.map j (id : ℝ → ℝ) ∘ g, he,
    (h.contMDiff.continuous.prodMap continuous_id).comp_continuousOn hcont, hinj.comp_injOn hg,
    fun t ht => congrArg (Prod.map j (id : ℝ → ℝ)) (hedge t ht), fun p hp h01 => ?_, ?_⟩
  · let U : Set (ℝ × ℝ) := ({0} ×ˢ Icc 0 1 ∪ Icc 0 1 ×ˢ {1}) ∪ {1} ×ˢ Icc 0 1
    have hU : IsPreconnected U :=
      ((isPreconnected_singleton.prod isPreconnected_Icc).union (0, 1) (by simp) (by simp)
        (isPreconnected_Icc.prod isPreconnected_singleton)).union (1, 1) (by simp) (by simp)
        (isPreconnected_singleton.prod isPreconnected_Icc)
    have hUs : ∀ p ∈ U, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1) := by
      rintro ⟨s, t⟩ hp
      simp only [U, mem_union, mem_prod, mem_singleton_iff, mem_Icc] at hp ⊢
      rcases hp with (⟨rfl, h⟩ | ⟨h, rfl⟩) | ⟨rfl, h⟩ <;> simp [h]
    have h0 : ((0 : ℝ), e) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, abs_le.1 he.le⟩
    obtain ⟨q, ⟨hq, hq0, hqB⟩, -⟩ := hc.2.2.1 k 0 (Or.inl rfl)
    have hgq := fst_mem_connectedComponentIn hc.1 k hq h0 hq0 (Or.inl hq0)
    refine TangleStack.mem_boundary_prod_real_iff.2 (hb _ hqB _ ?_).1
    rw [connectedComponentIn_eq hgq]
    refine (hU.image (fun p => (g p).1) (continuous_fst.comp_continuousOn
      (hcont.mono fun p hp => (hUs p hp).1))).subset_connectedComponentIn
      ⟨(0, 0), by simp [U], congrArg Prod.fst (hedge 0 ⟨le_rfl, zero_le_one⟩)⟩ ?_ ⟨p, ?_, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact TangleStack.mem_boundary_prod_real_iff.1 (hwall p (hUs p hp).1 (hUs p hp).2)
    · obtain ⟨s, t⟩ := p
      simp only [U, mem_union, mem_prod, mem_singleton_iff]
      rcases h01 with rfl | rfl | rfl
      exacts [Or.inl (Or.inl ⟨rfl, hp.2⟩), Or.inr ⟨rfl, hp.2⟩, Or.inl (Or.inr ⟨hp.1, rfl⟩)]
  · rw [hK, image_comp, ← image_inter hinj, hmeet, image_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The homomorphism of skein algebras given by the images of the links. It sends the links with an
arc parallel to the boundary to links with such an arc. -/
theorem exists_algHom_image (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ φ : MarkedSkeinModule o B R A →ₐ[R] MarkedSkeinModule o' B' R A,
      (∀ (L : MarkedLink I B) (K : MarkedLink I' B'), K.1 = Prod.map j (id : ℝ → ℝ) '' L.1 →
        φ (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o' R A K) ∧
      boundaryParallelIdeal o B R A ≤ (boundaryParallelIdeal o' B' R A).comap φ := by
  let f (L : MarkedLink I B) : MarkedLink I' B' := ⟨_, isMarkedLink_image h hb L.2⟩
  obtain ⟨φ, hφ⟩ := MarkedSkeinModule.exists_lift o R A (fun L => MarkedSkeinModule.mk o' R A (f L))
    (fun L K hLK => congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q (1 : R)))
      (Quot.sound (isotopicB_image h hb hLK (L' := f L) (K' := f K) rfl rfl)))
    (fun Lp L0 Li hL => MarkedSkeinModule.mk_skeinTriple o' R A
      (isSkeinTriple_image h hb hL (Kp := f Lp) (K0 := f L0) (Ki := f Li) rfl rfl rfl))
    fun L K hLK => (MarkedSkeinModule.mk_trivialUnion o' R A
      (isTrivialUnion_image h hLK (L' := f L) (K' := f K) rfl rfl)).trans (neg_smul _ _).symm
  have hφ' (L : MarkedLink I B) (K : MarkedLink I' B') (hK : K.1 = Prod.map j (id : ℝ → ℝ) '' L.1) :
      φ (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o' R A K :=
    (hφ L).trans (congrArg _ (Subtype.ext hK.symm))
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    refine (LinearMap.map_mul_iff φ).2 (LinearMap.ext_on_range
      (MarkedSkeinModule.span_range_mk o R A) fun L => LinearMap.ext_on_range
        (MarkedSkeinModule.span_range_mk o R A) fun K => ?_)
    change φ (MarkedSkeinModule.mk o R A L * MarkedSkeinModule.mk o R A K) =
      φ (MarkedSkeinModule.mk o R A L) * φ (MarkedSkeinModule.mk o R A K)
    rw [MarkedSkeinModule.mk_mul_mk, hφ L, hφ K, MarkedSkeinModule.mk_mul_mk]
    refine hφ' _ _ ?_
    change Prod.map id _ '' (Prod.map j id '' _) ∪ Prod.map id _ '' (Prod.map j id '' _) =
      Prod.map j (id : ℝ → ℝ) '' (_ ∪ _)
    simp only [image_union, image_image]
    rfl
  refine ⟨AlgHom.ofLinearMap φ (hφ' _ (MarkedLink.empty I' B') (image_empty _).symm) hmul, hφ', ?_⟩
  exact fun x hx => (Submodule.span_le (p := (boundaryParallelSubmodule o' B' R A).comap φ)).2 (by
    rintro _ ⟨L, hL, rfl⟩
    exact Submodule.subset_span ⟨f L, hasBoundaryParallelArc_image h hb hL rfl, hφ L⟩) hx

end Published2.MarkedSkein
