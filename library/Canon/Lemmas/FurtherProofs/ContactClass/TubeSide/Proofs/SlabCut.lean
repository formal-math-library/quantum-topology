/-
A weak compression body cut along a given slab.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.Slab

/-!
# The body cut along a given slab

A weak compression body cut along a given slab whose middle rim is its first circle is a weak
compression body with one circle less, if the circle does not separate the surface.  The loop
theorem finds such a slab near the circle; here the slab is given.

Route: the body retracts onto the cut body by contracting the two halves of the slab to their faces
and running the middle along a path in the new surface, so loops, discs, annuli and extensions pass
to it.

## Main result

* `FloerTheory.BorderedUniqueness.IsWeakCompressionBody.cut`
-/

open Set Metric Topology BorderedFloer Surface
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {n : ℕ} {W S : Set M} {l : Fin 2 → Circle → M}

/-- **Cutting along a slab.** The body cut along a slab that meets the surface in its rim, a band
round the first circle, is a weak body with the remaining circles if the first does not separate
the surface. -/
theorem IsWeakCompressionBody.cut {a : Fin (n + 1) → Circle → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ (n + 1) W S a l)
    (hconn : IsConnected (S \ range (a 0)))
    {E : closedBall (0 : ℂ) 1 × ℝ → ↥W} (hE : IsOpenEmbedding E)
    (hEbd : ∀ p, (E p : M) ∉ (𝓡∂ 3).boundary M) (hES : ∀ p, (E p : M) ∈ S ↔ ‖(p.1 : ℂ)‖ = 1)
    (hE0 : (range fun u : Circle => (E (Circle.toClosedBall u, 0) : M)) = range (a 0))
    (hEa : ∀ (i : Fin n) p, (E p : M) ∉ range (a i.succ))
    (hEl : ∀ s p, (E p : M) ∉ range (l s)) :
    IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ n (cutBody W fun w => E (w.1, w.2))
      (cutSurface S fun w => E (w.1, w.2)) (fun i => a i.succ) l := by
  classical
  set bd := (𝓡∂ 3).boundary M
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 h.isCompact
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1 h.isConnected
  have hB : ∀ x : W, x ∈ TopManifold.boundary 3 ↥W ↔ (x : M) ∈ S ∪ bd := fun x => by
    rw [← h.boundary_eq, Subtype.val_injective.mem_set_image]
  let e : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M := fun w => (E (w.1, w.2) : M)
  change IsWeakCompressionBody bd φ n (cutBody W e) (cutSurface S e) (fun i => a i.succ) l
  set T : Set ↥W := E '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  have heT : e '' {w | |(w.2 : ℝ)| < 1} = Subtype.val '' T := Subset.antisymm
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, ⟨_, ⟨mem_univ _, abs_lt.1 (show |(w.2 : ℝ)| < 1 from hw)⟩,
      rfl⟩, rfl⟩)
    (by rintro _ ⟨_, ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
        exact ⟨(z, ⟨t, Ioo_subset_Icc_self ht⟩), abs_lt.2 ht, rfl⟩)
  have heF : e '' {w | |(w.2 : ℝ)| = 1} =
      {x | ∃ z, ∃ s : ℝ, |s| = 1 ∧ (E (z, s) : M) = x} := Subset.antisymm
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨_, _, hw, rfl⟩)
    (by rintro _ ⟨z, s, hs, rfl⟩; exact ⟨(z, ⟨s, abs_le.1 hs.le⟩), hs, rfl⟩)
  have hface : ∀ z (s : ℝ), |s| = 1 → E (z, s) ∉ T := by
    rintro z s hs ⟨p, ⟨-, hp⟩, hpe⟩
    rw [hE.injective hpe] at hp
    exact absurd hs (abs_lt.2 hp).ne
  have hW' : cutBody W e = Subtype.val '' Tᶜ := by
    rw [cutBody, heT]
    ext x
    exact ⟨fun hx => ⟨⟨x, hx.1⟩, fun hxT => hx.2 ⟨_, hxT, rfl⟩, rfl⟩,
      by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, fun ⟨y', hy', he⟩ => hy (Subtype.ext he ▸ hy')⟩⟩
  set S' := cutSurface S e with hS'def
  have hS' : ∀ x : M, x ∈ S' ↔
      (x ∈ S ∧ x ∉ Subtype.val '' T) ∨ ∃ z, ∃ s : ℝ, |s| = 1 ∧ (E (z, s) : M) = x := fun x => by
    rw [hS'def, cutSurface, heT, heF]
    rfl
  have hS'W : ∀ x ∈ S', ∃ y : W, y ∉ T ∧ (y : M) = x := fun x hx => by
    rcases (hS' x).1 hx with ⟨hxS, hxT⟩ | ⟨z, s, hs, rfl⟩
    · exact ⟨⟨x, h.subset hxS⟩, fun h' => hxT ⟨_, h', rfl⟩, rfl⟩
    · exact ⟨_, hface z s hs, rfl⟩
  have hsub' : S' ⊆ cutBody W e := fun x hx => hW'.ge (by
    obtain ⟨y, hy, rfl⟩ := hS'W x hx
    exact mem_image_of_mem _ hy)
  -- the band on the surface
  let tc : Circle → closedBall (0 : ℂ) 1 := Circle.toClosedBall
  have htc : IsClosedEmbedding tc := Continuous.isClosedEmbedding (by fun_prop) fun u v huv =>
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) huv)
  have hbandS : ∀ p : Circle × ℝ, (E (tc p.1, p.2) : M) ∈ S := fun p =>
    (hES _).2 (Circle.norm_coe p.1)
  let βS : Circle × ℝ → ↥S := fun p => ⟨E (tc p.1, p.2), hbandS p⟩
  have hrimpt : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ u, tc u = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  have hβS : IsOpenEmbedding βS := by
    refine ⟨(IsEmbedding.subtypeVal.comp
      (hE.isEmbedding.comp (htc.isEmbedding.prodMap IsEmbedding.id))).codRestrict _ hbandS, ?_⟩
    have : range βS = inclusion h.subset ⁻¹' range E := by
      ext x
      refine ⟨fun ⟨p, hp⟩ => ⟨(tc p.1, p.2), Subtype.ext (congrArg Subtype.val hp :)⟩,
        fun ⟨⟨z, t⟩, hx⟩ => ?_⟩
      obtain ⟨u, rfl⟩ := hrimpt z ((hES (z, t)).1 ((congrArg Subtype.val hx).symm ▸ x.2))
      exact ⟨(u, t), Subtype.ext (congrArg Subtype.val hx :)⟩
    rw [this]
    exact hE.isOpen_range.preimage (continuous_inclusion h.subset)
  have hβST : ∀ x : S, inclusion h.subset x ∈ T ↔ x ∈ βS '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun x => by
    constructor
    · rintro ⟨⟨z, t⟩, ht, hx⟩
      obtain ⟨u, rfl⟩ := hrimpt z ((hES (z, t)).1 ((congrArg Subtype.val hx).symm ▸ x.2))
      exact ⟨(u, t), ⟨mem_univ _, ht.2⟩, Subtype.ext (congrArg Subtype.val hx :)⟩
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      exact ⟨_, ⟨mem_univ _, ht.2⟩, Subtype.ext rfl⟩
  have hcore : IsConnected (range fun u : Circle => βS (u, 0))ᶜ := by
    have himg : (Subtype.val : S → M) '' (range fun u : Circle => βS (u, 0))ᶜ =
        S \ range (a 0) := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, ← range_comp]
      exact congrArg (S \ ·) hE0
    refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hconn.isPreconnected)⟩
    obtain ⟨y, hy, -⟩ := himg.ge hconn.nonempty.some_mem
    exact ⟨y, hy⟩
  obtain ⟨k, hk, hQ₀⟩ := isOfType_compl_band h.isOfType hβS hcore
  obtain rfl : k = n + 1 := by omega
  -- the new surface
  set Q : Set M := S \ Subtype.val '' T
  let hQe : ↥(βS '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ ≃ₜ ↥Q :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, fun ⟨w, hw, hwy⟩ => hy ((hβST y).1 (by
          rwa [show inclusion h.subset y = w from Subtype.ext hwy.symm]))⟩
      · rintro ⟨hxS, hxT⟩
        exact ⟨⟨x, hxS⟩, fun hy => hxT ⟨_, (hβST _).2 hy, rfl⟩, rfl⟩))
  let sd : Fin 2 → ℝ := ![-1, 1]
  have hsd : ∀ i, |sd i| = 1 := fun i => by fin_cases i <;> simp [sd]
  let d : Fin 2 → C(closedBall (0 : ℂ) 1, M) := fun i =>
    ⟨fun z => E (z, sd i), continuous_subtype_val.comp (hE.continuous.comp (by fun_prop))⟩
  have hS'type : IsOfType ↥S' (n + 1) 0 0 := by
    have hd := isOfType_two_caps (hQ₀.of_homeomorph hQe) d
      (fun i z z' hzz => (Prod.ext_iff.1 (hE.injective (Subtype.ext hzz))).1)
      (fun i j hij => disjoint_left.2 fun x ⟨z, hz⟩ ⟨w, hw⟩ => hij (by
        have h2 := (Prod.ext_iff.1 (hE.injective (Subtype.ext (hz.trans hw.symm)))).2
        fin_cases i <;> fin_cases j <;> simp [sd] at h2 ⊢ <;> linarith))
      (fun i z => ⟨fun hq => (hES _).1 hq.1,
        fun hz => ⟨(hES _).2 hz, fun ⟨w, hw, hwe⟩ =>
          hface z _ (hsd i) (Subtype.ext hwe ▸ hw)⟩⟩)
      (fun i z hq => by
        obtain ⟨u, rfl⟩ := hrimpt z ((hES _).1 hq.1)
        have hq' : βS (u, sd i) ∈ (βS '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := fun h' =>
          hface (tc u) _ (hsd i) ((hβST (βS (u, sd i))).2 h' :)
        rw [← show hQe ⟨_, hq'⟩ = (⟨_, hq⟩ : Q) from Subtype.ext rfl, isPlanarAt_homeomorph_iff]
        refine not_isPlanarAt_of_mem_closure_compl hq' (h.isOfType.isPlanarAt_of_closed _) ?_
        rw [compl_compl]
        refine image_closure_subset_closure_image hβS.continuous ⟨(u, sd i), ?_, rfl⟩
        rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
        exact ⟨mem_univ _, abs_le.1 (hsd i).le⟩)
    refine hd.of_homeomorph (Homeomorph.setCongr ?_)
    ext x
    rw [hS', mem_union, mem_iUnion]
    refine or_congr Iff.rfl ⟨fun ⟨i, z, hz⟩ => ⟨z, _, hsd i, hz⟩, fun ⟨z, s, hs, hz⟩ => ?_⟩
    rcases (abs_eq zero_le_one).1 hs with rfl | rfl
    exacts [⟨1, z, hz⟩, ⟨0, z, hz⟩]
  -- the retraction
  obtain ⟨eS'⟩ := nonempty_homeomorph_standard hS'type
  have : PathConnectedSpace (standard (n + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier (n + 1))
  have : PathConnectedSpace ↥S' := eS'.symm.surjective.pathConnectedSpace eS'.symm.continuous
  have hfaceS' : ∀ z (s : ℝ), |s| = 1 → (E (z, s) : M) ∈ S' := fun z s hs =>
    (hS' _).2 (Or.inr ⟨z, s, hs, rfl⟩)
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨_, hfaceS' z₀ (-1) (by norm_num)⟩ : S')
    ⟨_, hfaceS' z₀ 1 abs_one⟩
  let iS' : C(↥S', ↥W) := ⟨fun x => ⟨x, (hW'.le (hsub' x.2)).elim fun y hy => hy.2 ▸ y.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  obtain ⟨r, hrT, hrid, hrP, y₀, hy₀⟩ := exists_slab_retraction hE
    (P := {x : W | (x : M) ∈ S'}) (disjoint_left.2 fun x hx hxT => by
      obtain ⟨y, hy, hyx⟩ := hS'W _ hx
      exact hy (Subtype.ext hyx ▸ hxT))
    hfaceS' ((γ.map iS'.continuous).cast rfl rfl) (fun t => (γ t).2)
  have hrbd : ∀ x : W, (x : M) ∈ bd → r x = x := fun x hx =>
    hrid x fun ⟨p, _, hp⟩ => hEbd p (hp ▸ hx)
  have hrS : ∀ x : S, (r (inclusion h.subset x) : M) ∈ S' := fun x => by
    by_cases hx : inclusion h.subset x ∈ T
    · exact hrP _ hx
    · rw [hrid _ hx]
      exact (hS' _).2 (Or.inl ⟨x.2, fun ⟨w, hw, hwe⟩ => hx ((Subtype.ext hwe :
        w = inclusion h.subset x) ▸ hw)⟩)
  have hrfix : ∀ {x : M} (hx : x ∈ W), (∀ p, (E p : M) ≠ x) → (r ⟨x, hx⟩ : M) = x :=
      fun {x} hx hxE => by
    rw [hrid]
    rintro ⟨p, -, hp⟩
    exact hxE p (congrArg Subtype.val hp)
  have hEa' : ∀ i u p, (E p : M) ≠ a (Fin.succ i) u := fun i u p hp => hEa i p ⟨u, hp.symm⟩
  have hEl' : ∀ s u p, (E p : M) ≠ l s u := fun s u p hp => hEl s p ⟨u, hp.symm⟩
  have hrW' : ∀ x : W, (r x : M) ∈ cutBody W e := fun x => hW'.ge (mem_image_of_mem _ (hrT x))
  let r' : C(↥W, ↥(cutBody W e)) :=
    ⟨fun x => ⟨r x, hrW' x⟩, (continuous_subtype_val.comp r.continuous).subtype_mk _⟩
  let rS : C(↥S, ↥S') :=
    ⟨fun x => ⟨r (inclusion h.subset x), hrS x⟩,
      (continuous_subtype_val.comp
        (r.continuous.comp (continuous_inclusion h.subset))).subtype_mk _⟩
  have hW'W : cutBody W e ⊆ W := fun x hx => hx.1
  have hoff : ∀ x : ↥(cutBody W e), inclusion hW'W x ∉ T := fun x hx =>
    x.2.2 (heT ▸ mem_image_of_mem Subtype.val hx)
  have hl : ∀ s, range (l s) ⊆ S' := fun s => by
    rintro _ ⟨u, rfl⟩
    have hu := (h.curve_isEmbedding.2 s).2 (mem_range_self u)
    rw [← hrfix (h.subset hu) (hEl' s u)]
    exact hrS ⟨_, hu⟩
  have ha : ∀ i : Fin n, range (a i.succ) ⊆ S' := fun i => by
    rintro _ ⟨u, rfl⟩
    have hu := (h.curve_isEmbedding.1 i.succ).2 (mem_range_self u)
    rw [← hrfix (h.subset hu) (hEa' i u)]
    exact hrS ⟨_, hu⟩
  obtain ⟨hMan, hbdry⟩ : TopManifold.IsTopologicalManifold 3 (cutBody W e) ∧
      Subtype.val '' TopManifold.boundary 3 (cutBody W e) = S' ∪ bd := by
    suffices ∀ V : Set M, V = Subtype.val '' Tᶜ → TopManifold.IsTopologicalManifold 3 V ∧
        Subtype.val '' TopManifold.boundary 3 V = S' ∪ bd from this _ hW'
    rintro V rfl
    let η : ↥Tᶜ ≃ₜ ↥(Subtype.val '' Tᶜ : Set M) := IsEmbedding.subtypeVal.homeomorphImage _
    obtain ⟨hm, hmb⟩ := isTopologicalManifold_compl_slab h.isTopologicalManifold hE
    refine ⟨hm.of_homeomorph η, ?_⟩
    rw [← TopManifold.image_boundary η, image_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (hmb y).1 hy with hy | ⟨z, s, hs, hzy⟩
      · rcases (hB _).1 hy with hy | hy
        · exact Or.inl ((hS' _).2 (Or.inl ⟨hy, fun ⟨w, hw, hwy⟩ =>
            y.2 ((Subtype.ext hwy : w = (y : W)) ▸ hw)⟩))
        · exact Or.inr hy
      · exact Or.inl ((hS' _).2 (Or.inr ⟨z, s, hs, congrArg Subtype.val hzy⟩))
    · rintro (hx | hx)
      · obtain ⟨y, hy, rfl⟩ := hS'W x hx
        refine ⟨⟨y, hy⟩, (hmb _).2 ?_, rfl⟩
        exact ((hS' _).1 hx).imp (fun h' => (hB y).2 (Or.inl h'.1))
          fun ⟨z, s, hs, hzy⟩ => ⟨z, s, hs, Subtype.ext hzy⟩
      · have hxW : x ∈ W := by
          obtain ⟨y, -, rfl⟩ := h.boundary_eq.ge (Or.inr hx)
          exact y.2
        exact ⟨⟨⟨x, hxW⟩, fun ⟨p, _, hp⟩ =>
          hEbd p (by rw [hp]; exact hx)⟩,
          (hmb _).2 (Or.inl ((hB _).2 (Or.inr hx))), rfl⟩
  refine
    { isCompact := hW' ▸ ((hE.isOpenMap _
        (isOpen_univ.prod isOpen_Ioo)).isClosed_compl.isCompact.image continuous_subtype_val)
      isConnected := ?_
      isTopologicalManifold := hMan
      boundary_eq := hbdry
      disjoint_boundary := disjoint_left.2 fun x hx hb => ?_
      subset := hsub'
      isOfType := hS'type
      curve_isEmbedding := ⟨fun i => ⟨(h.curve_isEmbedding.1 i.succ).1, ha i⟩,
        fun s => ⟨(h.curve_isEmbedding.2 s).1, hl s⟩⟩
      curve_disjoint := ⟨fun i j hij => h.curve_disjoint.1 fun he => hij (Fin.succ_injective _ he),
        fun i s => h.curve_disjoint.2.1 i.succ s, h.curve_disjoint.2.2⟩
      crossing := ?_
      exists_disc := fun i => ?_
      exists_annuli := ?_
      surjective := ?_
      exists_extension := fun u hu => ?_ }
  · have : cutBody W e = (fun x => (r x : M)) '' univ := Subset.antisymm
      (fun x hx => ⟨inclusion hW'W ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (hrid _ (hoff _))⟩)
      (image_subset_iff.2 fun x _ => hrW' x)
    rw [this]
    exact isConnected_univ.image _ (continuous_subtype_val.comp r.continuous).continuousOn
  · rcases (hS' x).1 hx with ⟨hxS, -⟩ | ⟨z, s, -, rfl⟩
    · exact disjoint_left.1 h.disjoint_boundary hxS hb
    · exact hEbd _ hb
  · set K : Set M := Subtype.val '' (E '' (univ ×ˢ Icc (-1 : ℝ) 1))
    have hK : IsClosed K :=
      (((isCompact_univ.prod isCompact_Icc).image hE.continuous).image
        continuous_subtype_val).isClosed
    refine exists_crossingChart_congr h.crossing hK ?_ ?_
    · rintro ⟨_, ⟨p, -, rfl⟩, hp⟩
      exact hEl' 0 1 p hp
    · ext x
      constructor
      · rintro ⟨hxS, hxK⟩
        exact ⟨(hS' x).2 (Or.inl ⟨hxS, fun hxT => hxK (image_mono (image_mono
          (prod_mono_right Ioo_subset_Icc_self)) hxT)⟩), hxK⟩
      · rintro ⟨hxS', hxK⟩
        rcases (hS' x).1 hxS' with ⟨hxS, -⟩ | ⟨z, s, hs, rfl⟩
        · exact ⟨hxS, hxK⟩
        · exact absurd ⟨_, ⟨(z, s), ⟨mem_univ _, abs_le.1 hs.le⟩, rfl⟩, rfl⟩ hxK
  · obtain ⟨D', hD'W, hD'⟩ := h.exists_disc i.succ
    refine ⟨⟨fun z => r ⟨D' z, hD'W (mem_range_self z)⟩, continuous_subtype_val.comp
      (r.continuous.comp (D'.continuous.subtype_mk _))⟩, range_subset_iff.2 fun z => hrW' _,
      fun z u hzu => ?_⟩
    show (r ⟨D' z, _⟩ : M) = a i.succ u
    rw [hrfix _ (by rw [hD' z u hzu]; exact hEa' i u)]
    exact hD' z u hzu
  · obtain ⟨G, hG, hGr⟩ := h.exists_annuli
    refine ⟨fun s => ⟨fun p => r ⟨G s p, (hG s).1 (mem_range_self p)⟩, continuous_subtype_val.comp
      (r.continuous.comp ((G s).continuous.subtype_mk _))⟩, fun s => ⟨range_subset_iff.2
        fun p => hrW' _, fun u => ?_, fun t => ?_⟩, fun x => ?_⟩
    · show (r ⟨G s (u, 0), _⟩ : M) = l s u
      rw [hrfix _ (by rw [(hG s).2.1]; exact hEl' s u)]
      exact (hG s).2.1 u
    · show (r ⟨G s (Circle.exp (2 * Real.pi * t), 1), _⟩ : M) = _
      rw [hrbd _ (by
        show G s (Circle.exp (2 * Real.pi * t), 1) ∈ bd
        rw [(hG s).2.2, ← hφ.range_eq]
        exact mem_range_self _)]
      exact (hG s).2.2 t
    · exact congrArg (fun y => (r y : M)) (Subtype.ext (hGr x))
  · have hrimS : (E (tc 1, 1) : M) ∈ S := hbandS (1, 1)
    let x₀ : S' := ⟨_, hfaceS' (tc 1) 1 abs_one⟩
    let iW : C(↥(cutBody W e), ↥W) := ⟨inclusion hW'W, continuous_inclusion hW'W⟩
    intro x
    refine SkeinStructure.surjective_map_of_path _ (PathConnectedSpace.joined x₀ x).some
      fun cls => ?_
    obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective cls
    obtain ⟨b, hb⟩ := h.surjective ⟨_, hrimS⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.map iW.continuous).cast rfl rfl)))
    obtain ⟨m, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
    have hfix0 : r (E (tc 1, 1)) = E (tc 1, 1) := hrid _ (hface _ _ abs_one)
    have h0 : x₀ = rS ⟨_, hrimS⟩ := Subtype.ext (congrArg Subtype.val hfix0).symm
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((m.map rS.continuous).cast h0 h0)), ?_⟩
    let ι' : C(↥S', ↥(cutBody W e)) := ⟨inclusion hsub', continuous_inclusion hsub'⟩
    have hr0 : ι' x₀ = r' (iW (ι' x₀)) :=
      Subtype.ext (congrArg Subtype.val (hrid (iW (ι' x₀)) (hoff (ι' x₀)))).symm
    have H := ((Path.Homotopic.Quotient.exact hb).map r').pathCast hr0 hr0
    change Path.Homotopic.Quotient.mk (((m.map rS.continuous).cast h0 h0).map ι'.continuous) =
      Path.Homotopic.Quotient.mk c
    refine Path.Homotopic.Quotient.eq.2 ?_
    convert H using 1
    · ext t
      rfl
    · ext t
      exact (congrArg Subtype.val (hrid _ (hoff (c t)))).symm
  · obtain ⟨ξ, hξ⟩ := Circle.exp_surjective (u (rS ⟨_, hbandS (1, 0)⟩))
    obtain ⟨F, hF⟩ := h.exists_extension (u.comp rS) fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · refine ⟨ContinuousMap.const _ ξ, fun t x hx => ?_⟩
        obtain ⟨v, hv⟩ := hE0.ge (mem_range_self t)
        rw [ContinuousMap.const_apply, hξ, ContinuousMap.comp_apply]
        refine congrArg u (Subtype.ext ?_)
        show (r (inclusion h.subset x) : M) = r (E (tc 1, 0))
        rw [show inclusion h.subset x = E (tc v, 0) from Subtype.ext (hx.trans hv.symm), hy₀, hy₀]
      · obtain ⟨θ, hθ⟩ := hu j
        refine ⟨θ, fun t x hx => ?_⟩
        have hfx : ((rS x : S') : M) = x := hrfix _ (by rw [hx]; exact hEa' j t)
        exact hθ t (rS x) (hfx.trans hx)
    let g : ℝ → C(closedBall (0 : ℂ) 1, Circle) := fun s =>
      if hs : |s| = 1 then u.comp ⟨fun z => ⟨E (z, s), hfaceS' z s hs⟩,
        (continuous_subtype_val.comp (hE.continuous.comp (by fun_prop))).subtype_mk _⟩
      else ContinuousMap.const _ 1
    obtain ⟨F', hF'g, hF'⟩ := exists_circleMap_faces hE F g fun s hs z hz => by
      simp only [g, dif_pos hs, ContinuousMap.comp_apply]
      rw [show E (z, s) = inclusion h.subset ⟨_, (hES (z, s)).2 hz⟩ from rfl, hF,
        ContinuousMap.comp_apply]
      exact congrArg u (Subtype.ext (congrArg Subtype.val (hrid _ (hface z s hs))).symm)
    refine ⟨F'.comp ⟨inclusion hW'W, continuous_inclusion hW'W⟩, fun x => ?_⟩
    rcases (hS' x).1 x.2 with ⟨hxS, -⟩ | ⟨z, s, hs, hzx⟩
    · have hoff' := hoff (inclusion hsub' x)
      show F' (inclusion h.subset ⟨x, hxS⟩) = u x
      rw [hF' (inclusion h.subset ⟨x, hxS⟩) fun p hp => (hES p).1
        ((congrArg Subtype.val hp : (E p : M) = x).symm ▸ hxS), hF,
        ContinuousMap.comp_apply]
      refine congrArg u (Subtype.ext ?_)
      exact (congrArg Subtype.val (hrid _ hoff') :)
    · have hx : x = ⟨_, hfaceS' z s hs⟩ := Subtype.ext hzx.symm
      subst hx
      show F' (E (z, s)) = _
      rw [hF'g z s hs]
      simp only [g, dif_pos hs, ContinuousMap.comp_apply]
      rfl

end FloerTheory.BorderedUniqueness

end
