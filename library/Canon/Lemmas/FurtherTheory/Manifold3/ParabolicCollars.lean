/-
Collars of the rest of the boundary as characteristic submanifold.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.EssentialAnnuli
import Canon.Lemmas.FurtherTheory.Manifold3.SideCollar
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.SkeinStructure.Guts.PieceMonotone

/-!
# Collars of the rest of the boundary

An isotopy that keeps the surface `P` also keeps the components of the rest of the boundary.  So a
fibred submanifold each of whose components reaches the rest of the boundary is irredundant.  If it
consists of collars of annuli there, and every other fibred submanifold moves into it, then it is
characteristic, and what is left over is a copy of the whole pair.

## Main results

* `FurtherTheory.isIrredundant_of_rest`, `FurtherTheory.isFull_of_rest`.
* `FurtherTheory.exists_homeomorph_compl_collars`.
* `FurtherTheory.isCharacteristicSubmanifold_collars`.
-/

open Set Topology TopManifold Manifold3 SkeinStructure.Guts
open scoped unitInterval

namespace FurtherTheory

variable {M : Type} [TopologicalSpace M] {P B : Set M}

/-- The frontier of a fibred submanifold stays away from the rest of the boundary. -/
theorem disjoint_frontier_rest (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B) :
    Disjoint (frontier B) (closure (boundary 3 M \ P)) := by
  obtain ⟨𝒜, h𝒜, -, hfr⟩ := hB.2.2.2
  rw [hfr, disjoint_iUnion₂_left]
  intro A hA
  obtain ⟨d, hd, rfl, hside, -⟩ := exists_neighbourhood_of_isEssentialAnnulus (h𝒜 A hA)
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ h
  have hb := closure_minimal sdiff_subset
    (isClosed_boundary_of_forall_exists_chart hP.1.exists_halfSpace_chart) h
  exact (hside p 0 ((mem_boundary_iff_of_neighbourhood hd p 0).1 hb)).2 h

/-- An isotopy that keeps `P` moves no point of the rest of the boundary out of its component of a
fibred submanifold. -/
theorem mem_component_of_isotopy (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B)
    {f : I → M ≃ₜ M} (hf : Continuous fun p : I × M => f p.1 p.2) (h0 : f 0 = Homeomorph.refl M)
    (hfP : ∀ t, f t '' P = P) {x : M} (hx : x ∈ B) (hxb : x ∈ boundary 3 M \ P) :
    f 1 x ∈ connectedComponentIn B x := by
  have hK : IsPreconnected (range fun t => f t x) := isPreconnected_range
    (hf.comp (Continuous.prodMk_left x))
  have hx0 : f 0 x = x := by rw [h0]; rfl
  have hfr : ∀ t, f t x ∉ frontier B := fun t h => disjoint_left.1 (disjoint_frontier_rest hP hB) h
    (subset_closure ⟨(image_boundary (f t)).subset ⟨x, hxb.1, rfl⟩, fun h =>
      hxb.2 ((f t).injective.mem_set_image.1 ((hfP t).symm.subset h))⟩)
  have hB0 : f 0 x ∈ interior B :=
    by_contra fun h => hfr 0 ⟨subset_closure (hx0.symm ▸ hx), h⟩
  have hsub : range (fun t => f t x) ⊆ interior B := by
    refine hK.subset_left_of_subset_union isOpen_interior hB.1.isOpen_compl
      (disjoint_left.2 fun z hz h => h (interior_subset hz)) ?_ ⟨f 0 x, ⟨0, rfl⟩, hB0⟩
    rintro _ ⟨t, rfl⟩
    by_cases h : f t x ∈ B
    exacts [Or.inl (by_contra fun hi => hfr t ⟨subset_closure h, hi⟩), Or.inr h]
  exact hK.subset_connectedComponentIn ⟨0, hx0⟩ (hsub.trans interior_subset) ⟨1, rfl⟩

/-- **A fibred submanifold all of whose components reach the rest of the boundary** is
irredundant. -/
theorem isIrredundant_of_rest (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B)
    (h : ∀ x ∈ B, (connectedComponentIn B x ∩ (boundary 3 M \ P)).Nonempty) :
    IsIrredundant P B := by
  rintro x hx ⟨f, hf, h0, hfP, hsub⟩
  obtain ⟨y, hy, hyb⟩ := h x hx
  have hyB := connectedComponentIn_subset _ _ hy
  refine (hsub ⟨y, hyB, rfl⟩).2 ?_
  rw [connectedComponentIn_eq hy]
  exact mem_component_of_isotopy hP hB hf h0 hfP hyB hyb

/-- If moreover each component has a connected frontier and every fibred submanifold can be moved
into it, then it is full. -/
theorem isFull_of_rest (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B)
    (h : ∀ x ∈ B, (connectedComponentIn B x ∩ (boundary 3 M \ P)).Nonempty)
    (hfr : ∀ x ∈ B, IsPreconnected (frontier B ∩ connectedComponentIn B x))
    (habs : ∀ B', IsFibredSubmanifold P B' → IsIsotopicInto P B' B) : IsFull P B := by
  intro R hR hBR
  have := hP.1.t2Space
  obtain ⟨f, hf, h0, hfP, hsub⟩ := habs _ hBR
  obtain ⟨g, hg, hr, hgB, -⟩ := id hR
  have hRc : IsPreconnected R := hr ▸ isPreconnected_range hg.continuous
  have hmem : ∀ q, g q ∈ R := fun q => hr ▸ mem_range_self q
  have hend : ∀ s : I, s = 0 ∨ s = 1 → g ((1, 0), s) ∈ B := fun s => (hgB _ _).2
  have hfrR : ∀ s : I, s = 0 ∨ s = 1 → g ((1, 0), s) ∈ frontier B := fun s hs =>
    frontier_eq_closure_inter_closure.symm.subset ⟨subset_closure (hend s hs),
      (subset_interior_of_isProductRegion hP hB hR).1 (hmem _)⟩
  have haB := hend 0 (Or.inl rfl)
  have hbB := hend 1 (Or.inr rfl)
  -- the two ends lie in one component
  have hab : connectedComponentIn B (g ((1, 0), 0)) = connectedComponentIn B (g ((1, 0), 1)) := by
    obtain ⟨y, hy, hyb⟩ := h _ haB
    obtain ⟨z, hz, hzb⟩ := h _ hbB
    have hS : IsPreconnected (connectedComponentIn B (g ((1, 0), 0)) ∪ R ∪
        connectedComponentIn B (g ((1, 0), 1))) :=
      (isPreconnected_connectedComponentIn.union' ⟨_, mem_connectedComponentIn haB, hmem _⟩
        hRc).union' ⟨_, Or.inr (hmem _), mem_connectedComponentIn hbB⟩
          isPreconnected_connectedComponentIn
    have hSB : f 1 '' (connectedComponentIn B (g ((1, 0), 0)) ∪ R ∪
        connectedComponentIn B (g ((1, 0), 1))) ⊆ B := (image_mono (union_subset (union_subset
      ((connectedComponentIn_subset _ _).trans subset_union_left) subset_union_right)
      ((connectedComponentIn_subset _ _).trans subset_union_left))).trans hsub
    rw [connectedComponentIn_eq hy, connectedComponentIn_eq hz, connectedComponentIn_eq
      (mem_component_of_isotopy hP hB hf h0 hfP (connectedComponentIn_subset _ _ hy) hyb),
      connectedComponentIn_eq
      (mem_component_of_isotopy hP hB hf h0 hfP (connectedComponentIn_subset _ _ hz) hzb)]
    exact connectedComponentIn_eq ((hS.image _
      (f 1).continuous.continuousOn).subset_connectedComponentIn ⟨y, Or.inl (Or.inl hy), rfl⟩ hSB
        ⟨z, Or.inr hz, rfl⟩)
  -- its frontier would be covered by the two ends
  have hA := hfr _ haB
  have hAR := component_eq_of_isProductRegion hP hB hR (hmem ((1, 0), 0)) ▸
    hA.subset_connectedComponentIn ⟨hfrR 0 (Or.inl rfl), mem_connectedComponentIn haB⟩
      (inter_subset_left.trans (frontier_eq_closure_inter_closure.subset.trans inter_subset_right))
  have hcl : ∀ s : I, IsClosed (range fun p => g (p, s)) := fun s =>
    (isCompact_range (hg.continuous.comp (by fun_prop))).isClosed
  obtain ⟨_, -, ⟨p, rfl⟩, q, hq⟩ := isPreconnected_closed_iff.1 hA _ _ (hcl 0) (hcl 1)
    (fun x hx => by
      obtain ⟨⟨p, s⟩, rfl⟩ := hr.symm.subset (hAR hx)
      rcases (hgB p s).1 (connectedComponentIn_subset _ _ hx.2) with rfl | rfl
      exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩])
    ⟨_, ⟨hfrR 0 (Or.inl rfl), mem_connectedComponentIn haB⟩, _, rfl⟩
    ⟨_, ⟨hfrR 1 (Or.inr rfl), hab ▸ mem_connectedComponentIn hbB⟩, _, rfl⟩
  exact zero_ne_one (Prod.mk.inj (hg.injective hq)).2.symm

/-! ### Collars of annuli -/

/-- One of finitely many copies of a product is open. -/
theorem isOpenEmbedding_copy {k : ℕ} {Z T : Type*} [TopologicalSpace Z] [TopologicalSpace T]
    (i : Fin k) : IsOpenEmbedding fun p : Z × T => ((i, p.1), p.2) := by
  refine ⟨(isEmbedding_prodMkRight i).prodMap .id, ?_⟩
  have e : range (fun p : Z × T => ((i, p.1), p.2)) =
      (fun x : (Fin k × Z) × T => x.1.1) ⁻¹' {i} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      rfl
    · rintro h
      exact ⟨(x.1.2, x.2), Prod.ext (Prod.ext (Eq.symm h) rfl) rfl⟩
  exact e ▸ (isOpen_discrete _).preimage (by fun_prop)

variable {k : ℕ} {g : (Fin k × (Circle × I)) × I → M}

/-- The ends of the collars away from their frontier lie in the boundary. -/
theorem mem_boundary_of_collars (hg : IsEmbedding g) (hr : range g = B)
    (hfr : ∀ q s, g (q, s) ∈ frontier B ↔ s = 0) (q : Fin k × (Circle × I)) :
    g (q, 1) ∈ boundary 3 M := by
  let V : Set ((Fin k × (Circle × I)) × I) := {x | x.2 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun continuous_snd continuous_const
  have hψ : IsOpenEmbedding fun x : ↥V => g x := by
    refine ⟨hg.comp .subtypeVal, ?_⟩
    have e : range (fun x : ↥V => g x) = interior B := by
      ext x
      constructor
      · rintro ⟨⟨⟨p, s⟩, h⟩, rfl⟩
        exact by_contra fun hi => h ((hfr p s).1 ⟨subset_closure (hr ▸ mem_range_self _), hi⟩)
      · intro hx
        obtain ⟨⟨p, s⟩, rfl⟩ := hr.symm.subset (interior_subset hx)
        exact ⟨⟨(p, s), fun h => ((hfr p s).2 h).2 hx⟩, rfl⟩
    exact e ▸ isOpen_interior
  have h1 : (q.2, 1) ∈ boundary 3 ((Circle × I) × I) :=
    CharacteristicPairExamples.ends_subset_boundary_thickAnnulus (Or.inr rfl)
  exact (mem_boundary_iff_of_isOpenEmbedding hψ ⟨(q, 1), one_ne_zero⟩).2
    ((mem_boundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal ⟨(q, 1), one_ne_zero⟩).1
      ((mem_boundary_iff_of_isOpenEmbedding (isOpenEmbedding_copy q.1) (q.2, 1)).2 h1))

/-- The components are the single collars. -/
theorem component_of_collars (hg : IsEmbedding g) (hr : range g = B)
    (q : (Fin k × (Circle × I)) × I) :
    connectedComponentIn B (g q) = range fun p : (Circle × I) × I => g ((q.1.1, p.1), p.2) := by
  have hsub : connectedComponentIn B (g q) ⊆ range g := hr ▸ connectedComponentIn_subset _ _
  have hK : IsPreconnected (g ⁻¹' connectedComponentIn B (g q)) := by
    rw [← hg.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponentIn
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, rfl⟩ := hsub hx
    have h : y.1.1 = q.1.1 := hK.constant (f := fun x => x.1.1) (by fun_prop) hx
      (mem_connectedComponentIn (hr ▸ mem_range_self q))
    exact ⟨(y.1.2, y.2), congrArg g (Prod.ext (Prod.ext h.symm rfl) rfl)⟩
  · exact (isPreconnected_range (hg.continuous.comp (by fun_prop))).subset_connectedComponentIn
      ⟨(q.1.2, q.2), rfl⟩ (hr ▸ range_subset_iff.2 fun p => mem_range_self _)

/-- **What is left beside collars** of annuli in the rest of the boundary is a copy of the pair. -/
theorem exists_homeomorph_compl_collars (hP : IsIncompressiblePair P) (hB : IsFibredSubmanifold P B)
    (hg : IsEmbedding g) (hr : range g = B) (hfr : ∀ q s, g (q, s) ∈ frontier B ↔ s = 0)
    (hgP : ∀ q s, g (q, s) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1) :
    ∃ e : M ≃ₜ ↥(closure Bᶜ), ∀ x, (e x : M) ∈ P ↔ x ∈ P := by
  have := hP.1.t2Space
  have := hP.2.1
  obtain ⟨k', c₀, hc₀, -⟩ := exists_isCollaredPiece_of_isFibredSubmanifold hB
  have hfrB : ∀ x ∈ frontier B, x ∉ closure (boundary 3 M \ P) := fun x hx =>
    disjoint_left.1 (disjoint_frontier_rest hP hB) hx
  -- a product neighbourhood of the frontier away from the rest of the boundary
  obtain ⟨c, hc, hcU, -⟩ := hc₀.exists_squeeze
    (isOpen_interior.union isClosed_closure.isOpen_compl :
      IsOpen (interior B ∪ (closure (boundary 3 M \ P))ᶜ)) fun x hx =>
    or_iff_not_imp_left.2 fun h => hfrB x ⟨subset_closure hx, h⟩
  have hcP : ∀ q t, 0 ≤ t → (c (q, t) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1) := fun q t ht => by
    have hb : c (q, t) ∈ boundary 3 M ↔ q.2.2 = 0 ∨ q.2.2 = 1 :=
      mem_boundary_iff_of_neighbourhood (hc.isOpenEmbedding.comp (isOpenEmbedding_copy q.1)) q.2 t
    have hn : c (q, t) ∈ closure Bᶜ := by
      have h := (hc.flip.mem_iff q (-t)).2 (neg_nonpos.2 ht)
      rwa [neg_neg] at h
    rw [closure_compl] at hn
    exact ⟨fun h => hb.1 (hP.2.2.2.2.2.1 h), fun h => by_contra fun hPn =>
      (hcU ⟨_, rfl⟩).resolve_left hn (subset_closure ⟨hb.2 h, hPn⟩)⟩
  -- the frontier in both sets of coordinates
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin k × (Circle × I) ≃ₜ Fin k' × (Circle × I),
      ∀ q, c (θ q, 0) = g (q, 0) := by
    have hu : IsEmbedding fun q => g (q, 0) := hg.comp (isEmbedding_prodMkLeft 0)
    have hv : IsEmbedding fun q => c (q, 0) :=
      hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    have e : range (fun q => g (q, 0)) = range fun q => c (q, 0) := by
      rw [← hc.frontier_eq]
      refine Subset.antisymm (range_subset_iff.2 fun q => (hfr q 0).2 rfl) fun x hx => ?_
      obtain ⟨⟨q, s⟩, rfl⟩ := hr.symm.subset (hB.1.frontier_subset hx)
      obtain rfl := (hfr q s).1 hx
      exact ⟨q, rfl⟩
    exact ⟨hu.toHomeomorph.trans ((Homeomorph.setCongr e).trans hv.toHomeomorph.symm), fun q =>
      congrArg Subtype.val (hv.toHomeomorph.apply_symm_apply _)⟩
  have hθP : ∀ q, ((θ q).2.2 = 0 ∨ (θ q).2.2 = 1) ↔ (q.2.2 = 0 ∨ q.2.2 = 1) := fun q => by
    rw [← hcP _ 0 le_rfl, hθ, hgP]
  -- the collars with the product neighbourhood
  let κ : (Fin k × (Circle × I)) × I → M := fun x =>
    if (x.2 : ℝ) ≤ 1 / 2 then g (x.1, projIcc 0 1 zero_le_one (1 - 2 * x.2))
    else c (θ x.1, 2 * x.2 - 1)
  have hκ1 : ∀ q (r s : I), (r : ℝ) = (1 - s) / 2 → κ (q, r) = g (q, s) := fun q r s h => by
    have h' : (r : ℝ) ≤ 1 / 2 := by linarith [s.2.1]
    refine (if_pos h').trans (congrArg (fun s => g (q, s)) ?_)
    rw [show 1 - 2 * (r : ℝ) = s by linarith, projIcc_val]
  have hκ2 : ∀ q (r s : I), (r : ℝ) = (1 + s) / 2 → κ (q, r) = c (θ q, s) := fun q r s h => by
    rcases s.2.1.eq_or_lt with h0 | h0
    · rw [← h0, hθ]
      exact hκ1 q r 0 (by rw [h, ← h0, Icc.coe_zero]; norm_num)
    · have h' : ¬ (r : ℝ) ≤ 1 / 2 := by linarith
      refine (if_neg h').trans (congrArg (fun s => c (θ q, s)) ?_)
      dsimp only
      linarith
  have hcase : ∀ r : I, (∃ s : I, (r : ℝ) = (1 - s) / 2) ∨ ∃ s : I, 0 < (s : ℝ) ∧
      (r : ℝ) = (1 + s) / 2 := fun r => by
    rcases le_or_gt (r : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨⟨1 - 2 * r, by linarith, by linarith [r.2.1]⟩, by dsimp only; ring⟩
    · exact Or.inr ⟨⟨2 * r - 1, by linarith, by linarith [r.2.2]⟩, by dsimp only; linarith,
        by dsimp only; ring⟩
  have hgB : ∀ x, g x ∈ B := fun x => hr ▸ mem_range_self x
  have hκ : Continuous κ := by
    refine Continuous.if_le (hg.continuous.comp (by fun_prop)) (hc.isOpenEmbedding.continuous.comp
      (by fun_prop)) (by fun_prop) continuous_const fun x hx => ?_
    rw [hx]
    norm_num [hθ]
  have hinj : Function.Injective κ := by
    rintro ⟨q, r⟩ ⟨q', r'⟩ h
    rcases hcase r with ⟨s, hs⟩ | ⟨s, h0, hs⟩ <;> rcases hcase r' with ⟨s', hs'⟩ | ⟨s', h0', hs'⟩
    · rw [hκ1 q r s hs, hκ1 q' r' s' hs'] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.injective h)
      exact Prod.ext rfl (Subtype.ext (hs.trans hs'.symm))
    · rw [hκ1 q r s hs, hκ2 q' r' s' hs'] at h
      exact (h0'.not_ge ((hc.mem_iff _ _).1 (h ▸ hgB _))).elim
    · rw [hκ2 q r s hs, hκ1 q' r' s' hs'] at h
      exact (h0.not_ge ((hc.mem_iff _ _).1 (h ▸ hgB _))).elim
    · rw [hκ2 q r s hs, hκ2 q' r' s' hs'] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.isOpenEmbedding.injective h)
      exact Prod.ext (θ.injective h1) (Subtype.ext (by rw [hs, hs', h2]))
  have hint : κ '' {x | (x.2 : ℝ) < 1 / 2} = interior B := by
    ext x
    constructor
    · rintro ⟨⟨q, r⟩, h, rfl⟩
      have h : (r : ℝ) < 1 / 2 := h
      obtain ⟨s, hs⟩ := (hcase r).resolve_right fun ⟨s, h0, hs⟩ => by linarith
      rw [hκ1 q r s hs]
      refine by_contra fun hi => ?_
      obtain rfl := (hfr q s).1 ⟨subset_closure (hgB _), hi⟩
      rw [Icc.coe_zero] at hs
      linarith
    · intro hx
      obtain ⟨⟨q, s⟩, rfl⟩ := hr.symm.subset (interior_subset hx)
      have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h =>
        ((hfr q s).2 (Subtype.ext h.symm)).2 hx
      exact ⟨(q, ⟨(1 - s) / 2, by linarith [s.2.2], by linarith⟩), by
        show (1 - (s : ℝ)) / 2 < 1 / 2
        linarith, hκ1 _ _ _ rfl⟩
  have hopen : IsOpen (κ '' {x | x.2 ≠ 1}) := by
    have e : κ '' {x | x.2 ≠ 1} = interior B ∪ c '' (univ ×ˢ Ioo (-1) 1) := by
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rintro _ ⟨⟨q, r⟩, h, rfl⟩
        rcases lt_or_ge (r : ℝ) (1 / 2) with h1 | h1
        · exact Or.inl (hint.subset ⟨(q, r), h1, rfl⟩)
        · have h2 : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 fun h' => h (Subtype.ext h')
          exact Or.inr ⟨(θ q, 2 * r - 1), ⟨trivial, by linarith, by linarith⟩,
            (hκ2 q r ⟨2 * r - 1, by linarith, by linarith⟩ (by dsimp only; ring)).symm⟩
      · rw [← hint]
        refine image_mono fun x (hx : (x.2 : ℝ) < 1 / 2) h => ?_
        rw [h, Icc.coe_one] at hx
        norm_num at hx
      · rintro _ ⟨⟨q, t⟩, ⟨-, h1, h2⟩, rfl⟩
        rcases le_or_gt t 0 with ht | ht
        · obtain ⟨⟨q', s⟩, h⟩ := hr.symm.subset ((hc.mem_iff q t).2 ht)
          refine ⟨(q', ⟨(1 - s) / 2, by linarith [s.2.2], by linarith [s.2.1]⟩), fun h' => ?_,
            (hκ1 _ _ _ rfl).trans h⟩
          have h3 : (1 - (s : ℝ)) / 2 = 1 := congrArg Subtype.val h'
          linarith [s.2.1]
        · refine ⟨(θ.symm q, ⟨(1 + t) / 2, by linarith, by linarith⟩), fun h' => ?_,
            (hκ2 _ _ ⟨t, ht.le, h2.le⟩ rfl).trans (by rw [θ.apply_symm_apply])⟩
          have h3 : (1 + t) / 2 = 1 := congrArg Subtype.val h'
          linarith
    exact e ▸ isOpen_interior.union
      (hc.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hκP : ∀ q r, κ (q, r) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1 := fun q r => by
    rcases hcase r with ⟨s, hs⟩ | ⟨s, h0, hs⟩
    · rw [hκ1 q r s hs, hgP]
    · rw [hκ2 q r s hs, hcP _ _ h0.le, hθP]
  obtain ⟨G, hG, hGi, hGr, hGκ, hGid⟩ := exists_injective_compl_collar hκ hinj hopen
  rw [hint, ← closure_compl] at hGr
  refine ⟨(hG.isClosedEmbedding hGi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hGr),
    fun x => ?_⟩
  show G x ∈ P ↔ x ∈ P
  by_cases hx : x ∈ range κ
  · obtain ⟨⟨q, r⟩, rfl⟩ := hx
    obtain ⟨r', h⟩ := hGκ (q, r)
    rw [h, hκP, hκP]
  · rw [hGid x hx]

/-- **Collars of annuli in the rest of the boundary are characteristic** if every fibred submanifold
can be moved into them. -/
theorem isCharacteristicSubmanifold_collars (hP : IsIncompressiblePair P)
    (hB : IsFibredSubmanifold P B) (hg : IsEmbedding g) (hr : range g = B)
    (hfr : ∀ q s, g (q, s) ∈ frontier B ↔ s = 0)
    (hgP : ∀ q s, g (q, s) ∈ P ↔ q.2.2 = 0 ∨ q.2.2 = 1)
    (habs : ∀ B', IsFibredSubmanifold P B' → IsIsotopicInto P B' B) :
    IsCharacteristicSubmanifold P B := by
  have h : ∀ x ∈ B, (connectedComponentIn B x ∩ (boundary 3 M \ P)).Nonempty := by
    intro x hx
    obtain ⟨q, rfl⟩ := hr.symm.subset hx
    refine ⟨g ((q.1.1, (1, ⟨1 / 2, by norm_num⟩)), 1), ?_, mem_boundary_of_collars hg hr hfr _,
      fun h => ?_⟩
    · rw [component_of_collars hg hr]
      exact ⟨((1, ⟨1 / 2, by norm_num⟩), 1), rfl⟩
    · rcases (hgP _ _).1 h with h | h <;> norm_num [Subtype.ext_iff] at h
  refine ⟨hP, hB, ⟨isIrredundant_of_rest hP hB h, isFull_of_rest hP hB h (fun x hx => ?_) habs⟩,
    habs⟩
  obtain ⟨q, rfl⟩ := hr.symm.subset hx
  have e : frontier B ∩ connectedComponentIn B (g q) = range fun p => g ((q.1.1, p), 0) := by
    rw [component_of_collars hg hr]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun p => ⟨(hfr _ _).2 rfl, (p, 0), rfl⟩)
    rintro _ ⟨h1, ⟨p, s⟩, rfl⟩
    obtain rfl := (hfr _ _).1 h1
    exact ⟨p, rfl⟩
  exact e ▸ isPreconnected_range (hg.continuous.comp (by fun_prop))

end FurtherTheory
