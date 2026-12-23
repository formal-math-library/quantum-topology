/-
Lattices of surfaces with coloured points which a flat tangle spans.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlatMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VerticalFramings

/-!
# Lattices spanned by a flat tangle

If two coloured points can fuse into one colour only, then the vertex of the three colours carries
the lattice of the surface with the one point onto that with the two.  If a flat tangle without
closed bands spans the first, then one with the vertex drawn in the collar spans the second.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.rim`: the rim of the surface of a handlebody.
* `FurtherTheorems.GraphLikeBasis.HasFlatSpan`: a flat tangle without closed bands spans the lattice.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnOver.nonempty_inter_rim`: drawings make no closed curves.
* `FurtherTheorems.GraphLikeBasis.connectedLattice_eq_bot_of_fused`: if no colour is possible.
* `FurtherTheorems.GraphLikeBasis.HasFlatSpan.of_fused`: if a single colour is.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold FurtherNotions.PointAction Set WRT WRT.PointStateSpace
open Canon (PlanarMatching TLCat)
open Canon.Skein (IsPlanarTangle)
open TuraevViro (Admissible)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **Components after a change in a closed region.**  Let two sets agree off a closed region.  If
all components of the first meet `B`, and so do those of the second which meet the region, then all
components of the second meet `B`. -/
theorem nonempty_connectedComponentIn_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {K K' R B : Set X} (hK' : IsCompact K') (hR : IsClosed R) (hB : IsClosed B)
    (hKK : ∀ x ∉ R, (x ∈ K' ↔ x ∈ K))
    (hin : ∀ x ∈ K', x ∈ R → (connectedComponentIn K' x ∩ B).Nonempty)
    (h : ∀ x ∈ K, (connectedComponentIn K x ∩ B).Nonempty) :
    ∀ x ∈ K', (connectedComponentIn K' x ∩ B).Nonempty := by
  intro x hx
  by_contra hne
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  -- the component is in a part of the second set, closed with its complement, off the region
  have hd : Subtype.val ⁻¹' (R ∪ B) ∩ connectedComponent (⟨x, hx⟩ : K') = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => hne ?_
    have hyx : (y : X) ∈ connectedComponentIn K' x := by
      rw [connectedComponentIn_eq_image hx]
      exact mem_image_of_mem _ hy.2
    rcases hy.1 with hyR | hyB
    · rw [connectedComponentIn_eq hyx]
      exact hin y y.2 hyR
    · exact ⟨y, hyx, hyB⟩
  rw [connectedComponent_eq_iInter_isClopen] at hd
  have : Nonempty {Q : Set K' // IsClopen Q ∧ (⟨x, hx⟩ : K') ∈ Q} :=
    ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨Q, hQ, hxQ⟩, hQd⟩ := ((hR.union hB).preimage continuous_subtype_val).isCompact
    |>.elim_directed_family_closed
    (fun Q : {Q : Set K' // IsClopen Q ∧ (⟨x, hx⟩ : K') ∈ Q} => Q.1) (fun Q => Q.2.1.isClosed) hd
    fun P Q => ⟨⟨P.1 ∩ Q.1, P.2.1.inter Q.2.1, P.2.2, Q.2.2⟩, inter_subset_left,
      inter_subset_right⟩
  have hcl : ∀ {Q : Set K'}, IsClosed Q → IsClosed (Subtype.val '' Q) := fun hQ =>
    (hQ.isCompact.image continuous_subtype_val).isClosed
  have hQR : ∀ y ∈ Q, (y : X) ∉ R ∪ B := fun y hy hyR => hQd.subset ⟨hyR, hy⟩
  have hxK : x ∈ K := (hKK x fun h => hQR _ hxQ (.inl h)).1 hx
  obtain ⟨y, hy, hyB⟩ := h x hxK
  obtain ⟨z, -, ⟨q, hq, rfl⟩, hz⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := K) (x := x)) (Subtype.val '' Q)
    (Subtype.val '' Qᶜ ∪ R) (hcl hQ.isClosed) ((hcl hQ.compl.isClosed).union hR)
    (fun z hz => by
      by_cases hzR : z ∈ R
      · exact .inr (.inr hzR)
      · have hz' := (hKK z hzR).2 (connectedComponentIn_subset _ _ hz)
        by_cases hzQ : (⟨z, hz'⟩ : K') ∈ Q
        exacts [.inl ⟨_, hzQ, rfl⟩, .inr (.inl ⟨_, hzQ, rfl⟩)])
    ⟨x, mem_connectedComponentIn hxK, _, hxQ, rfl⟩ ⟨y, hy, by
      by_cases hyR : y ∈ R
      · exact .inr hyR
      · exact .inl ⟨⟨y, (hKK y hyR).2 (connectedComponentIn_subset _ _ hy)⟩,
          fun h => hQR _ h (.inr hyB), rfl⟩⟩
  rcases hz with ⟨q', hq', h'⟩ | hz
  exacts [hq' (Subtype.ext h' ▸ hq), hQR _ hq (.inl hz)]

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {γ : ℝ → S.surface.carrier}

variable (H κ) in
/-- The **rim** of the surface of the handlebody `H`, presented by `κ`: the points at level zero of
its boundary. -/
def rim : Set F := shadow H κ 0 '' levelZero H κ

/-- The rim is compact. -/
theorem isCompact_rim (hκ : Continuous κ) : IsCompact (rim H κ) := by
  have h0 : Continuous fun y : S.surface.carrier =>
      κ (H.toBordismB.outCollar (halfLineMk 0, y)) :=
    hκ.comp ((continuous_outCollar_mk H).comp (Continuous.prodMk_right (0 : ℝ)))
  exact ((isClosed_singleton.preimage (continuous_snd.comp h0)).isCompact).image
    (continuous_fst.comp h0)

/-- **A drawing in the collar makes no closed curves**, if it has none itself and each of its curves
has an end on the rim. -/
theorem IsDrawnOver.nonempty_inter_rim [T2Space F] {d ε : ℝ} {Y : Set (ℝ × ℝ)} {C C' : Set F}
    (h : IsDrawnOver H κ γ d Y C C') (hκ : Continuous κ) (hγ : Continuous γ)
    (hγ0 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ) (hdε : d < ε) (hv : IsVertical H κ ε C)
    (hC' : IsCompact C') (hY1 : ∀ z ∈ Y, |z.1| ≤ 1) {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {M : PlanarMatching m n} (hM : ∀ k k', M.partner (.inr k) ≠ .inr k')
    (hY : IsPlanarTangle x y 0 d Y M 0)
    (hC : ∀ x ∈ C, (connectedComponentIn C x ∩ rim H κ).Nonempty) :
    ∀ x ∈ C', (connectedComponentIn C' x ∩ rim H κ).Nonempty := by
  let Ψ : ℝ × ℝ → F := fun w => shadow H κ w.2 (γ w.1)
  have hΨ : Continuous Ψ := continuous_fst.comp (hκ.comp ((continuous_outCollar_mk H).comp
    (continuous_snd.prodMk (hγ.comp continuous_fst))))
  have hR : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc 0 d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, O, rfl, hK, -, -⟩ := hY.exists_pieces
  have hYK : ∀ z, K z ⊆ (⋃ z, K z) ∪ ⋃ i, O i := fun z =>
    (subset_iUnion K z).trans subset_union_left
  refine nonempty_connectedComponentIn_inter hC' (hR.image hΨ).isClosed (isCompact_rim hκ).isClosed
    (fun x hx => ?_) ?_ hC
  · by_cases hxd : ∃ y ∈ levelZero H κ, ∃ r ∈ Ico 0 d, shadow H κ r y = x
    · obtain ⟨y, hy, r, hr, rfl⟩ := hxd
      have hyγ : y ∉ γ '' Icc (-1) 1 := by
        rintro ⟨s, hs, rfl⟩
        exact hx ⟨(s, r), ⟨hs, Ico_subset_Icc_self hr⟩, rfl⟩
      rw [h.mem_iff y hy r (Ico_subset_Icc_self hr), hv y hy r ⟨hr.1, hr.2.trans hdε⟩]
      refine ⟨fun h => h.elim ?_ And.left, fun h => .inr ⟨h, hyγ⟩⟩
      rintro ⟨z, hz, -, rfl⟩
      exact (hyγ ⟨_, abs_le.1 (hY1 z hz), rfl⟩).elim
    · push Not at hxd
      exact h.off x hxd
  · rintro _ hx ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hz2, hz1⟩ := ((h.mem_iff _ (hγ0 _ hw.1) _ hw.2).1 hx).resolve_right
      fun h => h.2 ⟨_, hw.1, rfl⟩
    have hzw : Ψ w = Ψ z := by
      show shadow H κ w.2 (γ w.1) = shadow H κ z.2 (γ z.1)
      rw [hz1, hz2]
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hz.resolve_right fun h => by
      obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0)
    have hKC : Ψ '' K a ⊆ C' := by
      rintro _ ⟨u, hu, rfl⟩
      exact (h.mem_iff _ (hγ0 _ (abs_le.1 (hY1 u (hYK a hu)))) _ ((hK a).2.2.2.2 u hu).1).2
        (.inl ⟨u, hYK a hu, rfl, rfl⟩)
    -- an end of the curve on the rim
    obtain ⟨i, hi⟩ : ∃ i, (x i, (0 : ℝ)) ∈ K a := by
      rcases a with i | k
      · exact ⟨i, (hK (.inl i)).2.2.1⟩
      · rcases hk : M.partner (.inr k) with i | k'
        · refine ⟨i, ?_⟩
          have h1 := (hK (M.partner (.inr k))).2.2.1
          rw [(hK (.inr k)).2.2.2.1, hk] at h1
          exact h1
        · exact (hM k k' hk).elim
    refine ⟨Ψ (x i, 0), ?_, _, hγ0 _ (abs_le.1 (hY1 _ (hYK a hi))), rfl⟩
    exact ((hK a).2.1.isPreconnected.image Ψ hΨ.continuousOn).subset_connectedComponentIn
      (hzw ▸ mem_image_of_mem Ψ ha) hKC (mem_image_of_mem Ψ hi)

/-- The middle lines of flat bands at level zero are the curves of the surface. -/
theorem IsFlatFraming.image_fst {F : Type*} {κ : H.toBordismB.carrier → F × ℝ}
    {P : BandedPoints S} {ι : Type*} {Z : ι → Set F} {l : ι → ℝ} {C : Set F}
    {T K : Set H.toBordismB.carrier} (h : IsFlatFraming P H κ ∅ Z l C T K) (hκ : Injective κ) :
    (fun x => (κ x).1) '' K = C ∧ InjOn (fun x => (κ x).1) K ∧ κ '' K = C ×ˢ {0} := by
  have hK : κ '' K = C ×ˢ {0} := by simpa using h.curves
  have h0 : ∀ x ∈ K, (κ x).2 = 0 := fun x hx => (hK.subset (mem_image_of_mem κ hx)).2
  refine ⟨?_, fun x hx y hy h => hκ (Prod.ext h ((h0 x hx).trans (h0 y hy).symm)), hK⟩
  rw [← image_image (g := Prod.fst) (f := κ), hK, fst_image_prod _ (singleton_nonempty _)]

/-- The integral lattice of the banded points `P` is **spanned by a flat tangle** without closed
bands in the handlebody `H`, presented by `κ`. -/
def HasFlatSpan (p : ℕ) (A : ℂˣ) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) : Prop :=
  ∃ (C : Set F) (T K : Set H.toBordismB.carrier) (hT : P.IsTangle H.toBordismB.outCollar T),
    IsFlatFraming P H κ (∅ : Finset ℕ) (fun _ => ∅) (fun _ => 0) C T K ∧
    (∀ x ∈ C, (connectedComponentIn C x ∩ rim H κ).Nonempty) ∧
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ ≠ 0 ∧
    connectedLattice p A P = Submodule.span (integralRing p A)
      {PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩}

/-- There are diagrams of the vertices of all admissible colours. -/
theorem exists_isVertexDiagram (δ : ℂ) (p a b : ℕ) :
    ∃ V : ∀ c, TLCat.of δ c ⟶ TLCat.of δ (a + b), ∀ c, Admissible p a b c →
      IsVertexDiagram a b (V c) := by
  have h : ∀ c, ∃ V : TLCat.of δ c ⟶ TLCat.of δ (a + b), Admissible p a b c →
      IsVertexDiagram a b V := fun c => by
    by_cases hc : Admissible p a b c
    · obtain ⟨D, hD⟩ := exists_vertexMatching hc
      exact ⟨_, fun _ => ⟨D, rfl, hD⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose V hV using h
  exact ⟨V, hV⟩

variable {p : ℕ} {A : ℂˣ} {P : BandedPoints S} {i₁ i₂ : Fin P.count} {n : ℕ}
  {e : Fin n ↪ Fin P.count} {j : Fin n} (hp : p.Prime) (hp₃ : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hγ : IsWideInterval P i₁ i₂ γ) (hj : e j = i₁)
  (he : ∀ i, i ∈ range e ↔ i ≠ i₂) (ha : P.colour i₁ + 2 ≤ p) (hb : P.colour i₂ + 2 ≤ p)
include hp hp₃ hA hγ hj he ha hb

/-- If the lattices of all colours into which two points fuse are zero, so is theirs. -/
theorem connectedLattice_eq_bot_of_fused (h0 : ∀ c, Admissible p (P.colour i₁) (P.colour i₂) c →
    connectedLattice p A (fusedPoints P e j c) = ⊥) : connectedLattice p A P = ⊥ := by
  obtain ⟨φ, hφ⟩ := exists_isCableSlide (P.colour i₁) (P.colour i₂)
  obtain ⟨χ, hχ⟩ := hγ.exists_isWideEquiv hj he rfl hφ hp₃ hA
  obtain ⟨V, hV⟩ := exists_isVertexDiagram (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) p (P.colour i₁)
    (P.colour i₂)
  obtain ⟨t, r, h1, -, h3⟩ :=
    hχ.exists_forkMaps hp₃ hA rfl hp (hp.odd_of_ne_two (by omega)) ha hb hV
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [← h3 x]
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc := (Finset.mem_filter.1 hc).2
  have hr := (h1 c hc).2.2.1 x hx
  rw [h0 c hc, Submodule.mem_bot] at hr
  rw [hr, map_zero]

/-- **Two points which fuse into one colour.**  If the lattice of only one of the colours of a point
into which two points fuse is not zero, and a flat tangle without closed bands spans it, then one
spans the lattice of the two points. -/
theorem HasFlatSpan.of_fused [T2Space F] [IsEmpty E.surface.carrier]
    [ConnectedSpace H.toBordismB.carrier] (hκ : Continuous κ) (hκ' : Injective κ)
    (hP : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ levelZero H κ) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hγ0 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ) {c : ℕ}
    (hc : Admissible p (P.colour i₁) (P.colour i₂) c)
    (h : HasFlatSpan p A (fusedPoints P e j c) H κ)
    (h0 : ∀ c', Admissible p (P.colour i₁) (P.colour i₂) c' → c' ≠ c →
      connectedLattice p A (fusedPoints P e j c') = ⊥) : HasFlatSpan p A P H κ := by
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨φ, hφ⟩ := exists_isCableSlide (P.colour i₁) (P.colour i₂)
  obtain ⟨χ, hχ⟩ := hγ.exists_isWideEquiv hj he rfl hφ hp₃ hA
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hδ0 : δ ≠ 0 := by
    simpa using (isUnit_chebyshevS hp hodd hA hδ (j := 1) (by omega)).ne_zero
  obtain ⟨V, hV⟩ := exists_isVertexDiagram δ p (P.colour i₁) (P.colour i₂)
  obtain ⟨t, r, h1, -, h3⟩ := hχ.exists_forkMaps hp₃ hA hδ hp hodd ha hb hV
  obtain ⟨D, hDV, hD, -⟩ := hV c hc
  obtain ⟨C, T, K, hT, hflat, hC, hne, hspan⟩ := h
  -- the tangle with the vertex in the collar
  obtain ⟨ε, hε, hv, -⟩ := hflat.exists_isVertical hκ' hd₀ hlev (by simp)
  obtain ⟨η, hη, hex⟩ := hχ.exists_isFlatFraming hp₃ hA hδ hδ0 hκ' hP hd₀ hlev (by simp) hγ hγ0 hj
    he hφ D hT hflat
  obtain ⟨d, Y, C', T', K', hT', hd, hdε, hYη, hY, hdraw, hflat', hmk⟩ := hex ε hε
  have hrv : r c (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩) =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ := by
    rw [← hmk, ← hDV]
    exact (h1 c hc).2.2.2.2 _
  have key : ∀ x ∈ connectedLattice p A P, t c (r c x) = x := fun x hx => by
    refine (Finset.sum_eq_single c (fun c' hc' hne => ?_) fun hc' => ?_).symm.trans (h3 x)
    · have hc' := (Finset.mem_filter.1 hc').2
      have hr := (h1 c' hc').2.2.1 x hx
      rw [h0 c' hc' hne, Submodule.mem_bot] at hr
      rw [hr, map_zero]
    · exact (hc' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hc.2.2.1; omega), hc⟩)).elim
  have hC' : IsCompact C' := by
    rw [← (hflat'.image_fst hκ').1]
    exact (isCompact_of_isRelFramingOf hflat'.framing.isRelFramingOf).image
      (continuous_fst.comp hκ)
  have hL : PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ ∈ connectedLattice p A P :=
    Submodule.subset_span ⟨_, inferInstance, rfl⟩
  refine ⟨C', T', K', hT', hflat', hdraw.nonempty_inter_rim hκ hγ.contMDiff.continuous hγ0 hdε hv
    hC' (fun z hz => (hYη z hz).trans (by linarith)) (fun k k' h => ?_) hY hC, fun h => hne ?_,
    le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hL)⟩
  · exact hD k k' (by rw [← Sum.swap_swap (D.partner (.inl k))]; exact congrArg Sum.swap h)
  · rw [← hrv, h, map_zero]
  · have hx' := (h1 c hc).2.2.1 x hx
    rw [hspan] at hx'
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hx'
    refine Submodule.mem_span_singleton.2 ⟨k, ?_⟩
    rw [← key x hx, ← hk, ← hrv, LinearMap.map_smul_of_tower, key _ hL]

end FurtherTheorems.GraphLikeBasis
