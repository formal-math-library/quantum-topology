/-
2-deformations carried by diffeomorphisms of a front boundary.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Cylinder
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Transport
import Canon.Lemmas.Skein.BandLengthwise

/-!
# 2-deformations carried by a diffeomorphism

Let `V` and `V'` be handlebodies with 1-handles only.  A diffeomorphism `g` of their front
boundaries carries relative 2-handlebodies with the 1-handles of `V` and further ones to those with
the 1-handles of `V'` and further ones.  It carries isotopies of the framed link, slides and
cancelling pairs along.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsTransport g V₁ V₂`: the diffeomorphism `g` carries
  the 1-handles of `V₁` to those of `V₂`.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsTransport g W₁ W₂`: it carries also the framed link of
  `W₁` to that of `W₂`.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.transport`: cancelling pairs are
  carried to cancelling pairs.
* `FurtherNotions.RelativeHandlebody.Region.IsMatching.isLinkEquivalent`: isotopies and slides of framed
  links are carried along.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {V V' V₁ V₂ : OneHandlebody s t}
  {g : V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V'.region.Front}

/-- A band that is run through backwards. -/
theorem isBandFamily_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandFamily I fun i p => b i (-p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => (h1 i).comp (contDiff_fst.neg.prodMk contDiff_snd).contMDiff, fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_, fun i s t ht => h5 i _ t ht⟩
  · show b i (-(s + 1), t) = b i (-s, t)
    rw [← h2 i (-(s + 1)) t, neg_add_rev, neg_add_cancel_comm]
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (-q.1, q.2)) (s, t) :=
      ((differentiable_fst.neg.prodMk differentiable_snd) _).mdifferentiableAt
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ fun q : ℝ × ℝ => (-q.1, q.2)) (s, t))
    rw [mfderiv_comp (s, t) ((h1 i).mdifferentiable (by simp) (-s, t)) hd]
    refine (h3 i (-s) t ht).comp ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_prodMap_id (ρ := Neg.neg) differentiable_neg.differentiableAt (by simp)
  · obtain ⟨rfl, rfl, k, hk⟩ := h4 i j _ t _ t' ht ht' h
    exact ⟨rfl, rfl, -k, by push_cast; linarith⟩

/-- Bands sweep out the same set when they are run through backwards. -/
theorem bandSet_reverse {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    (bandSet fun i p => b i (-p.1, p.2)) = bandSet b := by
  ext x
  exact ⟨fun ⟨i, s, t, ht, h⟩ => ⟨i, -s, t, ht, h⟩,
    fun ⟨i, s, t, ht, h⟩ => ⟨i, -s, t, ht, by simpa⟩⟩

/-- The handlebodies `V₁` and `V₂` have the 1-handles of `V` and `V'` and further ones, and the
diffeomorphism `g` of the front boundaries of `V` and `V'` carries the further 1-handles of `V₁` to
those of `V₂`. -/
structure OneHandlebody.IsTransport (g : V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V'.region.Front)
    (V₁ V₂ : OneHandlebody s t) : Prop where
  height_left : V₁.height = V.height
  height_right : V₂.height = V'.height
  subset_left : V.handles ⊆ V₁.handles
  subset_right : V'.handles ⊆ V₂.handles
  exists_right : ∀ φ ∈ V₁.handles \ V.handles, ∃ φ' ∈ V₂.handles \ V'.handles,
    Region.SendsFeet g φ φ'
  exists_left : ∀ φ' ∈ V₂.handles \ V'.handles, ∃ φ ∈ V₁.handles \ V.handles,
    Region.SendsFeet g φ φ'

/-- The handles of a handlebody with more handles than `V`. -/
theorem OneHandlebody.region_feet_eq (hh : V₁.height = V.height) (hs : V.handles ⊆ V₁.handles) :
    V₁.region.feet = V.region.feet ∪ V₁.handles \ V.handles := by
  show standardFeet s 0 ∪ V₁.handles ∪ standardFeet t V₁.height =
    standardFeet s 0 ∪ V.handles ∪ standardFeet t V.height ∪ V₁.handles \ V.handles
  rw [hh, union_right_comm _ (standardFeet t V.height), union_assoc _ V.handles,
    union_sdiff_cancel hs]

/-- Handlebodies of equal height are drawn in the same slab. -/
theorem OneHandlebody.region_carrier_eq (hh : V₁.height = V.height) :
    V₁.region.carrier = V.region.carrier :=
  congrArg slab hh

/-- Two framed links are joined by isotopies and slides. -/
def IsLinkEquivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] : FramedLink I M → FramedLink I M → Prop :=
  Relation.EqvGen fun L L' => L.IsotopicB L' ∨ IsLinkSlide L L'

/-- A diffeomorphism of front boundaries carries isotopies and slides along. -/
theorem Region.IsMatching.isLinkEquivalent {R₀ R₀' R R' : Region}
    {g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front} (h : Region.IsMatching g R R')
    {L L' : FramedLink (𝓡 3) R.Front} (hL : IsLinkEquivalent L L') :
    IsLinkEquivalent (h.mapLink L) (h.mapLink L') := by
  have h0 : Disjoint (range h.map) ((∅ : FramedLink (𝓡 3) R'.Front) : Set R'.Front) :=
    disjoint_empty _
  have hu : ∀ L, (h.mapLink L : Set R'.Front) =
      h.map '' L ∪ ((∅ : FramedLink (𝓡 3) R'.Front) : Set R'.Front) := fun L =>
    (union_empty _).symm
  induction hL with
  | rel L L' hL => exact .rel _ _ (hL.imp
      (fun hL => isotopicB_image_union h.contMDiff_map h.injective_map h.injective_mfderiv_map h0 hL
        (hu L) (hu L'))
      fun hL => hL.image_union h.contMDiff_map h.injective_map h.injective_mfderiv_map h0 (hu L)
        (hu L'))
  | refl L => exact .refl _
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Handlebodies whose framed links are joined by isotopies and slides are 2-equivalent. -/
theorem IsLinkEquivalent.twoEquivalent {W : Handlebody s t}
    {L L' : FramedLink (𝓡 3) W.region.Front} (h : IsLinkEquivalent L L') :
    (W.withLink L).TwoEquivalent (W.withLink L') := by
  induction h with
  | rel L L' h => exact .rel _ _ (h.imp (fun h => Or.inr ⟨L', h, rfl⟩) fun h => Or.inr ⟨L', h, rfl⟩)
  | refl L => exact .refl _
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans _ _ _ ih'

namespace OneHandlebody.IsTransport

variable (h : OneHandlebody.IsTransport g V₁ V₂)

include h in
/-- The inverse diffeomorphism carries the 1-handles back. -/
theorem symm : OneHandlebody.IsTransport g.symm V₂ V₁ where
  height_left := h.height_right
  height_right := h.height_left
  subset_left := h.subset_right
  subset_right := h.subset_left
  exists_right φ hφ := (h.exists_left φ hφ).imp fun _ h => ⟨h.1, h.2.symm⟩
  exists_left φ hφ := (h.exists_right φ hφ).imp fun _ h => ⟨h.1, h.2.symm⟩

include h in
/-- The diffeomorphism respects the identifications. -/
theorem isMatching : Region.IsMatching g V₁.region V₂.region :=
  Region.isMatching (region_carrier_eq h.height_left) (region_carrier_eq h.height_right)
    (region_feet_eq h.height_left h.subset_left) (region_feet_eq h.height_right h.subset_right)
    h.exists_right h.exists_left

include h in
/-- Two handles of `V₂` that are images of the same handle are equal. -/
theorem eq_right {φ φ' φ'' : AttachingMap} (h' : Region.SendsFeet g φ φ')
    (h'' : Region.SendsFeet g φ φ'') (hφ' : φ' ∈ V₂.handles) (hφ'' : φ'' ∈ V₂.handles) :
    φ' = φ'' := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have hsub : V'.region.feet ⊆ V₂.region.feet :=
    (region_feet_eq h.height_right h.subset_right).ge.trans' subset_union_left
  obtain ⟨e, ρ, h1⟩ := h'.symm.exists_eq hsub (Or.inl (Or.inr hφ'))
  obtain ⟨e', ρ', h2⟩ := h''
  have h3 := h1 false 0 h0 (φ'' (xor false e') (ρ' 0)) (Region.sends_symm_iff.2 (h2 false 0 h0))
  exact (V₂.isFeet.injective φ'' (Or.inl (Or.inr hφ'')) φ' (Or.inl (Or.inr hφ')) _ _ _
    (by simp) _ (by simp) h3).1.symm

end OneHandlebody.IsTransport

/-- The diffeomorphism `g` carries the 1-handles of `W₁` other than those of `V` to those of `W₂`
other than those of `V'`, and the framed link of `W₁` to that of `W₂`. -/
structure Handlebody.IsTransport (g : V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V'.region.Front)
    (W₁ W₂ : Handlebody s t) : Prop extends
    OneHandlebody.IsTransport g W₁.toOneHandlebody W₂.toOneHandlebody where
  mem_trace_iff : ∀ p q, Region.Sends g p q → (p ∈ W₁.trace ↔ q ∈ W₂.trace)

namespace Handlebody

variable {W₁ W₂ : Handlebody s t}

/-- The inverse diffeomorphism carries 1-handles and link back. -/
theorem IsTransport.symm (h : IsTransport g W₁ W₂) : IsTransport g.symm W₂ W₁ :=
  ⟨h.toIsTransport.symm, fun p q hpq => (h.mem_trace_iff q p (Region.sends_symm_iff.1 hpq)).symm⟩

/-- The framed link of `W₂` is the image of that of `W₁`. -/
theorem IsTransport.link_eq (h : IsTransport g W₁ W₂) :
    W₂.link = h.isMatching.mapLink W₁.link := by
  refine FramedLink.ext (W₂.region.trace_injective (Set.ext fun q => ?_))
  constructor
  · intro hq
    obtain ⟨p, hp⟩ := h.symm.isMatching.exists_sends ⟨q, hq.1⟩
    have hp := Region.sends_symm_iff.1 hp
    exact (h.isMatching.mem_trace_image_iff hp).2 ((h.mem_trace_iff _ _ hp).2 hq)
  · intro hq
    obtain ⟨p, hp⟩ := h.symm.isMatching.exists_sends ⟨q, hq.1⟩
    have hp := Region.sends_symm_iff.1 hp
    exact (h.mem_trace_iff _ _ hp).1 ((h.isMatching.mem_trace_image_iff hp).1 hq)

/-- Other framed links are carried along. -/
theorem IsTransport.withLink (h : IsTransport g W₁ W₂) (L : FramedLink (𝓡 3) W₁.region.Front) :
    IsTransport g (W₁.withLink L) (W₂.withLink (h.isMatching.mapLink L)) :=
  ⟨h.toIsTransport, fun _ _ hpq => (h.isMatching.mem_trace_image_iff hpq).symm⟩

/-! ### Cancelling pairs -/

/-- A band that runs once through the tube of a handle is carried to such a band. -/
theorem RunsOnce.exists_transport {R₀ R₀' R R' : Region} {g : R₀.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ R₀'.Front}
    (hg : Region.IsMatching g R R') {φ φ' : AttachingMap} (hφ : Region.SendsFeet g φ φ')
    (hR : φ ∈ R.feet) (hc : ∀ b, ∀ v ∈ shell, φ b v ∈ R.carrier)
    {k : ℝ × ℝ → R.Front} (h : RunsOnce R φ k) (hk : IsBandFamily (𝓡 3) fun _ : Fin 1 => k) :
    ∃ k' : ℝ × ℝ → R'.Front, IsBandFamily (𝓡 3) (fun _ : Fin 1 => k') ∧ RunsOnce R' φ' k' ∧
      (bandSet fun _ : Fin 1 => k') = hg.map '' bandSet fun _ : Fin 1 => k := by
  obtain ⟨γ, hγ, h⟩ := h
  obtain ⟨e, ρ, hφ⟩ := hφ.symm
  have hb : IsBandFamily (𝓡 3) fun _ : Fin 1 => hg.map ∘ k :=
    hk.comp_of_injOn hg.contMDiff_map hg.injective_map.injOn
      (fun x _ => hg.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint
  have hs : (bandSet fun _ : Fin 1 => hg.map ∘ k) = hg.map '' bandSet fun _ : Fin 1 => k :=
    bandSet_comp hg.map _
  have key : ∀ v ∈ shell, ∀ x, φ' false v ∈ R'.trace {hg.map x} ↔ φ e (ρ v) ∈ R.trace {x} :=
    fun v hv x => by
      have hv := Region.sends_symm_iff.1 (hφ false v (mem_closedBall_of_mem_shell hv))
      rw [← image_singleton, hg.mem_trace_image_iff hv, Bool.false_xor]
  cases e
  · refine ⟨_, hb, ⟨fun t => ρ.symm (γ t), fun t => by simpa using hγ t, fun s t hs ht v hv => ?_⟩,
      hs⟩
    rw [comp_apply, key v hv, h s t hs ht _ (by simpa [shell] using hv), ← map_smul,
      ← ρ.symm_apply_apply v, ρ.symm.injective.eq_iff, ρ.symm_apply_apply]
  · refine ⟨_, isBandFamily_reverse hb, ⟨fun t => ρ.symm (γ t), fun t => by simpa using hγ t,
      fun s t hs ht v hv => ?_⟩, (bandSet_reverse _).trans hs⟩
    have hw : ρ v ∈ shell := by simpa [shell] using hv
    have hw' := invert_mem_shell hw
    have h1 : φ true (ρ v) ∈ R.trace {k (-s, t)} ↔ φ false (invert (ρ v)) ∈ R.trace {k (-s, t)} :=
      ⟨fun h => Region.mem_trace_of_rel h (Region.apply_mem_outside hR hw' (hc _ _ hw'))
        (Or.inr ⟨φ, hR, true, _, hw, rfl, rfl⟩),
      fun h => Region.mem_trace_of_rel h (Region.apply_mem_outside hR hw (hc _ _ hw))
        (Or.inr ⟨φ, hR, false, _, hw', rfl, by rw [invert_invert]; rfl⟩)⟩
    have h2 : invert (ρ v) = (2 : ℝ) ^ (4 * -s) • γ t ↔ v = (2 : ℝ) ^ (4 * s) • ρ.symm (γ t) := by
      rw [← map_smul, ρ.eq_symm_apply, ← (LeftInverse.injective invert_invert).eq_iff (a := ρ v),
        invert_smul (hγ t) (by positivity), ← Real.rpow_neg zero_le_two, mul_neg]
    refine (key v hv _).trans ?_
    rw [h1, h _ t (by rwa [abs_neg]) ht _ hw', abs_neg, h2]

/-- Cancelling pairs are carried to cancelling pairs. -/
theorem IsCancellingPair.transport {W₁' W₂' : Handlebody s t} (hp : W₁.IsCancellingPair W₁')
    (h : IsTransport g W₁ W₂) (h' : IsTransport g W₁' W₂') (hs : W₂.handles ⊆ W₂'.handles) :
    W₂.IsCancellingPair W₂' := by
  obtain ⟨φ, hφ, -, hH, hd, k, hk, hk1, hkd, hkt⟩ := hp
  have hφ₁ : φ ∈ W₁'.handles := hH.ge (mem_insert _ _)
  obtain ⟨φ', hφ', hφφ'⟩ := h'.exists_right φ ⟨hφ₁, fun h0 => hφ (h.subset_left h0)⟩
  have hsub : V.region.feet ⊆ W₁'.region.feet :=
    (OneHandlebody.region_feet_eq h'.height_left h'.subset_left).ge.trans' subset_union_left
  obtain ⟨k', hk', hk1', e⟩ := hk1.exists_transport h'.isMatching hφφ' (Or.inl (Or.inr hφ₁))
    (fun b v hv => W₁'.mem_slab φ hφ₁ b v (mem_closedBall_of_mem_shell hv)) hk
  have hex : ∀ q ∈ V'.region.outside, ∃ p, Region.Sends g p q := fun q hq =>
    (Region.exists_sends (g := g.symm) hq).imp fun _ => Region.sends_symm_iff.1
  have hk'' : ∀ p q, Region.Sends g p q → (q ∈ W₂'.region.trace (bandSet fun _ : Fin 1 => k') ↔
      p ∈ W₁'.region.trace (bandSet fun _ : Fin 1 => k)) := fun p q hpq => by
    rw [e, h'.isMatching.mem_trace_image_iff hpq]
  refine ⟨φ', fun h0 => ?_, h'.height_right.trans h.height_right.symm, ?_, ?_, k', hk', hk1', ?_,
    ?_⟩
  · obtain ⟨ψ, hψ, hψ'⟩ := h.exists_left φ' ⟨h0, hφ'.2⟩
    refine hφ ?_
    rw [← h'.symm.eq_right hψ'.symm hφφ'.symm (hH.ge (mem_insert_of_mem _ hψ.1)) hφ₁]
    exact hψ.1
  · refine Subset.antisymm (fun χ' hχ' => ?_) (insert_subset hφ'.1 hs)
    by_cases hV : χ' ∈ V'.handles
    · exact Or.inr (h.subset_right hV)
    obtain ⟨χ, hχ, hχχ'⟩ := h'.exists_left χ' ⟨hχ', hV⟩
    obtain rfl | hχW := hH.le hχ.1
    · exact Or.inl (h'.eq_right hχχ' hφφ' hχ' hφ'.1)
    · obtain ⟨χ'', hχ'', hs'⟩ := h.exists_right χ ⟨hχW, hχ.2⟩
      rw [h'.eq_right hχχ' hs' hχ' (hs hχ''.1)]
      exact Or.inr hχ''.1
  · obtain ⟨e, ρ, he⟩ := hφφ'.exists_eq hsub (Or.inl (Or.inr hφ₁))
    rw [disjoint_left]
    rintro _ hq ⟨_, rfl, b, v, hv, rfl⟩
    obtain ⟨p, hp⟩ := hex _ (h.isMatching.outside_le_right hq.1)
    refine disjoint_left.1 hd ((h.mem_trace_iff _ _ hp).2 hq) ⟨φ, rfl, xor b e, ρ v, ?_, ?_⟩
    · simpa using hv
    · exact (he b v hv p hp).symm
  · rw [disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp⟩ := hex _ (h.isMatching.outside_le_right hq.1)
    exact disjoint_left.1 hkd ((h.mem_trace_iff _ _ hp).2 hq) ((hk'' p q hp).1 hq')
  · ext q
    by_cases hq : q ∈ V'.region.outside
    · obtain ⟨p, hp⟩ := hex q hq
      rw [← h'.mem_trace_iff _ _ hp, hkt, mem_union, mem_union, h.mem_trace_iff _ _ hp, hk'' p q hp]
    · refine iff_of_false (fun h0 => hq (h'.isMatching.outside_le_right h0.1)) ?_
      rintro (h0 | h0)
      · exact hq (h.isMatching.outside_le_right h0.1)
      · exact hq (h'.isMatching.outside_le_right h0.1)

end Handlebody

end FurtherNotions.RelativeHandlebody

end
