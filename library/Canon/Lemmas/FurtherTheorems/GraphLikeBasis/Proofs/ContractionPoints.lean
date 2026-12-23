/-
Handlebodies of lollipop trees with a contracted fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Contraction

/-!
# The handlebody of a contracted fork

* `FurtherTheorems.GraphLikeBasis.IsContraction.isFlatPresentation`: if a handlebody is the product of
  a neighbourhood of a banded graph and an interval, it is one for the contraction of a fork, with
  one banded point less.
-/

open scoped Manifold ContDiff
open Set Function BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool} {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
  {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE}

/-- Points on the ends of strips are equal only for the same half-edge. -/
theorem eq_of_strip_end_eq (G : Skein.StripGraph F nV nE) {h h' : Fin nE × Bool} {s s' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (he : G.strip h.1 (if h.2 then 1 else 0, s) = G.strip h'.1 (if h'.2 then 1 else 0, s')) :
    h = h' ∧ s = s' := by
  have hmem : ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun b s hs => ⟨by cases b <;> simp, hs⟩
  obtain ⟨h1, h2⟩ := G.strip_injective _ _ _ (hmem _ _ hs) _ (hmem _ _ hs') he
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  refine ⟨Prod.ext h1 ?_, h4⟩
  cases hx : h.2 <;> cases hy : h'.2 <;> simp_all

/-- The surface of a graph lies in the graph. -/
theorem _root_.Skein.StripGraph.pointSurface_subset_support (G : Skein.StripGraph F nV nE) :
    G.pointSurface ⊆ G.support :=
  union_subset_union_left _ (iUnion_mono fun _ => iUnion_subset fun _ => Subset.rfl)

namespace IsContraction

variable (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k) (hf : IsFork G h₁ h₂ h₃)

include hc hf

/-- The surface of the contraction lies in that of the graph. -/
theorem pointSurface_subset : G'.pointSurface ⊆ G.pointSurface := by
  have hdisc : ∀ y, (G.halfEdges y).card ≠ 1 → G.disc y ⊆ G.pointSurface :=
    fun y hy x hx => Or.inl (mem_iUnion₂.2 ⟨y, hy, hx⟩)
  have hstrip : ∀ e, G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G.pointSurface :=
    fun e x hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩)
  refine union_subset (iUnion₂_subset fun x hx => ?_) (iUnion_subset fun e => ?_)
  · have h : f x ≠ G.ends h₃.1 h₃.2 := fun h => by
      obtain ⟨e, he⟩ := hc.exists_edge hf
      exact hx (by rw [hc.halfEdges_eq hf h he, Finset.card_singleton])
    rw [hc.card_halfEdges hf h] at hx
    rw [hc.disc]
    by_cases h' : f x = G.ends h₃.1 !h₃.2
    · rw [h', contractedDisc_right hf]
      exact union_subset (union_subset (hdisc _ (by rw [hf.card]; norm_num)) (hstrip _))
        (hdisc _ (h' ▸ hx))
    · rw [contractedDisc_of_ne h h']
      exact hdisc _ hx
  · rw [hc.strip]
    by_cases h : k e = h₃.1
    · rw [h, image_contractedStrip_fst]
      exact hstrip _
    · rw [contractedStrip_of_ne h]
      exact hstrip _

/-- The surface of the graph is that of the contraction and the missing edge. -/
theorem pointSurface_subset_union (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) :
    G.pointSurface ⊆ G'.pointSurface ∪ G.strip h₂.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  have hfw : f (G'.ends e₃ !h₃.2) = G.ends h₃.1 !h₃.2 := by rw [hc.ends, he₃]
  have hdisc : ∀ x, f x ≠ G.ends h₃.1 h₃.2 → (G.halfEdges (f x)).card ≠ 1 →
      G'.disc x ⊆ G'.pointSurface := fun x h hx y hy => by
    rw [← hc.card_halfEdges hf h] at hx
    exact Or.inl (mem_iUnion₂.2 ⟨x, hx, hy⟩)
  have hstrip : ∀ e, G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G'.pointSurface :=
    fun e y hy => Or.inr (mem_iUnion.2 ⟨e, hy⟩)
  have h3 := hdisc (G'.ends e₃ !h₃.2) (hfw ▸ hf.ends_ne_ends.symm) (hfw ▸ hw)
  rw [hc.disc, hfw, contractedDisc_right hf, union_subset_iff, union_subset_iff] at h3
  refine union_subset (iUnion₂_subset fun y hy => ?_) (iUnion_subset fun e => ?_)
  · refine Subset.trans ?_ subset_union_left
    by_cases h : y = G.ends h₃.1 h₃.2
    · exact h ▸ h3.1.1
    by_cases h' : y = G.ends h₃.1 !h₃.2
    · exact h' ▸ h3.2
    obtain ⟨x, rfl⟩ := hc.exists_vertex_eq (v := y) (fun h1 => hy (h1 ▸ hf.left))
      fun h2 => hy (h2 ▸ hf.right)
    rw [← contractedDisc_of_ne h h', ← hc.disc]
    exact hdisc x h hy
  · by_cases h2 : e = h₂.1
    · exact h2 ▸ subset_union_right
    refine Subset.trans ?_ subset_union_left
    by_cases h1 : e = h₁.1
    · have := hstrip e₃
      rwa [hc.strip, he₃, image_contractedStrip_fst, ← h1] at this
    by_cases h : e = h₃.1
    · exact h ▸ h3.1.2
    obtain ⟨e, rfl⟩ := hc.exists_apply_eq h1 h2
    rw [← contractedStrip_of_ne h, ← hc.strip]
    exact hstrip e

/-- The contraction does not meet the disc of the missing vertex. -/
theorem disjoint_disc_support : Disjoint (G.disc (G.ends h₂.1 !h₂.2)) G'.support := by
  rw [hc.support_eq hf]
  refine disjoint_union_right.2 ⟨disjoint_iUnion₂_right.2 fun y hy => ?_,
    disjoint_iUnion₂_right.2 fun e he => ?_⟩
  · exact G.disjoint_disc _ _ (Ne.symm hy)
  · exact (disjoint_strip_disc G fun b h => he (congrArg Prod.fst
      (eq_of_card_eq_one (h := (h₂.1, !h₂.2)) (h' := (e, b)) hf.right h))).symm

variable [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {o : Manifold.Orientation (𝓡 2) F}
  {point : Fin nV → ℕ}

/-- **The handlebody of a contracted fork.** -/
theorem isFlatPresentation (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1)
    (hκ : IsFlatPresentation G o point P H κ) {i₁ i₂ : Fin P.count}
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    {n : ℕ} {j : Fin n ↪ Fin P.count} (hj : range j = {i₂}ᶜ) {x : Fin nV'}
    (hx : f x = G.ends h₃.1 h₃.2) {c : ℕ} {colour : Fin n → ℕ}
    (hcol : ∀ i, colour i = if j i = i₁ then c else P.colour (j i)) :
    IsFlatPresentation G' o (update (point ∘ f) x c) (subPoints P j colour) H κ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  have hxe : G'.ends e₃ h₃.2 = x := f.injective (by rw [hc.ends, he₃, hx])
  have hone : G'.halfEdges x = {(e₃, h₃.2)} := hc.halfEdges_eq hf hx he₃
  have hend : ∀ s, G'.strip e₃ (if h₃.2 then 1 else 0, s) =
      G.strip h₁.1 (if !h₁.2 then 1 else 0, s) := fun s => by
    rw [hc.strip, he₃]
    simpa using contractedStrip_end (G := G) (h₁ := h₁) (h₃ := h₃) false s
  have hcoll : ∀ {i i' : Fin P.count},
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i' 0)) → i = i' := fun h =>
    (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
      (H.toBordismB.isOpenEmbedding_outCollar.injective (hκ.injective h)))).1
  have hi : i₁ ≠ i₂ := by
    rintro rfl
    exact hf.fst_ne.1 (Prod.ext_iff.1 (eq_of_strip_end_eq G (h := (h₁.1, !h₁.2))
      (h' := (h₂.1, !h₂.2)) h0 h0 (congrArg Prod.fst (hi₁.symm.trans hi₂))).1).1
  have hji : ∀ i, i ≠ i₂ → ∃ l, j l = i := fun i hi => hj.superset hi
  have hat : ∀ {i : Fin P.count} {h h' : Fin nE × Bool} {ε : ℝ}, (∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)) →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h'.1 (if h'.2 then 1 else 0, 0), 0) → h = h' := fun heq h' =>
    (eq_of_strip_end_eq G h0 h0 (by
      simpa using congrArg Prod.fst ((heq 0 h0).symm.trans h'))).1
  refine ⟨hκ.contMDiff, hκ.injective, hκ.preserves, hκ.range_eq, fun y hy => ?_, fun l => ?_,
    fun h hh => ?_, ?_, fun l l' hl => hκ.directed (j l) (j l') (j.injective.ne hl)⟩
  · obtain ⟨z, hz, hz'⟩ := hκ.inside y (hc.pointSurface_subset hf hy)
    refine ⟨z, hz, fun hb => ?_⟩
    obtain ⟨i, t, ht, rfl⟩ := hz' hb
    obtain ⟨l, rfl⟩ := hji i (by
      rintro rfl
      obtain ⟨h, -, -, ε, hε, heq⟩ := hκ.ends i
      obtain rfl := hat heq (h' := (h₂.1, !h₂.2)) hi₂
      have hεt : ε * t ∈ Icc (-1 : ℝ) 1 := by
        rcases hε with rfl | rfl
        exacts [by simpa using ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      have h1 := G.strip_end_mem_disc h₂.1 (!h₂.2) hεt
      have h2 : G.strip h₂.1 (if !h₂.2 then 1 else 0, ε * t) = y :=
        congrArg Prod.fst ((heq t ht).symm.trans hz)
      exact disjoint_left.1 (hc.disjoint_disc_support hf) h1
        (G'.pointSurface_subset_support (h2 ▸ hy)))
    exact ⟨l, t, ht, rfl⟩
  · obtain ⟨h, hh, hcl, ε, hε, heq⟩ := hκ.ends (j l)
    by_cases hl : j l = i₁
    · obtain rfl := hat heq (h' := (h₁.1, !h₁.2)) (hl ▸ hi₁)
      refine ⟨(e₃, h₃.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_, ε, hε, fun t ht => ?_⟩
      · rw [hxe, hone, Finset.card_singleton]
      · rw [hxe, update_self]
        exact ((hcol l).trans (if_pos hl)).symm
      · rw [hend]
        exact heq t ht
    have hcard := (Finset.mem_filter.1 hh).2
    have hne : ∀ {i : Fin P.count} {h' : Fin nE × Bool},
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
          (G.strip h'.1 (if h'.2 then 1 else 0, 0), 0) → j l ≠ i → h ≠ h' := by
      rintro i h' hi' hli rfl
      exact hli (hcoll ((heq 0 h0).trans (by rw [mul_zero, hi'])))
    have hv : G.ends h.1 h.2 ≠ G.ends h₃.1 h₃.2 := fun h' => by
      rw [h', hf.card] at hcard
      omega
    have hedge : ∀ h' : Fin nE × Bool, G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 → h ≠ (h'.1, !h'.2) →
        h.1 ≠ h'.1 := fun h' h1 h2 h3 => by
      rcases Bool.eq_or_eq_not h.2 h'.2 with h4 | h4
      exacts [hv (by rw [h3, h4, h1]), h2 (Prod.ext h3 h4)]
    have h3 : h.1 ≠ h₃.1 := hedge h₃ rfl fun h' => hw (by rw [h'] at hcard; exact hcard)
    obtain ⟨e, he⟩ := hc.exists_apply_eq
      (hedge h₁ hf.ends_left (hne (h' := (h₁.1, !h₁.2)) hi₁ hl))
      (hedge h₂ hf.ends_right (hne (h' := (h₂.1, !h₂.2)) hi₂ fun h' => hj.subset ⟨l, rfl⟩ h'))
    have hfe : f (G'.ends e h.2) = G.ends h.1 h.2 := by rw [hc.ends, he]
    refine ⟨(e, h.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_, ε, hε, fun t ht => ?_⟩
    · rw [hc.card_halfEdges hf (hfe ▸ hv), hfe, hcard]
    · rw [update_of_ne fun h' => hv (by rw [← hfe, h', hx]), comp_apply, hfe, hcl]
      exact ((hcol l).trans (if_neg hl)).symm
    · rw [hc.strip, he, contractedStrip_of_ne h3]
      exact heq t ht
  · have hcard := (Finset.mem_filter.1 hh).2
    by_cases hx' : G'.ends h.1 h.2 = x
    · obtain rfl : h = (e₃, h₃.2) := Finset.mem_singleton.1
        (hone ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩)
      obtain ⟨l, rfl⟩ := hji i₁ hi
      exact ⟨l, by rw [hend]; exact hi₁⟩
    have hv : f (G'.ends h.1 h.2) ≠ G.ends h₃.1 h₃.2 := fun h' =>
      hx' (f.injective (h'.trans hx.symm))
    rw [hc.card_halfEdges hf hv, hc.ends] at hcard
    rw [hc.ends] at hv
    obtain ⟨i, hi'⟩ := hκ.points (k h.1, h.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard⟩)
    obtain ⟨l, rfl⟩ := hji i (by
      rintro rfl
      exact (hc.apply_ne h.1).2 (Prod.ext_iff.1 (eq_of_strip_end_eq G (h := (k h.1, h.2))
        (h' := (h₂.1, !h₂.2)) h0 h0 (congrArg Prod.fst (hi'.symm.trans hi₂))).1).1)
    refine ⟨l, ?_⟩
    rw [hc.strip, contractedStrip_of_ne fun h3 => ?_]
    · exact hi'
    · rcases Bool.eq_or_eq_not h.2 h₃.2 with h4 | h4
      exacts [hv (by rw [h3, h4]), hw (by rw [← h3, ← h4]; exact hcard)]
  · obtain ⟨δ, hδ, h⟩ := hκ.level
    exact ⟨δ, hδ, fun l r hr t ht => h (j l) r hr t ht⟩

end IsContraction

end FurtherTheorems.GraphLikeBasis
