/-
Lollipop trees with a contracted fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MergedDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut

/-!
# Lollipop trees with a contracted fork

At a fork of a lollipop tree one of the two edges to univalent vertices is removed, and the other
one takes the place of the third edge of the fork, which is contracted: with its two vertices it
becomes the disc of one vertex.

* `FurtherTheorems.GraphLikeBasis.IsContraction`: one banded graph is the contraction of a fork of
  another one.
* `FurtherTheorems.GraphLikeBasis.IsFork.exists_isContraction`: every fork can be contracted.
* `FurtherTheorems.GraphLikeBasis.IsContraction.isGraphLikeTree`: the result is a lollipop tree.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool}

/-- The rectangle `[0, 1] × [-1, 1]`, run backwards along the first side if `r` holds. -/
def turnStrip (r : Bool) (q : ℝ × ℝ) : ℝ × ℝ := (bif r then 1 - q.1 else q.1, q.2)

theorem turnStrip_turnStrip (r : Bool) (q : ℝ × ℝ) : turnStrip r (turnStrip r q) = q := by
  cases r <;> simp [turnStrip]

theorem turnStrip_end (r b : Bool) (s : ℝ) :
    turnStrip r (if b then 1 else 0, s) = (if xor b r then 1 else 0, s) := by
  cases r <;> cases b <;> simp [turnStrip]

theorem turnStrip_mem (r : Bool) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    turnStrip r q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  cases r
  · exact hq
  · exact ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hq.2⟩

/-- A smooth and immersed strip is so if it is run backwards. -/
theorem turnStrip_smooth {φ : ℝ × ℝ → F}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) φ (Icc 0 1 ×ˢ Icc (-1) 1) q)) (r : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (φ ∘ turnStrip r) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (φ ∘ turnStrip r) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  cases r
  · exact hφ
  have hm : MapsTo (turnStrip true) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun q hq => turnStrip_mem true hq
  let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hℓ : ∀ q, HasFDerivAt (turnStrip true) Λ q := fun q =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_sub 1).prodMk
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hs : ContDiff ℝ ∞ (turnStrip true) := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨hφ.1.comp hs.contMDiff.contMDiffOn hm, fun q hq => ?_⟩
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) q hq)
  have hg := ((hφ.1 _ (hm hq)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  rw [(hg.comp q (hℓ q).hasMFDerivAt.hasMFDerivWithinAt hm).mfderivWithin huniq]
  intro v w h
  have h2 : Λ v = Λ w := hφ.2 _ (hm hq) h
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  exact Prod.ext_iff.2 (by simpa [Λ] using h2)

/-- The third edge of a fork is no loop. -/
theorem IsFork.ends_ne_ends (hf : IsFork G h₁ h₂ h₃) :
    G.ends h₃.1 h₃.2 ≠ G.ends h₃.1 !h₃.2 := fun h => by
  have h1 : (h₃.1, !h₃.2) ∈ G.halfEdges (G.ends h₃.1 h₃.2) := by
    simp [Skein.StripGraph.halfEdges, ← h]
  rw [hf.eq] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1
  rcases h1 with h1 | h1 | h1
  exacts [hf.fst_ne.2.1 h1.1.symm, hf.symm.fst_ne.2.1 h1.1.symm, Bool.not_ne_self _ h1.2]

/-- The third edge of a fork does not lead to the univalent vertex of the first one. -/
theorem IsFork.ends_ne_ends_not (hf : IsFork G h₁ h₂ h₃) :
    G.ends h₁.1 (!h₁.2) ≠ G.ends h₃.1 !h₃.2 := fun h => hf.fst_ne.2.1
  (congrArg Prod.fst (eq_of_card_eq_one (h := (h₁.1, !h₁.2)) (h' := (h₃.1, !h₃.2)) hf.left
    h.symm)).symm

/-- The edges that are not in a fork do not meet it. -/
theorem IsFork.ends_ne_of_ne (hf : IsFork G h₁ h₂ h₃) {e : Fin nE} (h1 : e ≠ h₁.1)
    (h2 : e ≠ h₂.1) (h3 : e ≠ h₃.1) (b : Bool) :
    G.ends e b ≠ G.ends h₃.1 h₃.2 ∧ G.ends e b ≠ G.ends h₁.1 !h₁.2 := by
  refine ⟨fun h => ?_, fun h => h1 (congrArg Prod.fst
    (eq_of_card_eq_one (h := (h₁.1, !h₁.2)) (h' := (e, b)) hf.left h))⟩
  have h' : (e, b) ∈ G.halfEdges (G.ends h₃.1 h₃.2) := by simpa [Skein.StripGraph.halfEdges]
  rw [hf.eq] at h'
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h'
  tauto

variable (G h₁ h₃) in
/-- The disc of the vertex `v`, if the edge of `h₃` is contracted and that of `h₁` takes its
place. -/
def contractedDisc (v : Fin nV) : Set F :=
  if v = G.ends h₃.1 h₃.2 then G.disc (G.ends h₁.1 !h₁.2)
  else if v = G.ends h₃.1 !h₃.2 then G.disc (G.ends h₃.1 h₃.2) ∪
    G.strip h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc (G.ends h₃.1 !h₃.2)
  else G.disc v

variable (G h₁ h₃) in
theorem contractedDisc_left : contractedDisc G h₁ h₃ (G.ends h₃.1 h₃.2) =
    G.disc (G.ends h₁.1 !h₁.2) := if_pos rfl

theorem contractedDisc_right (hf : IsFork G h₁ h₂ h₃) :
    contractedDisc G h₁ h₃ (G.ends h₃.1 !h₃.2) = G.disc (G.ends h₃.1 h₃.2) ∪
      G.strip h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc (G.ends h₃.1 !h₃.2) :=
  (if_neg hf.ends_ne_ends.symm).trans (if_pos rfl)

theorem contractedDisc_of_ne {v : Fin nV} (h : v ≠ G.ends h₃.1 h₃.2) (h' : v ≠ G.ends h₃.1 !h₃.2) :
    contractedDisc G h₁ h₃ v = G.disc v := (if_neg h).trans (if_neg h')

variable (G h₁ h₃) in
/-- The strip of the edge `e`, if the edge of `h₃` is contracted and that of `h₁` takes its
place. -/
def contractedStrip (e : Fin nE) : ℝ × ℝ → F :=
  if e = h₃.1 then G.strip h₁.1 ∘ turnStrip (h₁.2 == h₃.2) else G.strip e

theorem contractedStrip_fst : contractedStrip G h₁ h₃ h₃.1 =
    G.strip h₁.1 ∘ turnStrip (h₁.2 == h₃.2) := if_pos rfl

theorem contractedStrip_of_ne {e : Fin nE} (he : e ≠ h₃.1) :
    contractedStrip G h₁ h₃ e = G.strip e := if_neg he

theorem contractedStrip_smooth (e : Fin nE) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (contractedStrip G h₁ h₃ e) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
        (contractedStrip G h₁ h₃ e) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  by_cases h : e = h₃.1
  · subst h
    rw [contractedStrip_fst]
    exact turnStrip_smooth ⟨G.contMDiffOn_strip _, G.mfderivWithin_strip_injective _⟩ _
  · rw [contractedStrip_of_ne h]
    exact ⟨G.contMDiffOn_strip e, G.mfderivWithin_strip_injective e⟩

/-- The ends of the edge that takes the place of the contracted one. -/
theorem contractedStrip_end (b : Bool) (s : ℝ) :
    contractedStrip G h₁ h₃ h₃.1 (if xor b h₃.2 then 1 else 0, s) =
      G.strip h₁.1 (if xor b !h₁.2 then 1 else 0, s) := by
  rw [contractedStrip_fst, comp_apply, turnStrip_end]
  congr 3
  cases b <;> cases h₁.2 <;> cases h₃.2 <;> rfl

theorem image_contractedStrip_fst (G : Skein.StripGraph F nV nE) (h₁ h₃ : Fin nE × Bool) :
    contractedStrip G h₁ h₃ h₃.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      G.strip h₁.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rw [contractedStrip_fst]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, turnStrip_mem _ hq, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, turnStrip_mem (h₁.2 == h₃.2) hq, by rw [comp_apply, turnStrip_turnStrip]⟩

theorem contractedStrip_injective {e e' : Fin nE} (he : e ≠ h₁.1) (he' : e' ≠ h₁.1) {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : contractedStrip G h₁ h₃ e q = contractedStrip G h₁ h₃ e' q') : e = e' ∧ q = q' := by
  by_cases h3 : e = h₃.1 <;> by_cases h3' : e' = h₃.1
  · subst h3 h3'
    rw [contractedStrip_fst] at h
    refine ⟨rfl, ?_⟩
    rw [← turnStrip_turnStrip (h₁.2 == h₃.2) q, ← turnStrip_turnStrip (h₁.2 == h₃.2) q',
      (G.strip_injective _ _ _ (turnStrip_mem _ hq) _ (turnStrip_mem _ hq') h).2]
  · subst h3
    rw [contractedStrip_fst, contractedStrip_of_ne h3'] at h
    exact (he' (G.strip_injective _ _ _ (turnStrip_mem _ hq) _ hq' h).1.symm).elim
  · subst h3'
    rw [contractedStrip_fst, contractedStrip_of_ne h3] at h
    exact (he (G.strip_injective _ _ _ hq _ (turnStrip_mem _ hq') h).1).elim
  · rw [contractedStrip_of_ne h3, contractedStrip_of_ne h3'] at h
    exact G.strip_injective _ _ _ hq _ hq' h

/-- The strip of an edge and the disc of a vertex at which it does not end are disjoint. -/
theorem disjoint_strip_disc (G : Skein.StripGraph F nV nE) {e : Fin nE} {v : Fin nV}
    (h : ∀ b, G.ends e b ≠ v) :
    Disjoint (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.disc v) := by
  rw [disjoint_iff_inter_eq_empty, G.strip_inter_disc]
  exact eq_empty_of_forall_notMem fun x ⟨b, hb, _⟩ => h b hb

/-- The strips of different edges are disjoint. -/
theorem disjoint_strip_strip (G : Skein.StripGraph F nV nE) {e e' : Fin nE} (h : e ≠ e') :
    Disjoint (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) (G.strip e' '' (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  exact h (G.strip_injective _ _ _ hq' _ hq hqq).1.symm

/-- The disc of a vertex is disjoint from an edge and its vertices, if it is none of these. -/
theorem disjoint_disc_edge (G : Skein.StripGraph F nV nE) {e : Fin nE} {b : Bool} {v : Fin nV}
    (h : v ≠ G.ends e b) (h' : v ≠ G.ends e !b) : Disjoint (G.disc v)
      (G.disc (G.ends e b) ∪ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ G.disc (G.ends e !b)) := by
  refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨G.disjoint_disc _ _ h,
    (disjoint_strip_disc G fun b' => ?_).symm⟩, G.disjoint_disc _ _ h'⟩
  rcases Bool.eq_or_eq_not b' b with rfl | rfl
  exacts [h.symm, h'.symm]

theorem disjoint_contractedDisc (hf : IsFork G h₁ h₂ h₃) {x y : Fin nV} (hxy : x ≠ y)
    (hx : x ≠ G.ends h₁.1 !h₁.2) (hy : y ≠ G.ends h₁.1 !h₁.2) :
    Disjoint (contractedDisc G h₁ h₃ x) (contractedDisc G h₁ h₃ y) := by
  have hu : G.ends h₁.1 (!h₁.2) ≠ G.ends h₃.1 h₃.2 := hf.ends_left ▸ hf.fst_ne.2.2.symm
  have hu' := hf.ends_ne_ends_not
  unfold contractedDisc
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact (hxy (h1.trans h2.symm)).elim
  · exact disjoint_disc_edge G hu hu'
  · exact G.disjoint_disc _ _ hy.symm
  · exact (disjoint_disc_edge G hu hu').symm
  · exact (hxy (h4.trans h6.symm)).elim
  · exact (disjoint_disc_edge G h5 h6).symm
  · exact G.disjoint_disc _ _ hx
  · exact disjoint_disc_edge G h1 h4
  · exact G.disjoint_disc _ _ hxy

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The points of the ends with a property that only one of them has. -/
theorem setOf_exists_end_eq {p : Bool → Prop} {b : Bool} (h : p b) (h' : ¬ p !b)
    (c : Bool → ℝ → F) : {y | ∃ b, p b ∧ ∃ s ∈ Icc (-1 : ℝ) 1, c b s = y} = c b '' Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨b', hb', s, hs, rfl⟩
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    exacts [⟨s, hs, rfl⟩, (h' hb').elim]
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨b, h, s, hs, rfl⟩

theorem contractedStrip_inter_contractedDisc (hf : IsFork G h₁ h₂ h₃) {e : Fin nE} {x : Fin nV}
    (he : e ≠ h₁.1) (he' : e ≠ h₂.1) (hx : x ≠ G.ends h₁.1 !h₁.2) :
    contractedStrip G h₁ h₃ e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ contractedDisc G h₁ h₃ x =
      {y | ∃ b, G.ends e b = x ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        contractedStrip G h₁ h₃ e (if b then 1 else 0, s) = y} := by
  have hvw := hf.ends_ne_ends
  have hvu := hf.fst_ne.2.2
  by_cases h3 : e = h₃.1
  · subst h3
    rw [image_contractedStrip_fst]
    unfold contractedDisc
    split_ifs with h1 h2
    · rw [strip_inter_disc_ends G (by simpa using hvu.symm),
        setOf_exists_end_eq (b := h₃.2) h1.symm fun h => hvw (h1.symm.trans h.symm)]
      exact image_congr fun s _ => by simpa using (contractedStrip_end false s).symm
    · have hwe : ∀ b, G.ends h₁.1 b ≠ G.ends h₃.1 !h₃.2 := fun b h => by
        rcases Bool.eq_or_eq_not b h₁.2 with rfl | rfl
        exacts [hvw (hf.ends_left.symm.trans h), hf.ends_ne_ends_not h]
      rw [inter_union_distrib_left, inter_union_distrib_left, (disjoint_strip_disc G hwe).inter_eq,
        (disjoint_strip_strip G he.symm).inter_eq, union_empty, union_empty, ← hf.ends_left,
        strip_inter_disc_ends G hvu, setOf_exists_end_eq (b := !h₃.2) h2.symm
        (fun h => h1 (by simpa using h.symm))]
      exact image_congr fun s _ => by simpa using (contractedStrip_end true s).symm
    · rw [(disjoint_strip_disc G fun b h => ?_).inter_eq]
      · refine (eq_empty_of_forall_notMem fun y hy => ?_).symm
        obtain ⟨b, hb, -⟩ := hy
        rcases Bool.eq_or_eq_not b h₃.2 with rfl | rfl
        exacts [h1 hb.symm, h2 hb.symm]
      · rcases Bool.eq_or_eq_not b h₁.2 with rfl | rfl
        exacts [h1 (h.symm.trans hf.ends_left), hx h.symm]
  · rw [contractedStrip_of_ne h3]
    have hne := hf.ends_ne_of_ne he he' h3
    unfold contractedDisc
    split_ifs with h1 h2
    · rw [(disjoint_strip_disc G fun b => (hne b).2).inter_eq]
      refine (eq_empty_of_forall_notMem fun y hy => ?_).symm
      obtain ⟨b, hb, -⟩ := hy
      exact (hne b).1 (hb.trans h1)
    · rw [inter_union_distrib_left, inter_union_distrib_left,
        (disjoint_strip_disc G fun b => (hne b).1).inter_eq, (disjoint_strip_strip G h3).inter_eq,
        empty_union, empty_union, G.strip_inter_disc, h2]
    · exact G.strip_inter_disc e x

/-- The banded graph `G'` is a **contraction of a fork** of `G`: the univalent vertex and the edge
of `h₂` are missing, the edge of `h₃` and its two vertices form the disc of one vertex, and the edge
of `h₁`, with its univalent vertex, has the place of that of `h₃`. -/
structure IsContraction (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (h₁ h₂ h₃ : Fin nE × Bool) (G' : Skein.StripGraph F nV' nE') (loop' : Fin g → Fin nE')
    (f : Fin nV' ↪ Fin nV) (k : Fin nE' ↪ Fin nE) : Prop
    extends IsForkCut G loop h₁ h₂ G' loop' f k where
  /-- The discs of the vertices. -/
  disc : ∀ x, G'.disc x = contractedDisc G h₁ h₃ (f x)
  /-- The strips of the edges. -/
  strip : ∀ e, G'.strip e = contractedStrip G h₁ h₃ (k e)

/-- **Every fork can be contracted.** -/
theorem IsFork.exists_isContraction [T2Space F] (hf : IsFork G h₁ h₂ h₃)
    (hl : ∀ i, G.ends (loop i) false = G.ends (loop i) true) :
    ∃ (nV' nE' : ℕ) (G' : Skein.StripGraph F nV' nE') (loop' : Fin g → Fin nE') (f : _) (k : _),
      IsContraction G loop h₁ h₂ h₃ G' loop' f k := by
  obtain ⟨nV', nE', f, k, d, loop', hd, hloop, hfr, hkr⟩ := hf.exists_numbering hl
  have hv : ∀ x, f x ≠ G.ends h₁.1 !h₁.2 := fun x h => by
    simpa [h] using hfr.subset ⟨x, rfl⟩
  have he : ∀ e, k e ≠ h₁.1 ∧ k e ≠ h₂.1 := fun e => by
    simpa using hkr.subset ⟨e, rfl⟩
  let G' : Skein.StripGraph F nV' nE' :=
    { ends := d
      disc := fun x => contractedDisc G h₁ h₃ (f x)
      strip := fun e => contractedStrip G h₁ h₃ (k e)
      valence_le := fun x => by
        refine (Finset.card_le_card_of_injOn (Prod.map k id) (fun h hh => ?_)
          ((k.injective.prodMap injective_id).injOn)).trans (G.valence_le (f x))
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hh ⊢
        rw [← hh]
        exact (hd h.1 h.2).symm
      disc_homeomorph := fun x => by
        by_cases h : f x = G.ends h₃.1 h₃.2
        · rw [h, contractedDisc_left]
          exact G.disc_homeomorph _
        by_cases h' : f x = G.ends h₃.1 !h₃.2
        · rw [h', contractedDisc_right hf]
          exact nonempty_homeomorph_disc_strip_disc G hf.ends_ne_ends
        · rw [contractedDisc_of_ne h h']
          exact G.disc_homeomorph _
      disjoint_disc := fun x y hxy => disjoint_contractedDisc hf (f.injective.ne hxy) (hv x) (hv y)
      contMDiffOn_strip := fun e => (contractedStrip_smooth (k e)).1
      mfderivWithin_strip_injective := fun e => (contractedStrip_smooth (k e)).2
      strip_injective := fun e e' q hq q' hq' h =>
        (contractedStrip_injective (he e).1 (he e').1 hq hq' h).imp_left fun h => k.injective h
      strip_inter_disc := fun e x => by
        rw [contractedStrip_inter_contractedDisc hf (he e).1 (he e).2 (hv x)]
        simp only [← hd, f.injective.eq_iff] }
  exact ⟨nV', nE', G', loop', f, k, ⟨hd, hloop, hfr, hkr⟩, fun _ => rfl, fun _ => rfl⟩

namespace IsContraction

variable {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
  {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE} (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k)
  (hf : IsFork G h₁ h₂ h₃)

include hc hf

/-- The contraction of a fork is the graph without one of the edges to a univalent vertex. -/
theorem support_eq : G'.support = partSupport G {G.ends h₂.1 !h₂.2}ᶜ {h₂.1}ᶜ := by
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  have hv : f (G'.ends e₃ h₃.2) = G.ends h₃.1 h₃.2 := by rw [hc.ends, he₃]
  have hw : f (G'.ends e₃ !h₃.2) = G.ends h₃.1 !h₃.2 := by rw [hc.ends, he₃]
  have hne : ∀ x, f x ≠ G.ends h₂.1 !h₂.2 := fun x h => by
    simpa [h] using hc.vertices.subset ⟨x, rfl⟩
  have hdisc : ∀ y, y ≠ G.ends h₂.1 (!h₂.2) →
      G.disc y ⊆ partSupport G {G.ends h₂.1 !h₂.2}ᶜ {h₂.1}ᶜ :=
    fun y hy x hx => Or.inl (mem_iUnion₂.2 ⟨y, hy, hx⟩)
  have hstrip : ∀ e, e ≠ h₂.1 → G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      partSupport G {G.ends h₂.1 !h₂.2}ᶜ {h₂.1}ᶜ :=
    fun e he x hx => Or.inr (mem_iUnion₂.2 ⟨e, he, hx⟩)
  have hdisc' : ∀ x, G'.disc x ⊆ G'.support := fun x y hy => Or.inl (mem_iUnion.2 ⟨x, hy⟩)
  have hstrip' : ∀ e, G'.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G'.support :=
    fun e y hy => Or.inr (mem_iUnion.2 ⟨e, hy⟩)
  have h3 := hdisc' (G'.ends e₃ !h₃.2)
  rw [hc.disc, hw, contractedDisc_right hf, union_subset_iff, union_subset_iff] at h3
  refine Subset.antisymm (union_subset (iUnion_subset fun x => ?_) (iUnion_subset fun e => ?_))
    (union_subset (iUnion₂_subset fun y hy => ?_) (iUnion₂_subset fun e he => ?_))
  · rw [hc.disc]
    by_cases h : f x = G.ends h₃.1 h₃.2
    · rw [h, contractedDisc_left]
      exact hdisc _ hf.ends_ne
    by_cases h' : f x = G.ends h₃.1 !h₃.2
    · rw [h', contractedDisc_right hf]
      exact union_subset (union_subset (hdisc _ (hv ▸ hne _)) (hstrip _ hf.symm.fst_ne.2.1.symm))
        (hdisc _ (hw ▸ hne _))
    · rw [contractedDisc_of_ne h h']
      exact hdisc _ (hne x)
  · rw [hc.strip]
    by_cases h : k e = h₃.1
    · rw [h, image_contractedStrip_fst]
      exact hstrip _ hf.fst_ne.1
    · rw [contractedStrip_of_ne h]
      exact hstrip _ (hc.apply_ne e).2
  · by_cases h1 : y = G.ends h₁.1 !h₁.2
    · have := hdisc' (G'.ends e₃ h₃.2)
      rwa [hc.disc, hv, contractedDisc_left, ← h1] at this
    by_cases h : y = G.ends h₃.1 h₃.2
    · exact h ▸ h3.1.1
    by_cases h' : y = G.ends h₃.1 !h₃.2
    · exact h' ▸ h3.2
    obtain ⟨x, rfl⟩ := hc.exists_vertex_eq h1 hy
    rw [← contractedDisc_of_ne h h', ← hc.disc]
    exact hdisc' x
  · by_cases h1 : e = h₁.1
    · have := hstrip' e₃
      rwa [hc.strip, he₃, image_contractedStrip_fst, ← h1] at this
    by_cases h : e = h₃.1
    · exact h ▸ h3.1.2
    obtain ⟨e, rfl⟩ := hc.exists_apply_eq h1 he
    rw [← contractedStrip_of_ne h, ← hc.strip]
    exact hstrip' e

/-- **The contraction of a fork of a lollipop tree is a lollipop tree.** -/
theorem isGraphLikeTree [T2Space F] (hG : IsGraphLikeTree G loop) : IsGraphLikeTree G' loop' :=
  hc.toIsForkCut.isGraphLikeTree hf (by
    rw [hc.support_eq hf]
    exact hf.symm.isDeformationRetract_partSupport (hG.elim (fun h => h.2.1) fun h => h.2.2.1)) hG

end IsContraction

end FurtherTheorems.GraphLikeBasis
