/-
The trimmed core of a thickened graph and straight position over an edge.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Straight position over an edge

The trimmed core is the part of the core of a thickened graph where the vertex pieces end below
the level `17 / 16`, so that only the edge pieces are met further out. Loose data are straight over
an interval of an edge when, in the chart of the edge, they run there along straight parallel
lines with framings pointing to the top sheet, and no square meets this part.

## Main definitions

* `LatticeConjectures.Skein.crossSection`: the cross section of the core of an edge.
* `LatticeConjectures.Skein.ThickGraph.trimmedCore`: the trimmed core.
* `LatticeConjectures.Skein.IsStraightOn`: straight position over an edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.trimmedCore_subset_pieces`: the trimmed core lies in the
  vertex pieces below `9 / 8` and the middle parts of the edges.
* `LatticeConjectures.Skein.ThickGraph.exists_bandFamily`: families of the chart of an edge.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-- The cross section of the core of an edge, in the chart of the edge. -/
def crossSection : Set (ℝ × ℝ) :=
  Ioo (-(3 / 4)) (3 / 4) ×ˢ Ioo (-(1 / 4)) (1 / 4)

/-- The cross section is open. -/
theorem isOpen_crossSection : IsOpen crossSection :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The core domain of an edge is open. -/
theorem isOpen_bandCoreDom : IsOpen bandCoreDom :=
  isOpen_Ioo.prod isOpen_crossSection

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The core with the vertex pieces cut at the level `17 / 16`. -/
def trimmedCore : Set (ℝ × ℝ × ℝ) :=
  (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 17 / 16})) ∪
    ⋃ e, G.bandMap e '' bandCoreDom

/-- The trimmed core lies in the core. -/
theorem trimmedCore_subset_core : G.trimmedCore ⊆ G.core :=
  union_subset_union (iUnion_mono fun _ => image_mono inter_subset_left) Subset.rfl

/-- The trimmed core is open. -/
theorem isOpen_trimmedCore : IsOpen G.trimmedCore := by
  refine (isOpen_iUnion fun v => ?_).union (isOpen_iUnion fun e => ?_)
  · exact (G.vertexMap_positive v).isOpen_image isOpen_vertexDom
      (((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))).inter
        (isOpen_lt continuous_snd.fst continuous_const))
      (inter_subset_left.trans vertexCoreDom_subset)
  · exact (G.bandMap_positive e).isOpen_image isOpen_bandDom isOpen_bandCoreDom
      bandCoreDom_subset

/-- A point of the core of an edge is a point of the trimmed core. -/
theorem bandMap_mem_trimmedCore {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandCoreDom) :
    G.bandMap e q ∈ G.trimmedCore :=
  Or.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hq⟩)

/-- The point of a vertex chart that a point near an end of an edge is. -/
theorem exists_vertexMap_eq {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom)
    (h : q.1 < 1 / 4 ∨ 3 / 4 < q.1) :
    ∃ v p, p ∈ vertexDom ∧ G.bandMap e q = G.vertexMap v p ∧
      p.2.1 = 1 + 4 * min q.1 (1 - q.1) ∧ p.2.2 = q.2.2 ∧
      (|q.2.1| < 3 / 4 → p.1 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) := by
  obtain ⟨⟨h0, h1⟩, ⟨hu0, hu1⟩, hz⟩ := hq
  rcases h with h | h
  · have hl := legPosition_mem Γ G.base (G.tail e)
    refine ⟨_, _, ?_, G.bandMap_start e q ⟨⟨h0, h1⟩, ⟨hu0, hu1⟩, hz⟩ h, ?_, rfl, fun hu => ?_⟩
    · exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith, by linarith⟩, hz⟩
    · rw [min_eq_left (by linarith)]
    · obtain ⟨ha, hb⟩ := abs_lt.1 hu
      exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  · have hl := legPosition_mem Γ G.base (Γ.flip (G.tail e))
    refine ⟨_, _, ?_, G.bandMap_end e q ⟨⟨h0, h1⟩, ⟨hu0, hu1⟩, hz⟩ h, ?_, rfl, fun hu => ?_⟩
    · exact ⟨⟨by linarith [hl.1], by linarith [hl.2]⟩, ⟨by linarith, by linarith⟩, hz⟩
    · rw [min_eq_right (by linarith)]
    · obtain ⟨ha, hb⟩ := abs_lt.1 hu
      exact ⟨by linarith [hl.1], by linarith [hl.2]⟩

/-- Away from the ends of an edge the trimmed core is the core of the edge. -/
theorem mem_bandCoreDom_of_mem_trimmedCore {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom)
    (ht : q.1 ∈ Icc (1 / 64 : ℝ) (63 / 64)) (h : G.bandMap e q ∈ G.trimmedCore) :
    q ∈ bandCoreDom := by
  simp only [trimmedCore, mem_union, mem_iUnion, mem_image] at h
  rcases h with ⟨v, p, ⟨hp, hp16⟩, he⟩ | ⟨e', q', hq', he⟩
  · have hends : q.1 < 1 / 4 ∨ 3 / 4 < q.1 :=
      (G.overlap e q hq v p (vertexCoreDom_subset hp) he.symm).imp And.left And.left
    obtain ⟨w, p', hp', he', hy, -, -⟩ := G.exists_vertexMap_eq hq hends
    obtain rfl : w = v := by
      by_contra hne
      exact disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hp')
        ((he.trans he').symm ▸ mem_image_of_mem _ (vertexCoreDom_subset hp))
    obtain rfl := (G.vertexMap_positive w).injOn (vertexCoreDom_subset hp) hp' (he.trans he')
    have h64 : (1 / 64 : ℝ) ≤ min q.1 (1 - q.1) := le_min ht.1 (by linarith [ht.2])
    have : p.2.1 < 17 / 16 := hp16
    linarith
  · exact (G.bandMap_inj (bandCoreDom_subset hq') hq he).2 ▸ hq'

/-- The trimmed core lies in the vertex pieces below `9 / 8` and the middle parts of the edges. -/
theorem trimmedCore_subset_pieces :
    G.trimmedCore ⊆ (⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 9 / 8})) ∪
      ⋃ e, G.bandMap e '' (Icc (1 / 32) (31 / 32) ×ˢ crossSection) := by
  rintro x (hx | hx) <;> simp only [mem_iUnion, mem_image] at hx
  · obtain ⟨v, p, ⟨hp, hp'⟩, rfl⟩ := hx
    exact Or.inl (mem_iUnion.2 ⟨v, p, ⟨hp, lt_trans hp' (by norm_num : (17 / 16 : ℝ) < 9 / 8)⟩,
      rfl⟩)
  · obtain ⟨e, q, hq, rfl⟩ := hx
    by_cases ht : q.1 ∈ Icc (1 / 32 : ℝ) (31 / 32)
    · exact Or.inr (mem_iUnion.2 ⟨e, q, ⟨ht, hq.2⟩, rfl⟩)
    have hm : min q.1 (1 - q.1) < 1 / 32 := by
      rcases not_and_or.1 ht with h | h
      · exact min_lt_of_left_lt (not_le.1 h)
      · exact min_lt_of_right_lt (by linarith [not_le.1 h])
    have hends : q.1 < 1 / 4 ∨ 3 / 4 < q.1 := by
      rcases min_lt_iff.1 hm with h | h
      exacts [Or.inl (by linarith), Or.inr (by linarith)]
    obtain ⟨v, p, hp, he, hy, hz, hx⟩ := G.exists_vertexMap_eq (bandCoreDom_subset hq) hends
    have h0 : 0 < min q.1 (1 - q.1) := lt_min hq.1.1 (by linarith [hq.1.2])
    refine Or.inl (mem_iUnion.2 ⟨v, p, ⟨⟨hx (abs_lt.2 hq.2.1), ⟨?_, ?_⟩, hz ▸ hq.2.2⟩, ?_⟩,
      he.symm⟩)
    · linarith
    · linarith
    · change p.2.1 < 9 / 8
      linarith

/-- The differential of the chart of an edge is bijective. -/
theorem bijective_fderiv_bandMap (e : E) {q : ℝ × ℝ × ℝ} (hq : q ∈ bandDom) :
    Function.Bijective (fderiv ℝ (G.bandMap e) q) :=
  bijective_fderiv_of_det3_pos ((G.bandMap_positive e).det_pos q hq)

/-- A family supported in a part of the chart of an edge, read in space. -/
theorem exists_bandFamily (e : E) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ bandDom)
    {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ R, Manifold.IsSupportedFamily (G.bandMap e '' O) R ∧
      ∀ t, ∀ q ∈ O, R t (G.bandMap e q) = G.bandMap e (Θ t q) :=
  hΘ.exists_conj hO ((G.bandMap_positive e).contDiffOn.mono hOs)
    ((G.bandMap_positive e).injOn.mono hOs) fun _ hx => G.bijective_fderiv_bandMap e (hOs hx)

/-- The differential of a map that is read in the chart of an edge as `f` near a point. -/
theorem fderiv_bandMap_conj {e : E} {R f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ bandDom) (hfq : f q ∈ bandDom) (hR : DifferentiableAt ℝ R (G.bandMap e q))
    (hf : DifferentiableAt ℝ f q)
    (h : R ∘ G.bandMap e =ᶠ[𝓝 q] G.bandMap e ∘ f) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ R (G.bandMap e q) (fderiv ℝ (G.bandMap e) q w) =
      fderiv ℝ (G.bandMap e) (f q) (fderiv ℝ f q w) := by
  have hB : ∀ p ∈ bandDom, DifferentiableAt ℝ (G.bandMap e) p := fun p hp =>
    ((G.bandMap_positive e).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds hp)).differentiableAt
      (by simp)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp q hR (hB q hq), h.fderiv_eq,
    fderiv_comp q (hB _ hfq) hf]
  rfl

end ThickGraph

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Straight position over an edge**: over the interval `J` of the edge `e` the data run along
the straight lines through the points of `P`, framed to the top sheet, and no square meets this
part. -/
structure IsStraightOn (G : ThickGraph Γ) (e : E) (J : Set ℝ) (P : Set (ℝ × ℝ)) (S : Shape C) :
    Prop where
  plaque_notMem : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ G.bandMap e '' (J ×ˢ crossSection)
  inter_eq : shapePoints S ∩ G.bandMap e '' (J ×ˢ crossSection) = G.bandMap e '' (J ×ˢ P)
  strand_eq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ J ×ˢ crossSection, S.strand r s = G.bandMap e q →
    ∃ a b c : ℝ, a ≠ 0 ∧ 0 < b ∧
      deriv (S.strand r) s = fderiv ℝ (G.bandMap e) q (a, 0, 0) ∧
      S.framing r s = fderiv ℝ (G.bandMap e) q (c, 0, b)

/-- Straight position is kept by maps that fix this part of space and move no further point into
it. -/
theorem IsStraightOn.move {G : ThickGraph Γ} {e : E} {J : Set ℝ} {P : Set (ℝ × ℝ)}
    {S : Shape C} (h : IsStraightOn G e J P S) (hS : S.IsLoose)
    {R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hR : Differentiable ℝ R)
    (hfix : ∀ x ∈ G.bandMap e '' (J ×ˢ crossSection), R =ᶠ[𝓝 x] id)
    (hback : ∀ x ∈ shapePoints S,
      R x ∈ G.bandMap e '' (J ×ˢ crossSection) → x ∈ G.bandMap e '' (J ×ˢ crossSection)) :
    IsStraightOn G e J P (S.move R) := by
  refine ⟨fun c q hq hm => ?_, ?_, fun r s hs q hq he => ?_⟩
  · exact h.plaque_notMem c q hq (hback _ (plaque_mem_shapePoints (S := S) c hq) hm)
  · rw [shapePoints_move]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, hm⟩
      have hxm := hback x hx hm
      rw [(hfix x hxm).self_of_nhds, id]
      exact h.inter_eq.subset ⟨hx, hxm⟩
    · intro x hx
      obtain ⟨hxS, hxm⟩ := h.inter_eq.superset hx
      exact ⟨⟨x, hxS, (hfix x hxm).self_of_nhds⟩, hxm⟩
  · have he' : R (S.strand r s) = G.bandMap e q := he
    have hm := hback _ (strand_mem_shapePoints (S := S) r hs) (he'.symm ▸ mem_image_of_mem _ hq)
    have hx : R (S.strand r s) = S.strand r s := (hfix _ hm).self_of_nhds
    obtain ⟨a, b, c, ha, hb, h1, h2⟩ := h.strand_eq r s hs q hq (hx.symm.trans he')
    refine ⟨a, b, c, ha, hb, ?_, ?_⟩
    · rw [show deriv (fun s => R (S.strand r s)) s = _ from deriv_comp_space (hR _)
        ((hS.strand_contDiff r).differentiable (by simp) s), (hfix _ hm).fderiv_eq, fderiv_id]
      exact h1
    · change fderiv ℝ R (S.strand r s) (S.framing r s) = _
      rw [(hfix _ hm).fderiv_eq, fderiv_id]
      exact h2

end LatticeConjectures.Skein
