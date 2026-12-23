/-
The lanes between the boxes of the vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.CapExchange
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.LaneTransfer

/-!
# Data with straight lanes between the boxes of the vertices

A figure made of the middle lines of the edges between the boxes of the vertices and of further
pieces off the middle of the edges runs straight through the boxes over the middle of the edges,
and outside the middle it consists of the end pieces of the lanes and of the further pieces.

## Main results

* `LatticeConjectures.Skein.isStraightThrough_lanes`: straight through the boxes.
* `LatticeConjectures.Skein.outerFigure_lanes`: the part outside the middle.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB RibbonSkein
open scoped ContDiff Manifold Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The boxes of the vertices miss the middle of the edges. -/
theorem BoxProfile.vertexBox_ne_bandMap (P : BoxProfile) (v : V) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ≤ 1)
    {e : E} {q : ℝ × ℝ × ℝ} (ht : q.1 ∈ Ioo (3 / 64 : ℝ) (61 / 64)) (hq : q.2 ∈ crossSection) :
    P.vertexBox G v p ≠ G.bandMap e q := by
  intro h
  have hqd : q ∈ bandDom := bandCoreDom_subset ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hq⟩
  have hy : (P.coords p).2.1 ≤ 19 / 16 := by
    rw [← P.height_one]
    exact (strictMono_of_deriv_pos P.deriv_height_pos).monotone hp
  have hq' : G.bandMap e q = G.vertexMap v (P.coords p) := h.symm
  have hends : q.1 < 1 / 4 ∨ 3 / 4 < q.1 :=
    (G.overlap e q hqd v _ (vertexCoreDom_subset (P.coords_mem _)) hq').imp And.left And.left
  obtain ⟨w, p', hp', he, hy', -, -⟩ := G.exists_vertexMap_eq hqd hends
  obtain rfl : w = v := by
    by_contra hne
    exact disjoint_left.1 (G.vertexMap_disjoint hne) (mem_image_of_mem _ hp')
      (by rw [← he, hq']; exact mem_image_of_mem _ (vertexCoreDom_subset (P.coords_mem _)))
  obtain rfl := (G.vertexMap_positive w).injOn hp' (vertexCoreDom_subset (P.coords_mem _))
    (he.symm.trans hq')
  have : (3 / 64 : ℝ) < min q.1 (1 - q.1) := lt_min ht.1 (by linarith [ht.2])
  linarith

/-- The middle line between the levels `3 / 64` and `61 / 64` runs in the band. -/
theorem ThickGraph.corePoint_eq_bandMap_middle (e : E) {t : ℝ}
    (ht : t ∈ Icc (3 / 64 : ℝ) (61 / 64)) : G.corePoint e t = G.bandMap e (t, 0, 0) := by
  rcases G.corePoint_cases e t with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · linarith [ht.1]
  · exact h
  · linarith [ht.2]

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {up : E → Bool} {col : E → C} {S : Shape C} {R : Figure C}

/-- **Straight lanes run straight through the boxes over the middle of the edges.** -/
theorem isStraightThrough_lanes (hfig : shapeFigure S = (⨆ e, curveFigureOn
      (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e) (outward (up e)) (col e)) ⊔ R)
    (hR : ∀ e (q : ℝ × ℝ × ℝ), q.1 ∈ Ioo (3 / 64 : ℝ) (61 / 64) → q.2 ∈ crossSection →
      (∀ z ∈ R.1, z.1 ≠ G.bandMap e q) ∧ ∀ w ∈ R.2, ∀ s, w.1 s ≠ G.bandMap e q)
    {Q : BandProfile} (h0 : Q.across (1 / 2) = 0) {η : ℝ}
    (hmaps : MapsTo Q.along (Icc (-η) (1 + η)) (Ioo (3 / 64) (61 / 64))) (e : E) :
    IsStraightThrough (Q.bandBox G e) (boundary (FreeMonoidalCategory.of (col e, up e))) η
      (shapeFigure S) := by
  have hmem : ∀ {p : ℝ × ℝ × ℝ}, p ∈ collaredCube η →
      (Q.coords p).1 ∈ Ioo (3 / 64 : ℝ) (61 / 64) ∧ (Q.coords p).2 ∈ crossSection :=
    fun {p} hp => ⟨hmaps hp.2.2, (Q.coords_mem p).2⟩
  have hcol := fun e' => BandProfile.column_map_bandBox (G := G) up col e' h0 (Icc (-η) (1 + η))
  refine ⟨fun w hw s hs => ?_, Set.ext fun z => ⟨fun ⟨hz, p, hp, hpz⟩ => ?_, ?_⟩⟩
  · rw [hfig] at hw
    simp only [Prod.snd_sup, Prod.snd_iSup, curveFigureOn, iSup_eq_iUnion, iUnion_empty,
      sup_eq_union, empty_union] at hw
    obtain ⟨p, hp, hps⟩ := hs
    exact (hR e _ (hmem hp).1 (hmem hp).2).2 w hw s hps.symm
  · rw [hfig] at hz
    simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
      mem_iUnion] at hz
    rcases hz with ⟨e', he'⟩ | hz
    · obtain ⟨t, ht, a, ha, b, hb, c, rfl⟩ := he'
      have hline : G.bandMap e (Q.coords p) = G.bandMap e' (t, 0, 0) :=
        hpz.trans (G.corePoint_eq_bandMap_middle e' ht)
      obtain ⟨rfl, hq⟩ := G.bandMap_inj (bandCoreDom_subset (Q.coords_mem p))
        (bandCoreDom_subset (⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num,
          by norm_num⟩ : ((t, 0, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom)) hline
      obtain ⟨w, ⟨hw, hwJ⟩, hwe⟩ := (hcol e).symm.le.1
        (show _ ∈ (curveFigureOn (Q.along '' Icc (-η) (1 + η)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (col e)).1 from
          ⟨t, ⟨p.2.2, hp.2.2, congrArg Prod.fst hq⟩, a, ha, b, hb, c, rfl⟩)
      refine ⟨w, ⟨hw, ?_⟩, hwe⟩
      rw [fst_eq_of_mem_column_single hw]
      exact ⟨by norm_num, by norm_num, hwJ⟩
    · exact absurd hpz.symm ((hR e _ (hmem hp).1 (hmem hp).2).1 z hz)
  · rintro ⟨w, ⟨hw, hwQ⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hwQ⟩
    obtain ⟨t, ⟨h, hh, rfl⟩, rest⟩ := (hcol e).le.1
      (show _ ∈ (Figure.map (Q.bandBox G e) _).1 from mem_image_of_mem _ ⟨hw, hwQ.2.2⟩)
    rw [hfig]
    exact Or.inl ((le_iSup (fun e => curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e)
      (G.coreFraming e) (outward (up e)) (col e)) e).1
        ⟨_, Ioo_subset_Icc_self (hmaps hh), rest⟩)

/-- **Outside the middle of the edges** lanes and further pieces leave the end pieces of the lanes
and the further pieces. -/
theorem outerFigure_lanes (hfig : shapeFigure S = (⨆ e, curveFigureOn
      (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e) (outward (up e)) (col e)) ⊔ R)
    (hR : ∀ e (q : ℝ × ℝ × ℝ), q.1 ∈ Ioo (3 / 64 : ℝ) (61 / 64) → q.2 ∈ crossSection →
      ∀ z ∈ R.1, z.1 ≠ G.bandMap e q) :
    outerFigure G S = (⨆ e, curveFigureOn (Icc (3 / 64) (7 / 128) ∪ Icc (121 / 128) (61 / 64))
      (G.corePoint e) (G.coreFraming e) (outward (up e)) (col e)) ⊔ R := by
  rw [outerFigure, hfig]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion,
      mem_ofPred_eq, curveFigureOn]
    constructor
    · rintro ⟨⟨e, t, ht, rest⟩ | hz, hout⟩
      · refine Or.inl ⟨e, t, ?_, rest⟩
        obtain ⟨a, -, b, -, c, hz⟩ := rest
        by_contra hne
        simp only [mem_Icc, not_or, not_and, not_le] at hne
        refine hout e ⟨t, ⟨hne.1 ht.1, ?_⟩, ?_⟩
        · by_contra h
          linarith [hne.2 (not_lt.1 h), ht.2]
        · rw [hz]
          exact (G.corePoint_eq_bandMap_middle e ht).symm
      · exact Or.inr hz
    · rintro (⟨e, t, ht, rest⟩ | hz)
      · have ht' : t ∈ Icc (3 / 64 : ℝ) (61 / 64) := by
          rcases ht with h | h <;> constructor <;> linarith [h.1, h.2]
        refine ⟨Or.inl ⟨e, t, ht', rest⟩, ?_⟩
        obtain ⟨a, -, b, -, c, hz⟩ := rest
        rintro e' ⟨s, hs, hse⟩
        have hline : G.bandMap e' (s, 0, 0) = G.bandMap e (t, 0, 0) := by
          rw [← G.corePoint_eq_bandMap_middle e ht']
          exact hse.trans (congrArg Prod.fst hz)
        have hd : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → ((x, 0, 0) : ℝ × ℝ × ℝ) ∈ bandDom := fun x hx =>
          bandCoreDom_subset ⟨hx, by norm_num, by norm_num⟩
        obtain rfl : s = t := congrArg Prod.fst (G.bandMap_inj
          (hd s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (hd t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩) hline).2
        rcases ht with h | h <;> linarith [h.1, h.2, hs.1, hs.2]
      · refine ⟨Or.inr hz, ?_⟩
        rintro e ⟨t, ht, hte⟩
        exact hR e _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩ z hz
          hte.symm
  · simp [Prod.snd_iSup, curveFigureOn]

end LatticeConjectures.Skein
