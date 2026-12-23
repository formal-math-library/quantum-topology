/-
The figure of the fused contents of the vertices.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandDiagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackOuter
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The figure of the fused contents

When the lanes over every edge are fused, an edge consists of its two ends, in each of which
lanes run into a coupon from which the middle line leaves, and of the middle line between. The
figure of a vertex with the three ends at its darts is the content of the vertex: the sum over
the edges and their two ends is the sum over the vertices and the darts there.

At an end the lanes reach the height `37/32` in the chart of the vertex, the coupon the height
`75/64`, and the middle line belongs to the content up to the height `19/16`.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.fusedEnd`: a fused end of an edge.

## Main results

* `LatticeConjectures.Skein.ThickGraph.fusedEnd_eq_chart`: a fused end in the chart of its vertex.
* `LatticeConjectures.Skein.ThickGraph.image_segments_sup_fused`: the segments, the fused bent
  boxes and the vertices are the middle lines and the fused contents.
-/

open CombinatorialMapB Set RibbonGraphB Filter RibbonSkein
open CategoryTheory
open scoped ContDiff Topology Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

/-- The lengths of the end of an edge between two heights. -/
theorem image_endLength_Icc (b : Bool) (y y' : ℝ) :
    endLength b '' Icc y y' =
      bif b then Icc (1 - (y' - 1) / 4) (1 - (y - 1) / 4) else
        Icc ((y - 1) / 4) ((y' - 1) / 4) := by
  cases b <;> ext t <;> simp only [endLength, cond_true, cond_false, mem_image, mem_Icc]
  · refine ⟨?_, fun ht => ⟨4 * t + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨z, hz, rfl⟩
    constructor <;> linarith
  · refine ⟨?_, fun ht => ⟨4 * (1 - t) + 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨z, hz, rfl⟩
    constructor <;> linarith

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- Each dart is one end of one edge and lies at one vertex. -/
theorem iSup_endDart {α : Type*} [CompleteLattice α] (f : D → α) :
    (⨆ e, f (G.endDart e false) ⊔ f (G.endDart e true)) =
      ⨆ v, ⨆ d : {d // Γ.vert d = v}, f d.1 := by
  refine le_antisymm (iSup_le fun e => sup_le ?_ ?_) (iSup_le fun v => iSup_le fun d => ?_)
  · exact le_iSup_of_le _ (le_iSup (fun d : {d // Γ.vert d = Γ.vert (G.endDart e false)} => f d.1)
      ⟨_, rfl⟩)
  · exact le_iSup_of_le _ (le_iSup (fun d : {d // Γ.vert d = Γ.vert (G.endDart e true)} => f d.1)
      ⟨_, rfl⟩)
  · refine le_iSup_of_le (Γ.edge d.1) ?_
    have h := G.endDart_isHead d.1
    cases hb : G.isHead d.1 <;> rw [hb] at h
    · exact h.symm ▸ le_sup_left
    · exact h.symm ▸ le_sup_right

/-- Strictly inside an edge the end of a band is a piece of the chart of its vertex. -/
theorem bandMap_endLength (e : E) (b : Bool) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Ioo (1 : ℝ) 2) :
    G.bandMap e (endLength b y, u, 0) =
      G.vertexMap (Γ.vert (G.endDart e b)) (G.laneEndPlace e u b, y, 0) := by
  rw [← (G.lane_near e b hu ⟨by linarith [hy.1], hy.2⟩).1]
  have ht : endLength b y ∈ Ioo (0 : ℝ) 1 := by
    cases b <;> simp only [endLength, cond_false, cond_true] <;>
      constructor <;> linarith [hy.1, hy.2]
  simp [lanePoint, not_le.2 ht.1, ht.2]

/-- The rectangle of a coupon at an end of an edge stands upright over an interval across in the
chart of its vertex. -/
theorem bandMap_bandSquare (e : E) (b : Bool) {lo hi : ℝ} (hlo : lo ∈ Ioo (-1 : ℝ) 1)
    (hhi : hi ∈ Ioo (-1 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    G.bandMap e (bandSquare b lo hi q) = G.vertexMap (Γ.vert (G.endDart e b))
      (legPosition Γ G.base (G.endDart e b) + (cond b lo (-hi) + (hi - lo) * q.1) / 4,
        37 / 32 + q.2 / 64, 0) := by
  obtain ⟨hq1, hq2⟩ := hq
  have h1 : lo + (hi - lo) * q.1 ∈ Ioo (-1 : ℝ) 1 := by
    simpa [mul_comm] using (convex_Ioo (-1 : ℝ) 1).add_smul_sub_mem hlo hhi hq1
  have h2 : hi - (hi - lo) * q.1 ∈ Ioo (-1 : ℝ) 1 := by
    rw [show hi - (hi - lo) * q.1 = hi + q.1 • (lo - hi) by rw [smul_eq_mul]; ring]
    exact (convex_Ioo (-1 : ℝ) 1).add_smul_sub_mem hhi hlo hq1
  have hy : 37 / 32 + q.2 / 64 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hq2.1], by linarith [hq2.2]⟩
  cases b
  · rw [show bandSquare false lo hi q =
        (endLength false (37 / 32 + q.2 / 64), hi - (hi - lo) * q.1, 0) by
      simp only [bandSquare, endLength, cond_false]; congr 1; ring,
      G.bandMap_endLength e false h2 hy]
    simp only [laneEndPlace, outward, cond_false, Bool.false_eq_true, if_false]
    congr 2
    ring
  · rw [show bandSquare true lo hi q =
        (endLength true (37 / 32 + q.2 / 64), lo + (hi - lo) * q.1, 0) by
      simp only [bandSquare, endLength, cond_true]; congr 1; ring,
      G.bandMap_endLength e true h1 hy]
    simp only [laneEndPlace, outward, cond_true, if_true]
    congr 2
    ring

variable {C : Type w} [Category.{v} C]

/-- **The end of a lane in the chart of its vertex.** -/
theorem curveFigureOn_lane_end (e : E) (b dir : Bool) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1)
    {J : Set ℝ} (hJ : J ⊆ Ioo 0 2) (X : C) :
    curveFigureOn (endLength b '' J) (G.lanePoint e u) (G.laneFraming e u) (outward dir) X =
      curveFigureOn J (fun y => G.vertexMap (Γ.vert (G.endDart e b)) (G.laneEndPlace e u b, y, 0))
        (fun y => fderiv ℝ (G.vertexMap (Γ.vert (G.endDart e b)))
          (G.laneEndPlace e u b, y, 0) (0, 0, 1)) (outward !(b == dir)) X := by
  refine (curveFigureOn_eq_of_change rfl _ fun y hy => ?_).symm
  have hy' := hJ hy
  have hev : (fun y => G.vertexMap (Γ.vert (G.endDart e b)) (G.laneEndPlace e u b, y, 0)) =ᶠ[𝓝 y]
      G.lanePoint e u ∘ endLength b := by
    filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
    exact (G.lane_near e b hu hz).1.symm
  have hd : HasDerivAt (endLength b) (-outward b * (1 / 4)) y := by
    unfold endLength
    cases b
    · simpa [outward] using ((hasDerivAt_id y).sub_const 1).div_const 4
    · simpa [outward] using (((hasDerivAt_id y).sub_const 1).div_const 4).const_sub 1
  have hT : endLength b y ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
    cases b <;> simp only [endLength, cond_true, cond_false] <;>
      constructor <;> linarith [hy'.1, hy'.2]
  refine ⟨hev.self_of_nhds, ⟨-outward b * (1 / 4), ?_, ?_⟩, 1, one_pos,
    ((G.lane_near e b hu hy').2.symm).trans (one_smul ℝ _).symm⟩
  · cases b <;> cases dir <;> simp [outward]
  · rw [hev.deriv_eq]
    exact (((G.contDiffAt_lane e hu hT).1.differentiableAt (by simp)).hasDerivAt.scomp y hd).deriv

section Fused

variable {κ : Type*} (le : κ → E) (u : κ → ℝ) (dir : κ → Bool) (col : κ → C) (top : ℝ)
  (lo hi : E → ℝ) (up : E → Bool) (X : E → C) (φ : D → Arrow C)

/-- A fused end of an edge: its lanes from the height `top` to `37/32`, the coupon `φ d` and the
middle line of colour `X` from the coupon up to the height `19/16`. -/
def fusedEnd (d : D) : Figure C :=
  (⨆ (i) (_ : le i = Γ.edge d), curveFigureOn (endLength (G.isHead d) '' Icc top (37 / 32))
      (G.lanePoint (Γ.edge d) (u i)) (G.laneFraming (Γ.edge d) (u i)) (outward (dir i))
      (col i)) ⊔
    curveFigureOn (endLength (G.isHead d) '' Icc (75 / 64) (19 / 16)) (G.corePoint (Γ.edge d))
      (G.coreFraming (Γ.edge d)) (outward (up (Γ.edge d))) (X (Γ.edge d)) ⊔
    (∅, {(unitSquare.domRestrict fun q =>
        G.bandMap (Γ.edge d) (bandSquare (G.isHead d) (lo (Γ.edge d)) (hi (Γ.edge d)) q), φ d)})

variable {le u dir col top lo hi up X φ}

/-- **A fused end in the chart of its vertex.** -/
theorem fusedEnd_eq_chart (hu : ∀ i, u i ∈ Ioo (-1 : ℝ) 1) (htop : 0 < top)
    (hlo : ∀ e, lo e ∈ Ioo (-1 : ℝ) 1) (hhi : ∀ e, hi e ∈ Ioo (-1 : ℝ) 1) (d : D) :
    G.fusedEnd le u dir col top lo hi up X φ d =
      (⨆ (i) (_ : le i = Γ.edge d), curveFigureOn (Icc top (37 / 32))
          (fun y => G.vertexMap (Γ.vert d)
            (G.laneEndPlace (Γ.edge d) (u i) (G.isHead d), y, 0))
          (fun y => fderiv ℝ (G.vertexMap (Γ.vert d))
            (G.laneEndPlace (Γ.edge d) (u i) (G.isHead d), y, 0) (0, 0, 1))
          (outward !(G.isHead d == dir i)) (col i)) ⊔
        curveFigureOn (Icc (75 / 64) (19 / 16))
          (fun y => G.vertexMap (Γ.vert d) (legPosition Γ G.base d, y, 0))
          (fun y => fderiv ℝ (G.vertexMap (Γ.vert d)) (legPosition Γ G.base d, y, 0) (0, 0, 1))
          (outward !(G.isHead d == up (Γ.edge d))) (X (Γ.edge d)) ⊔
        (∅, {(unitSquare.domRestrict fun q => G.vertexMap (Γ.vert d)
            (legPosition Γ G.base d + (cond (G.isHead d) (lo (Γ.edge d)) (-hi (Γ.edge d)) +
              (hi (Γ.edge d) - lo (Γ.edge d)) * q.1) / 4, 37 / 32 + q.2 / 64, 0), φ d)}) := by
  obtain ⟨e, b, rfl⟩ : ∃ e b, G.endDart e b = d := ⟨_, _, G.endDart_isHead d⟩
  have hsquare : (unitSquare.domRestrict fun q => G.bandMap e (bandSquare b (lo e) (hi e) q)) =
      unitSquare.domRestrict fun q => G.vertexMap (Γ.vert (G.endDart e b))
        (legPosition Γ G.base (G.endDart e b) +
          (cond b (lo e) (-hi e) + (hi e - lo e) * q.1) / 4, 37 / 32 + q.2 / 64, 0) :=
    funext fun q => G.bandMap_bandSquare e b (hlo e) (hhi e) q.2
  simp only [fusedEnd, edge_endDart, isHead_endDart]
  rw [hsquare, G.curveFigureOn_lane_end e b (up e) (u := 0) (by norm_num)
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  simp only [laneEndPlace, zero_div, mul_zero, add_zero]
  refine congrArg (· ⊔ _) (congrArg (· ⊔ _) (iSup_congr fun i => iSup_congr fun _ => ?_))
  rw [G.curveFigureOn_lane_end e b (dir i) (hu i)
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  rfl

/-- The segments, the fused bent box and the middle of one edge are its two fused ends and its
middle line. -/
theorem segments_sup_fused_edge (htop : top ≤ 147 / 128) (e : E) :
    (⨆ (i) (_ : le i = e),
      (curveFigureOn (Icc ((top - 1) / 4) (19 / 512)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i) ⊔
        curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i))) ⊔
      ((⨆ (i) (_ : le i = e), curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i)) ⊔
        (⨆ (i) (_ : le i = e), curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i)) ⊔
        curveFigureOn (Icc (11 / 256) (245 / 256)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (X e) ⊔
        (∅, {(unitSquare.domRestrict fun q => G.bandMap e (bandSquare false (lo e) (hi e) q),
            φ (G.endDart e false)),
          (unitSquare.domRestrict fun q => G.bandMap e (bandSquare true (lo e) (hi e) q),
            φ (G.endDart e true))})) =
      G.fusedEnd le u dir col top lo hi up X φ (G.endDart e false) ⊔
        curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (X e) ⊔
        G.fusedEnd le u dir col top lo hi up X φ (G.endDart e true) := by
  have htail : endLength false '' Icc top (37 / 32) =
      Icc ((top - 1) / 4) (19 / 512) ∪ Icc (19 / 512) (10 / 256) := by
    rw [image_endLength_Icc, cond_false,
      Icc_union_Icc_eq_Icc (by linarith) (by norm_num)]
    norm_num
  have hhead : endLength true '' Icc top (37 / 32) =
      Icc (493 / 512) (1 - (top - 1) / 4) ∪ Icc (246 / 256) (493 / 512) := by
    rw [image_endLength_Icc, cond_true, union_comm,
      Icc_union_Icc_eq_Icc (by norm_num) (by linarith)]
    norm_num
  have hmid : curveFigureOn (Icc (11 / 256) (245 / 256)) (G.corePoint e) (G.coreFraming e)
      (outward (up e)) (X e) =
        curveFigureOn (endLength false '' Icc (75 / 64) (19 / 16)) (G.corePoint e)
            (G.coreFraming e) (outward (up e)) (X e) ⊔
          curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
            (outward (up e)) (X e) ⊔
          curveFigureOn (endLength true '' Icc (75 / 64) (19 / 16)) (G.corePoint e)
            (G.coreFraming e) (outward (up e)) (X e) := by
    rw [← curveFigureOn_union, ← curveFigureOn_union, image_endLength_Icc, image_endLength_Icc,
      cond_false, cond_true]
    norm_num [Icc_union_Icc_eq_Icc]
  have hlanes : ∀ i, le i = e →
      (curveFigureOn (Icc ((top - 1) / 4) (19 / 512)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i) ⊔
        curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i)) =
      (curveFigureOn (Icc ((top - 1) / 4) (19 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i) ⊔
        curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i)) := fun i h => by rw [h]
  rw [iSup_congr fun i => iSup_congr fun h => hlanes i h, hmid,
    show ∀ a b : (unitSquare → ℝ × ℝ × ℝ) × Arrow C,
      ((∅, {a, b}) : Figure C) = (∅, {a}) ⊔ (∅, {b}) from fun a b =>
        Prod.ext (union_empty ∅).symm (insert_eq a {b})]
  simp only [fusedEnd, edge_endDart, isHead_endDart, htail, hhead, curveFigureOn_union,
    iSup_sup_eq]
  exact (fun a b c d r t m₀ m m₁ : Figure C =>
    (show a ⊔ b ⊔ (c ⊔ d ⊔ (m₀ ⊔ m ⊔ m₁) ⊔ (r ⊔ t)) = a ⊔ c ⊔ m₀ ⊔ r ⊔ m ⊔ (b ⊔ d ⊔ m₁ ⊔ t) by
      ac_rfl)) _ _ _ _ _ _ _ _ _

/-- **The segments, the fused bent boxes and the vertices regrouped**, as figures of space: the
middle lines between the contents of the vertices, each content being the figure of the vertex
with the fused ends at its darts. -/
theorem image_segments_sup_fused (htop : top ≤ 147 / 128) {bend : E → Figure C}
    {core content : V → Figure C}
    (hbend : ∀ e, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (bend e) = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      ((⨆ (i) (_ : le i = e), curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i)) ⊔
        (⨆ (i) (_ : le i = e), curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (u i))
          (G.laneFraming e (u i)) (outward (dir i)) (col i)) ⊔
        curveFigureOn (Icc (11 / 256) (245 / 256)) (G.corePoint e) (G.coreFraming e)
          (outward (up e)) (X e) ⊔
        (∅, {(unitSquare.domRestrict fun q => G.bandMap e (bandSquare false (lo e) (hi e) q),
            φ (G.endDart e false)),
          (unitSquare.domRestrict fun q => G.bandMap e (bandSquare true (lo e) (hi e) q),
            φ (G.endDart e true))})))
    (hcontent : ∀ v, Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (content v) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (core v ⊔ ⨆ d : {d // Γ.vert d = v},
        G.fusedEnd le u dir col top lo hi up X φ d.1)) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      ((⨆ i, (curveFigureOn (Icc ((top - 1) / 4) (19 / 512)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i) ⊔
        curveFigureOn (Icc (493 / 512) (1 - (top - 1) / 4)) (G.lanePoint (le i) (u i))
          (G.laneFraming (le i) (u i)) (outward (dir i)) (col i))) ⊔
        ((⨆ v, core v) ⊔ ⨆ e, bend e)) =
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      ((⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e) (G.coreFraming e)
        (outward (up e)) (X e)) ⊔ ⨆ v, content v) := by
  have hfibres : ∀ g : κ → Figure C, (⨆ i, g i) = ⨆ (e) (i) (_ : le i = e), g i := fun g =>
    le_antisymm (iSup_le fun i => le_iSup_of_le (le i) (le_iSup₂_of_le i rfl le_rfl))
      (iSup_le fun _ => iSup₂_le fun i _ => le_iSup g i)
  simp only [Figure.image_sup, image_iSup_figure, hbend, hcontent]
  simp only [← image_iSup_figure, ← Figure.image_sup]
  congr 1
  rw [hfibres, sup_left_comm, ← iSup_sup_eq,
    iSup_congr (G.segments_sup_fused_edge htop)]
  simp only [iSup_sup_eq, ← G.iSup_endDart]
  exact (fun c a m b : Figure C =>
    (show c ⊔ (a ⊔ m ⊔ b) = m ⊔ (c ⊔ (a ⊔ b)) by ac_rfl)) _ _ _ _

end Fused

end ThickGraph

end LatticeConjectures.Skein
