/-
The vertices of a piece in other surroundings off the planes.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.StandardLaws
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings.Cells
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings.RimOrders
import Canon.Lemmas.FloerLinks.TangleMaps.Surroundings.StarMaps

/-!
# Stars of a piece in other surroundings

Off the planes the star of a vertex of the piece with walls over the new segments is carried from
one of two known foams.  Over the end of an inner segment, and at the middles of the segment that
leaves there, it is that of the standard walls over the old web, moved from the one leaving segment
to the other; both leave a strictly convex set, so the cyclic orders about the edges are kept.  A
vertex of the piece alone has the star it had, and any other has that of the standard walls of a
product over the new web.

## Main definitions

* `Surroundings.endMap`: points over one leaving segment moved over another.

## Main results

* `Surroundings.IsSurrounding.isLawfulAt`: every vertex off the planes is lawful.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps.Surroundings

variable {Γ Γ' : PlaneWeb}

open Classical in
/-- Points over the set stay; points over the ends and the middle of the one segment go over those
of the other. -/
def endMap (U : Set (ℝ × ℝ)) (Γ Δ : PlaneWeb) (e : Fin Γ.numEdges) (e' : Fin Δ.numEdges)
    (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if x.1 ∈ U then x
  else (if x.1 = Γ.tail e then Δ.tail e'
    else if x.1 = Γ.head e then Δ.head e' else Δ.segmentMiddle e', x.2)

/-- A side of a rim is one for other pieces with the same steps where it is upright. -/
theorem mem_wallSides_of_steps {P Q : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)} {ε ε' : ℝ} {a b : ℝ × ℝ}
    {l : Fin 3} {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ wallSides P ε ε' a b l)
    (ha : s.1.1 = a → s.2.1 = a → layerSteps P ε ε' a l = layerSteps Q ε ε' a l)
    (hb : s.1.1 = b → s.2.1 = b → layerSteps P ε ε' b l = layerSteps Q ε ε' b l) :
    s ∈ wallSides Q ε ε' a b l := by
  rcases IsLayer.side_cases hs with rfl | rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · exact Or.inl (Or.inr ⟨z, ha rfl rfl ▸ hz, rfl⟩)
  · exact Or.inr ⟨z, hb rfl rfl ▸ hz, rfl⟩

/-- The middle of a segment is on another only if that is it. -/
theorem eq_of_middle_mem {A : PlaneWeb} {g e : Fin A.numEdges}
    (h : A.segmentMiddle e ∈ segment ℝ (A.tail g) (A.head g)) : g = e := by
  by_contra hne
  obtain ⟨g₁, g₂⟩ := A.segmentMiddle_ne e
  exact (A.meet e g (Ne.symm hne)
    ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩, h⟩).1.elim g₁ g₂

namespace IsSurrounding

variable {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {Δ Δ' : PlaneWeb} {G : FoamBetween Δ Δ}
  {ε ε' : ℝ} (h : IsSurrounding U W G Δ' ε ε')

section End

variable {e : Fin Γ.numEdges} {e' : Fin Δ.numEdges} {p : ℝ × ℝ}
  (hx : IsOuterEnd U Γ e p) (hx' : IsOuterEnd U Δ e' p) (hdir : Γ.tail e = p ↔ Δ.tail e' = p)
include h hx hx' hdir

/-- The ends and middles go to the ends and middles. -/
theorem endMap_ends (z : ℝ) :
    endMap U Γ Δ e e' (Γ.tail e, z) = (Δ.tail e', z) ∧
      endMap U Γ Δ e e' (Γ.head e, z) = (Δ.head e', z) ∧
      endMap U Γ Δ e e' (Γ.segmentMiddle e, z) = (Δ.segmentMiddle e', z) := by
  have inU : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, IsArcEnd U A → IsOuterEnd U A g p →
      ∀ {q}, q ∈ segment ℝ (A.tail g) (A.head g) → q ∈ U → q = p := fun {A g} hA hg {q} hq hqU =>
    eq_of_mem_outer h.frame.strict hA hg.outer hq hqU
      (hg.end_eq.elim (fun r => r ▸ left_mem_segment ℝ _ _) fun r => r ▸ right_mem_segment ℝ _ _)
      hg.mem
  have hmid : Γ.segmentMiddle e ∉ U := fun q => by
    have r := inU h.frame.rim hx ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      (smul_add _ _ _).symm⟩ q
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
    exact hx.end_eq.elim (fun i => g₁ (r.trans i.symm)) fun i => g₂ (r.trans i.symm)
  have hne := Γ.tail_ne_head e
  have hne' := Δ.tail_ne_head e'
  obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne e
  rcases hx.end_eq with q | q
  · have q' := hdir.1 q
    have hh : Γ.head e ∉ U := fun r =>
      hne (q.trans (inU h.frame.rim hx (right_mem_segment ℝ _ _) r).symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [endMap, if_pos (q.symm ▸ hx.mem), q, q']
    · rw [endMap, if_neg hh, if_neg hne.symm, if_pos rfl]
    · rw [endMap, if_neg hmid, if_neg g₁, if_neg g₂]
  · have q' : Δ.head e' = p := hx'.end_eq.resolve_left fun r => hne ((hdir.2 r).trans q.symm)
    have ht : Γ.tail e ∉ U := fun r =>
      hne ((inU h.frame.rim hx (left_mem_segment ℝ _ _) r).trans q.symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [endMap, if_neg ht, if_pos rfl]
    · rw [endMap, if_pos (q.symm ▸ hx.mem), q, q']
    · rw [endMap, if_neg hmid, if_neg g₁, if_neg g₂]

/-- It is injective over the set and over the segment. -/
theorem endMap_injOn :
    InjOn (endMap U Γ Δ e e') {x | x.1 ∈ U ∨ x.1 = Γ.tail e ∨ x.1 = Γ.head e ∨
      x.1 = Γ.segmentMiddle e} := by
  -- off the set it stays off
  have off : ∀ x : (ℝ × ℝ) × ℝ, x.1 ∉ U →
      (x.1 = Γ.tail e ∨ x.1 = Γ.head e ∨ x.1 = Γ.segmentMiddle e) →
      ∃ q, q ∉ U ∧ endMap U Γ Δ e e' x = (q, x.2) ∧
        ((x.1 = Γ.tail e ∧ q = Δ.tail e') ∨ (x.1 = Γ.head e ∧ q = Δ.head e') ∨
          (x.1 = Γ.segmentMiddle e ∧ q = Δ.segmentMiddle e')) := by
    rintro ⟨x, z⟩ hxU hcase
    obtain ⟨i₁, i₂, i₃⟩ := h.endMap_ends hx hx' hdir z
    dsimp only at hxU hcase ⊢
    have key : ∀ q, q ∈ segment ℝ (Δ.tail e') (Δ.head e') → q ≠ p → q ∉ U := fun q hq hne hqU =>
      hne (eq_of_mem_outer h.frame.strict h.model.rim hx'.outer hq hqU
        (hx'.end_eq.elim (fun r => r ▸ left_mem_segment ℝ _ _) fun r => r ▸ right_mem_segment ℝ _ _)
        hx'.mem)
    have hp' := hx'.end_eq
    rcases hcase with rfl | rfl | rfl
    · refine ⟨_, key _ (left_mem_segment ℝ _ _) (fun r => hxU ?_), i₁, Or.inl ⟨rfl, rfl⟩⟩
      rw [hdir.2 r]; exact hx.mem
    · refine ⟨_, key _ (right_mem_segment ℝ _ _) (fun r => hxU ?_), i₂,
        Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [hx.end_eq.resolve_left fun i => Δ.tail_ne_head e' ((hdir.1 i).trans r.symm)]
      exact hx.mem
    · refine ⟨_, key _ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        (smul_add _ _ _).symm⟩ (fun r => ?_), i₃, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      obtain ⟨g₁, g₂⟩ := Δ.segmentMiddle_ne e'
      exact hp'.elim (fun i => g₁ (r.trans i.symm)) fun i => g₂ (r.trans i.symm)
  intro x hx₀ y hy₀ exy
  by_cases hxU : x.1 ∈ U <;> by_cases hyU : y.1 ∈ U
  · simpa [endMap, hxU, hyU] using exy
  · obtain ⟨q, hq, e₂, -⟩ := off y hyU (hy₀.resolve_left hyU)
    rw [e₂, endMap, if_pos hxU] at exy
    exact absurd (by rw [exy] at hxU; exact hxU) hq
  · obtain ⟨q, hq, e₁, -⟩ := off x hxU (hx₀.resolve_left hxU)
    rw [e₁, endMap, if_pos hyU] at exy
    exact absurd (by rw [← exy] at hyU; exact hyU) hq
  · obtain ⟨q, -, e₁, c₁⟩ := off x hxU (hx₀.resolve_left hxU)
    obtain ⟨r, -, e₂, c₂⟩ := off y hyU (hy₀.resolve_left hyU)
    rw [e₁, e₂, Prod.mk.injEq] at exy
    obtain ⟨rfl, hz⟩ := exy
    obtain ⟨g₁, g₂⟩ := Δ.segmentMiddle_ne e'
    have hd := Δ.tail_ne_head e'
    refine Prod.ext ?_ hz
    rcases c₁ with ⟨i, i'⟩ | ⟨i, i'⟩ | ⟨i, i'⟩ <;> rcases c₂ with ⟨j, j'⟩ | ⟨j, j'⟩ | ⟨j, j'⟩ <;>
      rw [i'] at j' <;>
      first
        | exact i.trans j.symm
        | exact absurd j' hd | exact absurd j'.symm hd
        | exact absurd j' g₁ | exact absurd j'.symm g₁
        | exact absurd j' g₂ | exact absurd j'.symm g₂

/-- **The rims over the one segment go to those over the other.** -/
theorem wallSides_endMap (l : Fin 3) :
    wallSides (localPieces U W) ε ε' (Δ.tail e') (Δ.head e') l =
      Prod.map (endMap U Γ Δ e e') (endMap U Γ Δ e e') ''
        wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) l := by
  have far : ∀ {q : ℝ × ℝ} {q' : ℝ × ℝ}, e ∈ Γ.segmentsThrough q → e' ∈ Δ.segmentsThrough q' →
      q ≠ p → q' ≠ p →
      layerSteps (localPieces U W) ε ε' q l = layerSteps (localPieces U W) ε ε' q' l := by
    intro q q' hq hq' hn hn'
    have seg : ∀ {A : PlaneWeb} {g : Fin A.numEdges} {r : ℝ × ℝ}, g ∈ A.segmentsThrough r →
        r ∈ segment ℝ (A.tail g) (A.head g) := fun hg =>
      (PlaneWeb.mem_segmentsThrough.1 hg).elim (fun i => i ▸ left_mem_segment ℝ _ _)
        fun i => i ▸ right_mem_segment ℝ _ _
    rw [h.frame.layerSteps_eq_single hq hx.outer (fun hqU => absurd (eq_of_mem_outer h.frame.strict
        h.frame.rim hx.outer (seg hq) hqU (seg hx.through) hx.mem) hn) l,
      h.layerSteps_single hq' hx'.outer (fun hy => hn' (eq_of_mem_outer h.frame.strict
        h.model.rim hx'.outer (seg hq') hy.mem (seg hx'.through) hx'.mem)) l]
  obtain ⟨st, sh⟩ := WallFrame.self_mem_segmentsThrough (Γ := Γ) e
  obtain ⟨st', sh'⟩ := WallFrame.self_mem_segmentsThrough (Γ := Δ) e'
  have hsteps : layerSteps (localPieces U W) ε ε' (Δ.tail e') l =
        layerSteps (localPieces U W) ε ε' (Γ.tail e) l ∧
      layerSteps (localPieces U W) ε ε' (Δ.head e') l =
        layerSteps (localPieces U W) ε ε' (Γ.head e) l := by
    rcases hx.end_eq with q | q
    · have q' := hdir.1 q
      exact ⟨by rw [q, q'], (far sh sh' (fun r => Γ.tail_ne_head e (q.trans r.symm))
        fun r => Δ.tail_ne_head e' (q'.trans r.symm)).symm⟩
    · have q' : Δ.head e' = p :=
        hx'.end_eq.resolve_left fun r => Γ.tail_ne_head e ((hdir.2 r).trans q.symm)
      exact ⟨(far st st' (fun r => Γ.tail_ne_head e (r.trans q.symm))
        fun r => Δ.tail_ne_head e' (r.trans q'.symm)).symm, by rw [q, q']⟩
  have hA := fun z => (h.endMap_ends hx hx' hdir z).1
  have hB := fun z => (h.endMap_ends hx hx' hdir z).2.1
  simp only [wallSides, layerSides, image_union, image_image, image_pair, hsteps, Prod.map_apply,
    hA, hB]

/-- A cell over the one segment goes to one over the other. -/
theorem cellPoints_endMap {l : Fin 3} {s s' : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}
    (hs : s ∈ wallSides (localPieces U W) ε ε' (Γ.tail e) (Γ.head e) l)
    (hs' : s' ∈ wallSides (localPieces U W) ε ε' (Δ.tail e') (Δ.head e') l)
    (hss : Prod.map (endMap U Γ Δ e e') (endMap U Γ Δ e e') s = s') (k : Fin 3) :
    cellPoints U W Δ ε ε' ⟨(⟨e', hx'.outer⟩, l), s', hs'⟩ k =
      endMap U Γ Δ e e' (cellVertex U W ε ε' ⟨(⟨e, hx.outer⟩, l), s, hs⟩ k) := by
  subst hss
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rfl
  · rfl
  · rw [cellPoints_centre, WallFrame.cell_centre, (h.endMap_ends hx hx' hdir _).2.2]

omit hx' hdir in
/-- Over the end and the middle there are the cells over the segment alone. -/
theorem cell_over {v : (ℝ × ℝ) × ℝ} (hv : v.1 = p ∨ v.1 = Γ.segmentMiddle e)
    {c : FanCell U W ε ε'} (hc : v ∈ range (cellVertex U W ε ε' c)) : c.1.1.1 = e := by
  have hseg := (h.frame.cell_mem_box c (subset_convexHull ℝ _ hc)).1
  rcases hv with q | q <;> rw [q] at hseg
  exacts [h.frame.eq_of_outer hx c.1.1.2 hseg, eq_of_middle_mem hseg]

/-- **Three triangles at an edge keep their order.** -/
theorem endMap_order {v : (ℝ × ℝ) × ℝ} (hv : v.1 = p ∨ v.1 = Γ.segmentMiddle e)
    (t : Fin 3 → Fin (fanSize U W ε ε')) (w : (ℝ × ℝ) × ℝ) (q : Fin 3 → (ℝ × ℝ) × ℝ)
    (hq : ∀ i, range (fanVertex U W ε ε' (t i)) = {v, w, q i})
    (ho : RightHandOrder (w - v) (q 0 - v) (q 1 - v) (q 2 - v)) :
    RightHandOrder (endMap U Γ Δ e e' w - endMap U Γ Δ e e' v)
      (endMap U Γ Δ e e' (q 0) - endMap U Γ Δ e e' v)
      (endMap U Γ Δ e e' (q 1) - endMap U Γ Δ e e' v)
      (endMap U Γ Δ e e' (q 2) - endMap U Γ Δ e e' v) := by
  have seg : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, IsOuterEnd U A g p →
      p ∈ segment ℝ (A.tail g) (A.head g) := fun hg =>
    hg.end_eq.elim (fun r => r ▸ left_mem_segment ℝ _ _) fun r => r ▸ right_mem_segment ℝ _ _
  have mid : ∀ {A : PlaneWeb} (g : Fin A.numEdges),
      A.segmentMiddle g ∈ segment ℝ (A.tail g) (A.head g) := fun g =>
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
  have inU : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, IsArcEnd U A → IsOuterEnd U A g p →
      ∀ {y}, y ∈ segment ℝ (A.tail g) (A.head g) → y ∈ U → y = p := fun hA hg _ hy hyU =>
    eq_of_mem_outer h.frame.strict hA hg.outer hy hyU (seg hg) hg.mem
  have midne : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, IsOuterEnd U A g p →
      A.segmentMiddle g ≠ p := fun {A g} hg r => hg.end_eq.elim
    (fun i => (A.segmentMiddle_ne g).1 (r.trans i.symm))
    fun i => (A.segmentMiddle_ne g).2 (r.trans i.symm)
  have hvt : ∀ i, v ∈ range (fanVertex U W ε ε' (t i)) := fun i => hq i ▸ Or.inl rfl
  have hwt : ∀ i, w ∈ range (fanVertex U W ε ε' (t i)) := fun i => hq i ▸ Or.inr (Or.inl rfl)
  have hqt : ∀ i, q i ∈ range (fanVertex U W ε ε' (t i)) :=
    fun i => hq i ▸ Or.inr (Or.inr rfl)
  -- triangles of the walls alone lie in one plane
  have flat : ¬ ∀ i, ∃ c, t i = fanIndex U W ε ε' (.inr c) := fun hall => by
    have line : ∀ i, ∀ x ∈ range (fanVertex U W ε ε' (t i)),
        ∃ r : ℝ, x.1 = Γ.tail e + r • (Γ.head e - Γ.tail e) := fun i x hx₀ => by
      obtain ⟨c, hc⟩ := hall i
      have hvc := hvt i
      rw [hc, fanVertex_index] at hx₀ hvc
      have := (h.frame.cell_mem_box c (subset_convexHull ℝ _ hx₀)).1
      rw [h.cell_over hx hv hvc, segment_eq_image'] at this
      obtain ⟨r, -, hr⟩ := this
      exact ⟨r, hr.symm⟩
    obtain ⟨a, ha⟩ := line 0 v (hvt 0)
    obtain ⟨b, hb⟩ := line 0 w (hwt 0)
    choose r hr using fun i => line i (q i) (hqt i)
    have zero : ∀ x y : (ℝ × ℝ) × ℝ, (∃ m : ℝ, x.1 = m • (Γ.head e - Γ.tail e)) →
        (∃ m : ℝ, y.1 = m • (Γ.head e - Γ.tail e)) → det3 (w - v) x y = 0 := by
      rintro ⟨x, x₂⟩ ⟨y, y₂⟩ ⟨m, rfl⟩ ⟨n, rfl⟩
      have : (w - v).1 = (b - a) • (Γ.head e - Γ.tail e) := by
        rw [Prod.fst_sub, ha, hb]; module
      simp only [det3, this, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have dir : ∀ i, ∃ m : ℝ, (q i - v).1 = m • (Γ.head e - Γ.tail e) := fun i =>
      ⟨r i - a, by rw [Prod.fst_sub, ha, hr i]; module⟩
    simp only [RightHandOrder, zero _ _ (dir _) (dir _), lt_self_iff_false, and_self, or_self] at ho
  have loc : ∀ i {x}, x ∈ range (fanVertex U W ε ε' (t i)) →
      (∀ c, t i ≠ fanIndex U W ε ε' (.inr c)) → x.1 ∈ U := fun i x hx₀ hno => by
    rcases fanIndex_cases (t i) with ⟨u, hu⟩ | ⟨c, hc⟩
    · rw [hu, fanVertex_index] at hx₀
      obtain ⟨k, rfl⟩ := hx₀
      exact u.2 k
    · exact absurd hc (hno c)
  have outside : ∀ x, (∀ i, x ∈ range (fanVertex U W ε ε' (t i))) → x.1 ∈ U := fun x hx₀ => by
    by_contra hxU
    exact flat fun i => by
      by_contra hno
      exact hxU (loc i (hx₀ i) (not_exists.1 hno))
  have hvp : v.1 = p := hv.resolve_right fun r =>
    midne hx (inU h.frame.rim hx (mid e) (r ▸ outside v hvt))
  have hwU := outside w hwt
  have fv : endMap U Γ Δ e e' v = v := if_pos (hvp.symm ▸ hx.mem)
  have fw : endMap U Γ Δ e e' w = w := if_pos hwU
  rw [fv, fw]
  by_cases hwp : w.1 = p
  · have hd₁ : (w - v).1 = 0 := by rw [Prod.fst_sub, hwp, hvp, sub_self]
    have hd₂ : (w - v).2 ≠ 0 := fun r => by
      have : w - v = 0 := Prod.ext hd₁ r
      simp [RightHandOrder, this, det3] at ho
    have key : ∀ i, (∃ A ∈ U, (q i - v).1 = A - p ∧ (endMap U Γ Δ e e' (q i) - v).1 = A - p) ∨
        ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), (q i - v).1 = c • (Γ.segmentMiddle e - p) ∧
          (endMap U Γ Δ e e' (q i) - v).1 = c' • (Δ.segmentMiddle e' - p) := fun i => by
      by_cases hqU : (q i).1 ∈ U
      · exact Or.inl ⟨_, hqU, by rw [Prod.fst_sub, hvp], by
          rw [endMap, if_pos hqU, Prod.fst_sub, hvp]⟩
      obtain ⟨c, hc⟩ : ∃ c, t i = fanIndex U W ε ε' (.inr c) := by
        by_contra hno
        exact hqU (loc i (hqt i) (not_exists.1 hno))
      have hvc := hvt i
      rw [hc, fanVertex_index] at hvc
      have hm : cellVertex U W ε ε' c 2 ∈ ({v, w, q i} : Set _) := by
        rw [← hq i, hc, fanVertex_index]
        exact mem_range_self 2
      have hc₂ : (cellVertex U W ε ε' c 2).1 = Γ.segmentMiddle e := by
        rw [WallFrame.cell_centre, h.cell_over hx hv hvc]
      have hqm : (q i).1 = Γ.segmentMiddle e := by
        rcases hm with r | r | r
        · exact absurd (hc₂.symm.trans (r ▸ hvp)) (midne hx)
        · exact absurd (hc₂.symm.trans (r ▸ hwp)) (midne hx)
        · exact r ▸ hc₂
      refine Or.inr ⟨1, one_pos, 1, one_pos, by rw [Prod.fst_sub, hqm, hvp, one_smul], ?_⟩
      rw [show q i = (Γ.segmentMiddle e, (q i).2) from Prod.ext hqm rfl,
        (h.endMap_ends hx hx' hdir _).2.2, Prod.fst_sub, hvp, one_smul]
    have moved := fun {i j k : Fin 3} => turnsLeft_moved (i := i) (j := j) (k := k) h.frame.strict
      hx.mem (h.frame.rim.notMem_interior hx.outer (seg hx)) (midne hx) (midne hx')
      (fun y hy => inU h.frame.rim hx ((convex_segment _ _).segment_subset (seg hx) (mid e) hy))
      (fun y hy => inU h.model.rim hx' ((convex_segment _ _).segment_subset (seg hx') (mid e') hy))
      key
    rw [Locality.rightHandOrder_of_upright hd₁ hd₂] at ho ⊢
    split_ifs at ho ⊢
    exacts [moved ho, moved ho]
  · have hqU : ∀ i, (q i).1 ∈ U := fun i => loc i (hqt i) fun c hc => by
      have hvc := hvt i
      have hwc := hwt i
      rw [hc, fanVertex_index] at hvc hwc
      have := (h.frame.cell_mem_box c (subset_convexHull ℝ _ hwc)).1
      rw [h.cell_over hx hv hvc] at this
      exact hwp (inU h.frame.rim hx this hwU)
    have fq : ∀ i, endMap U Γ Δ e e' (q i) = q i := fun i => if_pos (hqU i)
    rwa [fq, fq, fq]

/-- **Vertices over a shared end, and the middles of its segment, are lawful.** -/
theorem end_lawful {v : (ℝ × ℝ) × ℝ} (hv : v.1 = p ∨ v.1 = Γ.segmentMiddle e)
    (hz : v.2 ∈ Ioo (0 : ℝ) 1) {t₀ : Fin (size U W Δ ε ε')}
    (ht₀ : endMap U Γ Δ e e' v ∈ range (vertexOf U W Δ ε ε' t₀)) :
    IsLawfulAt (vertexOf U W Δ ε ε') (labelOf U W Δ ε ε') (endMap U Γ Δ e e' v) := by
  classical
  obtain ⟨m₁, m₂, m₃⟩ := h.endMap_ends hx hx' hdir v.2
  have hpseg' : p ∈ segment ℝ (Δ.tail e') (Δ.head e') :=
    hx'.end_eq.elim (fun r => r ▸ left_mem_segment ℝ _ _) fun r => r ▸ right_mem_segment ℝ _ _
  have hvS : v.1 ∈ U ∨ v.1 = Γ.tail e ∨ v.1 = Γ.head e ∨ v.1 = Γ.segmentMiddle e :=
    hv.elim (fun q => Or.inl (q.symm ▸ hx.mem)) fun q => Or.inr (Or.inr (Or.inr q))
  have himg : (v.1 = p ∧ endMap U Γ Δ e e' v = v) ∨
      endMap U Γ Δ e e' v = (Δ.segmentMiddle e', v.2) := hv.imp
    (fun q => ⟨q, by rw [endMap, if_pos (q.symm ▸ hx.mem)]⟩)
    fun q => by rw [show v = (Γ.segmentMiddle e, v.2) from Prod.ext q rfl]; exact m₃
  have M : IsStarMap (fanVertex U W ε ε') (vertexOf U W Δ ε ε') (fanLabel U W ε ε')
      (labelOf U W Δ ε ε') (endMap U Γ Δ e e') v := by
    refine ⟨h.frame.fan_vertex_injective, h.frame.fan_triangle_injective, h.triangle_injective,
      (h.endMap_injOn hx hx' hdir).mono ?_, fun t ht => ?_, fun t' ht' => ?_,
      h.endMap_order hx hx' hdir hv⟩
    · rintro w ⟨t, hvt, hwt⟩
      rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at hvt hwt
      · obtain ⟨k, rfl⟩ := hwt
        exact Or.inl (u.2 k)
      · obtain rfl := h.cell_over hx hv hvt
        obtain ⟨p₁, p₂, -, -⟩ := (h.frame.isLayer c.1).side_ends c.2.2
        simp only [Sum.elim_inr, range_cellVertex, mem_insert_iff, mem_singleton_iff] at hwt
        rcases hwt with rfl | rfl | rfl
        exacts [Or.inr (p₁.imp_right Or.inl), Or.inr (p₂.imp_right Or.inl),
          Or.inr (Or.inr (Or.inr rfl))]
    · rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at ht
      · refine ⟨index U W Δ ε ε' (.inl u), fun k => ?_, by rw [labelOf_index, fanLabel_index]; rfl⟩
        rw [vertexOf_index, fanVertex_index]
        exact (if_pos (u.2 k)).symm
      · obtain ⟨⟨⟨g, hg⟩, l⟩, s, hs⟩ := c
        obtain rfl : g = e := h.cell_over hx hv ht
        have hs' := (h.wallSides_endMap hx hx' hdir l).ge ⟨s, hs, rfl⟩
        refine ⟨index U W Δ ε ε' (.inr ⟨(⟨e', hx'.outer⟩, l), _, hs'⟩), fun k => ?_, ?_⟩
        · rw [vertexOf_index, fanVertex_index]
          exact h.cellPoints_endMap hx hx' hdir hs hs' rfl k
        · rw [labelOf_index, fanLabel_index]
          exact thickness_eq_of_outerEnd h.frame.rim h.model.rim h.inner hx hx'
    · rcases index_cases t' with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at ht'
      · rcases himg with ⟨-, q⟩ | q <;> rw [q] at ht'
        · refine ⟨fanIndex U W ε ε' (.inl u), by rw [fanVertex_index]; exact ht', fun k => ?_⟩
          rw [vertexOf_index, fanVertex_index]
          exact (if_pos (u.2 k)).symm
        · exfalso
          obtain ⟨k, hk⟩ := ht'
          have hk' : (W.vertex u.1 k).1 = Δ.segmentMiddle e' := congrArg Prod.fst hk
          have r := eq_of_mem_outer h.frame.strict h.model.rim hx'.outer
            (⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩ :
              Δ.segmentMiddle e' ∈ segment ℝ (Δ.tail e') (Δ.head e'))
            (hk' ▸ u.2 k) hpseg' hx'.mem
          obtain ⟨g₁, g₂⟩ := Δ.segmentMiddle_ne e'
          exact hx'.end_eq.elim (fun i => g₁ (r.trans i.symm)) fun i => g₂ (r.trans i.symm)
      · obtain ⟨⟨⟨g, hg⟩, l⟩, s', hs'⟩ := c
        have hseg := (h.cell_mem_box ⟨(⟨g, hg⟩, l), s', hs'⟩ (subset_convexHull ℝ _ ht')).1
        obtain rfl : g = e' := by
          rcases himg with ⟨q, q'⟩ | q
          · rw [q', q] at hseg; exact h.model.eq_of_outer hx' hg hseg
          · rw [q] at hseg; exact eq_of_middle_mem hseg
        obtain ⟨s, hs, hss⟩ := (h.wallSides_endMap hx hx' hdir l).le hs'
        set c₀ : FanCell U W ε ε' := ⟨(⟨e, hx.outer⟩, l), s, hs⟩
        have hk : ∀ k, cellPoints U W Δ ε ε' ⟨(⟨g, hg⟩, l), s', hs'⟩ k =
            endMap U Γ Δ e g (cellVertex U W ε ε' c₀ k) :=
          h.cellPoints_endMap hx hx' hdir hs hs' hss
        refine ⟨fanIndex U W ε ε' (.inr c₀), ?_, fun k => by
          rw [vertexOf_index, fanVertex_index]; exact hk k⟩
        obtain ⟨k, hkv⟩ := ht'
        simp only [Sum.elim_inr, hk] at hkv
        rw [fanVertex_index]
        refine ⟨k, h.endMap_injOn hx hx' hdir ?_ hvS hkv⟩
        obtain ⟨p₁, p₂, -, -⟩ := (h.frame.isLayer c₀.1).side_ends c₀.2.2
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        exacts [Or.inr (p₁.imp_right Or.inl), Or.inr (p₂.imp_right Or.inl),
          Or.inr (Or.inr (Or.inr rfl))]
  obtain ⟨t, ⟨k, hk⟩, -⟩ := M.exists_preimage t₀ ht₀
  exact M.isLawfulAt (F := h.frame.fanFoam h.frame.fan_edgeShape (h.frame.fan_laws h.middle))
    (h.frame.fanFoam_isEmbedded _ _) h.frame.fan_edgeShape hz
    (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, hk⟩)

end End

include h

/-- **A vertex of the piece alone is lawful.** -/
theorem piece_lawful {v : (ℝ × ℝ) × ℝ} (hz : v.2 ∈ Ioo (0 : ℝ) 1) {u₀ : Fin W.numTriangles}
    (hu₀ : IsLocal U W u₀) (hv₀ : v ∈ range (W.vertex u₀))
    (hno : ∀ e, ¬ IsOuterEnd U Γ e v.1) :
    IsLawfulAt (vertexOf U W Δ ε ε') (labelOf U W Δ ε ε') v := by
  classical
  have hfan : ∀ c : FanCell U W ε ε', v ∉ range (cellVertex U W ε ε' c) := fun c hc => by
    obtain ⟨a, b, d, -⟩ := h.frame.exists_end_of_mem hu₀ c (subset_convexHull ℝ _ hv₀)
      (subset_convexHull ℝ _ hc)
    exact hno _ ⟨a, b, c.1.1.2, d⟩
  have hnew : ∀ c : Cell U W Δ ε ε', v ∉ range (cellPoints U W Δ ε ε' c) := fun c hc => by
    obtain ⟨e, he, -⟩ := h.exists_end_of_local hu₀ (subset_convexHull ℝ _ hv₀) c.1.1.2
      (h.cell_mem_box c (subset_convexHull ℝ _ hc)).1
    exact hno e he
  have M : IsStarMap (fanVertex U W ε ε') (vertexOf U W Δ ε ε') (fanLabel U W ε ε')
      (labelOf U W Δ ε ε') id v := by
    refine ⟨h.frame.fan_vertex_injective, h.frame.fan_triangle_injective, h.triangle_injective,
      Function.injective_id.injOn, fun t ht => ?_, fun t' ht' => ?_, fun _ _ _ _ q => q⟩
    · rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index] at ht
      · exact ⟨index U W Δ ε ε' (.inl u), fun k => by
          rw [vertexOf_index, fanVertex_index]; rfl, by rw [labelOf_index, fanLabel_index]; rfl⟩
      · exact absurd ht (hfan c)
    · rcases index_cases t' with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at ht'
      · exact ⟨fanIndex U W ε ε' (.inl u), by rw [fanVertex_index]; exact ht', fun k => by
          rw [vertexOf_index, fanVertex_index]; rfl⟩
      · exact absurd ht' (hnew c)
  obtain ⟨k, hk⟩ := hv₀
  exact M.isLawfulAt (F := h.frame.fanFoam h.frame.fan_edgeShape (h.frame.fan_laws h.middle))
    (h.frame.fanFoam_isEmbedded _ _) h.frame.fan_edgeShape hz (Finset.mem_image.2
      ⟨(fanIndex U W ε ε' (.inl ⟨u₀, hu₀⟩), k), Finset.mem_univ _,
        (congrFun (fanVertex_index _) k).trans hk⟩)

/-- **A vertex of the walls away from the piece is lawful.** -/
theorem wall_lawful {v : (ℝ × ℝ) × ℝ} (hz : v.2 ∈ Ioo (0 : ℝ) 1) {c₀ : Cell U W Δ ε ε'}
    (hv₀ : v ∈ range (cellPoints U W Δ ε ε' c₀)) (hend : ∀ e', ¬ IsOuterEnd U Δ e' v.1)
    (hmid : ∀ e' r, v.1 = Δ.segmentMiddle e' → ¬ IsOuterEnd U Δ e' r) :
    IsLawfulAt (vertexOf U W Δ ε ε') (labelOf U W Δ ε ε') v := by
  classical
  -- where a side at the vertex is upright the steps are those of the model
  have hsteps : ∀ {g : Fin Δ.numEdges}, (Δ.tail g ∉ U ∨ Δ.head g ∉ U) →
      ∀ {r : ℝ × ℝ}, (r = Δ.tail g ∨ r = Δ.head g) → (v.1 = r ∨ v.1 = Δ.segmentMiddle g) →
      ∀ l, layerSteps (localPieces U W) ε ε' r l = layerSteps (localPieces U G) ε ε' r l :=
    fun {g} hg {r} hr hvr l => h.layerSteps_eq_model
      (PlaneWeb.mem_segmentsThrough.2 (hr.imp Eq.symm Eq.symm)) hg
      (hvr.elim (fun q => q ▸ hend g) fun q => hmid g r q) l
  have toModel : ∀ {g : Fin Δ.numEdges}, (Δ.tail g ∉ U ∨ Δ.head g ∉ U) → ∀ {l : Fin 3}
      {P Q : Set ((Fin 3 → (ℝ × ℝ) × ℝ) × ℕ)} {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)},
      (∀ r, (r = Δ.tail g ∨ r = Δ.head g) → (v.1 = r ∨ v.1 = Δ.segmentMiddle g) →
        layerSteps P ε ε' r l = layerSteps Q ε ε' r l) →
      s ∈ wallSides P ε ε' (Δ.tail g) (Δ.head g) l →
      v ∈ range (wallTriangle ε ε' (Δ.tail g) (Δ.head g) l s) →
      s ∈ wallSides Q ε ε' (Δ.tail g) (Δ.head g) l := by
    intro g hg l P Q s hPQ hs hv
    obtain ⟨k, hk⟩ := hv
    have at_v : ∀ {r}, s.1.1 = r → s.2.1 = r → v.1 = r ∨ v.1 = Δ.segmentMiddle g :=
      fun {r} a b => by
        rw [← hk]
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        exacts [Or.inl a, Or.inl b, Or.inr rfl]
    exact mem_wallSides_of_steps hs (fun a b => hPQ _ (Or.inl rfl) (at_v a b))
      fun a b => hPQ _ (Or.inr rfl) (at_v a b)
  obtain ⟨⟨⟨g₀, hg₀⟩, l₀⟩, s₀, hs₀⟩ := c₀
  have hseg₀ := (h.cell_mem_box ⟨(⟨g₀, hg₀⟩, l₀), s₀, hs₀⟩ (subset_convexHull ℝ _ hv₀)).1
  have hnloc : ∀ u, IsLocal U W u → v ∉ range (W.vertex u) := fun u hu hvu => by
    obtain ⟨-, -, hx', -⟩ := h.exists_end_of_local hu (subset_convexHull ℝ _ hvu) hg₀ hseg₀
    exact hend _ hx'
  set c₁ : FanCell U G ε ε' :=
    ⟨(⟨g₀, hg₀⟩, l₀), s₀, toModel hg₀ (fun r hr hv => hsteps hg₀ hr hv l₀) hs₀ hv₀⟩
  have hnlocG : ∀ u, IsLocal U G u → v ∉ range (G.vertex u) := fun u hu hvu => by
    obtain ⟨a, b, d, -⟩ := h.model.exists_end_of_mem hu c₁ (subset_convexHull ℝ _ hvu)
      (subset_convexHull ℝ _ hv₀)
    exact hend _ ⟨a, b, hg₀, d⟩
  have M : IsStarMap (fanVertex U G ε ε') (vertexOf U W Δ ε ε') (fanLabel U G ε ε')
      (labelOf U W Δ ε ε') id v := by
    refine ⟨h.model.fan_vertex_injective, h.model.fan_triangle_injective, h.triangle_injective,
      Function.injective_id.injOn, fun t ht => ?_, fun t' ht' => ?_, fun _ _ _ _ q => q⟩
    · rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨⟨⟨⟨g, hg⟩, l⟩, s, hs⟩, rfl⟩ <;>
        rw [fanVertex_index] at ht
      · exact absurd ht (hnlocG u.1 u.2)
      · refine ⟨index U W Δ ε ε' (.inr ⟨(⟨g, hg⟩, l), s,
          toModel hg (fun r hr hv => (hsteps hg hr hv l).symm) hs ht⟩), fun k => ?_, ?_⟩
        · rw [vertexOf_index, fanVertex_index]; rfl
        · rw [labelOf_index, fanLabel_index]; rfl
    · rcases index_cases t' with ⟨u, rfl⟩ | ⟨⟨⟨⟨g, hg⟩, l⟩, s, hs⟩, rfl⟩ <;>
        rw [vertexOf_index] at ht'
      · exact absurd ht' (hnloc u.1 u.2)
      · refine ⟨fanIndex U G ε ε' (.inr ⟨(⟨g, hg⟩, l), s,
          toModel hg (fun r hr hv => hsteps hg hr hv l) hs ht'⟩), ?_, fun k => ?_⟩
        · rw [fanVertex_index]; exact ht'
        · rw [vertexOf_index, fanVertex_index]; rfl
  obtain ⟨k, hk⟩ := hv₀
  exact M.isLawfulAt
    (F := h.model.fanFoam h.model.fan_edgeShape (h.model.fan_laws h.modelMiddle))
    (h.model.fanFoam_isEmbedded _ _) h.model.fan_edgeShape hz (Finset.mem_image.2
      ⟨(fanIndex U G ε ε' (.inr c₁), k), Finset.mem_univ _,
        (congrFun (fanVertex_index _) k).trans hk⟩)

/-- **Every vertex off the planes is lawful.** -/
theorem isLawfulAt {v : (ℝ × ℝ) × ℝ} (hz : v.2 ∈ Ioo (0 : ℝ) 1) {t₀ : Fin (size U W Δ ε ε')}
    (ht₀ : v ∈ range (vertexOf U W Δ ε ε' t₀)) :
    IsLawfulAt (vertexOf U W Δ ε ε') (labelOf U W Δ ε ε') v := by
  classical
  by_cases hend : ∃ e', IsOuterEnd U Δ e' v.1
  · obtain ⟨e', hx'⟩ := hend
    obtain ⟨e, hx, hdir⟩ := h.exists_old_end hx'
    have hfix : endMap U Γ Δ e e' v = v := by rw [endMap, if_pos hx.mem]
    have := h.end_lawful hx hx' hdir.symm (Or.inl rfl) hz (t₀ := t₀) (by rw [hfix]; exact ht₀)
    rwa [hfix] at this
  by_cases hmid : ∃ e' r, v.1 = Δ.segmentMiddle e' ∧ IsOuterEnd U Δ e' r
  · obtain ⟨e', r, hv, hx'⟩ := hmid
    obtain ⟨e, hx, hdir⟩ := h.exists_old_end hx'
    have himg : endMap U Γ Δ e e' (Γ.segmentMiddle e, v.2) = v :=
      ((h.endMap_ends hx hx' hdir.symm v.2).2.2).trans (Prod.ext hv.symm rfl)
    have := h.end_lawful hx hx' hdir.symm (v := (Γ.segmentMiddle e, v.2)) (Or.inr rfl) hz
      (t₀ := t₀) (by rw [himg]; exact ht₀)
    rwa [himg] at this
  simp only [not_exists, not_and] at hend hmid
  by_cases hloc : ∃ u, IsLocal U W u ∧ v ∈ range (W.vertex u)
  · obtain ⟨u, hu, hvu⟩ := hloc
    refine h.piece_lawful hz hu hvu fun e hx => ?_
    obtain ⟨e', hx', -⟩ := h.exists_new_end hx
    exact hend e' hx'
  rcases index_cases t₀ with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index] at ht₀
  · exact absurd ⟨u.1, u.2, ht₀⟩ hloc
  · exact h.wall_lawful hz ht₀ hend fun e' r q => hmid e' r q

end IsSurrounding

end FloerLinks.TangleMaps.Surroundings

end
