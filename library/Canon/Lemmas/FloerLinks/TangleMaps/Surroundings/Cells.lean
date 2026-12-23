/-
A piece with standard walls over the segments of other surroundings.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.EndTriangles
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanEdges
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.StandardWalls

/-!
# A piece in other surroundings

Let a foam from `Γ` to `Γ'` be walls outside a disc with collars of fixed heights, and let `Δ`,
`Δ'` have the same segments in the disc.  The triangles of the foam over the disc, and over every
segment of `Δ` that leaves it the fans with the steps of the piece, make a triangulation in space:
they meet only over outer ends of inner segments, which the two webs share, or over ends that the
piece does not reach, where there is one step in each layer.

## Main definitions

* `Surroundings.IsSurrounding`: the data.
* `Surroundings.vertexOf`, `Surroundings.labelOf`: the triangles and their thicknesses.

## Main results

* `Surroundings.IsSurrounding.exists_end_of_local`: the piece meets the new walls over shared ends.
* `Surroundings.IsSurrounding.inter`: the triangles meet properly.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

namespace IsLayer

variable {a b : ℝ × ℝ} {lo hi : ℝ} {Sa Sb : Set (ℝ × ℝ)} (h : IsLayer a b lo hi Sa Sb)
include h

/-- What a triangle of the fan has over an end is spanned by its points there. -/
theorem end_hull {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi]))
    (hp : x.1 = a ∨ x.1 = b) :
    x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi] ∩ Prod.fst ⁻¹' {x.1}) := by
  obtain ⟨ξ, -, ξa, ξb, -, -, -, ξc, -⟩ := h.exists_gauge
  obtain ⟨p₁, p₂, -, -⟩ := h.side_ends hs
  have key : ∀ σ : ℝ, σ * ξ x + 1 = 0 → (∀ u, 0 ≤ σ * ξ (a, u) + 1) →
      (∀ u, 0 ≤ σ * ξ (b, u) + 1) →
      (∀ u, σ * ξ (a, u) + 1 = 0 → a = x.1) → (∀ u, σ * ξ (b, u) + 1 = 0 → b = x.1) →
      x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi] ∩ Prod.fst ⁻¹' {x.1}) := by
    intro σ hfx hna hnb hza hzb
    let f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := σ • ξ + AffineMap.const ℝ _ 1
    have hf : ∀ y, f y = σ * ξ y + 1 := fun y => by simp [f]
    have hend : ∀ v : (ℝ × ℝ) × ℝ, v.1 = a ∨ v.1 = b → 0 ≤ f v ∧ (f v = 0 → v.1 = x.1) := by
      rintro ⟨v₁, v₂⟩ (e | e) <;> dsimp only at e <;> subst e <;> rw [hf]
      exacts [⟨hna _, hza _⟩, ⟨hnb _, hzb _⟩]
    have hval : ∀ v ∈ range ![s.1, s.2, layerCentre a b lo hi],
        0 ≤ f v ∧ (f v = 0 → v.1 = x.1) := by
      rw [IsLayer.range_triangle]
      rintro v (rfl | rfl | rfl)
      · rw [hf, ξc, mul_zero, zero_add]
        exact ⟨zero_le_one, fun e => absurd e one_ne_zero⟩
      · exact hend _ p₁
      · exact hend _ p₂
    refine convexHull_mono ?_
      (mem_convexHull_face f (fun v hv => (hval v hv).1) hx (by rw [hf]; exact hfx))
    exact fun v hv => ⟨hv.1, (hval v hv.1).2 hv.2⟩
  obtain ⟨x₁, x₂⟩ := x
  rcases hp with e | e <;> dsimp only at e <;> subst e
  · exact key 1 (by rw [ξa]; norm_num) (fun u => by rw [ξa]; norm_num)
      (fun u => by rw [ξb]; norm_num) (fun _ _ => rfl) fun u e => by rw [ξb] at e; norm_num at e
  · exact key (-1) (by rw [ξb]; norm_num) (fun u => by rw [ξa]; norm_num)
      (fun u => by rw [ξb]; norm_num) (fun u e => by rw [ξa] at e; norm_num at e) fun _ _ => rfl

/-- What a triangle of the fan has at one of the two heights is spanned by its points there. -/
theorem level_hull {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)} (hs : s ∈ layerSides a b lo hi Sa Sb)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi]))
    (hu : x.2 = lo ∨ x.2 = hi) :
    x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi] ∩ Prod.snd ⁻¹' {x.2}) := by
  have hbox : ∀ y ∈ range ![s.1, s.2, layerCentre a b lo hi], y.2 ∈ Icc lo hi := fun y hy =>
    (h.mem_box hs (subset_convexHull ℝ _ hy)).2
  let η : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  have hη : ∀ y, η y = y.2 := fun y => rfl
  rcases hu with e | e
  · let f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := η - AffineMap.const ℝ _ lo
    have hf : ∀ y, f y = y.2 - lo := fun y => by simp [f, hη]
    refine convexHull_mono ?_ (mem_convexHull_face f
      (fun y hy => by rw [hf]; linarith [(hbox y hy).1]) hx (by rw [hf]; linarith))
    exact fun y hy => ⟨hy.1, by
      rw [mem_preimage, mem_singleton_iff, e]; linarith [hf y, show f y = 0 from hy.2]⟩
  · let f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ hi - η
    have hf : ∀ y, f y = hi - y.2 := fun y => by simp [f, hη]
    refine convexHull_mono ?_ (mem_convexHull_face f
      (fun y hy => by rw [hf]; linarith [(hbox y hy).2]) hx (by rw [hf]; linarith))
    exact fun y hy => ⟨hy.1, by
      rw [mem_preimage, mem_singleton_iff, e]; linarith [hf y, show f y = 0 from hy.2]⟩

/-- **The fan covers the rectangle.** -/
theorem exists_cover {x : (ℝ × ℝ) × ℝ} (hx₁ : x.1 ∈ segment ℝ a b) (hx₂ : x.2 ∈ Icc lo hi) :
    ∃ s ∈ layerSides a b lo hi Sa Sb,
      x ∈ convexHull ℝ (range ![s.1, s.2, layerCentre a b lo hi]) := by
  set C := layerCentre a b lo hi
  obtain ⟨j, hj⟩ := mem_iUnion.1 (prod_subset_iUnion_collarFan a b lo hi (show x ∈ _ from
    ⟨hx₁, by rw [segment_eq_Icc h.lt.le]; exact hx₂⟩))
  have fill : ∀ {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}, s ∈ layerSides a b lo hi Sa Sb →
      ∀ {y : (ℝ × ℝ) × ℝ}, y ∈ segment ℝ s.1 s.2 → x ∈ segment ℝ y C →
      ∃ s ∈ layerSides a b lo hi Sa Sb, x ∈ convexHull ℝ (range ![s.1, s.2, C]) := by
    intro s hs y hy hxy
    have hk : ∀ k, ![s.1, s.2, C] k ∈ convexHull ℝ (range ![s.1, s.2, C]) :=
      fun k => subset_convexHull ℝ _ (mem_range_self k)
    exact ⟨s, hs, (convex_convexHull ℝ _).segment_subset
      ((convex_convexHull ℝ _).segment_subset (hk 0) (hk 1) hy) (hk 2) hxy⟩
  have level : ∀ {s : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)}, s ∈ layerSides a b lo hi Sa Sb →
      x ∈ convexHull ℝ {s.1, s.2, C} →
      ∃ s ∈ layerSides a b lo hi Sa Sb, x ∈ convexHull ℝ (range ![s.1, s.2, C]) := fun hs hx' =>
    let ⟨_, hy, hxy⟩ := exists_mem_of_cover hx' subset_rfl
    fill hs hy hxy
  have upright : ∀ {p : ℝ × ℝ} {S : Set (ℝ × ℝ)}, IsStepChain lo hi S →
      (∀ z ∈ S, ∃ s ∈ layerSides a b lo hi Sa Sb,
        segment ℝ s.1 s.2 = segment ℝ (p, z.1) (p, z.2)) →
      x ∈ convexHull ℝ {(p, lo), (p, hi), C} →
      ∃ s ∈ layerSides a b lo hi Sa Sb, x ∈ convexHull ℝ (range ![s.1, s.2, C]) := by
    intro p S hS hsides hx'
    obtain ⟨y, hy, hxy⟩ := exists_mem_of_cover hx' subset_rfl
    rw [← Prod.image_mk_segment_right, segment_eq_Icc h.lt.le] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨z, hz, hwz⟩ := hS.cover w hw
    obtain ⟨s, hs, hseg⟩ := hsides z hz
    refine fill hs ?_ hxy
    rw [hseg, ← Prod.image_mk_segment_right, segment_eq_Icc (hwz.1.trans hwz.2)]
    exact ⟨w, hwz, rfl⟩
  have three : ∀ P Q, range (collarFan a b lo hi j) ⊆ {P, Q, C} →
      x ∈ convexHull ℝ {P, Q, C} := fun _ _ hsub => convexHull_mono hsub hj
  fin_cases j
  · exact level (s := ((b, lo), (a, lo))) (Or.inl (Or.inl (Or.inl rfl))) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact upright h.right (fun z hz => ⟨_, Or.inr ⟨z, hz, rfl⟩, segment_symm ℝ _ _⟩) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact level (s := ((a, hi), (b, hi))) (Or.inl (Or.inl (Or.inr rfl))) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))
  · exact upright h.left (fun z hz => ⟨_, Or.inl (Or.inr ⟨z, hz, rfl⟩), rfl⟩) (three _ _
      (range_subset_iff.2 fun k => by fin_cases k <;> simp [collarFan, C, layerCentre]))

end IsLayer

namespace Surroundings

variable {Γ Γ' : PlaneWeb} (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (Δ : PlaneWeb) (ε ε' : ℝ)

/-- A step of the rim of a rectangle over a segment of the second web that leaves the set. -/
abbrev Cell : Type :=
  Σ x : {e : Fin Δ.numEdges // Δ.tail e ∉ U ∨ Δ.head e ∉ U} × Fin 3,
    ↥(wallSides (localPieces U W) ε ε' (Δ.tail x.1.1) (Δ.head x.1.1) x.2)

/-- The triangles: those of the foam over the set and the cells. -/
abbrev Index : Type :=
  {t : Fin W.numTriangles // IsLocal U W t} ⊕ Cell U W Δ ε ε'

/-- The triangles are finitely many. -/
instance : Fintype (Index U W Δ ε ε') := Fintype.ofFinite _

/-- The number of triangles. -/
abbrev size : ℕ := Fintype.card (Index U W Δ ε ε')

/-- The numbering of the triangles. -/
def index : Index U W Δ ε ε' ≃ Fin (size U W Δ ε ε') := Fintype.equivFin _

/-- The vertices of a cell. -/
def cellPoints (c : Cell U W Δ ε ε') : Fin 3 → (ℝ × ℝ) × ℝ :=
  wallTriangle ε ε' (Δ.tail c.1.1.1) (Δ.head c.1.1.1) c.1.2 c.2

/-- The vertices of the triangles. -/
def vertexOf (t : Fin (size U W Δ ε ε')) : Fin 3 → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun t => W.vertex t.1) (cellPoints U W Δ ε ε') ((index U W Δ ε ε').symm t)

/-- The thicknesses of the triangles. -/
def labelOf (t : Fin (size U W Δ ε ε')) : ℕ :=
  Sum.elim (fun t => W.thickness (W.toFoam.facet t.1)) (fun c => Δ.thickness c.1.1.1)
    ((index U W Δ ε ε').symm t)

variable {U W Δ ε ε'}

/-- The triangle of a place has its vertices. -/
theorem vertexOf_index (i : Index U W Δ ε ε') :
    vertexOf U W Δ ε ε' (index U W Δ ε ε' i) =
      Sum.elim (fun t => W.vertex t.1) (cellPoints U W Δ ε ε') i := by
  simp only [vertexOf, Equiv.symm_apply_apply]

/-- The triangle of a place has its thickness. -/
theorem labelOf_index (i : Index U W Δ ε ε') :
    labelOf U W Δ ε ε' (index U W Δ ε ε' i) =
      Sum.elim (fun t => W.thickness (W.toFoam.facet t.1)) (fun c => Δ.thickness c.1.1.1) i := by
  simp only [labelOf, Equiv.symm_apply_apply]

/-- Every triangle is one of the piece or a cell. -/
theorem index_cases (t : Fin (size U W Δ ε ε')) :
    (∃ u, t = index U W Δ ε ε' (.inl u)) ∨ ∃ c, t = index U W Δ ε ε' (.inr c) := by
  obtain ⟨i, rfl⟩ := (index U W Δ ε ε').surjective t
  rcases i with u | c
  exacts [Or.inl ⟨u, rfl⟩, Or.inr ⟨c, rfl⟩]

/-- The centre of a cell is over the middle of its segment. -/
theorem cellPoints_centre (c : Cell U W Δ ε ε') :
    cellPoints U W Δ ε ε' c 2 = (Δ.segmentMiddle c.1.1.1,
      (wallLevel ε ε' c.1.2.castSucc + wallLevel ε ε' c.1.2.succ) / 2) := rfl

/-- Ends of inner segments are shared. -/
theorem innerAt_nonempty {Γ Δ : PlaneWeb} {U : Set (ℝ × ℝ)}
    (h : innerSegments U Γ = innerSegments U Δ) {p : ℝ × ℝ} (hp : (innerAt U Γ p).Nonempty) :
    (innerAt U Δ p).Nonempty := by
  classical
  obtain ⟨f, hf⟩ := hp
  obtain ⟨hfp, hft, hfh⟩ := Finset.mem_filter.1 hf
  obtain ⟨g, hgt, hgh, e⟩ : (Γ.tail f, Γ.head f, Γ.thickness f) ∈ innerSegments U Δ :=
    h ▸ ⟨f, hft, hfh, rfl⟩
  simp only [Prod.mk.injEq] at e
  exact ⟨g, Finset.mem_filter.2 ⟨by
    rw [PlaneWeb.mem_segmentsThrough, ← e.1, ← e.2.1]
    exact PlaneWeb.mem_segmentsThrough.1 hfp, hgt, hgh⟩⟩

/-- **Webs with the same segments inside share outer ends of inner segments**, with the segments
that leave there directed alike. -/
theorem exists_outerEnd {Γ Δ : PlaneWeb} {U : Set (ℝ × ℝ)} (hΓ : IsArcEnd U Γ)
    (hΔ : IsArcEnd U Δ) (h : innerSegments U Γ = innerSegments U Δ) {e : Fin Γ.numEdges}
    {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p) :
    ∃ e' : Fin Δ.numEdges, IsOuterEnd U Δ e' p ∧ (Γ.tail e = p ↔ Δ.tail e' = p) := by
  classical
  have seg : ∀ {A : PlaneWeb} {g : Fin A.numEdges}, g ∈ A.segmentsThrough p →
      p ∈ segment ℝ (A.tail g) (A.head g) := fun hg => by
    rcases PlaneWeb.mem_segmentsThrough.1 hg with q | q <;> rw [← q]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨f, hf⟩ := id hx.inner
  obtain ⟨-, hone, hall⟩ := innerAt_outer hΓ hx.mem hf hx.outer (seg hx.through)
  obtain ⟨f', hf'⟩ := innerAt_nonempty h hx.inner
  have same : ∀ g ∈ innerAt U Δ p, Δ.tail g = Γ.tail f ∧ Δ.head g = Γ.head f := by
    intro g hg
    obtain ⟨hgp, hgt, hgh⟩ := Finset.mem_filter.1 hg
    obtain ⟨g₀, h₁, h₂, e⟩ : (Δ.tail g, Δ.head g, Δ.thickness g) ∈ innerSegments U Γ :=
      h ▸ ⟨g, hgt, hgh, rfl⟩
    simp only [Prod.mk.injEq] at e
    have : g₀ ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨by
      rw [PlaneWeb.mem_segmentsThrough, ← e.1, ← e.2.1]
      exact PlaneWeb.mem_segmentsThrough.1 hgp, h₁, h₂⟩
    rw [hone, Finset.mem_singleton] at this
    exact this ▸ ⟨e.1, e.2.1⟩
  obtain ⟨hf't, hf'h⟩ := same f' hf'
  have hf'p : f' ∈ Δ.segmentsThrough p := (Finset.mem_filter.1 hf').1
  have hdeg := Δ.degree p ((PlaneWeb.mem_segmentsThrough.1 hf'p).imp (fun q => ⟨f', q⟩)
    fun q => ⟨f', q⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨g, hg, hgf⟩ := Finset.exists_mem_ne (s := Δ.segmentsThrough p)
    (by rcases hdeg with q | q <;> exact lt_of_lt_of_eq (by norm_num) q.symm) f'
  have hgout : Δ.tail g ∉ U ∨ Δ.head g ∉ U := not_and_or.1 fun hin => by
    obtain ⟨a, b⟩ := same g (Finset.mem_filter.2 ⟨hg, hin⟩)
    exact hgf (Δ.eq_of_ends (by rw [a, b, hf't, hf'h]))
  obtain ⟨-, -, hall'⟩ := innerAt_outer hΔ hx.mem hf' hgout (seg hg)
  refine ⟨g, ⟨hx.mem, hg, hgout, ⟨f', hf'⟩⟩, ?_⟩
  have ways : ∀ {A : PlaneWeb} {a b : Fin A.numEdges}, a ≠ b → A.segmentsThrough p = {a, b} →
      (A.tail a = p ↔ A.head b = p) := fun {A a b} hab hA => by
    obtain ⟨b', hA', hne, hways, -⟩ := PlaneWeb.exists_opposite (Δ := A) (e := a)
      (by rw [hA]; simp) (by rw [hA, Finset.card_pair hab])
    obtain rfl : b = b' := by
      have : b ∈ ({a, b'} : Finset _) := by rw [← hA', hA]; simp
      simpa [hab.symm] using this
    rcases hways with ⟨i, j⟩ | ⟨i, j⟩
    · simp [i, j]
    · exact ⟨fun q => absurd (q.trans i.symm) (A.tail_ne_head a),
        fun q => absurd (j.trans q.symm) (A.tail_ne_head b)⟩
  have hef : e ≠ f := fun q => by
    subst q; exact hx.outer.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)
  rw [ways hef hall, ways hgf hall', hf'h]

/-- The segment that leaves at the outer end of an inner one is as thick as that. -/
theorem thickness_eq_inner {A : PlaneWeb} {U : Set (ℝ × ℝ)} (hA : IsArcEnd U A)
    {e f : Fin A.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U A e p) (hf : f ∈ innerAt U A p) :
    A.thickness e = A.thickness f := by
  classical
  have hef : e ≠ f := fun q => by
    subst q; exact hx.outer.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)
  obtain ⟨-, -, hall⟩ := innerAt_outer hA hx.mem hf hx.outer
    (hx.end_eq.elim (fun q => q ▸ left_mem_segment ℝ _ _) fun q => q ▸ right_mem_segment ℝ _ _)
  obtain ⟨f', h', -, -, ht⟩ := PlaneWeb.exists_opposite hx.through
    (by rw [hall, Finset.card_pair hef])
  have : f ∈ ({e, f'} : Finset _) := by rw [← h', hall]; simp
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  exact this.resolve_left hef.symm ▸ ht.symm

/-- Webs with the same segments inside are as thick at shared outer ends. -/
theorem thickness_eq_of_outerEnd {Γ Δ : PlaneWeb} {U : Set (ℝ × ℝ)} (hΓ : IsArcEnd U Γ)
    (hΔ : IsArcEnd U Δ) (h : innerSegments U Γ = innerSegments U Δ) {e : Fin Γ.numEdges}
    {e' : Fin Δ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p) (hx' : IsOuterEnd U Δ e' p) :
    Δ.thickness e' = Γ.thickness e := by
  classical
  obtain ⟨f, hf⟩ := hx.inner
  obtain ⟨hfp, hft, hfh⟩ := Finset.mem_filter.1 hf
  obtain ⟨g, hgt, hgh, q⟩ : (Γ.tail f, Γ.head f, Γ.thickness f) ∈ innerSegments U Δ :=
    h ▸ ⟨f, hft, hfh, rfl⟩
  simp only [Prod.mk.injEq] at q
  rw [thickness_eq_inner hΓ hx hf, q.2.2]
  refine thickness_eq_inner hΔ hx' (Finset.mem_filter.2 ⟨?_, hgt, hgh⟩)
  rw [PlaneWeb.mem_segmentsThrough, ← q.1, ← q.2.1]
  exact PlaneWeb.mem_segmentsThrough.1 hfp

/-- A foam with collars over webs that agree with two others in the disc, and one to compare
with over the first of these. -/
structure IsSurrounding {Δ : PlaneWeb} (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ')
    (G : FoamBetween Δ Δ) (Δ' : PlaneWeb) (ε ε' : ℝ) : Prop where
  /-- The foam has walls outside and collars. -/
  frame : WallFrame U W ε ε'
  /-- The foam to compare with has collars of the same heights. -/
  model : WallFrame U G ε ε'
  /-- Next to the collars of the foam are middles. -/
  middle : ∀ e : Fin Γ.numEdges, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
    ∀ t, (Γ.tail e, z) ∈ range (W.vertex t) → (Γ.head e, z) ∈ range (W.vertex t) →
      ∃ k, (W.vertex t k).1 = Γ.segmentMiddle e
  /-- Next to the collars of the foam to compare with are middles. -/
  modelMiddle : ∀ e : Fin Δ.numEdges, (Δ.tail e ∉ U ∨ Δ.head e ∉ U) → ∀ z, z = ε ∨ z = 1 - ε' →
    ∀ t, (Δ.tail e, z) ∈ range (G.vertex t) → (Δ.head e, z) ∈ range (G.vertex t) →
      ∃ k, (G.vertex t k).1 = Δ.segmentMiddle e
  /-- The upper web is clear on the rim. -/
  rimTop : IsArcEnd U Δ'
  /-- The lower webs have the same segments inside. -/
  inner : innerSegments U Γ = innerSegments U Δ
  /-- The upper webs have the same segments inside. -/
  innerTop : innerSegments U Γ' = innerSegments U Δ'
  /-- The new webs have the same segments outside. -/
  outer : outerSegments U Δ = outerSegments U Δ'
  /-- They are as thick in both. -/
  thickTop : ∀ (e : Fin Δ.numEdges) (e' : Fin Δ'.numEdges), (Δ.tail e ∉ U ∨ Δ.head e ∉ U) →
    Δ'.tail e' = Δ.tail e → Δ'.head e' = Δ.head e → Δ'.thickness e' = Δ.thickness e
  /-- The new web meets the set only where the old one does. -/
  meet : ∀ p ∈ U, p ∈ webSupport Δ → p ∈ webSupport Γ

namespace IsSurrounding

variable {G : FoamBetween Δ Δ} {Δ' : PlaneWeb} (h : IsSurrounding U W G Δ' ε ε')
include h

/-- An outer end of the new web is one of the old. -/
theorem exists_old_end {e' : Fin Δ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Δ e' p) :
    ∃ e : Fin Γ.numEdges, IsOuterEnd U Γ e p ∧ (Δ.tail e' = p ↔ Γ.tail e = p) :=
  exists_outerEnd h.model.rim h.frame.rim h.inner.symm hx

/-- An outer end of the old web is one of the new. -/
theorem exists_new_end {e : Fin Γ.numEdges} {p : ℝ × ℝ} (hx : IsOuterEnd U Γ e p) :
    ∃ e' : Fin Δ.numEdges, IsOuterEnd U Δ e' p ∧ (Γ.tail e = p ↔ Δ.tail e' = p) :=
  exists_outerEnd h.frame.rim h.model.rim h.inner hx

/-- At a point of the set under a new wall an old one starts too. -/
theorem exists_outer_through {p : ℝ × ℝ} (hp : p ∈ U) {e' : Fin Δ.numEdges}
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) (hpe : p ∈ segment ℝ (Δ.tail e') (Δ.head e')) :
    ∃ g, (Γ.tail g ∉ U ∨ Γ.head g ∉ U) ∧ p ∈ segment ℝ (Γ.tail g) (Γ.head g) := by
  classical
  obtain ⟨g, hg⟩ := mem_iUnion.1 (h.meet p hp (mem_iUnion.2 ⟨e', hpe⟩))
  by_cases hgo : Γ.tail g ∉ U ∨ Γ.head g ∉ U
  · exact ⟨g, hgo, hg⟩
  rw [not_or, not_not, not_not] at hgo
  have hgp : g ∈ Γ.segmentsThrough p := by
    by_contra hno
    exact h.model.rim.notMem_interior hout hpe (h.frame.strict.openSegment_subset hgo.1 hgo.2
      (Γ.tail_ne_head g) (mem_openSegment_of_ne_left_right
        (fun q => hno (PlaneWeb.mem_segmentsThrough.2 (Or.inl q)))
        (fun q => hno (PlaneWeb.mem_segmentsThrough.2 (Or.inr q))) hg))
  obtain ⟨f, hf⟩ := innerAt_nonempty h.inner ⟨g, Finset.mem_filter.2 ⟨hgp, hgo⟩⟩
  obtain ⟨e, hx, -⟩ := h.exists_old_end
    ⟨hp, (innerAt_outer h.model.rim hp hf hout hpe).1, hout, ⟨f, hf⟩⟩
  exact ⟨e, hx.outer, (PlaneWeb.mem_segmentsThrough.1 hx.through).elim
    (fun q => q ▸ left_mem_segment ℝ _ _) fun q => q ▸ right_mem_segment ℝ _ _⟩

/-- **The piece meets the new walls only over shared ends of inner segments.** -/
theorem exists_end_of_local {t : Fin W.numTriangles} (ht : IsLocal U W t) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) {e' : Fin Δ.numEdges}
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) (hxe : x.1 ∈ segment ℝ (Δ.tail e') (Δ.head e')) :
    ∃ e, IsOuterEnd U Γ e x.1 ∧ IsOuterEnd U Δ e' x.1 ∧
      x ∈ convexHull ℝ (range (W.vertex t) ∩ Prod.fst ⁻¹' {x.1}) := by
  classical
  have hxU : x.1 ∈ U := convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 ht)
    (h.frame.strict.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx
  have hz : x.2 ∈ Icc (0 : ℝ) 1 :=
    convexHull_min (t := Prod.snd ⁻¹' Icc (0 : ℝ) 1) (range_subset_iff.2 (W.height_mem t))
      ((convex_Icc _ _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) hx
  obtain ⟨g, hgo, hg⟩ := h.exists_outer_through hxU hout hxe
  obtain ⟨c, hc⟩ := h.frame.exists_cell_of_box hgo hg hz
  obtain ⟨-, hce, hin, hface⟩ := h.frame.exists_end_of_mem ht c hx hc
  obtain ⟨f, hf⟩ := innerAt_nonempty h.inner hin
  exact ⟨_, ⟨hxU, hce, c.1.1.2, hin⟩,
    ⟨hxU, (innerAt_outer h.model.rim hxU hf hout hxe).1, hout, ⟨f, hf⟩⟩, hface⟩

/-- Over a new end that is none of an inner segment each layer has one step. -/
theorem layerSteps_single {p : ℝ × ℝ} {e' : Fin Δ.numEdges} (he : e' ∈ Δ.segmentsThrough p)
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) (hno : ¬ IsOuterEnd U Δ e' p) (l : Fin 3) :
    layerSteps (localPieces U W) ε ε' p l =
      {(wallLevel ε ε' l.castSucc, wallLevel ε ε' l.succ)} := by
  fin_cases l
  · rfl
  · have hP : pieceSteps (localPieces U W) ε ε' p = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun z hz => hno ?_
      obtain ⟨-, -, -, t, ht, hzt, -⟩ := WallFrame.mem_pieceSteps_iff.1 hz
      obtain ⟨e, -, hx, -⟩ := h.exists_end_of_local ht (subset_convexHull ℝ _ hzt) hout
        ((PlaneWeb.mem_segmentsThrough.1 he).elim (fun q => q ▸ left_mem_segment ℝ _ _)
          fun q => q ▸ right_mem_segment ℝ _ _)
      exact hx
    ext z
    simp [layerSteps, rimSteps, wallLevel, hP]
  · rfl

/-- There the steps are those of the foam to compare with. -/
theorem layerSteps_eq_model {p : ℝ × ℝ} {e' : Fin Δ.numEdges} (he : e' ∈ Δ.segmentsThrough p)
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) (hno : ¬ IsOuterEnd U Δ e' p) (l : Fin 3) :
    layerSteps (localPieces U W) ε ε' p l = layerSteps (localPieces U G) ε ε' p l :=
  (h.layerSteps_single he hout hno l).trans (h.model.layerSteps_eq_single he hout
    (fun hp => Finset.not_nonempty_iff_eq_empty.1 fun hin => hno ⟨hp, he, hout, hin⟩) l).symm

/-- The steps over a new end follow each other. -/
theorem layerSteps_isChain {p : ℝ × ℝ} {e' : Fin Δ.numEdges} (he : e' ∈ Δ.segmentsThrough p)
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) (l : Fin 3) :
    IsStepChain (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ)
      (layerSteps (localPieces U W) ε ε' p l) := by
  by_cases hx : IsOuterEnd U Δ e' p
  · obtain ⟨e, he', -⟩ := h.exists_old_end hx
    exact h.frame.layerSteps_isChain he'.through he'.outer l
  · rw [h.layerSteps_eq_model he hout hx l]
    exact h.model.layerSteps_isChain he hout l

/-- The steps of the whole upright line over a new end follow each other. -/
theorem uprightSteps_isChain {p : ℝ × ℝ} {e' : Fin Δ.numEdges} (he : e' ∈ Δ.segmentsThrough p)
    (hout : Δ.tail e' ∉ U ∨ Δ.head e' ∉ U) : IsStepChain 0 1 (uprightSteps U W ε ε' p) := by
  by_cases hx : IsOuterEnd U Δ e' p
  · obtain ⟨e, he', -⟩ := h.exists_old_end hx
    exact h.frame.uprightSteps_isChain he'.through he'.outer
  · rw [show uprightSteps U W ε ε' p = uprightSteps U G ε ε' p from
      iUnion_congr fun l => h.layerSteps_eq_model he hout hx l]
    exact h.model.uprightSteps_isChain he hout

/-- The rectangles over a new segment. -/
theorem isLayer (x : {e : Fin Δ.numEdges // Δ.tail e ∉ U ∨ Δ.head e ∉ U} × Fin 3) :
    IsLayer (Δ.tail x.1.1) (Δ.head x.1.1) (wallLevel ε ε' x.2.castSucc) (wallLevel ε ε' x.2.succ)
      (layerSteps (localPieces U W) ε ε' (Δ.tail x.1.1) x.2)
      (layerSteps (localPieces U W) ε ε' (Δ.head x.1.1) x.2) :=
  ⟨Δ.tail_ne_head _, h.frame.wallLevel_lt _,
    h.layerSteps_isChain (WallFrame.self_mem_segmentsThrough _).1 x.1.2 _,
    h.layerSteps_isChain (WallFrame.self_mem_segmentsThrough _).2 x.1.2 _⟩

/-- A cell is over its segment and in its layer. -/
theorem cell_mem_box (c : Cell U W Δ ε ε') {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (cellPoints U W Δ ε ε' c))) :
    x.1 ∈ segment ℝ (Δ.tail c.1.1.1) (Δ.head c.1.1.1) ∧
      x.2 ∈ Icc (wallLevel ε ε' c.1.2.castSucc) (wallLevel ε ε' c.1.2.succ) :=
  (h.isLayer c.1).mem_box c.2.2 hx

/-- A cell has a vertex off the set. -/
theorem cell_not_local (c : Cell U W Δ ε ε') : ∃ k, (cellPoints U W Δ ε ε' c k).1 ∉ U := by
  by_contra hall
  push Not at hall
  have hseg : ∀ k, (cellPoints U W Δ ε ε' c k).1 ∈
      segment ℝ (Δ.tail c.1.1.1) (Δ.head c.1.1.1) :=
    fun k => (h.cell_mem_box c (subset_convexHull ℝ _ (mem_range_self k))).1
  have e := eq_of_mem_outer h.frame.strict h.model.rim c.1.1.2 (hseg 0) (hall 0) (hseg 2) (hall 2)
  change (c.2.1.1).1 = Δ.segmentMiddle c.1.1.1 at e
  obtain ⟨g₁, g₂⟩ := Δ.segmentMiddle_ne c.1.1.1
  rcases ((h.isLayer c.1).side_ends c.2.2).1 with q | q
  exacts [g₁ (e.symm.trans q), g₂ (e.symm.trans q)]

/-- Cells with the same points are one. -/
theorem cell_eq_of_range {c d : Cell U W Δ ε ε'}
    (e : range (cellPoints U W Δ ε ε' c) = range (cellPoints U W Δ ε ε' d)) : c = d := by
  obtain ⟨p₁, p₂, -, -⟩ := (h.isLayer d.1).side_ends d.2.2
  obtain ⟨k, hk⟩ : cellPoints U W Δ ε ε' c 2 ∈ range (cellPoints U W Δ ε ε' d) :=
    e ▸ mem_range_self 2
  have hne : ∀ v : (ℝ × ℝ) × ℝ, v.1 = Δ.tail d.1.1.1 ∨ v.1 = Δ.head d.1.1.1 →
      v ≠ cellPoints U W Δ ε ε' c 2 := fun v hv q => by
    rw [q] at hv
    exact hv.elim (WallFrame.middle_ne_end _ _).1 (WallFrame.middle_ne_end _ _).2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact absurd hk (hne _ p₁)
  · exact absurd hk (hne _ p₂)
  rw [cellPoints_centre, cellPoints_centre, Prod.mk.injEq] at hk
  obtain ⟨⟨⟨ec, hec⟩, lc⟩, sc, hsc⟩ := c
  obtain ⟨⟨⟨ed, hed⟩, ld⟩, sd, hsd⟩ := d
  dsimp only at hk
  obtain rfl := Δ.segmentMiddle_injective hk.1
  obtain rfl : lc = ld := by
    have h₂ := hk.2
    fin_cases lc <;> fin_cases ld <;>
      first | rfl | (exfalso; simp [wallLevel] at h₂; linarith [h.frame.pos, h.frame.posTop,
        h.frame.room])
  obtain rfl := (h.isLayer (⟨ed, hec⟩, lc)).eq_of_range hsc hsd e
  rfl

/-- The vertices of a triangle differ, and span it. -/
theorem affineIndependent (t : Fin (size U W Δ ε ε')) :
    AffineIndependent ℝ (vertexOf U W Δ ε ε' t) := by
  rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index]
  · exact W.embedded.2.1 u.1
  · exact (h.isLayer c.1).affineIndependent c.2.2

/-- The vertices of a triangle differ. -/
theorem vertex_injective (t : Fin (size U W Δ ε ε')) :
    Function.Injective (vertexOf U W Δ ε ε' t) :=
  (h.affineIndependent t).injective

/-- The triangles lie in the slab. -/
theorem mem_slab (t : Fin (size U W Δ ε ε')) (k : Fin 3) :
    (vertexOf U W Δ ε ε' t k).2 ∈ Icc (0 : ℝ) 1 := by
  rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [vertexOf_index]
  · exact W.height_mem u.1 k
  · obtain ⟨-, hb₁, hb₂⟩ := h.cell_mem_box c (subset_convexHull ℝ _ (mem_range_self k))
    exact ⟨(h.frame.wallLevel_mem _).1.trans hb₁, hb₂.trans (h.frame.wallLevel_mem _).2⟩

/-- No two triangles have the same points. -/
theorem triangle_injective :
    Function.Injective fun t => Finset.univ.image (vertexOf U W Δ ε ε' t) := by
  intro t t' e
  have mixed : ∀ {u : {t // IsLocal U W t}} {c : Cell U W Δ ε ε'},
      range (W.vertex u.1) ≠ range (cellPoints U W Δ ε ε' c) := fun {u c} q => by
    obtain ⟨k, hk⟩ := h.cell_not_local c
    obtain ⟨m, hm⟩ : cellPoints U W Δ ε ε' c k ∈ range (W.vertex u.1) := q ▸ mem_range_self k
    exact hk (hm ▸ u.2 m)
  have e' : range (vertexOf U W Δ ε ε' t) = range (vertexOf U W Δ ε ε' t') := by
    simpa using congrArg (fun s : Finset ((ℝ × ℝ) × ℝ) => (s : Set ((ℝ × ℝ) × ℝ))) e
  rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases index_cases t' with ⟨u', rfl⟩ | ⟨c', rfl⟩ <;>
    rw [vertexOf_index, vertexOf_index] at e' <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
  · exact congrArg (fun i => index U W Δ ε ε' (.inl i))
      (Subtype.ext (W.triangle_injective (Finset.coe_injective (by simpa using e'))))
  · exact absurd e' mixed
  · exact absurd e'.symm mixed
  · exact congrArg (fun i => index U W Δ ε ε' (.inr i)) (h.cell_eq_of_range e')

/-- What a cell has over an end is a part of one step. -/
theorem cell_face (c : Cell U W Δ ε ε') {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (cellPoints U W Δ ε ε' c)))
    (hp : x.1 = Δ.tail c.1.1.1 ∨ x.1 = Δ.head c.1.1.1) :
    ∃ z ∈ uprightSteps U W ε ε' x.1,
      range (cellPoints U W Δ ε ε' c) ∩ Prod.fst ⁻¹' {x.1} ⊆ {(x.1, z.1), (x.1, z.2)} ∧
      x ∈ convexHull ℝ (range (cellPoints U W Δ ε ε' c) ∩ Prod.fst ⁻¹' {x.1}) := by
  obtain ⟨z, hz, hsub⟩ := (h.isLayer c.1).face_end c.2.2 hp
  refine ⟨z, mem_iUnion.2 ⟨c.1.2, ?_⟩, hsub, (h.isLayer c.1).end_hull c.2.2 hx hp⟩
  rcases hz with ⟨e, hz⟩ | ⟨e, hz⟩ <;> rwa [e]

/-- Two cells meet in what their common points span. -/
theorem cell_inter (c d : Cell U W Δ ε ε') :
    convexHull ℝ (range (cellPoints U W Δ ε ε' c)) ∩
        convexHull ℝ (range (cellPoints U W Δ ε ε' d)) ⊆
      convexHull ℝ (range (cellPoints U W Δ ε ε' c) ∩ range (cellPoints U W Δ ε ε' d)) := by
  rintro x ⟨hx, hy⟩
  obtain ⟨hxs, hxl⟩ := h.cell_mem_box c hx
  obtain ⟨hys, hyl⟩ := h.cell_mem_box d hy
  by_cases he : c.1.1 = d.1.1
  · obtain ⟨⟨ec, lc⟩, sc, hsc⟩ := c
    obtain ⟨⟨ed, ld⟩, sd, hsd⟩ := d
    dsimp only at he hxs hxl hys hyl hx hy ⊢
    subst he
    by_cases hl : lc = ld
    · subst hl
      exact (h.isLayer (ec, lc)).inter hsc hsd ⟨hx, hy⟩
    -- two layers meet in their common level
    obtain ⟨hu₁, hu₂⟩ :
        (x.2 = wallLevel ε ε' lc.castSucc ∨ x.2 = wallLevel ε ε' lc.succ) ∧
          (x.2 = wallLevel ε ε' ld.castSucc ∨ x.2 = wallLevel ε ε' ld.succ) := by
      rcases lt_or_gt_of_ne hl with hlt | hlt
      · exact ⟨Or.inr (le_antisymm hxl.2 ((h.frame.wallLevel_mono hlt).trans hyl.1)),
          Or.inl (le_antisymm (hxl.2.trans (h.frame.wallLevel_mono hlt)) hyl.1)⟩
      · exact ⟨Or.inl (le_antisymm (hyl.2.trans (h.frame.wallLevel_mono hlt)) hxl.1),
          Or.inr (le_antisymm hyl.2 ((h.frame.wallLevel_mono hlt).trans hxl.1))⟩
    refine convexHull_mono ?_
      (convexHull_inter_of_subset_pair ((h.isLayer (ec, lc)).face_level hsc hu₁)
        ((h.isLayer (ec, ld)).face_level hsd hu₂)
        ⟨(h.isLayer (ec, lc)).level_hull hsc hx hu₁, (h.isLayer (ec, ld)).level_hull hsd hy hu₂⟩)
    exact fun y hy' => ⟨hy'.1.1, hy'.2.1⟩
  · -- two segments meet over a common end
    obtain ⟨hp₁, hp₂⟩ := Δ.meet _ _ (fun e => he (Subtype.ext e)) ⟨hxs, hys⟩
    obtain ⟨z, hz, hzs, hzx⟩ := h.cell_face c hx hp₁
    obtain ⟨w, hw, hws, hwx⟩ := h.cell_face d hy hp₂
    refine convexHull_mono ?_
      ((h.uprightSteps_isChain (e' := c.1.1.1)
        (PlaneWeb.mem_segmentsThrough.2 (hp₁.imp Eq.symm Eq.symm)) c.1.1.2).hull_inter
          hz hw hzs hws ⟨hzx, hwx⟩)
    exact fun y hy' => ⟨hy'.1.1, hy'.2.1⟩

/-- A triangle of the piece and a cell meet in what their common points span. -/
theorem local_cell_inter {t : Fin W.numTriangles} (ht : IsLocal U W t) (c : Cell U W Δ ε ε') :
    convexHull ℝ (range (W.vertex t)) ∩ convexHull ℝ (range (cellPoints U W Δ ε ε' c)) ⊆
      convexHull ℝ (range (W.vertex t) ∩ range (cellPoints U W Δ ε ε' c)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨e, hxe, hxe', hface⟩ :=
    h.exists_end_of_local ht hx c.1.1.2 (h.cell_mem_box c hx').1
  obtain ⟨z, hz, hzs⟩ := h.frame.local_face ht hxe.mem hxe.through hxe.outer hxe.inner
    (convexHull_nonempty_iff.1 ⟨x, hface⟩)
  obtain ⟨w, hw, hws, hwx⟩ := h.cell_face c hx' (hxe'.end_eq.imp Eq.symm Eq.symm)
  refine convexHull_mono ?_
    ((h.frame.uprightSteps_isChain hxe.through hxe.outer).hull_inter hz hw hzs hws ⟨hface, hwx⟩)
  exact fun y hy' => ⟨hy'.1.1, hy'.2.1⟩

/-- **The triangles meet in what their common points span.** -/
theorem inter (t t' : Fin (size U W Δ ε ε')) :
    convexHull ℝ (range (vertexOf U W Δ ε ε' t)) ∩
        convexHull ℝ (range (vertexOf U W Δ ε ε' t')) ⊆
      convexHull ℝ (range (vertexOf U W Δ ε ε' t) ∩ range (vertexOf U W Δ ε ε' t')) := by
  rcases index_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases index_cases t' with ⟨u', rfl⟩ | ⟨c', rfl⟩ <;>
    simp only [vertexOf_index, Sum.elim_inl, Sum.elim_inr]
  · simpa using W.embedded.2.2.1 u.1 u'.1
  · exact h.local_cell_inter u.2 c'
  · rw [inter_comm, inter_comm (range (cellPoints U W Δ ε ε' c))]
    exact h.local_cell_inter u'.2 c
  · exact h.cell_inter c c'

end IsSurrounding

end Surroundings

end FloerLinks.TangleMaps

end
