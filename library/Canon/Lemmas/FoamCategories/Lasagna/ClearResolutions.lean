/-
The resolutions of a diagram that fits a disc, seen from the disc.
-/
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces

/-!
# Resolutions outside a disc

The inner points of the ladder of a crossing lie in the interior of its quadrilateral.  So where
the crossing lies outside a disc, every piece of its ladder has an inner point and a middle off
the disc, and every web made of the pieces of the diagram is walls over the outside.

* `FoamCat.node_mem_interior`: inner points are interior.
* `FoamCat.isClearOutside_of_pieces`: webs of pieces are clear of the disc outside.
-/

namespace FoamCat

open GlFoam

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- The centroid of three corners of a nondegenerate triangle is interior to any convex set that
has them. -/
theorem centroid_mem_interior {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a b c : ℝ × ℝ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (h : det2 (b - a) (c - a) ≠ 0) :
    (1 / 3 : ℝ) • (a + b + c) ∈ interior S := by
  set Δ := det2 (b - a) (c - a) with hΔ
  let u : ℝ × ℝ → ℝ := fun p => det2 (p - a) (c - a) / Δ
  let v : ℝ × ℝ → ℝ := fun p => det2 (b - a) (p - a) / Δ
  have hu : Continuous u := by simp only [u, det2]; fun_prop
  have hv : Continuous v := by simp only [v, det2]; fun_prop
  refine mem_interior.2 ⟨{p | 0 < u p ∧ 0 < v p ∧ u p + v p < 1}, fun p hp => ?_, ?_, ?_⟩
  · have e : (1 - u p - v p) • a + u p • b + v p • c = p := by
      have coord : ∀ (a₀ b₀ c₀ p₀ : ℝ), Δ * (p₀ - a₀) = det2 (p - a) (c - a) * (b₀ - a₀) +
          det2 (b - a) (p - a) * (c₀ - a₀) →
          (1 - u p - v p) * a₀ + u p * b₀ + v p * c₀ = p₀ := fun a₀ b₀ c₀ p₀ e => by
        simp only [u, v]
        field_simp
        linear_combination -e
      refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      · exact coord _ _ _ _ (by simp [hΔ, det2]; ring)
      · exact coord _ _ _ _ (by simp [hΔ, det2]; ring)
    have mem := hS.sum_mem (t := Finset.univ) (w := ![1 - u p - v p, u p, v p])
      (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simp <;> linarith [hp.1, hp.2.1, hp.2.2])
      (by rw [Fin.sum_univ_three]; simp; ring)
      (fun i _ => by fin_cases i <;> simpa)
    rw [Fin.sum_univ_three] at mem
    simpa [e] using mem
  · exact (isOpen_lt continuous_const hu).inter
      ((isOpen_lt continuous_const hv).inter (isOpen_lt (hu.add hv) continuous_const))
  · have e₁ : u ((1 / 3 : ℝ) • (a + b + c)) = 1 / 3 := by
      have : det2 ((1 / 3 : ℝ) • (a + b + c) - a) (c - a) = 1 / 3 * Δ := by
        simp [hΔ, det2]; ring
      simp only [u, this]
      field_simp
    have e₂ : v ((1 / 3 : ℝ) • (a + b + c)) = 1 / 3 := by
      have : det2 (b - a) ((1 / 3 : ℝ) • (a + b + c) - a) = 1 / 3 * Δ := by
        simp [hΔ, det2]; ring
      simp only [v, this]
      field_simp
    simp only [Set.mem_ofPred_eq, e₁, e₂]
    norm_num

/-- A point strictly between an interior point and a point of a convex set is interior. -/
theorem halfway_mem_interior {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {p q : ℝ × ℝ}
    (hp : p ∈ S) (hq : q ∈ interior S) : halfway p q ∈ interior S := by
  have e : halfway p q = (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p := by
    ext <;> simp [halfway] <;> ring
  rw [e]
  exact hS.combo_interior_self_mem_interior hq hp (by norm_num) (by norm_num) (by norm_num)

/-- **The inner points of a ladder are interior** to the quadrilateral of the crossing. -/
theorem node_mem_interior (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) :
    D.node c k ∈ interior (convexHull ℝ (corners D c)) := by
  obtain ⟨hdet, x, hxl, hxr⟩ := D.strands_cross c
  set a := D.tail (D.leftStrand c)
  set b := D.head (D.leftStrand c)
  set p := D.tail (D.rightStrand c)
  set q := D.head (D.rightStrand c)
  have hset : ({a, p, b, q} : Set (ℝ × ℝ)) = corners D c := D.corner_set c
  have hull : ∀ z ∈ ({a, p, b, q} : Set (ℝ × ℝ)), z ∈ convexHull ℝ (corners D c) :=
    fun z hz => subset_convexHull ℝ _ (hset ▸ hz)
  have hS : Convex ℝ (convexHull ℝ (corners D c)) := convex_convexHull ℝ _
  have htri : det2 (b - a) (p - a) ≠ 0 := by
    rw [openSegment_eq_image'] at hxl hxr
    obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hxl
    obtain ⟨t, ⟨ht, -⟩, he⟩ := hxr
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at he
    intro h0
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at h0
    have key : t * ((b.1 - a.1) * (q.2 - p.2) - (b.2 - a.2) * (q.1 - p.1)) = 0 := by
      linear_combination (b.1 - a.1) * he.2 - (b.2 - a.2) * he.1 - h0
    exact hdet ((mul_eq_zero.1 key).resolve_left ht.ne')
  have hcentre : ladderCentre a p q b ∈ interior (convexHull ℝ (corners D c)) := by
    have e : ladderCentre a p q b =
        (3 / 4 : ℝ) • ((1 / 3 : ℝ) • (a + b + p)) + (1 / 4 : ℝ) • q := by
      ext <;> simp [ladderCentre] <;> ring
    rw [e]
    exact hS.combo_interior_self_mem_interior
      (centroid_mem_interior hS (hull a (by simp)) (hull b (by simp)) (hull p (by simp)) htri)
      (hull q (by simp)) (by norm_num) (by norm_num) (by norm_num)
  have e : ladderCentre a p b q = ladderCentre a p q b := by
    ext <;> simp [ladderCentre] <;> ring
  rw [← e] at hcentre
  show ladderNode a p b q k ∈ _
  fin_cases k <;> first
    | exact absurd hk (by decide)
    | exact halfway_mem_interior hS (hull _ (by simp)) hcentre

/-- Every piece of a ladder has an inner point at an end, and its middle is interior to the
quadrilateral. -/
theorem piece_mem_interior (c : Fin D.numCrossings) (i : Fin 8) :
    (D.pieceTail (.inr (c, i)) ∈ interior (convexHull ℝ (corners D c)) ∨
        D.pieceHead (.inr (c, i)) ∈ interior (convexHull ℝ (corners D c))) ∧
      (1 / 2 : ℝ) • (D.pieceTail (.inr (c, i)) + D.pieceHead (.inr (c, i))) ∈
        interior (convexHull ℝ (corners D c)) := by
  have hS : Convex ℝ (convexHull ℝ (corners D c)) := convex_convexHull ℝ _
  have mid : ∀ p q : ℝ × ℝ, (1 / 2 : ℝ) • (p + q) = halfway p q := fun p q => by
    ext <;> simp [halfway] <;> ring
  have hmem : ∀ k, D.node c k ∈ convexHull ℝ (corners D c) := D.node_mem_hull c
  have hi : 4 ≤ ladderSource i ∨ 4 ≤ ladderTarget i := by fin_cases i <;> decide
  show (D.node c (ladderSource i) ∈ _ ∨ D.node c (ladderTarget i) ∈ _) ∧
    (1 / 2 : ℝ) • (D.node c (ladderSource i) + D.node c (ladderTarget i)) ∈ _
  rw [mid]
  rcases hi with h | h
  · refine ⟨.inl (node_mem_interior c h), ?_⟩
    rw [show halfway (D.node c (ladderSource i)) (D.node c (ladderTarget i)) =
      halfway (D.node c (ladderTarget i)) (D.node c (ladderSource i)) by
        ext <;> simp [halfway] <;> ring]
    exact halfway_mem_interior hS (hmem _) (node_mem_interior c h)
  · exact ⟨.inr (node_mem_interior c h), halfway_mem_interior hS (hmem _) (node_mem_interior c h)⟩

/-- A segment of a diagram that does not lie in the disc has its middle or both ends off it. -/
def HasClearSegments (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ e, InDisc D U e ∨
    ((1 / 2 : ℝ) • (D.tail e + D.head e) ∉ U ∨ D.tail e ∉ U ∧ D.head e ∉ U)

/-- The interior of a set clear of the interior of a convex disc is clear of the disc. -/
theorem notMem_of_mem_interior (hU : Convex ℝ U) (hint : (interior U).Nonempty) {S : Set (ℝ × ℝ)}
    (hS : S ∩ interior U = ∅) {x : ℝ × ℝ} (hx : x ∈ interior S) : x ∉ U := by
  intro hxU
  have : x ∈ closure (interior U) := by
    rw [hU.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hxU
  obtain ⟨y, hyS, hyU⟩ := mem_closure_iff.1 this _ isOpen_interior hx
  exact Set.eq_empty_iff_forall_notMem.1 hS y ⟨interior_subset hyS, hyU⟩

/-- **A web made of pieces of a fitting diagram is clear of the disc outside.** -/
theorem isClearOutside_of_pieces (hU : Convex ℝ U) (hint : (interior U).Nonempty) {m : ℕ}
    (hD : FitsDisc D U m) (hclear : HasClearSegments D U) {Γ : PlaneWeb}
    (hΓ : ∀ i, ∃ x : D.Piece, Γ.tail i = D.pieceTail x ∧ Γ.head i = D.pieceHead x) :
    IsClearOutside U Γ := by
  intro i
  obtain ⟨x, ht, hh⟩ := hΓ i
  rw [ht, hh]
  rcases x with e | ⟨c, k⟩
  · show (D.tail e ∈ U ∧ D.head e ∈ U) ∨ _
    rcases hD.2.1 e with h | h
    · exact .inl h
    · exact (hclear e).imp id fun hc => ⟨h, hc⟩
  · by_cases hc : (c : ℕ) < m
    · have hout := hD.2.2.1 c hc
      obtain ⟨hend, hmid⟩ := piece_mem_interior c k
      refine .inr ⟨Set.eq_empty_iff_forall_notMem.2 fun y hy =>
        Set.eq_empty_iff_forall_notMem.1 hout y ⟨?_, hy.2⟩,
        .inl (notMem_of_mem_interior hU hint hout hmid)⟩
      exact (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _) hy.1
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hD.2.2.2 c (not_lt.1 hc)
      have hsub : convexHull ℝ (corners D c) ⊆ U := convexHull_min (by
        rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU
      exact .inl ⟨hsub (D.node_mem_hull c _), hsub (D.node_mem_hull c _)⟩

/-- The edges of a resolution are pieces of the diagram. -/
theorem isClearOutside_resolution (hU : Convex ℝ U) (hint : (interior U).Nonempty) {m : ℕ}
    (hD : FitsDisc D U m) (hclear : HasClearSegments D U) (r : D.State) :
    IsClearOutside U (D.resolution r) :=
  isClearOutside_of_pieces hU hint hD hclear fun i => ⟨D.pieceAt r i, rfl, rfl⟩

end FoamCat
