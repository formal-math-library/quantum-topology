import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The ends of the lines of a bordism

In a defect bordism without points every line is a circle or has its two ends on the boundary, so
the points with a given label on the boundary are even in number.

## Main definitions

* `FurtherNotions.BulkLines.pointCount x M`: the number of points of `M` with the line label `x`.

## Main results

* `FurtherNotions.BulkLines.even_pointCount_add`: this number has the same parity at both ends of a
  bordism.
-/

noncomputable section

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

namespace FurtherNotions.BulkLines

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- The points of a decorated surface with the line label `x`. -/
def linePoints (x : D.Label 1) (M : DefectObj D) : Set ℕ :=
  {v | M.complex.label {v} = some ⟨1, x⟩}

/-- The number of points of a decorated surface with the line label `x`. -/
def pointCount (x : D.Label 1) (M : DefectObj D) : ℕ := (linePoints x M).ncard

theorem linePoints_subset (x : D.Label 1) (M : DefectObj D) :
    linePoints x M ⊆ M.complex.vertices := fun v hv => by
  rw [vertices, Set.mem_ofPred_eq, mem_faces, show M.complex.label {v} = _ from hv]
  rfl

theorem finite_linePoints (x : D.Label 1) (M : DefectObj D) : (linePoints x M).Finite :=
  M.complex.finite_vertices.subset (linePoints_subset x M)

/-- The points on a line that lie in an end are the points of this end. -/
theorem mem_linePoints_iff {K : StratifiedComplex D.Label 0} {m : ℕ → ℕ}
    (hm : ∀ s ∈ M.complex.faces, K.label (s.image m) = M.complex.label s) {x : D.Label 1} {v : ℕ} :
    (K.label {v} = some ⟨1, x⟩ ∧ {v} ∈ (·.image m) '' M.complex.faces) ↔
      v ∈ m '' linePoints x M := by
  have hw {w : ℕ} (hw : w ∈ M.complex.vertices) : K.label {m w} = M.complex.label {w} := by
    rw [← hm _ hw, Finset.image_singleton]
  constructor
  · rintro ⟨hv, s, hs, hsv⟩
    obtain ⟨w, hws⟩ := nonempty_of_mem_faces hs
    obtain rfl : m w = v := Finset.mem_singleton.1
      ((show s.image m = {v} from hsv) ▸ Finset.mem_image_of_mem m hws)
    exact ⟨w, (hw (mem_vertices_of_mem hs hws)).symm.trans hv, rfl⟩
  · rintro ⟨w, hwx, rfl⟩
    have hwM := linePoints_subset x M hwx
    exact ⟨(hw hwM).trans hwx, {w}, hwM, Finset.image_singleton m w⟩

variable [IsEmpty (D.Label 0)]

/-- A vertex by which a point of a line extends to a piece of the line lies on the line. -/
theorem label_of_isCoface {K : StratifiedComplex D.Label 0} (hK : K.Frontier) {x : D.Label 1}
    {v w : ℕ} (hv : K.label {v} = some ⟨1, x⟩) (h : K.IsCoface {v} w) :
    K.label {w} = some ⟨1, x⟩ := by
  have he : K.label {w, v} = some ⟨1, x⟩ := h.2.trans hv
  have hsub : ({w} : Finset ℕ) ⊆ {w, v} :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self w _)
  obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1
    (K.isSome_of_subset (by rw [he]; rfl) hsub (Finset.singleton_nonempty w))
  rcases hK he hsub hy with h | h
  · rw [hy, h]
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 h)
    exact isEmptyElim y

/-- The points with a given line label on the boundary of a bordism are even in number. -/
theorem even_pointCount_add (x : D.Label 1) (W : DefectBordism M N) :
    Even (pointCount x M + pointCount x N) := by
  classical
  set K := W.complex
  set E : Set (Finset ℕ) := (·.image W.inMap) '' M.complex.faces ∪
    (·.image W.outMap) '' N.complex.faces
  have hF : K.HasFacets E := W.isDecorated.hasFacets
  let S : Finset ℕ := K.vertexFinset.filter fun v => K.label {v} = some ⟨1, x⟩
  have hS {v : ℕ} : v ∈ S ↔ K.label {v} = some ⟨1, x⟩ :=
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
      ⟨K.finite_vertices.mem_toFinset.2 (mem_faces.2 (by rw [h]; rfl)), h⟩⟩
  -- the graph of the lines with the label `x`
  let G : SimpleGraph S :=
    { Adj a b := a ≠ b ∧ K.label {b.1, a.1} = some ⟨1, x⟩
      symm := ⟨fun a b h => ⟨h.1.symm, Finset.pair_comm a.1 b.1 ▸ h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hco (a : S) (b : ℕ) : K.IsCoface {a.1} b ↔ ∃ h : b ∈ S, G.Adj a ⟨b, h⟩ := by
    have ha := hS.1 a.2
    constructor
    · intro h
      refine ⟨hS.2 (label_of_isCoface hF.frontier ha h), fun e => h.1 ?_, h.2.trans ha⟩
      exact Finset.mem_singleton.2 (congrArg Subtype.val e).symm
    · rintro ⟨hb, hne, h⟩
      exact ⟨fun e => hne (Subtype.ext (Finset.mem_singleton.1 e).symm), h.trans ha.symm⟩
  have hdeg (a : S) : Odd (G.degree a) ↔ {a.1} ∈ E := by
    by_cases hE : {a.1} ∈ E
    · obtain ⟨c, hc⟩ := hF.exists_one _ hE _ (hS.1 a.2) rfl
      obtain ⟨hcS, hac⟩ := (hco a c).1 ((hc c).2 rfl)
      have : G.neighborFinset a = {⟨c, hcS⟩} := by
        ext b
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext ((hc b).1 ((hco a b).2 ⟨b.2, h⟩)), fun h => h ▸ hac⟩
      simp [← SimpleGraph.card_neighborFinset_eq_degree, this, hE]
    · obtain ⟨c, d, hcd, hall, -⟩ := hF.exists_two _ hE _ (hS.1 a.2) rfl
      obtain ⟨hcS, hac⟩ := (hco a c).1 ((hall c).2 (.inl rfl))
      obtain ⟨hdS, had⟩ := (hco a d).1 ((hall d).2 (.inr rfl))
      have : G.neighborFinset a = {⟨c, hcS⟩, ⟨d, hdS⟩} := by
        ext b
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h => ((hall b).1 ((hco a b).2 ⟨b.2, h⟩)).imp Subtype.ext Subtype.ext, ?_⟩
        rintro (rfl | rfl) <;> assumption
      rw [← SimpleGraph.card_neighborFinset_eq_degree, this,
        Finset.card_pair fun e => hcd (congrArg Subtype.val e)]
      simp [hE]
  have hends : (Subtype.val '' {a : S | Odd (G.degree a)} : Set ℕ) =
      W.inMap '' linePoints x M ∪ W.outMap '' linePoints x N := by
    ext v
    rw [Set.mem_union, ← mem_linePoints_iff W.label_in, ← mem_linePoints_iff W.label_out,
      ← and_or_left]
    simp only [hdeg, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, hS]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  have h := G.even_card_odd_degree_vertices
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective] at h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and] at h
  rwa [hends, Set.ncard_union_eq (W.disjoint_ends.mono (Set.image_mono (linePoints_subset x M))
    (Set.image_mono (linePoints_subset x N))) ((finite_linePoints x M).image _)
    ((finite_linePoints x N).image _), (W.injOn_in.mono (linePoints_subset x M)).ncard_image,
    (W.injOn_out.mono (linePoints_subset x N)).ncard_image] at h

end FurtherNotions.BulkLines

end
