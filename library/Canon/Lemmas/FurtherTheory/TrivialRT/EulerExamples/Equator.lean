import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.AlgebraSphere
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.ThinCylinder

/-!
# The sphere with one circle

The double cone, with the apices `3` and `4`, on the edges of the triangle `012`, which are the end
of a surface between two regions.

## Main definitions

* `FurtherTheory.EulerExamples.equatorObj σ`: this sphere, the circle having the label `σ`.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerExamples

namespace Equator

open Globe (Label points adjacency wall half realise realise_adjacency vertices_join)

/-- The labels of the simplices. -/
def label (s : Finset ℕ) : Option (Σ i, Label i) :=
  if s.Nonempty ∧ s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s then
    some (if 3 ∈ s then half false else if 4 ∈ s then half true else wall)
  else none

/-- The signs of the simplices. -/
def sign (s : Finset ℕ) : ℤˣ :=
  (-1) ^ (range 3 \ s).sum id * if 4 ∈ s then 1 else -1

/-- The double cone. -/
def plain : StratifiedComplex Label 1 where
  label := label
  label_empty := if_neg fun h => by simpa using h.1
  finite_faces := (range 5).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, label] at hs
    by_cases h : s.Nonempty ∧ s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s
    · exact mem_powerset.2 h.2.1
    · simp [if_neg h] at hs
  isSome_of_subset s t hs hts ht := by
    simp only [label] at hs ⊢
    by_cases h : s.Nonempty ∧ s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s
    · rw [if_pos ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
        fun h' => h.2.2.2 (h'.trans hts)⟩]
      rfl
    · simp [if_neg h] at hs
  card_le s x hx := by
    have key : ∀ s ∈ (range 5).powerset, (label s).all fun x => s.card + 1 ≤ x.1 + 1 := by
      decide +kernel
    have hs : s ∈ (range 5).powerset := by
      simp only [label] at hx
      split_ifs at hx with h
      all_goals exact mem_powerset.2 h.2.1
    simpa [hx] using key s hs
  orient := topOrient label 1 sign
  orient_eq_one := topOrient_eq_one _ _ _

theorem orient_link {v : ℕ} {u : Finset ℕ} (hu : (plain.link v).IsTop u) :
    (plain.link v).orient u = sign (insert v u) * shuffleSign u {v} := by
  refine (if_pos hu).trans ?_
  obtain ⟨x, hx, hc⟩ := hu
  simp only [link] at hx
  split_ifs at hx with h
  congr 1
  exact if_pos ⟨x, hx, by rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩

theorem vertices_plain {v : ℕ} (hv : v ∈ plain.vertices) : v ∈ range 5 := by
  have h : (label {v}).isSome := hv
  simp only [label] at h
  split_ifs at h with h'
  all_goals first
    | exact singleton_subset_iff.1 h'.2.1
    | simp at h

theorem vertices_link_plain {v w : ℕ} (hw : w ∈ (plain.link v).vertices) : w ∈ (range 5).erase v :=
    by
  refine mem_erase.2 ⟨fun e => ?_, vertices_plain (vertices_link hw)⟩
  subst e
  have h : ((plain.link w).label {w}).isSome := hw
  simp [link] at h

/-- The signs of the boundary of a triangle. -/
def triSign (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range 3 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

theorem isModelledAt_apex {v : ℕ} (hv : v ∈ ({3, 4} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  let o : ℤˣ := if v = 3 then -1 else 1
  refine ⟨half (v = 4), o, ?_, (by decide : 1 ≤ 3), Or.inl ⟨rfl, fun h =>
    absurd (show (3 : ℕ) = 1 from h) (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (1 + 1) (half (v = 4)) o (StratifiedComplex.empty Label 4)
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ ({0, 2, 4} : Finset ℕ) := fun {w} hw => by
    rcases vertices_join hw with ⟨h, h'⟩ | ⟨-, h'⟩
    · have : w / 2 < 3 := h'
      simp only [mem_insert, mem_singleton]
      omega
    · simp [vertices, mem_faces, StratifiedComplex.empty] at h'
  refine equivalent_of_table (2 * ·) ((range 5).erase v) {0, 2, 4}
    (fun w hw => vertices_link_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => sign (insert v u) * shuffleSign u {v}) (triSign o)
    (fun u hu => orient_link hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

/-- The signs of the sphere around a point of the circle. -/
def joinSign (o : ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range 2 \ evenPart u).sum id) *
    (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then -1 else 1)) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

/-- The vertices of the link of a vertex of the circle, for those of the sphere around it. -/
def linkVertex (v w : ℕ) : ℕ :=
  if w = 3 then 1 else if w = 4 then 3 else if w < v then 2 * w else 2 * (w - 1)

theorem isModelledAt_wall {v : ℕ} (hv : v ∈ ({0, 1, 2} : Finset ℕ)) :
    IsModelledAt adjacency plain v := by
  let o : ℤˣ := (-1) ^ (v + 1)
  refine ⟨wall, o, ?_, by decide, Or.inr ⟨2, PUnit.unit, 1, points, rfl, rfl,
    fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
  · change label {v} = _
    fin_cases hv <;> decide
  let J := joinSphere (1 + 1) wall o points
  have hJ : ∀ {w}, w ∈ J.vertices → w ∈ range 4 := fun {w} hw => by
    rw [mem_range]
    rcases vertices_join hw with ⟨h, h'⟩ | ⟨h, h'⟩
    · have : w / 2 < 2 := h'
      omega
    · have h' : (points.label {w / 2}).isSome := h'
      simp only [Globe.points, twoPointSphere] at h'
      split_ifs at h' with h₀ h₁
      · have := singleton_injective h₀
        omega
      · have := singleton_injective h₁
        omega
      · simp at h'
  refine equivalent_of_table (linkVertex v) ((range 5).erase v) (range 4)
    (fun w hw => vertices_link_plain hw) (fun w hw => hJ hw) ?_ ?_ ?_
    (fun u => sign (insert v u) * shuffleSign u {v}) (joinSign o)
    (fun u hu => orient_link hu) (fun u hu => if_pos hu) ?_
  all_goals fin_cases hv <;> decide +kernel

theorem isModelled_plain : ∀ v ∈ plain.vertices, IsModelledAt adjacency plain v := fun v hv => by
  have h := mem_range.1 (vertices_plain hv)
  interval_cases v
  all_goals first
    | exact isModelledAt_wall (by decide)
    | exact isModelledAt_apex (by decide)

end Equator

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The double cone, with the apices `3` and `4`, on the edges of the triangle `012`, a circle with
the label `σ`. -/
def equatorObj : DefectObj (eulerRTData k) where
  complex := Equator.plain.mapLabel (Globe.realise σ)
  isModelled v hv := by
    refine (Equator.isModelled_plain v ?_).mapLabel (Globe.realise σ) (Globe.realise_adjacency σ)
    change {v} ∈ (Equator.plain.mapLabel (Globe.realise σ)).faces at hv
    rwa [faces_mapLabel] at hv

theorem label_equator (s : Finset ℕ) :
    (equatorObj σ).complex.label s =
      if s.Nonempty ∧ s ⊆ range 5 ∧ ¬ range 3 ⊆ s ∧ ¬ {3, 4} ⊆ s then
        some (if 3 ∈ s then regionLabel σ.source else if 4 ∈ s then regionLabel σ.target
          else ⟨2, σ⟩) else none := by
  change Option.map _ (Equator.label s) = _
  unfold Equator.label
  split_ifs <;> rfl

end FurtherTheory.EulerExamples
