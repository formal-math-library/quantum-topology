/-
The seam of a cut between parallel sheets, as a web.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.VertexPieces
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint
import Canon.Lemmas.FoamCategories.SpaceFoam.Facets
import Mathlib.Data.Finset.SymmDiff

/-!
# The seam of a cut

Where the seam of the cut `c` is crossed from right to left, the cut opens or closes: an edge of the
web splits or two edges merge. Everything is described for the sheets between two cuts `i` and `j`,
which are `0` and `N` for the whole foam.

* `FoamCat.SpaceFoam.region`: the object at a point where the cuts in `S` are open.
* `FoamCat.SpaceFoam.seamWord`: the web of one seam.
* `FoamCat.SpaceFoam.cupCell`, `FoamCat.SpaceFoam.capCell`: the foams at a minimum and at a maximum
  of a seam.
* `FoamCat.SpaceFoam.isWebAdjoint_seam`: they make the seam adjoint to itself.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

section Defs

variable (i j : ℕ) (S : Finset ℕ) (c : ℕ)

/-- The object made of the sheets between the cuts `i` and `j` where the cuts in `S` are open. -/
def region : Option (List ℕ) := some (facets S i j)

/-- The facets to the left of the cut `c`, without the last one. -/
def beforeCut : List ℕ := (facets S i c).dropLast

/-- The number of sheets just to the left of the cut `c` that lie on each other. -/
def leftOfCut : ℕ := (facets S i c).getLastD 0

/-- The number of sheets just to the right of the cut `c` that lie on each other. -/
def rightOfCut : ℕ := (facets S c j).headD 0

/-- The facets to the right of the cut `c`, without the first one. -/
def afterCut : List ℕ := (facets S c j).tail

/-- The vertex of a web at the seam of the cut `c`, when the cuts in `S` are open on its right. -/
def seamVertex : Vertex :=
  if c ∈ S then .merge (leftOfCut i S c) (rightOfCut j S c)
  else .split (leftOfCut i S c) (rightOfCut j S c)

/-- The web with the seam of the cut `c` as its only vertex, when the cuts in `S` are open on its
right. -/
def seamWord : List WebStep := (seamVertex i j S c).word (beforeCut i S c)

variable (k : Type u) [CommRing k]

/-- The foam at a minimum of the seam of the cut `c`, when the cuts in `S` are open below it. -/
noncomputable def cupCell : FoamCell k :=
  pieceCell k (beforeCut i S c)
    (if c ∈ S then .zip (leftOfCut i S c) (rightOfCut j S c)
      else .cup (leftOfCut i S c) (rightOfCut j S c)) (afterCut j S c)

/-- The foam at a maximum of the seam of the cut `c`, when the cuts in `S` are open above it. -/
noncomputable def capCell : FoamCell k :=
  pieceCell k (beforeCut i S c)
    (if c ∈ S then .unzip (leftOfCut i S c) (rightOfCut j S c)
      else .cap (leftOfCut i S c) (rightOfCut j S c)) (afterCut j S c)

end Defs

variable {i j N n c : ℕ} {S T : Finset ℕ}

/-- The sheets to the left of a cut. -/
theorem facets_left_cut (hc : i < c) : facets S i c = beforeCut i S c ++ [leftOfCut i S c] := by
  obtain ⟨L, a, h⟩ := exists_facets_eq_append (S := S) hc
  simp [beforeCut, leftOfCut, h]

/-- The sheets to the right of a cut. -/
theorem facets_right_cut (hc : c < j) : facets S c j = rightOfCut j S c :: afterCut j S c := by
  obtain ⟨b, R, h⟩ := exists_facets_eq_cons (S := S) hc
  simp [rightOfCut, afterCut, h]

/-- The region at a cut. -/
theorem region_eq (hc : i < c) (hc' : c < j) :
    region i j S = some (eraseZeros (beforeCut i S c ++
      (if c ∈ S then [leftOfCut i S c, rightOfCut j S c]
        else [leftOfCut i S c + rightOfCut j S c]) ++ afterCut j S c)) := by
  have h := facets_join hc.le hc'.le (facets_left_cut (S := S) hc) (facets_right_cut hc')
  rw [region, ← eraseZeros_eq_self (zero_notMem_facets (S := S)), h]
  split_ifs <;> simp

/-- What lies on the two sides of a cut does not depend on the cut itself. -/
theorem cut_congr (h : ∀ x, x ≠ c → (x ∈ S ↔ x ∈ T)) :
    beforeCut i S c = beforeCut i T c ∧ leftOfCut i S c = leftOfCut i T c ∧
      rightOfCut j S c = rightOfCut j T c ∧ afterCut j S c = afterCut j T c := by
  have h₁ : facets S i c = facets T i c := facets_congr fun x _ hx => h x hx.ne
  have h₂ : facets S c j = facets T c j := facets_congr fun x hx _ => h x hx.ne'
  simp [beforeCut, leftOfCut, rightOfCut, afterCut, h₁, h₂]

/-- A seam only opens or closes its own cut. -/
theorem mem_toggle_iff {x : ℕ} (h : x ≠ c) : x ∈ S ∆ {c} ↔ x ∈ S := by
  simp [Finset.mem_symmDiff, h]

/-- A seam opens or closes its cut. -/
theorem mem_toggle_self : c ∈ S ∆ {c} ↔ c ∉ S := by
  simp [Finset.mem_symmDiff]

/-- The facets that meet at a cut are at most `n` together, if the labels are where it is closed. -/
theorem leftOfCut_add_rightOfCut_le (hj : j ≤ N) (hc : i < c) (hc' : c < j) (hT : IsThin N n T)
    (hcT : c ∉ T) (h : ∀ x ∈ T, x ∈ S) : leftOfCut i S c + rightOfCut j S c ≤ n := by
  obtain ⟨p, -, hpc, -, hp, h₁⟩ := exists_facets_last (S := S) hc
  obtain ⟨q, hcq, hqN, -, hq, h₂⟩ := exists_facets_first (S := S) hc'
  have := hT.sub_le (i := p) (hqN.trans hj) fun x hx hx' hxT => by
    rcases lt_trichotomy x c with hxc | rfl | hxc
    · exact hp x hx hxc (h x hxT)
    · exact hcT hxT
    · exact hq x hxc hx' (h x hxT)
  simp only [leftOfCut, rightOfCut, h₁, h₂, List.getLastD_concat, List.headD_cons]
  omega

/-- The labels at a cut are not zero. -/
theorem leftOfCut_pos (hc : i < c) : 0 < leftOfCut i S c := by
  have h := zero_notMem_facets (S := S) (i := i) (j := c)
  rw [facets_left_cut hc] at h
  simp at h
  omega

/-- The labels at a cut are not zero. -/
theorem rightOfCut_pos (hc : c < j) : 0 < rightOfCut j S c := by
  have h := zero_notMem_facets (S := S) (i := c) (j := j)
  rw [facets_right_cut hc] at h
  simp at h
  omega

theorem zero_notMem_beforeCut (hc : i < c) : 0 ∉ beforeCut i S c := fun h =>
  zero_notMem_facets (S := S) (i := i) (j := c) (by rw [facets_left_cut hc]; simp [h])

theorem zero_notMem_afterCut (hc : c < j) : 0 ∉ afterCut j S c := fun h =>
  zero_notMem_facets (S := S) (i := c) (j := j) (by rw [facets_right_cut hc]; simp [h])

theorem zero_notMem_labels (hc : i < c) (hc' : c < j) : 0 ∉ (seamVertex i j S c).labels := by
  have h₁ := leftOfCut_pos (S := S) hc
  have h₂ := rightOfCut_pos (S := S) hc'
  unfold seamVertex
  split_ifs <;> simp [Vertex.labels] <;> omega

/-- The vertex of a seam has labels that are not zero. -/
theorem seamVertex_fits (hc : i < c) (hc' : c < j) (h : leftOfCut i S c + rightOfCut j S c ≤ n) :
    (seamVertex i j S c).Fits n := by
  have h₁ := leftOfCut_pos (S := S) hc
  have h₂ := rightOfCut_pos (S := S) hc'
  unfold seamVertex
  split_ifs <;> simp [Vertex.Fits, h₁, h₂, h]

/-- The web of a seam has one vertex. -/
theorem seamWord_eq (hc : i < c) (hc' : c < j) :
    seamWord i j S c = [(seamVertex i j S c).step (beforeCut i S c).length] := by
  rw [seamWord, Vertex.word_eq, if_neg (zero_notMem_labels hc hc'),
    eraseZeros_eq_self (zero_notMem_beforeCut hc)]

/-- The facets around a cut, by the vertex of its seam. -/
theorem facets_eq_input (hc : i < c) (hc' : c < j) :
    facets S i j = beforeCut i S c ++ (seamVertex i j S c).input ++ afterCut j S c := by
  rw [facets_join hc.le hc'.le (facets_left_cut (S := S) hc) (facets_right_cut hc'), seamVertex]
  split_ifs <;> simp [Vertex.input]

/-- The facets on the left of a seam. -/
theorem facets_toggle_eq_output (hc : i < c) (hc' : c < j) :
    facets (S ∆ {c}) i j =
      beforeCut i S c ++ (seamVertex i j S c).output ++ afterCut j S c := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := cut_congr (i := i) (j := j) (S := S ∆ {c}) (T := S) fun x hx =>
    mem_toggle_iff hx
  rw [facets_eq_input hc hc', e₁, e₄]
  unfold seamVertex
  by_cases h : c ∈ S <;> simp [mem_toggle_self, h, e₂, e₃, Vertex.input, Vertex.output]

/-- The web of a seam leads to the region on its left. -/
theorem wordAct_seamWord (hc : i < c) (hc' : c < j)
    (h : leftOfCut i S c + rightOfCut j S c ≤ n) :
    wordAct (webAct n) (seamWord i j S c) (region i j S) = region i j (S ∆ {c}) := by
  rw [seamWord_eq hc hc', region, region, facets_eq_input hc hc', facets_toggle_eq_output hc hc',
    wordAct_cons, wordAct_nil]
  exact (seamVertex_fits hc hc' h).act _ _

variable {k : Type u} [CommRing k]

/-- **A seam is adjoint to itself** by its minimum and its maximum. -/
theorem isWebAdjoint_seam (hc : i < c) (hc' : c < j) (h : leftOfCut i S c + rightOfCut j S c ≤ n) :
    IsWebAdjoint k n (region i j S) (region i j (S ∆ {c})) (seamWord i j S c)
      (seamWord i j (S ∆ {c}) c) (cupCell i j S c k) (capCell i j (S ∆ {c}) c k) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := cut_congr (i := i) (j := j) (S := S ∆ {c}) (T := S) fun x hx =>
    mem_toggle_iff hx
  rw [region_eq hc hc', region_eq hc hc']
  by_cases hcS : c ∈ S
  · simpa [seamWord, seamVertex, cupCell, capCell, mem_toggle_self, hcS, e₁, e₂, e₃, e₄,
      Vertex.word] using isWebAdjoint_merge (k := k) (beforeCut i S c) _ _ (afterCut j S c) h
  · simpa [seamWord, seamVertex, cupCell, capCell, mem_toggle_self, hcS, e₁, e₂, e₃, e₄,
      Vertex.word] using isWebAdjoint_split (k := k) (beforeCut i S c) _ _ (afterCut j S c) h

end FoamCat.SpaceFoam
