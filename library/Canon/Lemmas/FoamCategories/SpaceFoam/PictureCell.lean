/-
Pictures of seams as foams between webs.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Crossings
import Canon.Lemmas.FoamCategories.SpaceFoam.Frame

/-!
# Pictures of seams as foams between webs

A level of a picture of seams is a web and a picture is a foam between the webs below and above it.

* `FoamCat.SpaceFoam.web`: the web at a level of a picture.
* `FoamCat.SpaceFoam.pictureCell`: the foam of a picture.
* `FoamCat.SpaceFoam.IsLevel`, `FoamCat.SpaceFoam.IsLayer`: all labels are at most `n`.
* `FoamCat.SpaceFoam.pictureCell_mem`: the foam of a picture goes between its webs.
-/

universe u

open PresentedBicategory
open scoped symmDiff

namespace FoamCat.SpaceFoam

/-- The web at a level of a picture with `N` sheets, on whose right the cuts in `O` are open. -/
def web (N : ℕ) (O : Finset ℕ) : List ℕ → List WebStep
  | [] => []
  | c :: v => seamWord 0 N (openAt O v) c ++ web N O v

section Cells

variable (k : Type u) [CommRing k] (N : ℕ) (O : Finset ℕ)

/-- The foam of a node on whose right the cuts in `O` are open. -/
noncomputable def nodeCell : Node → FoamCell k
  | .cup c => cupCell 0 N O c k
  | .cap c => capCell 0 N O c k
  | .cross c d => crossingCell k 0 N O c d
  | .dot b a j => if h : j < a then
      pieceCell k (facets O 0 b) (.dot a ⟨j, h⟩) (facets O (b + a) N) else 1

/-- The foam of a layer. -/
noncomputable def layerCell (l : Layer) : FoamCell k :=
  whisk k (web N (openAt O (l.2.1.dom ++ l.2.2)) l.1) (web N O l.2.2)
    (nodeCell k N (openAt O l.2.2) l.2.1)

/-- The foam of a picture, read from the bottom. -/
noncomputable def pictureCell (D : List Layer) : FoamCell k := (D.map (layerCell k N O)).prod

end Cells

/-- All seams of a level belong to cuts between `N` sheets, and all labels are at most `n`. -/
def IsLevel (N n : ℕ) (O : Finset ℕ) : List ℕ → Prop
  | [] => IsThin N n O
  | c :: v => (0 < c ∧ c < N) ∧ IsThin N n (openAt O (c :: v)) ∧ IsLevel N n O v

/-- The layer `l` is a part of a foam with `N` sheets and labels at most `n`. -/
def IsLayer (N n : ℕ) (O : Finset ℕ) (l : Layer) : Prop :=
  IsLevel N n O (l.1 ++ l.2.1.dom ++ l.2.2) ∧ IsLevel N n O (l.1 ++ l.2.1.cod ++ l.2.2) ∧
    l.2.1.Fits N (openAt O l.2.2)

variable {N n : ℕ} {O S T : Finset ℕ} {k : Type u} [CommRing k]

/-- The labels on the right of a level. -/
theorem IsLevel.isThin {v : List ℕ} (h : IsLevel N n O v) : IsThin N n (openAt O v) := by
  cases v with
  | nil => exact h
  | cons c v => exact h.2.1

/-- A level in two parts. -/
theorem isLevel_append {u v : List ℕ} :
    IsLevel N n O (u ++ v) ↔ IsLevel N n (openAt O v) u ∧ IsLevel N n O v := by
  induction u with
  | nil => exact ⟨fun h => ⟨h.isThin, h⟩, And.right⟩
  | cons c u ih => simp [IsLevel, ih, and_assoc, openAt_append]

@[simp]
theorem web_nil : web N O [] = [] := rfl

@[simp]
theorem web_cons (c : ℕ) (v : List ℕ) :
    web N O (c :: v) = seamWord 0 N (openAt O v) c ++ web N O v := rfl

/-- The web of a level in two parts. -/
theorem web_append (u v : List ℕ) : web N O (u ++ v) = web N (openAt O v) u ++ web N O v := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [web, ih, openAt_append]

/-- A cut that opens and closes again. -/
theorem toggle_toggle (S : Finset ℕ) (c : ℕ) : S ∆ {c} ∆ {c} = S :=
  symmDiff_symmDiff_cancel_right _ _

/-- Two cuts open or close in any order. -/
theorem toggle_comm (S : Finset ℕ) (c d : ℕ) : S ∆ {c} ∆ {d} = S ∆ {d} ∆ {c} :=
  symmDiff_right_comm _ _ _

/-- The facets that meet at a seam are at most `n` together. -/
theorem IsThin.cut_le {c : ℕ} (h : IsThin N n S) (h' : IsThin N n (S ∆ {c}))
    (hc : 0 < c ∧ c < N) : leftOfCut 0 S c + rightOfCut N S c ≤ n := by
  by_cases hcS : c ∈ S
  · refine leftOfCut_add_rightOfCut_le le_rfl hc.1 hc.2 h' (by simp [mem_toggle_self, hcS])
      fun x hx => ?_
    rcases eq_or_ne x c with rfl | hxc
    · exact hcS
    · exact (mem_toggle_iff hxc).1 hx
  · exact leftOfCut_add_rightOfCut_le le_rfl hc.1 hc.2 h hcS fun x hx => hx

/-- The labels where two cuts are closed are among those where they are open or closed. -/
theorem isThin_sdiff {c d : ℕ} (hcd : c ≠ d) (h₁ : IsThin N n S)
    (h₂ : IsThin N n (S ∆ {c})) (h₃ : IsThin N n (S ∆ {d})) (h₄ : IsThin N n (S ∆ {c} ∆ {d})) :
    IsThin N n (S \ {c, d}) := by
  by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
  · convert h₄ using 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
    grind
  · convert h₂ using 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
    grind
  · convert h₃ using 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_symmDiff]
    grind
  · convert h₁ using 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- A level is a web from the region on its right to the region on its left. -/
theorem wordAct_web {w : List ℕ} (h : IsLevel N n O w) :
    wordAct (webAct n) (web N O w) (region 0 N O) = region 0 N (openAt O w) := by
  induction w with
  | nil => rfl
  | cons c v ih =>
    rw [web, wordAct_append, ih h.2.2, openAt_cons]
    exact wordAct_seamWord h.1.1 h.1.2 (h.2.2.isThin.cut_le h.2.1 h.1)

/-- The facets around the facet of a dot. -/
theorem facets_dot {b a : ℕ} (ha₀ : 0 < a) (hba : b + a ≤ N) (hb : b = 0 ∨ b ∈ S)
    (ha : b + a = N ∨ b + a ∈ S) (hS : ∀ x, b < x → x < b + a → x ∉ S) :
    facets S 0 N = facets S 0 b ++ [a] ++ facets S (b + a) N := by
  have h₁ : facets S b (b + a) = [a] := by
    rw [facets_of_forall (by omega) hS, Nat.add_sub_cancel_left]
  have h₂ : facets S b N = [a] ++ facets S (b + a) N := by
    rw [← h₁]
    rcases ha with ha | ha
    · rw [ha, facets_self, List.append_nil]
    · exact facets_append (by omega) hba ha
  rcases hb with rfl | hb
  · simpa using h₂
  · rw [facets_append (Nat.zero_le b) (by omega) hb, h₂, List.append_assoc]

/-- The foam of a node goes between the webs below and above it. -/
theorem nodeCell_mem {g : Node} (h : IsLevel N n O g.dom) (h' : IsLevel N n O g.cod)
    (hg : g.Fits N O) :
    nodeCell k N O g ∈ foamCells k n (region 0 N O) (web N O g.dom) (web N O g.cod) := by
  cases g with
  | cup c =>
    obtain ⟨hc, -, -, h₁, h₂⟩ := h'
    have := (isWebAdjoint_seam (k := k) hc.1 hc.2 (h₂.cut_le h₁ hc)).unit_mem
    simpa [nodeCell, web, Node.dom, Node.cod] using this
  | cap c =>
    obtain ⟨hc, -, -, h₁, h₂⟩ := h
    have h₃ := (isWebAdjoint_seam (k := k) (S := O ∆ {c}) hc.1 hc.2
      (IsThin.cut_le h₁ (by rwa [toggle_toggle]) hc)).counit_mem
    rw [toggle_toggle] at h₃
    simpa [nodeCell, web, Node.dom, Node.cod] using h₃
  | cross c d =>
    obtain ⟨hc, h₁, hd, h₂, h₃⟩ := h
    obtain ⟨-, -, -, h₄, -⟩ := h'
    have := crossingCell_mem (k := k) (S := O) le_rfl hc hd hg.2.2
      (isThin_sdiff hg.2.2 h₃ h₄ h₂ (by rw [toggle_comm]; exact h₁))
    simpa [nodeCell, web, Node.dom, Node.cod] using this
  | dot b a j =>
    obtain ⟨hj, hba, hb, ha, hO⟩ := hg
    have := pieceCell_dot_mem (k := k) (n := n) (facets O 0 b) a ⟨j, hj⟩ (facets O (b + a) N)
    rw [← facets_dot (by omega) hba hb ha hO, eraseZeros_eq_self zero_notMem_facets] at this
    simpa [nodeCell, hj, web, Node.dom, Node.cod, region] using this

/-- The cuts on the left of a node do not depend on whether one looks below or above it. -/
theorem openAt_dom (S : Finset ℕ) (g : Node) : openAt S g.dom = openAt S g.cod := by
  cases g with
  | cup c => simp [Node.dom, Node.cod]
  | cap c => simp [Node.dom, Node.cod]
  | cross c d => exact toggle_comm _ _ _
  | dot b a j => rfl

/-- A layer beside further strands. -/
theorem isLayer_beside {u u' v v' : List ℕ} {g : Node} : IsLayer N n O (u ++ u', g, v' ++ v) ↔
    IsLevel N n (openAt (openAt O v) (u' ++ g.dom ++ v')) u ∧ IsLayer N n (openAt O v) (u', g, v') ∧
      IsLevel N n O v := by
  simp only [IsLayer, isLevel_append, openAt_append, openAt_dom]
  tauto

/-- A colour that does not occur in a level does not change its cut. -/
theorem mem_openAt {w : List ℕ} {x : ℕ} (h : x ∉ w) : x ∈ openAt S w ↔ x ∈ S := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.mem_cons, not_or] at h
    rw [openAt_cons, mem_toggle_iff h.1, ih h.2]

/-- All labels of a level are at most `n` if they are so where its cuts are closed. -/
theorem isLevel_of_isThin {w : List ℕ} (hw : ∀ c ∈ w, 0 < c ∧ c < N) (hT : IsThin N n T)
    (h : ∀ x ∈ T, x ∈ S ∧ x ∉ w) : IsLevel N n S w := by
  induction w with
  | nil => exact hT.mono fun x hx => (h x hx).1
  | cons c w ih =>
    exact ⟨hw c (by simp), hT.mono fun x hx => (mem_openAt (h x hx).2).2 (h x hx).1,
      ih (fun d hd => hw d (by simp [hd])) fun x hx =>
        ⟨(h x hx).1, fun hxw => (h x hx).2 (by simp [hxw])⟩⟩

/-- A crossing is a part of a foam when the labels are at most `n` where both seams are closed. -/
theorem isLayer_cross {c d : ℕ} : IsLayer N n S ([], .cross c d, []) ↔
    (0 < c ∧ c < N) ∧ (0 < d ∧ d < N) ∧ c ≠ d ∧ IsThin N n (S \ {c, d}) := by
  constructor
  · rintro ⟨⟨hc, h₁, hd, h₂, h₃⟩, ⟨-, -, -, h₄, -⟩, -, -, hcd⟩
    exact ⟨hc, hd, hcd, isThin_sdiff hcd h₃ h₄ h₂ (by rw [toggle_comm]; exact h₁)⟩
  · rintro ⟨hc, hd, hcd, h⟩
    exact ⟨isLevel_of_isThin (by simp [Node.dom, hc, hd]) h (by simp [Node.dom]),
      isLevel_of_isThin (by simp [Node.cod, hc, hd]) h (by simp +contextual [Node.cod]),
      hc, hd, hcd⟩

/-- A crossing beside seams is a part of a foam when the labels are at most `n` where the cuts in
`l` are closed and all these seams belong to `l`. -/
theorem isLayer_of_isThin {u v l : List ℕ} {c d : ℕ} (hcd : c ≠ d) (h : u ++ [c, d] ++ v ⊆ l)
    (hN : ∀ x ∈ l, 0 < x ∧ x < N) (hT : IsThin N n T) (hTS : ∀ x ∈ T, x ∈ S ∧ x ∉ l) :
    IsLayer N n S (u, .cross c d, v) := by
  have h' : u ++ [d, c] ++ v ⊆ l := fun x hx => h (by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto)
  exact ⟨isLevel_of_isThin (fun x hx => hN x (h hx)) hT fun x hx =>
      ⟨(hTS x hx).1, fun hx' => (hTS x hx).2 (h hx')⟩,
    isLevel_of_isThin (fun x hx => hN x (h' hx)) hT fun x hx =>
      ⟨(hTS x hx).1, fun hx' => (hTS x hx).2 (h' hx')⟩,
    hN c (h (by simp)), hN d (h (by simp)), hcd⟩

/-- The foam of a layer goes between the webs below and above it. -/
theorem layerCell_mem {l : Layer} (h : IsLayer N n O l) :
    layerCell k N O l ∈ foamCells k n (region 0 N O) (web N O (l.1 ++ l.2.1.dom ++ l.2.2))
      (web N O (l.1 ++ l.2.1.cod ++ l.2.2)) := by
  obtain ⟨u, g, v⟩ := l
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [List.append_assoc, isLevel_append] at h₁ h₂ h₃ ⊢
  refine whisk_mem _ _ (nodeCell_mem h₁.2.1 h₂.2.1 h₃) (wordAct_web h₁.2.2) ?_ ?_
  · simp [web_append]
  · simp [web_append, openAt_append, openAt_dom]

/-- **The foam of a picture goes between the webs below and above it.** -/
theorem pictureCell_mem {x y : List ℕ} {D : List Layer} (h : IsPath x D y)
    (hD : ∀ l ∈ D, IsLayer N n O l) :
    pictureCell k N O D ∈ foamCells k n (region 0 N O) (web N O x) (web N O y) := by
  induction D generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact one_mem_cells _ _
  | cons l D ih =>
    obtain ⟨rfl, h⟩ := h
    rw [pictureCell, List.map_cons, List.prod_cons]
    exact mul_mem_cells (layerCell_mem (hD l (by simp))) (ih h fun l' hl' => hD l' (by simp [hl']))

/-- Pictures above each other. -/
theorem pictureCell_append (D E : List Layer) :
    pictureCell k N O (D ++ E) = pictureCell k N O D * pictureCell k N O E := by
  simp [pictureCell]

end FoamCat.SpaceFoam
