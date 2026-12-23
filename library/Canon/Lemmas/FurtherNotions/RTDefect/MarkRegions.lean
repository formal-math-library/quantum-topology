/-
The regions beside the punctures of decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.FurtherTheory.RTDefect.Equator
import Canon.Lemmas.FurtherTheory.RTDefect.SphereClasses
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace
import Canon.Lemmas.FurtherNotions.RTDefect.WallSides

/-!
# The regions beside a puncture

Around a puncture of a decorated surface there are the regions that its strand has between its
walls: those of a line in their order, of which the first contains the tangent vector, and the two
regions of a wall, of which the tangent vector is in the second one if it is the normal.

## Main results

* `FurtherNotions.RTDefect.region_of_isPuncture`: the regions around a puncture.
* `FurtherNotions.RTDefect.regions_of_mark`: the regions beside a mark of a drawing.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

/-- Between two entries that follow each other in a sublist there is none of the sublist. -/
theorem exists_between_of_sublist {a b : ℕ} {l₁ l₂ s : List ℕ} (h : (l₁ ++ a :: b :: l₂).Sublist s)
    (hs : s.Nodup) : ∃ p m q : List ℕ, s = p ++ (a :: (m ++ [b])) ++ q ∧
      ∀ u ∈ m, u ∉ l₁ ++ a :: b :: l₂ := by
  obtain ⟨s₁, s', rfl, h₁, h⟩ := List.append_sublist_iff.1 h
  obtain ⟨s₂, s', rfl, ha, h⟩ := List.cons_sublist_iff.1 h
  obtain ⟨s₃, s₄, rfl, hb, h⟩ := List.cons_sublist_iff.1 h
  obtain ⟨p, m, rfl⟩ := List.append_of_mem ha
  obtain ⟨m', q, rfl⟩ := List.append_of_mem hb
  refine ⟨s₁ ++ p, m ++ m', q ++ s₄, by simp, fun u hu hu' => ?_⟩
  have hl := h.subset
  have hl₁ := h₁.subset
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hs hu hu'
  grind

/-- A cyclic chain is a chain. -/
theorem isChain_of_cycle {r : ℕ → ℕ → Prop} : ∀ {l : List ℕ}, Cycle.Chain r l → l.IsChain r
  | [], _ => .nil
  | a :: l, h => ((Cycle.chain_coe_cons r a l).1 h).left_of_append (l₁ := a :: l)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Sphere

variable {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- Two neighbours of a vertex, in the direction `δ`, have the region between them in common: that
of the edge to a neighbour, or the one on the side of the wall that contains this edge. -/
theorem exists_region_between
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {v a b : ℕ} {l : List ℕ}
    {δ : ℤˣ} (hn : (v :: a :: (l ++ [b])).Nodup)
    (hc : List.IsChain (fun u w => {v, u, w} ∈ S.faces ∧
      S.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = δ) (a :: (l ++ [b])))
    (hl : ∀ u ∈ l, ∀ w : WallLabel P, S.label {v, u} ≠ some ⟨2, w⟩) :
    ∃ r : ι, (S.label {v, a} = some ⟨3, r⟩ ∨ ∃ w : WallLabel P, S.label {v, a} = some ⟨2, w⟩ ∧
        r = if S.orient {v, a} * shuffleSign {a} {v} = δ then w.target else w.source) ∧
      (S.label {v, b} = some ⟨3, r⟩ ∨ ∃ w : WallLabel P, S.label {v, b} = some ⟨2, w⟩ ∧
        r = if S.orient {v, b} * shuffleSign {b} {v} = δ then w.source else w.target) := by
  obtain ⟨r, h₁, h₂⟩ := label_between_walls hS l hn (hc.imp fun _ _ h => h.1) hl
  have hab : (a :: l) ++ [b] = a :: (l ++ [b]) := rfl
  have h₃ := (List.isChain_cons.1 hc).1 _ (List.head_mem_head? (l := l ++ [b]) (by simp))
  have h₄ := (List.isChain_append.1 (hab ▸ hc)).2.2 _
    (List.getLast_mem_getLast? (l := a :: l) (by simp)) _ rfl
  have hz := List.head_mem (l := l ++ [b]) (by simp)
  have hy := List.getLast_mem (l := a :: l) (by simp)
  revert h₁ h₂ h₃ h₄ hz hy
  generalize (l ++ [b]).head _ = z
  generalize (a :: l).getLast _ = y
  intro h₁ h₂ h₃ h₄ hz hy
  rw [List.nodup_cons, ← hab, List.nodup_append] at hn
  have hva : v ≠ a := fun h => hn.1 (h ▸ by simp)
  have hvb : v ≠ b := fun h => hn.1 (h ▸ by simp)
  have hvz : v ≠ z := fun h => hn.1 (h ▸ List.mem_cons_of_mem a hz)
  have hvy : v ≠ y := fun h => hn.1 (h ▸ List.mem_append_left _ hy)
  have hyb : y ≠ b := hn.2.2.2 y hy b (by simp)
  have haz : a ≠ z := by
    rcases List.mem_append.1 hz with h | h
    · exact fun e => (List.nodup_cons.1 hn.2.1).1 (e ▸ h)
    · exact hn.2.2.2 a (by simp) z h
  have h₂' : S.label {v, b, y} = some ⟨3, r⟩ := Finset.pair_comm y b ▸ h₂
  have hr {r' : ι} {s : Finset ℕ} (h : S.label s = some ⟨3, r'⟩) (h' : S.label s = some ⟨3, r⟩) :
      r' = r := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (h.symm.trans h'))).2
  refine ⟨r, ?_, ?_⟩
  · rcases label_triangle hS hva (by simpa using ⟨hvz.symm, haz.symm⟩) h₃.1 with
      ⟨r', h, h'⟩ | ⟨w, h, h'⟩
    · exact .inl (hr h' h₁ ▸ h)
    · refine .inr ⟨w, h, (hr h' h₁).symm.trans ?_⟩
      rw [← ite_not]
      refine if_congr ?_ rfl rfl
      rw [← h₃.2, shuffleSign_singleton_swap hva.symm]
      generalize S.orient {v, a} = o
      generalize S.orient {v, a, z} = o'
      generalize shuffleSign {v} {a} = c
      generalize shuffleSign {v, a} {z} = d
      revert o o' c d
      decide
  · rcases label_triangle hS hvb (by simpa using ⟨hvy.symm, hyb⟩)
      (mem_faces.2 (by rw [h₂']; rfl)) with ⟨r', h, h'⟩ | ⟨w, h, h'⟩
    · exact .inl (hr h' h₂' ▸ h)
    · refine .inr ⟨w, h, (hr h' h₂').symm.trans (if_congr ?_ rfl rfl)⟩
      rw [← h₄.2, Finset.pair_comm y b, shuffleSign_insert_left (by simpa using hvb),
        shuffleSign_insert_left (by simpa using hvy), shuffleSign_singleton_swap hvb.symm,
        shuffleSign_singleton_swap hyb]
      generalize S.orient {v, b} = o
      generalize S.orient {v, b, y} = o'
      generalize shuffleSign {v} {b} = c
      generalize shuffleSign {v} {y} = d
      generalize shuffleSign {b} {y} = e
      revert o o' c d e
      decide

/-- From a vertex in a wall there is an edge in the wall. -/
theorem exists_edge_of_wall
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {w : WallLabel P} {v : ℕ}
    (hv : S.label {v} = some ⟨2, w⟩) : ∃ u, v ≠ u ∧ S.label {v, u} = some ⟨2, w⟩ := by
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, -, -, -, -, e⟩⟩ :=
    hS v (mem_faces.2 (by rw [hv]; rfl))
  · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hv))) (by rw [hl]; norm_num)
  obtain ⟨rfl, hy⟩ : j = 2 ∧ HEq y w := by
    obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hv))
    exact ⟨Fin.castSucc_injective _ h, h'⟩
  obtain rfl := eq_of_heq hy
  obtain ⟨s, hs⟩ := (equivalence_equivalent.symm e).exists_label (z := ⟨2, y⟩)
    ⟨{0}, label_joinSphere_of (by simp)
      (by decide : evenPart {0} ⊂ Finset.range 2) (by decide : 2 ≤ 3) (.inl ⟨by decide, rfl⟩)⟩
  have hc : s.card + 2 ≤ 3 := (S.link v).card_le hs
  have hc' := Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hs]; rfl)))
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
  have hu : {u} ∈ (S.link v).faces := Option.isSome_iff_exists.2 ⟨_, hs⟩
  exact ⟨u, by simpa using (mem_faces_link.1 hu).1, (label_link_of_mem hu).symm.trans hs⟩

/-- The regions of a circle are those that it is given. -/
theorem exists_region_of_circleLabel {L : Fin 4 → Type v} {n : ℕ} (wall : Fin n → L 2 × ℤˣ)
    (region : ℕ → L 3) {s : Finset ℕ} {c : L 3} (h : circleLabel wall region s = some ⟨3, c⟩) :
    ∃ j, c = region j := by
  simp only [circleLabel, circleVertexLabel] at h
  split_ifs at h
  · exact ⟨_, (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2).symm⟩
  · exact absurd (congrArg (fun y : Σ i, L i => (y.1 : ℕ)) (Option.some.inj h)) (by norm_num)
  · exact ⟨_, (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2).symm⟩
  · exact ⟨_, (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2).symm⟩

/-- The regions at a point of a line are those of the line. -/
theorem exists_region_of_line_edge
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {x : LineLabel P E}
    {v u : ℕ} (hv : S.label {v} = some ⟨1, x⟩) (hne : v ≠ u) {r : ι}
    (hr : S.label {v, u} = some ⟨3, r⟩) : ∃ j, r = x.region j := by
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, hK, -, hε, -, e⟩⟩ :=
    hS v (mem_faces.2 (by rw [hv]; rfl))
  · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hv))) (by rw [hl]; norm_num)
  obtain ⟨rfl, hy⟩ : j = 1 ∧ HEq y x := by
    obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hv))
    exact ⟨Fin.castSucc_injective _ h, h'⟩
  obtain rfl := eq_of_heq hy
  obtain rfl := hε one_pos
  obtain ⟨s, hs⟩ := e.exists_label (z := ⟨3, r⟩) ⟨{u}, (if_neg (by simpa using hne)).trans hr⟩
  rcases (label_joinSphere_eq hs).2.2.2 with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd (congrArg (fun y : Σ i, rtLabels P E PEmpty.{v + 2} i => (y.1 : ℕ)) h)
      (by norm_num)
  · obtain ⟨t, ht⟩ := (class_mk_eq_mk_iff.1 hK : Equivalent K (circleSphere
      (L := rtLabels P E PEmpty.{v + 2}) (fun a => ((y.wall a).1, y.sign a))
        fun j => y.region (Fin.ofNat _ (j + 1))).reverse).exists_label ⟨_, h⟩
    obtain ⟨j, hj⟩ := exists_region_of_circleLabel _ _ ht
    exact ⟨_, hj⟩

/-- Between two neighbours that follow each other in the order around a vertex there is one
region. -/
theorem exists_region_of_isAround
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {p a c : ℕ} {ε : ℤˣ}
    {l₁ l₂ : List ℕ} (h : IsAround S p ε (l₁ ++ a :: c :: l₂)) :
    ∃ r : ι, (S.label {p, a} = some ⟨3, r⟩ ∨ ∃ w : WallLabel P, S.label {p, a} = some ⟨2, w⟩ ∧
        r = if S.orient {p, a} * shuffleSign {a} {p} = ε then w.target else w.source) ∧
      (S.label {p, c} = some ⟨3, r⟩ ∨ ∃ w : WallLabel P, S.label {p, c} = some ⟨2, w⟩ ∧
        r = if S.orient {p, c} * shuffleSign {c} {p} = ε then w.source else w.target) := by
  obtain ⟨hw, star, hs, hn, hf, hc⟩ := h
  obtain ⟨l, m, q, rfl, hm⟩ := exists_between_of_sublist hs hn
  have hv : p ∉ a :: (m ++ [c]) := fun h =>
    ((hf _).1 (List.mem_append_left _ (List.mem_append_right _ h))).1 rfl
  exact exists_region_between hS (List.nodup_cons.2 ⟨hv, hn.sublist (by simp)⟩)
    (isChain_of_cycle hc).left_of_append.right_of_append
    fun u hu w h => hm u hu (hw u ⟨fun h => hv (h ▸ by simp [hu]), w, h⟩)

/-- In an order around a vertex the neighbours that no edge in a wall joins to it may be left
out. -/
theorem isAround_sublist {L : Fin 4 → Type v} {S : StratifiedComplex L 1} {p : ℕ} {ε : ℤˣ}
    {l l' : List ℕ} (h : IsAround S p ε l) (hl : l'.Sublist l)
    (hw : ∀ u ∈ l, IsWallEdge S p u → u ∈ l') : IsAround S p ε l' :=
  ⟨fun u hu => hw u (h.1 u hu) hu, h.2.imp fun _ h => ⟨hl.trans h.1, h.2⟩⟩

end Sphere

section Puncture

variable {R : Finset ι} {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- The region after the first `j` walls at a strand, from the tangent vector on. -/
def strandRegion : StrandLabel P E R → ℕ → ι
  | .inl x, j => x.1.region (Fin.ofNat _ j)
  | .inr w, j => if w.2 = 1 ↔ j = 1 then w.1.1.source else w.1.1.target

/-- The walls at a strand separate these regions. -/
theorem region_of_walls {X : StrandLabel P E R} {j : ℕ} {w : WallLabel P × ℤˣ}
    (h : X.walls[j]? = some w) :
    strandRegion X j = (if w.2 = 1 then w.1.source else w.1.target) ∧
      strandRegion X (j + 1) = if w.2 = 1 then w.1.target else w.1.source := by
  match X with
  | .inl x =>
    rw [StrandLabel.walls, List.getElem?_ofFn] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    have hs := x.1.source_wall ⟨j, hj⟩
    have ht := x.1.target_wall ⟨j, hj⟩
    have h₁ : (Fin.ofNat _ j : Fin (x.1.size + 1)) = Fin.castSucc ⟨j, hj⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h₂ : (Fin.ofNat _ (j + 1) : Fin (x.1.size + 1)) = Fin.succ ⟨j, hj⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    simp only [strandRegion, h₁, h₂]
    rcases Int.units_eq_one_or (x.1.sign ⟨j, hj⟩) with h' | h' <;> rw [h'] at hs ht ⊢
    · exact ⟨hs.symm, ht.symm⟩
    · exact ⟨ht.symm, hs.symm⟩
  | .inr (w, t) =>
    rcases j with _ | _ | j
    · obtain rfl := Option.some.inj h
      rcases Int.units_eq_one_or t with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj h
      rcases Int.units_eq_one_or t with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · exact absurd h (by simp [StrandLabel.walls])

/-- A region between the walls at a puncture is the one that the strand has there. -/
theorem region_of_isPuncture (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {τ : Set (ℕ × ℤˣ)} {p v u : ℕ} {X : StrandLabel P E R} {ε : ℤˣ} {A B : List ℕ}
    (h : IsPuncture S τ p X v ε (A ++ B)) (hu : IsAround S p ε (A ++ u :: B)) {r : ι}
    (hr : S.label {p, u} = some ⟨3, r⟩) : r = strandRegion X A.length := by
  have hne {s : Finset ℕ} {ρ : ι} {w : WallLabel P} (h : S.label s = some ⟨3, ρ⟩)
      (h' : S.label s = some ⟨2, w⟩) : False :=
    absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (h.symm.trans h'))) (by norm_num)
  have inj {s : Finset ℕ} {c c' : ι} (h : S.label s = some ⟨3, c⟩)
      (h' : S.label s = some ⟨3, c'⟩) : c = c' :=
    eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (h.symm.trans h'))).2
  -- the wall at the place `j`
  have key {j : ℕ} {a : ℕ} (ha : (A ++ B)[j]? = some a) : ∃ w : WallLabel P,
      S.label {p, a} = some ⟨2, w⟩ ∧
      strandRegion X j = (if S.orient {p, a} * shuffleSign {a} {p} = ε then w.source
        else w.target) ∧
      strandRegion X (j + 1) = if S.orient {p, a} * shuffleSign {a} {p} = ε then w.target
        else w.source := by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    have hj' : j < X.walls.length := h.label_ends.length_eq ▸ hj
    obtain ⟨hl, hs⟩ := h.label_ends.get hj hj'
    have aux : ∀ a b s ε : ℤˣ, (a = b ↔ s = ε) → (a * b = ε ↔ s = 1) := by decide
    obtain ⟨h₀, h₁⟩ := region_of_walls (List.getElem?_eq_getElem hj')
    exact ⟨_, hl, h₀.trans (if_congr (aux _ _ _ _ hs).symm rfl rfl),
      h₁.trans (if_congr (aux _ _ _ _ hs).symm rfl rfl)⟩
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, a, rfl⟩
  · rcases B with _ | ⟨b, B⟩
    · match X, h with
      | .inl x, h =>
        have hn : x.1.size = 0 := by simpa [StrandLabel.walls] using h.label_ends.length_eq.symm
        obtain ⟨j, rfl⟩ := exists_region_of_line_edge hS h.label_point.1 (fun h' => by
          rw [← h', Finset.pair_eq_singleton] at hr
          exact absurd (congrArg (fun y : Σ i, HigherLabel P E i => (y.1 : ℕ))
            (Option.some.inj (h.label_point.1.symm.trans hr))) (by norm_num)) hr
        exact congrArg x.1.region (Fin.ext (by have := j.isLt; simp; omega))
      | .inr w, h => exact absurd h.label_ends.length_eq (by simp [StrandLabel.walls])
    · obtain ⟨ρ, h₁, h₂⟩ := exists_region_of_isAround hS (l₁ := []) hu
      obtain ⟨w, hw, h₀, -⟩ := key (j := 0) (a := b) rfl
      obtain ⟨w', hw', rfl⟩ := h₂.resolve_left fun h => hne h hw
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hw.symm.trans hw'))).2
      exact (inj hr (h₁.resolve_right fun ⟨w, h, _⟩ => hne hr h)).trans h₀.symm
  · obtain ⟨ρ, h₁, h₂⟩ := exists_region_of_isAround hS (l₁ := A) (a := a) (c := u) (l₂ := B)
      (List.append_assoc A [a] (u :: B) ▸ hu)
    obtain ⟨w, hw, -, h₃⟩ := key (j := A.length) (a := a) (by simp)
    obtain ⟨w', hw', rfl⟩ := h₁.resolve_left fun h => hne h hw
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hw.symm.trans hw'))).2
    rw [List.length_append]
    exact (inj hr (h₂.resolve_right fun ⟨w, h, _⟩ => hne hr h)).trans h₃.symm

end Puncture

section Drawing

variable (d : EquatorialSphere P E) (b : Bool) (i : Fin (d.marks b).length)

/-- Neighbours in a row are joined by an edge in a region. -/
theorem exists_region_of_infix {u w : ℕ} (h : [u, w] <:+: d.left :: d.marks b ++ [d.right]) :
    ∃ c, d.sphere.label {u, w} = some ⟨3, c⟩ := by
  have hc := (Cycle.chain_coe_cons _ _ _).1 d.chain_circle
  cases b
  · have h' : [w, u] <:+: d.left :: (d.marks true ++ d.right :: (d.marks false).reverse ++
        [d.left]) := by
      refine (List.reverse_infix.2 h : _).trans (List.IsSuffix.isInfix
        ⟨d.left :: d.marks true, by simp⟩)
    obtain ⟨c, hc⟩ := List.isChain_pair.1 (hc.infix h')
    exact ⟨c, Finset.pair_comm u w ▸ hc⟩
  · exact List.isChain_pair.1 (hc.infix (h.trans (List.IsPrefix.isInfix
      ⟨(d.marks false).reverse ++ [d.left], by simp⟩)))

/-- On the right of a mark in a row there is the region of its tangent vector, and on the left the
one that follows the walls behind the row. -/
theorem regions_of_mark :
    ∃ l, [l, (d.marks b)[i], d.tangent b i] <:+: d.left :: d.marks b ++ [d.right] ∧
      d.sphere.label {(d.marks b)[i], d.tangent b i} =
        some ⟨3, (strandRegion (d.strand b i) 0 : ι)⟩ ∧
      d.sphere.label {(d.marks b)[i], l} =
        some ⟨3, (strandRegion (d.strand b i) (d.next b i true).length : ι)⟩ := by
  obtain ⟨l, hlr, ha⟩ := d.isAround b i
  have hp := d.isPuncture b i
  rw [← d.next_append] at hp
  obtain ⟨c, hr⟩ := hp.exists_region
  obtain ⟨c', hl⟩ := exists_region_of_infix d b
    ((List.IsPrefix.isInfix ⟨[d.tangent b i], rfl⟩).trans hlr)
  rw [Finset.pair_comm] at hl
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  have hS := isModelledAt_of_isDefectSphere hT hT'
  obtain rfl := region_of_isPuncture hS hp (isAround_sublist ha (List.sublist_cons_self _ _)
    fun u hu ⟨_, w, hw⟩ => (List.mem_cons.1 hu).resolve_left fun e => absurd
      (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
        (Option.some.inj (hr.symm.trans (e ▸ hw)))) (by norm_num)) hl
  obtain rfl := region_of_isPuncture (A := []) hS hp hp.isAround hr
  exact ⟨l, hlr, hr, hl⟩

end Drawing

/-- Without punctures the whole sphere is in one region. -/
theorem exists_regions_eq (d : SphereDrawing P E) (hd : ∀ b, d.marks b = []) :
    ∃ r, d.regions = {r} := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  have hS := isModelledAt_of_isDefectSphere hT hT'
  have hF := frontier_of_isModelledAt (higherData P E).exists_isDefectSphere d.sphere hS
  have hedge {u w : ℕ} (h : IsWallEdge d.sphere u w) : False := by
    obtain ⟨p, b, hp, -⟩ := d.exists_mark u w h
    simp [hd] at hp
  have hlabel {s : Finset ℕ} {x : Σ i, HigherLabel P E i} (hx : d.sphere.label s = some x) :
      ∃ r, x = ⟨3, r⟩ := by
    obtain ⟨i, x⟩ := x
    have hc := d.sphere.card_le hx
    have hs := Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hx]; rfl)))
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (by change s.card + 1 ≤ 2 at hc; omega : s.card = 1)
      exact absurd (d.mem_marks v x hx) (by simp [hd])
    | 2, w =>
      rcases (by change s.card + 1 ≤ 3 at hc; omega : s.card = 1 ∨ s.card = 2) with h | h
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
        obtain ⟨u, hu⟩ := exists_edge_of_wall hS hx
        exact (hedge ⟨hu.1, w, hu.2⟩).elim
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h
        exact (hedge ⟨huv, w, hx⟩).elim
    | 3, r => exact ⟨r, rfl⟩
  have hc : IsLocallyConstant d.sphere.labelAt := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
    refine ⟨⋂ v ∈ d.sphere.support x.1, {y | y.1 v ≠ 0}, isOpen_biInter_finset fun v _ =>
      isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const,
      Set.mem_iInter₂.2 fun v hv => (Finset.mem_filter.1 hv).2, fun y hy => ?_⟩
    have hxy : d.sphere.support x.1 ⊆ d.sphere.support y.1 := fun v hv =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1, Set.mem_iInter₂.1 hy v hv⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_faces.1 y.2.2.2.1)
    obtain ⟨r, rfl⟩ := hlabel ha
    obtain ⟨r', rfl⟩ := hlabel hc
    exact hc.trans (((congrArg some) ((hF hc hxy ha).resolve_right (lt_irrefl _))).symm.trans
      ha.symm)
  obtain ⟨f⟩ := DefectData.nonempty_homeomorph_sphere hT'
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 hT
  have g := (e.toHomeomorph.symm.trans f).symm
  have : PreconnectedSpace d.sphere.Space := by
    have h : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
    exact g.surjective.denseRange.preconnectedSpace g.continuous
  obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))).2
    (zero_le_one : (0 : ℝ) ≤ 1)
  let y := g ⟨z, hz⟩
  obtain ⟨_, ha⟩ := Option.isSome_iff_exists.1 (mem_faces.1 y.2.2.2.1)
  obtain ⟨r, rfl⟩ := hlabel ha
  refine ⟨r, Finset.eq_singleton_iff_unique_mem.2 ⟨(d.mem_regions r).2 ⟨_, ha⟩, fun i hi => ?_⟩⟩
  obtain ⟨s, hs⟩ := (d.mem_regions i).1 hi
  obtain ⟨x, hx⟩ := exists_support_eq (P := d.sphere) (s := s) (mem_faces.2 (by rw [hs]; rfl))
  have h := hc.apply_eq_of_preconnectedSpace x y
  rw [labelAt, labelAt, hx, hs, ha] at h
  exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2

end FurtherNotions.RTDefect

end
