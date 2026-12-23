/-
The regions at the walls of decorated spheres.
-/
import Canon.DefectTQFT.RTDefect.Labels
import Canon.Lemmas.DefectTQFT.Gray.Realise.CyclicOrder
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData

/-!
# The sides of walls on decorated spheres

Seen from outside, a wall on a sphere has its first region on the left and the second one on the
right.  Around a vertex the region does not change between two walls.

## Main results

* `FurtherNotions.RTDefect.region_of_triangle`: the region on a side of a wall.
* `FurtherNotions.RTDefect.region_between_walls`: the region between two walls at a vertex.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- Spheres around points have the neighbourhoods that the labels prescribe. -/
theorem isModelledAt_of_isDefectSphere {T : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
    (h : Class.mk T = Class.mk S) (hT : IsDefectSphere (higherData P E).adjacency (i := 0) T) :
    ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v :=
  (PointDefects.hasInvariantModels (higherData P E) 1).of_equivalent
    (equivalence_equivalent.symm (class_mk_eq_mk_iff.1 h)) hT.1

/-- A triangle at an edge of a decorated sphere is in the region of the edge, or in one of the two
regions of its wall. -/
theorem label_triangle (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {u v t : ℕ} (huv : u ≠ v) (ht : t ∉ ({u, v} : Finset ℕ)) (hf : {u, v, t} ∈ S.faces) :
    (∃ r, S.label {u, v} = some ⟨3, r⟩ ∧ S.label {u, v, t} = some ⟨3, r⟩) ∨
      ∃ w : WallLabel P, S.label {u, v} = some ⟨2, w⟩ ∧ S.label {u, v, t} = some ⟨3,
        if S.orient {u, v} * S.orient {u, v, t} = shuffleSign {u, v} {t} then w.source
        else w.target⟩ := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have hf2 : {u, v} ∈ S.faces := S.isSome_of_subset hf (by
    intro a
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto) (by simp)
  have hu : u ∈ S.vertices := mem_vertices_of_mem hf2 (by simp)
  have hv : v ∈ (S.link u).vertices := mem_faces_link.2 ⟨by simpa using huv, by simp, hf2⟩
  have hvt : {v, t} ∈ (S.link u).faces := mem_faces_link.2
    ⟨by simpa using ⟨huv, Ne.symm ht.1⟩, by simp, hf⟩
  have ht' : t ∈ ((S.link u).link v).vertices :=
    mem_faces_link.2 ⟨by simpa using Ne.symm ht.2, by simp, hvt⟩
  have hl : ((S.link u).link v).label {t} = S.label {u, v, t} :=
    (label_link_of_mem ht').trans (label_link_of_mem hvt)
  have hl' : (S.link u).label {v} = S.label {u, v} := label_link_of_mem hv
  rcases link_cases (S := S.link u) (src := WallLabel.source) (tgt := WallLabel.target)
    (fun m hm => PointDefects.isModelledAt_link (D := higherData P E) (hS u hu) hm)
    (fun _ => rfl) hv with ⟨r, hr, hp⟩ | ⟨w, hw, hp⟩
  · exact .inl ⟨r, hl'.symm.trans hr, hl.symm.trans (hp.label_eq ht')⟩
  · refine .inr ⟨w, hl'.symm.trans hw, hl.symm.trans ((hp.label_eq ht').trans ?_)⟩
    have h₁ : (S.link u).orient {v} = S.orient {u, v} * shuffleSign {v} {u} :=
      orient_link ⟨_, hw, rfl⟩
    have h₂ : ((S.link u).link v).orient {t} = (S.link u).orient {v, t} * shuffleSign {t} {v} :=
      orient_link ⟨_, hp.label_eq ht', rfl⟩
    have h₃ : (S.link u).orient {v, t} = S.orient {u, v, t} * shuffleSign {v, t} {u} :=
      orient_link ⟨_, (label_link_of_mem hvt).trans (hl.symm.trans (hp.label_eq ht')), by
        rw [Finset.card_pair (Ne.symm ht.2)]; rfl⟩
    refine congrArg (fun r => some (⟨3, r⟩ : Σ i, rtLabels P E PEmpty.{v + 2} i))
      (if_congr ?_ rfl rfl)
    rw [h₁, h₂, h₃, shuffleSign_insert_left (by simpa using Ne.symm ht.2),
      shuffleSign_insert_left (by simpa using huv), shuffleSign_singleton_swap ht.1,
      shuffleSign_singleton_swap ht.2]
    generalize S.orient {u, v} = a
    generalize S.orient {u, v, t} = b
    generalize shuffleSign {v} {u} = c
    generalize shuffleSign {u} {t} = d
    generalize shuffleSign {v} {t} = e
    revert a b c d e
    decide

/-- Seen from outside, a wall has its first region on the left and the second one on the right. -/
theorem region_of_triangle (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {u v t : ℕ} {w : WallLabel P} {r : ι} (huv : u ≠ v) (ht : t ∉ ({u, v} : Finset ℕ))
    (hw : S.label {u, v} = some ⟨2, w⟩) (hr : S.label {u, v, t} = some ⟨3, r⟩) :
    r = if S.orient {u, v} * S.orient {u, v, t} = shuffleSign {u, v} {t} then w.source
      else w.target := by
  rcases label_triangle hS huv ht (mem_faces.2 (by rw [hr]; rfl)) with ⟨_, h, -⟩ | ⟨w', h, h'⟩
  · exact absurd (congrArg (fun z : Σ i, rtLabels P E PEmpty.{v + 2} i => (z.1 : ℕ))
      (Option.some.inj (h.symm.trans hw))) (by norm_num)
  · obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (h.symm.trans hw))).2
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hr.symm.trans h'))).2

/-- Around a vertex the triangles from one neighbour to a later one are in one region if no wall
leaves the vertex between them. -/
theorem label_between_walls
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {v b : ℕ} :
    ∀ (l : List ℕ) {a : ℕ}, (v :: a :: (l ++ [b])).Nodup →
      List.IsChain (fun u w => {v, u, w} ∈ S.faces) (a :: (l ++ [b])) →
      (∀ u ∈ l, ∀ w : WallLabel P, S.label {v, u} ≠ some ⟨2, w⟩) →
      ∃ r : ι, S.label {v, a, (l ++ [b]).head (by simp)} = some ⟨3, r⟩ ∧
        S.label {v, (a :: l).getLast (by simp), b} = some ⟨3, r⟩
  | [], a, hn, hc, _ => by
    have hf : {v, a, b} ∈ S.faces := by simpa using hc
    simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases label_triangle hS (u := v) (v := a) (t := b) hn.1.1
      (by simpa using ⟨Ne.symm hn.1.2.1, Ne.symm hn.2.1.1⟩) hf with ⟨r, -, h⟩ | ⟨w, -, h⟩ <;>
      exact ⟨_, h, h⟩
  | m :: l, a, hn, hc, hl => by
    have hc' := List.isChain_cons_cons.1 hc
    have hn' : (v :: m :: (l ++ [b])).Nodup := hn.sublist (by simp)
    obtain ⟨r, h₁, h₂⟩ := label_between_walls hS l hn' hc'.2 fun u hu =>
      hl u (List.mem_cons_of_mem _ hu)
    refine ⟨r, ?_, h₂⟩
    have hm : ∀ w : WallLabel P, S.label {v, m} ≠ some ⟨2, w⟩ := hl m List.mem_cons_self
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, not_or] at hn
    have key {t : ℕ} (hv : t ≠ v) (ht : t ≠ m) (hf : {v, m, t} ∈ S.faces) :
        S.label {v, m, t} = S.label {v, m} := by
      rcases label_triangle hS hn.1.2.1 (by simpa using ⟨hv, ht⟩) hf with ⟨r, h, h'⟩ | ⟨w, h, -⟩
      · exact h'.trans h.symm
      · exact absurd h (hm w)
    have hz := List.head_mem (l := l ++ [b]) (by simp)
    have h₃ := key (t := (l ++ [b]).head (by simp)) (fun h => hn.1.2.2 (h ▸ hz))
      (fun h => hn.2.2.1 (h ▸ hz)) (mem_faces.2 (by rw [h₁]; rfl))
    have h₄ := key (t := a) (Ne.symm hn.1.1) hn.2.1.1 (Finset.pair_comm a m ▸ hc'.1)
    exact (congrArg S.label (congrArg (insert v) (Finset.pair_comm a m))).trans
      (h₄.trans (h₃.symm.trans h₁))

/-- Two walls that follow each other around a vertex, in the direction `δ`, have the region between
them in common. -/
theorem region_between_walls
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {v a b : ℕ} {l : List ℕ}
    {δ : ℤˣ} (hn : (v :: a :: (l ++ [b])).Nodup)
    (hc : List.IsChain (fun u w => {v, u, w} ∈ S.faces ∧
      S.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = δ) (a :: (l ++ [b])))
    (hl : ∀ u ∈ l, ∀ w : WallLabel P, S.label {v, u} ≠ some ⟨2, w⟩) {w w' : WallLabel P}
    (ha : S.label {v, a} = some ⟨2, w⟩) (hb : S.label {v, b} = some ⟨2, w'⟩) :
    (if S.orient {v, a} * shuffleSign {a} {v} = δ then w.target else w.source) =
      if S.orient {v, b} * shuffleSign {b} {v} = δ then w'.source else w'.target := by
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
  have e₁ := region_of_triangle hS hva (by simpa using ⟨hvz.symm, haz.symm⟩) ha h₁
  have e₂ := region_of_triangle hS hvb (by simpa using ⟨hvy.symm, hyb⟩) hb
    (Finset.pair_comm y b ▸ h₂)
  refine Eq.trans (e₁.trans ?_).symm (e₂.trans (if_congr ?_ rfl rfl))
  · rw [← ite_not]
    refine if_congr ?_ rfl rfl
    rw [← h₃.2, shuffleSign_singleton_swap hva.symm]
    generalize S.orient {v, a} = o
    generalize S.orient {v, a, z} = o'
    generalize shuffleSign {v} {a} = c
    generalize shuffleSign {v, a} {z} = d
    revert o o' c d
    decide
  · rw [← h₄.2, Finset.pair_comm y b, shuffleSign_insert_left (by simpa using hvb),
      shuffleSign_insert_left (by simpa using hvy), shuffleSign_singleton_swap hvb.symm,
      shuffleSign_singleton_swap hyb]
    generalize S.orient {v, b} = o
    generalize S.orient {v, b, y} = o'
    generalize shuffleSign {v} {b} = c
    generalize shuffleSign {v} {y} = d
    generalize shuffleSign {b} {y} = e
    revert o o' c d e
    decide

end FurtherNotions.RTDefect

end
