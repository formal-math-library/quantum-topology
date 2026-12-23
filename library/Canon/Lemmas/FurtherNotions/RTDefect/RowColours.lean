/-
Colours of the triangles along the rows of a drawn sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.LabelProjection
import Canon.Lemmas.FurtherNotions.RTDefect.PathColours
import Canon.Lemmas.FurtherNotions.RTDefect.Triangles
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso

/-!
# Colours along the rows of a drawn sphere

A drawn sphere has two rows of punctures on a circle of edges, which leaves two halves of the
sphere.  The triangles of one half at a puncture have an order from the left to the right.  If all
triangles of the sphere have colours in `ZMod 2`, and for every edge the sum of the two colours at
it is given, then these sums determine the changes of the colour along a row.

## Main results

* `FurtherNotions.RTDefect.exists_sector`: the triangles of one half at a puncture.
* `FurtherNotions.RTDefect.colour_row`: the colours along a row, in one half of the sphere.
* `FurtherNotions.RTDefect.colour_mark`: the colours at the ends of the walls there.
* `FurtherNotions.RTDefect.colour_first`: the colours of both rows at their left end.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- On either side of an edge there is one triangle. -/
theorem IsTri.unique {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
    (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v) {δ : ℤˣ} {a b c c' : ℕ}
    (h : IsTri S δ a b c) (h' : IsTri S δ a b c') : c = c' :=
  eq_of_triangles hS h.1 h'.1 h.2 h'.2

variable (d : EquatorialSphere P E)

/-- The decorated sphere of a drawing. -/
theorem isDefectSphere_sphere : IsDefectSphere (higherData P E).adjacency (i := 0) d.sphere := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  exact DefectData.isDefectSphere_of_equivalent (class_mk_eq_mk_iff.1 hT) hT'

variable {d} in
/-- An edge of a wall lies in a triangle. -/
theorem exists_triangle_of_isWallEdge {x y : ℕ} (h : IsWallEdge d.sphere x y) :
    ∃ s ∈ facesOf d.sphere 3, {x, y} ⊆ s := by
  obtain ⟨hxy, w, hw⟩ := h
  have he : {x, y} ∈ d.sphere.faces := mem_faces.2 (by rw [hw]; rfl)
  obtain ⟨C⟩ := nonempty_cyclicOrder (isDefectSphere_sphere d)
    (mem_vertices_of_mem he (mem_insert_self x _))
  obtain ⟨n, rfl⟩ := exists_vertex_eq C (u := y)
    (mem_faces_link.2 ⟨by simpa using hxy, by simp, he⟩)
  exact ⟨_, triangle_mem_facesOf C (n + 1), by intro; simp; tauto⟩

/-- No vertex of a row is repeated. -/
theorem nodup_row (b : Bool) : (d.left :: d.marks b ++ [d.right]).Nodup := by
  have h := d.nodup_circle
  cases b
  · have h' : (d.left :: d.right :: (d.marks false).reverse).Nodup := h.sublist (by simp)
    refine (List.Perm.nodup_iff ?_).2 h'
    simpa using ((List.reverse_perm (d.marks false)).symm.append_right [d.right]).trans
      (List.perm_append_comm (l₂ := [d.right]))
  · exact h.sublist (by simp)

/-- The marks are different vertices. -/
theorem eq_of_marks_eq {b c : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length}
    (h : (d.marks b)[i] = (d.marks c)[j]) : b = c ∧ i.1 = j.1 := by
  have hd := d.nodup_circle
  have key {i : Fin (d.marks true).length} {j : Fin (d.marks false).length}
      (h : (d.marks true)[i] = (d.marks false)[j]) : False := by
    refine (List.nodup_append.1 hd).2.2 (d.marks true)[i] (by simp) (d.marks false)[j] ?_ h
    simp
  rcases b <;> rcases c
  · exact ⟨rfl, (List.Nodup.getElem_inj_iff ((nodup_row d false).sublist (by simp))).1 h⟩
  · exact (key h.symm).elim
  · exact (key h).elim
  · exact ⟨rfl, (List.Nodup.getElem_inj_iff ((nodup_row d true).sublist (by simp))).1 h⟩

/-- The neighbours of a mark in its row. -/
theorem eq_of_infix {b : Bool} {i : Fin (d.marks b).length} {l r : ℕ}
    (h : [l, (d.marks b)[i], r] <:+: d.left :: d.marks b ++ [d.right]) :
    l = (d.left :: d.marks b)[i.1] ∧ r = (d.marks b ++ [d.right])[i.1 + 1]'(by simp) := by
  obtain ⟨n, hn, h⟩ := List.infix_iff_getElem?.1 h
  have h₀ : (d.left :: d.marks b ++ [d.right])[0 + n]? = some l := h 0 (by simp)
  have h₁ : (d.left :: d.marks b ++ [d.right])[1 + n]? = some (d.marks b)[i] := h 1 (by simp)
  have h₂ : (d.left :: d.marks b ++ [d.right])[2 + n]? = some r := h 2 (by simp)
  have hi : (d.left :: d.marks b ++ [d.right])[i.1 + 1]? = some (d.marks b)[i] := by
    simp
  obtain rfl : n = i := by
    have := (List.getElem?_inj (by simp) (nodup_row d b)).1 (hi.trans h₁.symm)
    omega
  constructor
  · rw [zero_add, List.getElem?_append_left (by simp),
      List.getElem?_eq_getElem (by simp)] at h₀
    exact (Option.some.inj h₀).symm
  · rw [show 2 + i.1 = i.1 + 1 + 1 by omega, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_eq_getElem (by simp)] at h₂
    exact (Option.some.inj h₂).symm

/-- A list with a part that goes on after another one. -/
theorem exists_append_of_sublist {α : Type*} {A B T : List α} {l : α}
    (h : (A ++ l :: B).Sublist T) : ∃ T₁ T₂, T = T₁ ++ l :: T₂ ∧ A.Sublist T₁ ∧ B.Sublist T₂ := by
  obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := List.append_sublist_iff.1 h
  obtain ⟨s₁, s₂, rfl, hl, h₃⟩ := List.cons_sublist_iff.1 h₂
  obtain ⟨q, q', rfl⟩ := List.append_of_mem hl
  exact ⟨r₁ ++ q, q' ++ s₂, by simp, h₁.trans (List.sublist_append_left _ _),
    h₃.trans (List.sublist_append_right _ _)⟩

/-- The next vertices in the walls at a mark in one half of the sphere, from left to right. -/
def nextRight (b : Bool) (i : Fin (d.marks b).length) (behind : Bool) : List ℕ :=
  if behind then (d.next b i behind).reverse else d.next b i behind

variable {d} in
/-- The next vertices in one half of the sphere in their order. -/
theorem mem_nextRight {b : Bool} {i : Fin (d.marks b).length} {behind : Bool} {u : ℕ} :
    u ∈ nextRight d b i behind ↔ u ∈ d.next b i behind := by
  cases behind <;> simp [nextRight]

/-- The triangles at a mark in one half of the sphere, from the left to the right. -/
theorem exists_sector (b : Bool) (i : Fin (d.marks b).length) (behind : Bool) :
    let l := (d.left :: d.marks b)[i.1]
    let r := (d.marks b ++ [d.right])[i.1 + 1]'(by simp)
    ∃ M, ((d.marks b)[i] :: l :: (M ++ [r])).Nodup ∧
      (l :: (M ++ [r])).IsChain
        (IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[i]) ∧
      (nextRight d b i behind).Sublist M := by
  obtain ⟨l, r, hlr, ⟨-, _, h₀, h₁, h₂, h₃⟩, -⟩ := d.exists_isPuncture b i
  obtain ⟨rfl, rfl⟩ := eq_of_infix d hlr
  intro l r
  obtain ⟨_, hT, hn, -, hc⟩ := exists_star h₀ h₁ h₂ h₃
  obtain ⟨T₁, T₂, rfl, ht₁, ht₂⟩ := exists_append_of_sublist hT
  rw [Cycle.chain_coe_cons] at hc
  cases behind
  · have hn' : ((d.marks b)[i] :: l :: (T₂ ++ [r])).Nodup := by
      have h : ((d.marks b)[i] :: l :: (T₂ ++ [r])).Perm ((d.marks b)[i] :: r :: l :: T₂) := by
        simpa using List.perm_append_comm (l₁ := l :: T₂) (l₂ := [r])
      exact h.nodup_iff.2 (hn.sublist (by simp [l, r]))
    refine ⟨T₂, hn', ?_, ht₂⟩
    have h := isChain_isTri hn' (hc.suffix ⟨r :: T₁, by simp [l, r]⟩)
    cases b <;> exact h
  · have hn' : ((d.marks b)[i] :: r :: (T₁ ++ [l])).Nodup := hn.sublist (by simp [l, r])
    have h := isChain_isTri hn' (hc.prefix ⟨T₂ ++ [r], by simp [l, r]⟩)
    have he : l :: (T₁.reverse ++ [r]) = (r :: (T₁ ++ [l])).reverse := by simp
    refine ⟨T₁.reverse, ?_, ?_, List.reverse_sublist.2 ht₁⟩
    · rw [he]
      exact ((List.reverse_perm _).cons _).nodup_iff.2 hn'
    · rw [he, List.isChain_reverse]
      refine h.imp fun u w h => ?_
      cases b <;> exact h.swap

/-- The first edge of a row lies in a triangle of each half of the sphere. -/
theorem exists_isTri_left {b : Bool} (h₀ : 0 < (d.marks b).length) (behind : Bool) : ∃ t₀,
    IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[0] d.left t₀ := by
  obtain ⟨M, -, hM, -⟩ := exists_sector d b ⟨0, h₀⟩ behind
  exact ⟨_, (List.isChain_cons.1 hM).1 _ (List.head_mem_head? (by simp))⟩

section Colours

variable {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}
  (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {c g : Finset ℕ → ZMod 2}
  (hg : ∀ e ∈ facesOf S 2, ∑ t ∈ (facesOf S 3).filter (e ⊆ ·), g t = c e)

include hS hg

/-- Going around a vertex, the colour changes at the edges between different colours. -/
theorem add_eq_sum_of_isTri {δ : ℤˣ} {z l w t q : ℕ} {M : List ℕ}
    (hn : (z :: l :: (M ++ [w])).Nodup) (hc : (l :: (M ++ [w])).IsChain (IsTri S δ z))
    (ht : IsTri S δ z l t) (hq : IsTri S δ z q w) :
    g {z, l, t} + g {z, q, w} = (M.map fun m => c {z, m}).sum := by
  obtain ⟨C⟩ := nonempty_cyclicOrder hS (mem_vertices_of_mem ht.2.1 (mem_insert_self _ _))
  obtain rfl : t = (M ++ [w]).head (by simp) :=
    ht.unique hS.1 ((List.isChain_cons.1 hc).1 _ (List.head_mem_head? _))
  obtain rfl : q = (l :: M).getLast (by simp) := by
    refine hq.rotate.unique hS.1 (IsTri.rotate ?_)
    exact (List.isChain_append.1 (show ((l :: M) ++ [w]).IsChain _ from hc)).2.2 _
      (List.getLast_mem_getLast? _) _ (by simp)
  exact add_eq_sum hg C M hn (hc.imp fun _ _ h => h.2.1)

end Colours

section Row

variable {d} {c g : Finset ℕ → ZMod 2}
  (hg : ∀ e ∈ facesOf d.sphere 2, ∑ t ∈ (facesOf d.sphere 3).filter (e ⊆ ·), g t = c e)
include hg

/-- The colours at the edges of a row, in one half of the sphere. -/
theorem colour_row {b behind : Bool} {κ : ℕ → ZMod 2} (hκ : κ 0 = 0)
    (h : ∀ (i : Fin (d.marks b).length) (M : List ℕ),
      let l := (d.left :: d.marks b)[i.1]
      let r := (d.marks b ++ [d.right])[i.1 + 1]'(by simp)
      ((d.marks b)[i] :: l :: (M ++ [r])).Nodup → (nextRight d b i behind).Sublist M →
        (M.map fun m => c {(d.marks b)[i], m}).sum = κ i + κ (i + 1))
    {t₀ : ℕ} (h₀ : 0 < (d.marks b).length)
    (ht₀ : IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[0] d.left t₀) :
    ∀ (i : ℕ) (hi : i < (d.marks b).length) (t : ℕ),
      IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[i]
        ((d.left :: d.marks b)[i]'(Nat.lt_succ_of_lt hi)) t →
        g {(d.marks b)[i], (d.left :: d.marks b)[i]'(Nat.lt_succ_of_lt hi), t} =
          g {(d.marks b)[0], d.left, t₀} + κ i
  | 0, hi, t, ht => by
    rw [hκ, add_zero, ht.unique (isDefectSphere_sphere d).1 ht₀]
    rfl
  | i + 1, hi, t, ht => by
    have hi' : i < (d.marks b).length := by omega
    obtain ⟨M, hn, hc, hs⟩ := exists_sector d b ⟨i, hi'⟩ behind
    have h' := h ⟨i, hi'⟩ M hn hs
    have hr : (d.marks b ++ [d.right])[i + 1]'(by simp; omega) = (d.marks b)[i + 1] :=
      List.getElem_append_left hi
    have h₁ := (List.isChain_cons.1 hc).1 _ (List.head_mem_head? (by simp))
    have h₂ := add_eq_sum_of_isTri (isDefectSphere_sphere d) hg hn hc h₁ (hr ▸ ht.rotate.rotate)
    have ih := colour_row hκ h h₀ ht₀ i hi' _ h₁
    have hs : ({(d.marks b)[i + 1], (d.marks b)[i], t} : Finset ℕ) =
        {(d.marks b)[i], t, (d.marks b)[i + 1]} := by
      rw [insert_comm, pair_comm]
    rw [List.getElem_cons_succ, hs, ← hr]
    have h₃ := h₂.trans h'
    simp only [Fin.getElem_fin] at h₃
    linear_combination h₃ - ih - g {(d.marks b)[0], d.left, t₀} * (by rfl : (2 : ZMod 2) = 0)

/-- The colour at the end of a wall, in one half of the sphere. -/
theorem colour_mark {b behind : Bool} {κ : ℕ → ZMod 2} (hκ : κ 0 = 0)
    (h : ∀ (i : Fin (d.marks b).length) (M : List ℕ),
      let l := (d.left :: d.marks b)[i.1]
      let r := (d.marks b ++ [d.right])[i.1 + 1]'(by simp)
      ((d.marks b)[i] :: l :: (M ++ [r])).Nodup → (nextRight d b i behind).Sublist M →
        (M.map fun m => c {(d.marks b)[i], m}).sum = κ i + κ (i + 1))
    {t₀ : ℕ} (h₀ : 0 < (d.marks b).length)
    (ht₀ : IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[0] d.left t₀)
    {i : Fin (d.marks b).length} {u : ℕ} (hu : u ∈ d.next b i behind)
    (hc : c {(d.marks b)[i], u} = 0) {s : Finset ℕ} (hs : s ∈ facesOf d.sphere 3)
    (hs' : {(d.marks b)[i], u} ⊆ s) :
    ∃ M₁ M₂, ((d.marks b)[i] :: (d.left :: d.marks b)[i.1] ::
        (M₁ ++ u :: M₂ ++ [(d.marks b ++ [d.right])[i.1 + 1]'(by simp)])).Nodup ∧
      (nextRight d b i behind).Sublist (M₁ ++ u :: M₂) ∧
      g s = g {(d.marks b)[0], d.left, t₀} + κ i + (M₁.map fun m => c {(d.marks b)[i], m}).sum := by
  obtain ⟨M, hn, hM, hsub⟩ := exists_sector d b i behind
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem (hsub.subset (mem_nextRight.2 hu))
  refine ⟨M₁, M₂, hn, hsub, ?_⟩
  have hn' : ((d.marks b)[i] :: (d.left :: d.marks b)[i.1] :: (M₁ ++ [u])).Nodup :=
    hn.sublist (by simp)
  have hM' := hM.prefix (l₁ := (d.left :: d.marks b)[i.1] :: (M₁ ++ [u]))
    ⟨M₂ ++ [(d.marks b ++ [d.right])[i.1 + 1]'(by simp)], by simp⟩
  have h₁ := (List.isChain_cons.1 hM').1 _ (List.head_mem_head? (by simp))
  have h₂ := (List.isChain_append.1 (show (((d.left :: d.marks b)[i.1] :: M₁) ++
    [u]).IsChain _ from hM')).2.2 _ (List.getLast_mem_getLast? (by simp)) u (by simp)
  have h₃ := add_eq_sum_of_isTri (isDefectSphere_sphere d) hg hn' hM' h₁ h₂
  have h₄ := colour_row hg hκ h h₀ ht₀ i i.2 _ h₁
  have hz : (d.marks b)[i] ≠ u := fun e => (List.nodup_cons.1 hn').1 (by simp [← e])
  generalize ((d.left :: d.marks b)[i.1] :: M₁).getLast (by simp) = q at h₂ h₃
  have hq : {(d.marks b)[i], q, u} ∈ facesOf d.sphere 3 :=
    mem_facesOf.2 ⟨h₂.2.1, by simpa using List.toFinset_card_of_nodup h₂.1⟩
  have h₅ : g s = g {(d.marks b)[i], q, u} := by
    rcases eq_or_ne s {(d.marks b)[i], q, u} with h | h
    · rw [h]
    · obtain ⟨C⟩ := nonempty_cyclicOrder (isDefectSphere_sphere d)
        (mem_vertices_of_mem h₂.2.1 (mem_insert_self _ _))
      exact CharTwo.add_eq_zero.1 ((add_eq_of_triangles hg C hz hs hq h hs'
        (by intro; simp; tauto)).trans hc)
  rw [← h₃, h₅]
  exact (by decide : ∀ x y z : ZMod 2, x = z → y = z + (x + y)) _ _ _ h₄

/-- At the left end the colours of the two rows are the same. -/
theorem colour_left {behind : Bool} {x y t t' : ℕ} (hxy : x ≠ y)
    (hc : ∀ m, m ≠ x → m ≠ y → c {d.left, m} = 0)
    (ht : IsTri d.sphere (if true = behind then -1 else 1) x d.left t)
    (ht' : IsTri d.sphere (if false = behind then -1 else 1) y d.left t') :
    g {x, d.left, t} = g {y, d.left, t'} := by
  have hS := isDefectSphere_sphere d
  have h₁ : IsTri d.sphere (if true = behind then -1 else 1) d.left t x := ht.rotate.rotate
  have h₂ : IsTri d.sphere (if true = behind then -1 else 1) d.left y t' := by
    have h := ht'.rotate.rotate.swap
    cases behind <;> exact h
  have hl : d.left ∈ d.sphere.vertices := mem_vertices_of_mem h₁.2.1 (mem_insert_self _ _)
  obtain ⟨C⟩ := nonempty_cyclicOrder hS hl
  have hlink {δ : ℤˣ} {a b : ℕ} (h : IsTri d.sphere δ d.left a b) :
      a ∈ (d.sphere.link d.left).vertices := by
    have hn : d.left ≠ a := fun e => by simpa [e] using h.1
    exact mem_faces_link.2 ⟨by simpa using hn, by simp, d.sphere.isSome_of_subset h.2.1
      (by intro; simp; tauto) (by simp)⟩
  obtain ⟨_, h₃, h₄, h₅, h₆⟩ := C.exists_star (hlink h₂) (hlink h₁.swap) hxy.symm
    (if true = behind then -1 else 1)
  obtain ⟨_, h₃, h₄, -, h₆⟩ := exists_star h₃ h₄ h₅ h₆
  obtain ⟨M, M', rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h₃)
  rw [Cycle.chain_coe_cons] at h₆
  have hn : (d.left :: y :: (M ++ [x])).Nodup := h₄.sublist (by simp)
  have h := add_eq_sum_of_isTri hS hg hn
    (isChain_isTri hn (h₆.prefix ⟨M' ++ [y], by simp⟩)) h₂ h₁
  rw [List.sum_eq_zero fun z hz => ?_, CharTwo.add_eq_zero] at h
  · rw [insert_comm y, h, insert_comm x, pair_comm]
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    have hn' := List.nodup_cons.1 (List.nodup_cons.1 hn).2
    exact hc m (fun e => (List.nodup_append.1 hn'.2).2.2 m hm x (by simp) e)
      fun e => hn'.1 (by simp [← e, hm])

/-- The first edges of all rows have the same colours. -/
theorem colour_first {behind b b' : Bool} {t t' : ℕ}
    (hc : ∀ (h : ∀ b, 0 < (d.marks b).length) (m : ℕ), (∀ b, m ≠ (d.marks b)[0]'(h b)) →
      c {d.left, m} = 0) (h : 0 < (d.marks b).length) (h' : 0 < (d.marks b').length)
    (ht : IsTri d.sphere (if b = behind then -1 else 1) (d.marks b)[0] d.left t)
    (ht' : IsTri d.sphere (if b' = behind then -1 else 1) (d.marks b')[0] d.left t') :
    g {(d.marks b)[0], d.left, t} = g {(d.marks b')[0], d.left, t'} := by
  have key (h₀ : 0 < (d.marks true).length) (h₁ : 0 < (d.marks false).length) :
      (d.marks true)[0] ≠ (d.marks false)[0] ∧ ∀ m, m ≠ (d.marks true)[0] →
        m ≠ (d.marks false)[0] → c {d.left, m} = 0 :=
    ⟨fun e => Bool.noConfusion (eq_of_marks_eq d (i := ⟨0, h₀⟩) (j := ⟨0, h₁⟩) e).1,
      fun m hm hm' => hc (by rintro (_ | _) <;> assumption) m (by rintro (_ | _) <;> assumption)⟩
  rcases b <;> rcases b'
  · rw [ht.unique (isDefectSphere_sphere d).1 ht']
  · exact (colour_left hg (key h' h).1 (key h' h).2 ht' ht).symm
  · exact colour_left hg (key h h').1 (key h h').2 ht ht'
  · rw [ht.unique (isDefectSphere_sphere d).1 ht']

end Row

end FurtherNotions.RTDefect

end
