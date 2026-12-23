/-
The boundary of a surface made of discs.
-/
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitInsert
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.UnitAnnulus
import Canon.Lemmas.FurtherNotions.CircleCap.NormalForm

/-!
# The boundary of a surface made of discs

The boundary of a surface without outgoing circles is the signed sum of the surfaces in which one
disc is cut in two.  The new slots may have any names.

## Main results

* `FurtherNotions.CircleCap.boundary_mem`: submodules with the boundary.
* `FurtherNotions.CircleCap.boundary_sub_mem`: the boundary up to all terms but one.
-/

universe w u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Renaming the slots of the two halves of a disc. -/
theorem cutItems_map {f : Perm ℕ} {p q : ℕ} (P B Q : List (ℕ × Option L)) :
    (cutItems disc (f p) (f q) (P.map (Prod.map f id)) (B.map (Prod.map f id))
      (Q.map (Prod.map f id)) : CellList α β) = (cutItems disc p q P B Q).map (mapSlots f) := by
  simp [cutItems, mapSlots, lastBrane, getLast?_map, Option.bind_map]

/-- The terms of the boundary, with names for the new slots. -/
theorem exists_of_mem_splitList_map (hβ : β.numClosed = 0) {f : Perm ℕ} {p q : ℕ} (hp : f p = 0)
    (hq : f q = 1) {l : CellList α β} {t : ℤ × CellList α β}
    (ht : t ∈ CellList.splitList d (l.map (mapSlots f))) :
    ∃ (pre post : CellList α β) (P B Q : List (ℕ × Option L)),
      l = pre ++ disc (P ++ (B ++ Q)) :: post ∧ CutCond (2 ≤ ·) P B Q ∧
        t.2 = (pre ++ (cutItems disc p q P B Q ++ post)).map (mapSlots f) := by
  obtain ⟨pre, x, post, hl, u, hu, e⟩ := CellList.exists_of_mem_splitList ht
  obtain ⟨pre, l', rfl, rfl, hl'⟩ := map_eq_append_iff.1 hl
  obtain ⟨x, post, rfl, rfl, rfl⟩ := map_eq_cons_iff.1 hl'
  cases x with
  | disc w =>
    simp only [mapSlots, splitTerms, mem_filterMap] at hu
    obtain ⟨⟨P, B, Q⟩, hc, hu⟩ := hu
    have hw := eq_of_mem_cuts hc
    rw [append_assoc] at hw
    obtain ⟨P, w, rfl, rfl, hw'⟩ := map_eq_append_iff.1 hw
    obtain ⟨B, Q, rfl, rfl, rfl⟩ := map_eq_append_iff.1 hw'
    by_cases hc : map (Prod.map f id) P ≠ [] ∧ 2 ≤ (map (Prod.map f id) B).length ∧
        2 ≤ (map (Prod.map f id) P).length + (map (Prod.map f id) Q).length
    · rw [if_pos hc] at hu
      refine ⟨pre, post, P, B, Q, rfl, by simpa [CutCond] using hc, ?_⟩
      cases hu
      rw [e, map_append, map_append, ← cutItems_map, hp, hq, append_assoc]
      rfl
    · rw [if_neg hc] at hu
      cases hu
  | annulus c => exact (Fin.cast hβ c).elim0
  | _ => simp [mapSlots, splitTerms] at hu

variable {l : CellList α β} {p q : ℕ}

/-- The boundary of a surface after a renaming that makes room for the new slots. -/
theorem exists_boundaryTerms_eq (hl : l.IsNodal) (hpq : p ≠ q) (hp : p ∉ l.slots)
    (hq : q ∉ l.slots) : ∃ f : Perm ℕ, f p = 0 ∧ f q = 1 ∧
      l.boundaryTerms d = CellList.splitList d (l.map (mapSlots f)) := by
  obtain ⟨f, hf⟩ := exists_perm_of_injOn (p :: q :: l.slots)
    (f := fun a => if a = p then 0 else if a = q then 1 else a + 2) fun a _ b _ h => by
      split_ifs at h <;> omega
  refine ⟨f, by rw [hf p (by simp), if_pos rfl], by
    rw [hf q (by simp), if_neg hpq.symm, if_pos rfl], ?_⟩
  rw [CellList.boundaryTerms]
  refine congrArg _ (map_congr_left fun x hx => ?_)
  have key {a : ℕ} (ha : a ∈ l.slots) : a + 2 = f a := by
    rw [hf a (by simp [ha]), if_neg (ne_of_mem_of_not_mem ha hp),
      if_neg (ne_of_mem_of_not_mem ha hq)]
  exact mapSlots_congr x (fun a ha => key (CellList.mem_slots.2 ⟨x, hx, ha⟩))
    fun a ha => key (hl.end_mem_slots hx ha)

/-- **The boundary of a surface** lies in every submodule with the surfaces in which a disc is cut
in two. -/
theorem boundary_mem (hl : l.IsNodal) (hβ : β.numClosed = 0) (hpq : p ≠ q) (hp : p ∉ l.slots)
    (hq : q ∉ l.slots) {S : Submodule K (SurfaceChains K d α β)}
    (h : ∀ (pre post : CellList α β) (P B Q : List (ℕ × Option L)),
      l = pre ++ disc (P ++ (B ++ Q)) :: post → CutCond (2 ≤ ·) P B Q →
        chainClass K d (pre ++ (cutItems disc p q P B Q ++ post)) ∈ S) :
    boundaryChain K d α β (chainClass K d l) ∈ S := by
  obtain ⟨f, hfp, hfq, e⟩ := exists_boundaryTerms_eq (d := d) hl hpq hp hq
  rw [boundaryChain_chainClass hl, CellList.boundarySum, e]
  refine list_sum_mem fun _ hz => ?_
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hz
  obtain ⟨pre, post, P, B, Q, h₁, h₂, h₃⟩ := exists_of_mem_splitList_map hβ hfp hfq ht
  rw [h₃, chainClass_map_mapSlots]
  exact S.smul_mem _ (h pre post P B Q h₁ h₂)

/-- A sum over the cuts of a word, up to all terms but one. -/
theorem cutSum_sub_mem {E M : Type*} [AddCommGroup M] (S : AddSubgroup M)
    (F : List E → List E → List E → M) (u v x : List E)
    (h : ∀ P B R, P ++ (B ++ R) = u ++ (v ++ x) →
      P.length ≠ u.length ∨ B.length ≠ v.length → F P B R ∈ S) :
    cutSum F (u ++ (v ++ x)) - F u v x ∈ S := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]
  rw [← cutSum_eq_single (fun P B R => (F P B R : M ⧸ S)) u v x fun P B R h₁ h₂ =>
    (QuotientAddGroup.eq_zero_iff _).2 (h P B R h₁ h₂)]
  change QuotientAddGroup.mk' S (cutSum F _) = _
  rw [cutSum, map_wordSum, cutSum]
  exact wordSum_congr fun _ _ _ => map_wordSum _ _ _

/-- **The boundary of a surface, up to all terms but one**, in which its first disc is cut between
`A` and `B`. -/
theorem boundary_sub_mem {A B : List (ℕ × Option L)} {R : CellList α β}
    (hl : CellList.IsNodal (disc (A ++ B) :: R)) (hβ : β.numClosed = 0) (hpq : p ≠ q)
    (hp : p ∉ CellList.slots (disc (A ++ B) :: R)) (hq : q ∉ CellList.slots (disc (A ++ B) :: R))
    (hA : 2 ≤ A.length) (hB : 2 ≤ B.length) {S : Submodule K (SurfaceChains K d α β)}
    (h : ∀ (pre post : CellList α β) (P B' Q : List (ℕ × Option L)),
      disc (A ++ B) :: R = pre ++ disc (P ++ (B' ++ Q)) :: post → CutCond (2 ≤ ·) P B' Q →
        ¬ (pre = [] ∧ P = A ∧ B' = B) →
          chainClass K d (pre ++ (cutItems disc p q P B' Q ++ post)) ∈ S) :
    ∃ u : ℤˣ, boundaryChain K d α β (chainClass K d (disc (A ++ B) :: R)) -
      ((u : ℤ) : K) • chainClass K d (cutItems disc p q A B [] ++ R) ∈ S := by
  classical
  obtain ⟨f, hfp, hfq, e⟩ := exists_boundaryTerms_eq (d := d) hl hpq hp hq
  have e' : (disc (A ++ B) :: R : CellList α β).map (mapSlots f) =
      [disc ((A ++ B).map (Prod.map f id))] ++ R.map (mapSlots f) := rfl
  refine ⟨(cutExponent d A B ([] : List (ℕ × Option L))).negOnePow, ?_⟩
  rw [boundaryChain_chainClass hl, CellList.boundarySum, e, e', signedSum_splitList_append,
    splitList_singleton, signedSum_splitTerms_disc, cutSum_map, add_sub_right_comm]
  have hcut (P B' Q : List (ℕ × Option L)) : chainClass K d
      ((cutItems disc 0 1 (P.map (Prod.map f id)) (B'.map (Prod.map f id))
        (Q.map (Prod.map f id)) : CellList α β) ++ R.map (mapSlots f)) =
      chainClass K d (cutItems disc p q P B' Q ++ R) := by
    rw [← hfp, ← hfq, cutItems_map, ← map_append, chainClass_map_mapSlots]
  refine S.add_mem ?_ (S.smul_mem _ (list_sum_mem fun _ hz => ?_))
  · have key := cutSum_sub_mem S.toAddSubgroup (fun P B' Q => if CutCond (2 ≤ ·)
        (P.map (Prod.map f id)) (B'.map (Prod.map f id)) (Q.map (Prod.map f id)) then
      sign K (cutExponent d (P.map (Prod.map f id)) (B'.map (Prod.map f id))
        (Q.map (Prod.map f id))) • chainClass K d
          ((cutItems disc 0 1 (P.map (Prod.map f id)) (B'.map (Prod.map f id))
            (Q.map (Prod.map f id)) : CellList α β) ++ R.map (mapSlots f)) else 0) A B []
      fun P B' Q h₁ h₂ => ?_
    · have hA' : A ≠ [] := ne_nil_of_length_pos (by omega)
      rw [append_nil, if_pos (by simp [CutCond, hA', hA, hB]), hcut] at key
      simpa [cutExponent] using key
    · split_ifs with hc
      · rw [hcut]
        refine S.smul_mem _ (h [] R P B' Q (by simp [h₁]) (by simpa [CutCond] using hc) ?_)
        rintro ⟨-, rfl, rfl⟩
        simp at h₂
      · exact zero_mem _
  · obtain ⟨t, ht, rfl⟩ := mem_map.1 hz
    obtain ⟨pre, post, P, B', Q, h₁, h₂, h₃⟩ := exists_of_mem_splitList_map hβ hfp hfq ht
    have h₄ := h (disc (A ++ B) :: pre) post P B' Q (by simp [h₁]) h₂ (by simp)
    rw [← chainClass_map_mapSlots f] at h₄
    rw [h₃]
    exact S.smul_mem _ h₄

end FurtherNotions.CircleCap
