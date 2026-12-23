/-
The hubs of a sphere at which an edge is cut.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CutEdge
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.RenamedEdges
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.WallPaths

/-!
# The hubs of a starred sphere

An edge of a decorated sphere is cut at a new vertex.  The hubs of the other vertices remain.  At
the two ends of the edge the new vertex stands for the other end.  At the third vertices of the two
triangles with this edge there is a further edge in a region.

## Main definitions

* `FurtherNotions.RTDefect.starName a b w`: the former names of the ends of edges.

## Main results

* `FurtherNotions.RTDefect.areRenamed_starName`: the edges at the old vertices have former names.
-/

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

universe u

namespace FurtherNotions.RTDefect

variable {a b w v u : ℕ}

/-- The end of an edge that lies there after the edge `{a, b}` is cut at `w`. -/
def starEnd (a b w : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x = (a, b) then (a, w) else if x = (b, a) then (b, w) else x

/-- The end of an edge that lay there before the edge `{a, b}` was cut at `w`, if there was any. -/
def starName (a b w : ℕ) (y : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if y = (a, w) then some (a, b) else if y = (b, w) then some (b, a)
  else if y.1 = w ∨ y.2 = w ∨ y = (a, b) ∨ y = (b, a) then none else some y

theorem starEnd_of_starName (y x : ℕ × ℕ) (h : starName a b w y = some x) :
    starEnd a b w x = y := by
  unfold starName at h
  unfold starEnd
  split_ifs at h <;> obtain rfl := Option.some.inj h <;> simp_all

/-- The ends of the edge may be exchanged. -/
theorem starName_comm (hab : a ≠ b) : starName a b w = starName b a w := by
  funext y
  by_cases h : y = (a, w)
  · simp [starName, h, hab]
  · simp only [starName, if_neg h, or_comm (a := y = (a, b))]

/-- The former ends of the edges at a vertex. -/
theorem fst_of_starName (hab : a ≠ b) {x : ℕ × ℕ} (h : starName a b w (v, u) = some x) :
    x.1 = v ∧ (u ≠ v → v ≠ x.2) := by
  unfold starName at h
  split_ifs at h with h₁ h₂ h₃ <;> obtain rfl := Option.some.inj h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    exact ⟨rfl, fun _ => hab⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨rfl, fun _ => hab.symm⟩
  · exact ⟨rfl, Ne.symm⟩

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} (hab : a ≠ b) (he : {a, b} ∈ S.faces)
  (hw : w ∉ S.vertices)
include hab he hw

/-- The edges have the same labels after an edge is cut, and those in walls the same directions. -/
theorem label_of_starName {x y : ℕ × ℕ} (h : starName a b w y = some x)
    (hy : {y.1, y.2} ∈ (S.starEdge a b w).faces) :
    (S.starEdge a b w).label {y.1, y.2} = S.label {x.1, x.2} ∧
      ∀ c, S.label {x.1, x.2} = some ⟨2, c⟩ → endSign (S.starEdge a b w) y = endSign S x := by
  have ha : a ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem he (by simp))
  have hb : b ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem he (by simp))
  have hl : (S.starEdge a b w).label {y.1, y.2} = S.label (starParent a b w {y.1, y.2}) :=
    if_neg (mem_faces_starEdge.1 hy).1
  unfold starName at h
  split_ifs at h with h₁ h₂ h₃ <;> obtain rfl := Option.some.inj h
  · subst h₁
    have h₄ : starParent a b w {a, w} = {a, b} := by
      rw [starParent, if_pos (by simp), Finset.pair_comm a w,
        Finset.erase_insert (by simpa using ha.symm), Finset.singleton_union, Finset.insert_idem]
    refine ⟨hl.trans (by rw [h₄]), fun c hc => ?_⟩
    simpa [starRenaming, ha] using endSign_starEdge ha (hl.trans ((congrArg _ h₄).trans hc))
  · subst h₂
    have h₄ : starParent a b w {b, w} = {b, a} := by
      rw [starParent, if_pos (by simp), Finset.pair_comm b w,
        Finset.erase_insert (by simpa using hb.symm), Finset.pair_comm a b, Finset.singleton_union,
        Finset.insert_idem]
    refine ⟨hl.trans (by rw [h₄]), fun c hc => ?_⟩
    simpa [starRenaming, hb, hab, ha] using
      endSign_starEdge hb (hl.trans ((congrArg _ h₄).trans hc))
  · have h₄ : w ∉ ({y.1, y.2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h₃ (h.elim (fun h => .inl h.symm) fun h => .inr (.inl h.symm))
    exact ⟨hl.trans (by rw [starParent_of_notMem h₄]), fun _ _ => by
      rw [endSign, endSign, orient_starEdge hy h₄]⟩

/-- The neighbours of a vertex before an edge is cut. -/
theorem isStar_renameStar (hv : v ≠ w) {l : List ℕ} (h : IsStar (S.starEdge a b w) v l)
    (hc : Cycle.Chain (IsTri (S.starEdge a b w) 1 v) l) :
    IsStar S v (renameStar (starName a b w) v l) := by
  have key {a b : ℕ} (hab : a ≠ b) (he : {a, b} ∈ S.faces) (h : IsStar (S.starEdge a b w) a l)
      (hc : Cycle.Chain (IsTri (S.starEdge a b w) 1 a) l) :
      IsStar S a (renameStar (starName a b w) a l) := by
    have ha : a ≠ w := by
      rintro rfl
      exact hw (mem_vertices_of_mem he (by simp))
    rw [renameStar, List.filterMap_eq_map_iff_forall_eq_some.2 fun u hu => ?_]
    · exact h.of_starEdge_left hab he hw hc
    · have hub : u ≠ b := by
        rintro rfl
        exact (mem_faces_starEdge.1 ((h.2.1 u).1 hu).2).1 subset_rfl
      by_cases hu : u = w <;> simp [starName, hu, ha, hab, hub]
  rcases eq_or_ne v a with rfl | hva
  · exact key hab he h hc
  rcases eq_or_ne v b with rfl | hvb
  · rw [starEdge_comm hab] at h hc
    rw [starName_comm hab]
    exact key hab.symm (Finset.pair_comm a v ▸ he) h hc
  · have hf : (fun u => (starName a b w (v, u)).map Prod.snd) = Option.guard (· ≠ w) := by
      funext u
      by_cases hu : u = w <;> simp [starName, hu, hva, hvb, hv, Option.guard]
    rw [renameStar, hf, List.filterMap_eq_filter]
    exact h.of_starEdge hab he hw hva hvb hv hc

omit he hw in
/-- The edges at the old vertices have former names. -/
theorem areRenamed_starName {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (hS : IsDefectSphere D.adjacency (i := 0) (S.starEdge a b w)) (hv : v ∈ S.vertices) :
    AreRenamed (starName a b w) (S.starEdge a b w) S v v := by
  have hvw : v ≠ w := ne_of_mem_of_not_mem hv hw
  have hl : (S.starEdge a b w).label {v} = S.label {v} := by
    rw [label_starEdge, starLabel, if_neg, starParent_of_notMem (by simpa using hvw.symm)]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_singleton]
    exact fun h => hab (h.1.trans h.2.symm)
  have hv' : v ∈ (S.starEdge a b w).vertices := mem_faces.2 (hl ▸ mem_faces.1 hv)
  refine ⟨hl.symm, fun _ _ => (orient_starEdge hv' (by simpa using hvw.symm)).symm,
    fun u x hx => (fst_of_starName hab hx).1, fun u x hu hf hx => ?_, fun u hu => ?_,
    fun l hl => isStar_renameStar hab he hw hvw hl (hl.chain_isTri hS hv')⟩
  · obtain ⟨rfl, h⟩ := fst_of_starName hab hx
    exact ⟨h hu, (label_of_starName hab he hw hx hf).1.symm⟩
  · obtain ⟨x, hx⟩ : ∃ x, starName a b w (v, u) = some x := by
      by_cases huw : u = w
      · subst huw
        rcases ((isWallEdge_starEdge_iff hab he hw).1 hu.symm).1 with rfl | rfl
        · exact ⟨_, if_pos rfl⟩
        · exact ⟨_, (if_neg (by simpa using hab.symm)).trans (if_pos rfl)⟩
      · have h₁ := (mem_faces_starEdge.1 hu.mem_faces).1
        have h₂ : (v, u) ≠ (a, b) := by
          rintro ⟨⟩
          exact h₁ subset_rfl
        have h₃ : (v, u) ≠ (b, a) := by
          rintro ⟨⟩
          exact h₁ (Finset.pair_comm a b).subset
        exact ⟨(v, u), by simp_all [starName]⟩
    obtain ⟨h₁, h₂⟩ := label_of_starName hab he hw hx hu.mem_faces
    obtain ⟨-, c, hc⟩ := hu
    exact ⟨x, hx, (h₂ c (h₁.symm.trans hc)).symm⟩

end FurtherNotions.RTDefect
