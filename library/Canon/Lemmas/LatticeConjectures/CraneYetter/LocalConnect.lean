/-
Flags of one tetrahedron with common entries are joined by changes of the others.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.FlagTables
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing

/-!
# Flags of one tetrahedron with common entries

In one tetrahedron, two flags with the same entries in a set are joined by changes of entries
outside it. At one vertex the flags with one given entry form a cycle of at most eight flags
under the changes of the other two; all are joined through the flags on the inner edge. Flags at
the two vertices are joined across the inner edge, at a flag there with the common entries.

## Main results

* `LatticeConjectures.DualCellulation.changeSetoid_of_localAgree`: agreeing flags are joined.
-/

namespace LatticeConjectures.DualCellulation

open SimplexGluing

/-- Applying `a` and `b` in turn, beginning with `a`. -/
def alternate {α : Type*} (a b : α → α) : ℕ → α → α
  | 0, x => x
  | n + 1, x => alternate b a n (a x)

/-- Alternate changes of two entries of a set stay in the class. -/
theorem changeSetoid_alternate {ι Φ : Type*} (ch : ι → Φ → Φ) {S : Set ι} (n : ℕ) :
    ∀ {i j : ι}, i ∈ S → j ∈ S → ∀ x, changeSetoid ch S x (alternate (ch i) (ch j) n x) := by
  induction n with
  | zero => exact fun _ _ x => (changeSetoid ch S).refl' x
  | succ n ih =>
    exact fun hi hj x =>
      (changeSetoid ch S).trans' (changeSetoid_change ch hi x) (ih hj hi _)

/-- A simplex of the support names its face. -/
theorem face_eq_of_elim_eq : ∀ a b : Option (Fin 4),
    a.elim Finset.univ Finset.univ.erase = b.elim Finset.univ Finset.univ.erase → a = b := by
  decide

/-- The two vertices off a pair of faces name the pair. -/
theorem pair_eq_of_erase_eq : ∀ x y : Fin 4 × Fin 4, x.1 < x.2 → y.1 < y.2 →
    (Finset.univ.erase x.1).erase x.2 = (Finset.univ.erase y.1).erase y.2 → x = y := by
  decide

set_option synthInstance.maxSize 2000 in
/-- At one vertex the flags that agree in all but two entries lie on one cycle of their
changes, of length at most eight. -/
theorem exists_alternate_eq : ∀ pos s (i j : Fin 3) (f g : LocalFlag),
    (i ≠ 0 → j ≠ 0 → flagFace pos s f = flagFace pos s g) →
    (i ≠ 1 → j ≠ 1 → facePair pos s f.1.1 = facePair pos s g.1.1) →
    (i ≠ 2 → j ≠ 2 → flagCorner pos s f = flagCorner pos s g) →
    ∃ n : Fin 8, alternate (localChange pos i) (localChange pos j) n f = g := by
  decide +kernel

/-- Every three-cell at a vertex meets the inner edge. -/
theorem exists_inner_corner_eq : ∀ pos s (f : LocalFlag),
    ∃ h : LocalFlag, h.1.1.1 = 0 ∧ flagCorner pos s h = flagCorner pos s f := by
  decide +kernel

/-- A two-cell that occurs at both vertices meets the inner edge. -/
theorem inner_of_facePair_eq : ∀ pos s (f g : LocalFlag),
    facePair pos s f.1.1 = facePair pos (!s) g.1.1 →
      f.1.1.1 = 0 ∨ (localOtherEdge pos f).1.1.1 = 0 := by
  decide +kernel

variable {pos s : Bool} {f g : LocalFlag} {S : Set (Fin 4)}

/-- Flags with the same vertices of the edge have the same edge. -/
theorem flagFace_eq_of_flagSupport_eq {s' : Bool}
    (h : flagSupport pos s f = flagSupport pos s' g) : flagFace pos s f = flagFace pos s' g :=
  face_eq_of_elim_eq _ _ h

/-- Flags with the same vertices of the two-cell have the same two-cell. -/
theorem facePair_eq_of_flagPair_eq {s' : Bool} (h : flagPair pos s f = flagPair pos s' g) :
    facePair pos s f.1.1 = facePair pos s' g.1.1 :=
  pair_eq_of_erase_eq _ _ (facePair_lt _ _ _) (facePair_lt _ _ _) h

/-- Flags at one vertex that agree in `S` are joined by changes of other entries. -/
theorem changeSetoid_of_localAgree_side (h : LocalAgree pos S (s, f) (s, g)) :
    changeSetoid (localMove pos) Sᶜ (s, f) (s, g) := by
  classical
  obtain ⟨-, hF, hP, hC⟩ := h
  have hmove : ∀ (k : Fin 3) (x : LocalFlag),
      localMove pos k.succ (s, x) = (s, localChange pos k x) := fun _ _ => rfl
  have hlift : ∀ (n : ℕ) (i j : Fin 3) (x : LocalFlag),
      alternate (localMove pos i.succ) (localMove pos j.succ) n (s, x) =
        (s, alternate (localChange pos i) (localChange pos j) n x) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih => exact fun i j x => by rw [alternate, hmove, ih]; rfl
  have key : ∀ (i j : Fin 3) (x y : LocalFlag), i.succ ∉ S → j.succ ∉ S →
      (i ≠ 0 → j ≠ 0 → flagFace pos s x = flagFace pos s y) →
      (i ≠ 1 → j ≠ 1 → facePair pos s x.1.1 = facePair pos s y.1.1) →
      (i ≠ 2 → j ≠ 2 → flagCorner pos s x = flagCorner pos s y) →
      changeSetoid (localMove pos) Sᶜ (s, x) (s, y) := by
    intro i j x y hi hj h1 h2 h3
    obtain ⟨n, rfl⟩ := exists_alternate_eq pos s i j x y h1 h2 h3
    rw [← hlift]
    exact changeSetoid_alternate _ _ hi hj _
  by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S <;>
    by_cases h3 : (3 : Fin 4) ∈ S
  · rw [flag_ext pos s f g (flagFace_eq_of_flagSupport_eq (hF h1))
      (facePair_eq_of_flagPair_eq (hP h2)) (hC h3)]
  · exact key 2 2 f g h3 h3 (fun _ _ => flagFace_eq_of_flagSupport_eq (hF h1))
      (fun _ _ => facePair_eq_of_flagPair_eq (hP h2)) (fun h => absurd rfl h)
  · exact key 1 1 f g h2 h2 (fun _ _ => flagFace_eq_of_flagSupport_eq (hF h1))
      (fun h => absurd rfl h) (fun _ _ => hC h3)
  · exact key 1 2 f g h2 h3 (fun _ _ => flagFace_eq_of_flagSupport_eq (hF h1))
      (fun h => absurd rfl h) (fun _ h => absurd rfl h)
  · exact key 0 0 f g h1 h1 (fun h => absurd rfl h)
      (fun _ _ => facePair_eq_of_flagPair_eq (hP h2)) (fun _ _ => hC h3)
  · exact key 0 2 f g h1 h3 (fun h => absurd rfl h)
      (fun _ _ => facePair_eq_of_flagPair_eq (hP h2)) (fun _ h => absurd rfl h)
  · exact key 0 1 f g h1 h2 (fun h => absurd rfl h) (fun _ h => absurd rfl h)
      (fun _ _ => hC h3)
  · obtain ⟨x, hx, hxc⟩ := exists_inner_corner_eq pos s f
    obtain ⟨y, hy, hyc⟩ := exists_inner_corner_eq pos s g
    have hxy : flagFace pos s x = flagFace pos s y := by simp [flagFace, hx, hy]
    exact ((changeSetoid (localMove pos) Sᶜ).trans'
      (key 0 1 f x h1 h2 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => hxc.symm))
      ((changeSetoid (localMove pos) Sᶜ).trans'
        (key 1 2 x y h2 h3 (fun _ _ => hxy) (fun h => absurd rfl h) (fun _ h => absurd rfl h))
        (key 0 1 y g h1 h2 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => hyc))))

/-- Agreement in `S` is transitive. -/
theorem LocalAgree.trans {p q r : Bool × LocalFlag} (h : LocalAgree pos S p q)
    (h' : LocalAgree pos S q r) : LocalAgree pos S p r :=
  ⟨fun e => (h.1 e).trans (h'.1 e), fun e => (h.2.1 e).trans (h'.2.1 e),
    fun e => (h.2.2.1 e).trans (h'.2.2.1 e), fun e => (h.2.2.2 e).trans (h'.2.2.2 e)⟩

/-- Agreement in `S` is symmetric. -/
theorem LocalAgree.symm {p q : Bool × LocalFlag} (h : LocalAgree pos S p q) :
    LocalAgree pos S q p :=
  ⟨fun e => (h.1 e).symm, fun e => (h.2.1 e).symm, fun e => (h.2.2.1 e).symm,
    fun e => (h.2.2.2 e).symm⟩

/-- If a flag agrees with one at the other vertex, so does a flag on the inner edge. -/
theorem exists_inner_localAgree (h : LocalAgree pos S (s, f) (!s, g)) :
    ∃ x : LocalFlag, x.1.1.1 = 0 ∧ LocalAgree pos S (s, f) (s, x) := by
  obtain ⟨-, hF, hP, -⟩ := h
  by_cases h1 : (1 : Fin 4) ∈ S
  · refine ⟨f, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    by_contra hk
    have he : flagFace pos s f = some (legFace pos s f.1.1.1) := if_neg hk
    have hs := (flagFace_mem pos s f _ he).1
    have hs' := (flagFace_mem pos (!s) g _
      ((flagFace_eq_of_flagSupport_eq (hF h1)).symm.trans he)).1
    exact Bool.not_ne_self s (hs.symm.trans hs').symm
  by_cases h2 : (2 : Fin 4) ∈ S
  · rcases inner_of_facePair_eq pos s f g (facePair_eq_of_flagPair_eq (hP h2)) with hi | hi
    · exact ⟨f, hi, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨_, hi, fun _ => rfl, fun e => absurd e h1,
        fun _ => by simp only [flagPair, (localOtherEdge_spec pos s f).2.1],
        fun _ => (localOtherEdge_spec pos s f).2.2.symm⟩
  · obtain ⟨x, hx, hxc⟩ := exists_inner_corner_eq pos s f
    exact ⟨x, hx, fun _ => rfl, fun e => absurd e h1, fun e => absurd e h2, fun _ => hxc.symm⟩

/-- Flags of one tetrahedron that agree in the entries of `S` are joined by changes of others. -/
theorem changeSetoid_of_localAgree (pos : Bool) (S : Set (Fin 4)) {p q : Bool × LocalFlag}
    (h : LocalAgree pos S p q) : changeSetoid (localMove pos) Sᶜ p q := by
  obtain ⟨s, f⟩ := p
  obtain ⟨s', g⟩ := q
  rcases (Bool.eq_or_eq_not s' s) with rfl | rfl
  · exact changeSetoid_of_localAgree_side h
  · have h0 : (0 : Fin 4) ∉ S := fun e => Bool.not_ne_self s (h.1 e).symm
    obtain ⟨x, hx, hfx⟩ := exists_inner_localAgree h
    have hend : LocalAgree pos S (s, x) (!s, localOtherEnd x) :=
      ⟨fun e => absurd e h0, fun _ => (flagSupport_otherEnd pos s x hx).1.symm,
        fun _ => (flagSupport_otherEnd pos s x hx).2.symm,
        fun _ => (localOtherEnd_spec pos s x hx).2.2.symm⟩
    refine (changeSetoid _ _).trans' (changeSetoid_of_localAgree_side hfx)
      ((changeSetoid _ _).trans' ?_
        (changeSetoid_of_localAgree_side ((hfx.trans hend).symm.trans h)))
    have hm : localMove pos 0 (s, x) = (!s, localOtherEnd x) := if_pos hx
    exact hm ▸ changeSetoid_change (localMove pos) h0 (s, x)

end LatticeConjectures.DualCellulation
