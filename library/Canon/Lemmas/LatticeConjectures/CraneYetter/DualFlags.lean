/-
The flags of the cellulation dual to glued tetrahedra.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraph
import Canon.Lemmas.LatticeConjectures.CraneYetter.FlagTables
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing

/-!
# The flags of the cellulation dual to glued tetrahedra

A flag of the dual cellulation is a flag of the tables at one of the two vertices of a
tetrahedron. The changes of edge, two-cell and three-cell are those of the tables. The change of
the vertex goes across the inner edge or to the tetrahedron across a triangle. With the vertices
of the tetrahedra given, each flag has a simplex dual to its edge, one dual to its two-cell and
one dual to its three-cell, and a change keeps the entries other than its own.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.flagEquiv`: the flags in the coordinates of the
  tables.
* `LatticeConjectures.DualCellulation.Gluing.IsRealisation`: vertices for the tetrahedra.
* `LatticeConjectures.DualCellulation.Gluing.Agree`: flags with the same entries in a set.
-/

namespace LatticeConjectures.DualCellulation.Gluing

open CombinatorialMapB SimplexGluing

universe u v w x

noncomputable section

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Finite Tet]
  [DecidableEq Tet]

/-- The curves of the dual cellulation. -/
abbrev dualCurves : PlaquetteCurves G.dualMap G.Plaquette :=
  ofSystem G.dualSystem

/-- A flag is a flag of the tables at its vertex. -/
def flagEquiv : G.dualCurves.Flag ≃ (Tet × Bool) × LocalFlag where
  toFun f := ((G.pointEquiv f.1.1).1, (⟨(G.pointEquiv f.1.1).2, f.1.2⟩, f.2))
  invFun y := (⟨G.pointEquiv.symm (y.1, y.2.1.1), y.2.1.2⟩, y.2.2)
  left_inv f := Prod.ext (Subtype.ext (G.pointEquiv.symm_apply_apply f.1.1)) rfl
  right_inv := fun ⟨_, ⟨⟨_, _, _, _⟩, _⟩, _⟩ => rfl

/-- Two flags of the tables are equal when leg, sheet, number and side agree. -/
theorem localFlag_ext {f g : LocalFlag} (hk : f.1.1.1 = g.1.1.1)
    (ht : f.1.1.2.2.1 = g.1.1.2.2.1) (hi : (f.1.1.2.2.2 : ℕ) = g.1.1.2.2.2) (hb : f.2 = g.2) :
    f = g := by
  obtain ⟨⟨⟨k, c, top, i⟩, hc⟩, b⟩ := f
  obtain ⟨⟨⟨k', c', top', i'⟩, hc'⟩, b'⟩ := g
  obtain rfl : c = false := hc
  obtain rfl : c' = false := hc'
  obtain rfl : k = k' := hk
  obtain rfl : top = top' := ht
  obtain rfl : b = b' := hb
  obtain rfl : i = i' := Fin.ext hi
  rfl

/-- The step from a corner in the coordinates of the tables. -/
theorem pointEquiv_cornerStep (y : G.Point × Bool) :
    ((G.pointEquiv (G.dualCurves.cornerStep y).1).1, (G.pointEquiv (G.dualCurves.cornerStep y).1).2,
      (G.dualCurves.cornerStep y).2) =
    ((G.pointEquiv y.1).1, localCornerStep (G.pos y.1.1.1.1) ((G.pointEquiv y.1).2, y.2)) := by
  obtain ⟨⟨d, c, top, i⟩, b⟩ := y
  cases c
  · rfl
  · change ((G.pointEquiv (G.chordPerm ⟨d, true, !top, i⟩)).1,
      (G.pointEquiv (G.chordPerm ⟨d, true, !top, i⟩)).2, !b) = _
    rw [G.pointEquiv_chordPerm]
    rfl

/-- The change of the edge is that of the table. -/
theorem flagEquiv_otherEdge (f : G.dualCurves.Flag) :
    G.flagEquiv (G.dualCurves.otherEdge f) = ((G.flagEquiv f).1,
      localOtherEdge (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).2) := by
  have hside : ∀ y, (G.dualCurves.cornerStep y).1.2.1 = false := fun y =>
    (congrArg (fun z : (Tet × Bool) × LocalPoint × Bool => z.2.1.2.1)
      (G.pointEquiv_cornerStep y)).trans (localCornerStep_side _ _)
  have hother : G.dualCurves.otherEdge f =
      (⟨_, hside (G.dualCurves.chord f.1.1, !f.2)⟩,
        (G.dualCurves.cornerStep (G.dualCurves.chord f.1.1, !f.2)).2) :=
    G.dualCurves.otherEdge_eq_iterate_cornerStep f (n := 1) (hside _)
  have h := G.pointEquiv_cornerStep (G.chordPerm f.1.1, !f.2)
  have e := G.pointEquiv_chordPerm f.1.1
  have h2 := (Prod.ext_iff.1 h).2.trans
    (congrArg (fun z : (Tet × Bool) × LocalPoint => localCornerStep (G.pos z.1.1) (z.2, !f.2)) e)
  rw [hother]
  exact Prod.ext ((Prod.ext_iff.1 h).1.trans (congrArg Prod.fst e))
    (Prod.ext (Subtype.ext (congrArg (fun z : LocalPoint × Bool => z.1) h2))
      (congrArg (fun z : LocalPoint × Bool => z.2) h2))

/-- The change of the two-cell is that of the table. -/
theorem flagEquiv_otherCell (f : G.dualCurves.Flag) :
    G.flagEquiv (G.dualCurves.otherCell f) =
      ((G.flagEquiv f).1, localOtherCell (G.flagEquiv f).2) := by
  obtain ⟨⟨⟨⟨v, k⟩, c, top, i⟩, hc⟩, b⟩ := f
  obtain rfl : c = false := hc
  have hn : ∀ t, G.dualCurves.mid (G.dualMap.edge (v, k)) t = sideCount k false t := fun t =>
    G.sidePoints_eq (v, k) false t
  have h1 := hn top
  have h2 := hn (!top)
  have hi : (i : ℕ) < sideCount k false top := lt_of_lt_of_eq i.isLt (hn top)
  cases b
  all_goals
    change G.flagEquiv (PlaquetteCurves.otherCell _ _) = (v, localOtherCell
      (⟨⟨k, false, top, ⟨(i : ℕ), hi⟩⟩, rfl⟩, _))
    simp only [PlaquetteCurves.otherCell, localOtherCell]
    split_ifs
    all_goals first
      | exact Prod.ext rfl (localFlag_ext rfl rfl rfl rfl)
      | exact Prod.ext rfl (localFlag_ext rfl rfl (congrArg (fun n => n - 1) (hn _)) rfl)
      | omega

/-- The changes other than that of the vertex are those of the tables. -/
theorem flagEquiv_change_succ (f : G.dualCurves.Flag) (i : Fin 3) :
    G.flagEquiv (G.dualCurves.change i.succ f) =
      ((G.flagEquiv f).1, localChange (G.pos (G.flagEquiv f).1.1) i (G.flagEquiv f).2) := by
  fin_cases i
  · exact G.flagEquiv_otherEdge f
  · exact G.flagEquiv_otherCell f
  · rfl

/-- A flag on the inner edge passes to the other vertex of its tetrahedron. -/
theorem flagEquiv_otherEnd_inner (f : G.dualCurves.Flag)
    (h : (G.flagEquiv f).2.1.1.1 = 0) : G.flagEquiv (G.dualCurves.otherEnd f) =
      (((G.flagEquiv f).1.1, !(G.flagEquiv f).1.2), localOtherEnd (G.flagEquiv f).2) := by
  obtain ⟨⟨⟨⟨⟨σ, s⟩, k⟩, c, top, i⟩, hc⟩, b⟩ := f
  obtain rfl : c = false := hc
  obtain rfl : k = 0 := h
  have hd := G.flipPerm_inner σ s
  refine Prod.ext (congrArg (fun d : (Tet × Bool) × Fin 3 => d.1) hd)
    (localFlag_ext (congrArg (fun d : (Tet × Bool) × Fin 3 => d.2) hd) rfl ?_ rfl)
  refine (Fin.val_rev i).trans ?_
  exact (congrArg (fun n => n - ((i : ℕ) + 1)) (G.sidePoints_eq ((σ, s), 0) false top)).trans
    (Fin.val_rev (Fin.cast (G.sidePoints_eq ((σ, s), 0) false top) i)).symm

/-- A flag on a leg passes to the tetrahedron across its triangle. -/
theorem exists_flagEquiv_otherEnd_leg (f : G.dualCurves.Flag)
    (h : (G.flagEquiv f).2.1.1.1 ≠ 0) :
    ∃ σ' g', G.flagEquiv (G.dualCurves.otherEnd f) = ((σ', !(G.flagEquiv f).1.2), g') ∧
      g'.1.1.1 ≠ 0 ∧ g'.2 = !(G.flagEquiv f).2.2 ∧
      (g'.1.1.2.2.2 : ℕ) = 2 - ((G.flagEquiv f).2.1.1.2.2.2 : ℕ) ∧
      G.face (G.flagEquiv f).1.1
          (legFace (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2 (G.flagEquiv f).2.1.1.1) =
        G.face σ' (legFace (G.pos σ') (!(G.flagEquiv f).1.2) g'.1.1.1) := by
  obtain ⟨⟨⟨⟨⟨σ, s⟩, k⟩, c, top, i⟩, hc⟩, b⟩ := f
  obtain rfl : c = false := hc
  replace h : k ≠ 0 := h
  obtain rfl : top = false := by
    have : (i : ℕ) < sideCount k false top := lt_of_lt_of_eq i.isLt (G.sidePoints_eq _ _ _)
    cases top <;> simp_all [sideCount]
  obtain ⟨σ', k', hk', hflip', hf⟩ := G.exists_flipPerm_leg σ s h
  have hflip := hflip'.symm
  have hv : (σ', !s) = (G.flipPerm ((σ, s), k)).1 := congrArg Prod.fst hflip
  refine ⟨σ', (G.flagEquiv (G.dualCurves.otherEnd (⟨⟨((σ, s), k), false, false, i⟩, rfl⟩, b))).2,
    Prod.ext hv.symm rfl, ?_, rfl, ?_, ?_⟩
  · exact fun e => hk' ((congrArg Prod.snd hflip).trans e)
  · refine (Fin.val_rev i).trans ?_
    refine (congrArg (fun n => n - ((i : ℕ) + 1))
      (G.sidePoints_eq ((σ, s), k) false false)).trans ?_
    change 3 - ((i : ℕ) + 1) = 2 - (i : ℕ)
    omega
  · exact hf.symm.trans (congrArg (fun k => G.face σ' (legFace (G.pos σ') (!s) k))
      (congrArg Prod.snd hflip))

/-! ### The simplices dual to the entries -/

variable {V : Type x}

/-- Vertices of the tetrahedra that realise the gluing: a tetrahedron has four of them and is
determined by them, glued triangles have the same vertices in the same order, and the tetrahedra
round a simplex are connected through triangles that contain it. -/
structure IsRealisation [DecidableEq V] (vert : Tet → Fin 4 → V) : Prop where
  injective : ∀ σ, Function.Injective (vert σ)
  image_injective : Function.Injective fun σ => Finset.univ.image (vert σ)
  vert_eq : ∀ σ σ' j j', G.face σ j = G.face σ' j' →
    ∀ r : Fin 3, vert σ (j.succAbove r) = vert σ' (j'.succAbove r)
  star : ∀ (t : Finset V) (χ : Tet → Prop), t.Nonempty →
    (∀ σ σ' j j', G.face σ j = G.face σ' j' →
      t ⊆ (Finset.univ.erase j).image (vert σ) → χ σ → χ σ') →
    ∀ σ σ', t ⊆ Finset.univ.image (vert σ) → t ⊆ Finset.univ.image (vert σ') → χ σ → χ σ'

variable (vert : Tet → Fin 4 → V) [DecidableEq V]

/-- The vertices of the simplex dual to the edge of a flag. -/
def cellSupport (f : G.dualCurves.Flag) : Finset V :=
  (flagSupport (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2 (G.flagEquiv f).2).image
    (vert (G.flagEquiv f).1.1)

/-- The vertices of the edge dual to the two-cell of a flag. -/
def cellPair (f : G.dualCurves.Flag) : Finset V :=
  (flagPair (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2 (G.flagEquiv f).2).image
    (vert (G.flagEquiv f).1.1)

/-- The vertex dual to the three-cell of a flag. -/
def cellVertex (f : G.dualCurves.Flag) : V :=
  vert (G.flagEquiv f).1.1
    (flagCorner (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2 (G.flagEquiv f).2)

/-- Two flags agree in the entries of `S`. -/
def Agree (S : Set (Fin 4)) (f g : G.dualCurves.Flag) : Prop :=
  (0 ∈ S → (G.flagEquiv f).1 = (G.flagEquiv g).1) ∧
    (1 ∈ S → G.cellSupport vert f = G.cellSupport vert g) ∧
    (2 ∈ S → G.cellPair vert f = G.cellPair vert g) ∧
    (3 ∈ S → G.cellVertex vert f = G.cellVertex vert g)

/-- The flag of a tetrahedron with the given coordinates. -/
def flagAt (σ : Tet) (p : Bool × LocalFlag) : G.dualCurves.Flag :=
  G.flagEquiv.symm ((σ, p.1), p.2)

/-- A flag is the flag at its coordinates. -/
theorem flagAt_flagEquiv (f : G.dualCurves.Flag) :
    G.flagAt (G.flagEquiv f).1.1 ((G.flagEquiv f).1.2, (G.flagEquiv f).2) = f :=
  G.flagEquiv.symm_apply_apply f

/-- Two flags of one tetrahedron agree as their coordinates do. -/
theorem agree_flagAt_iff (hr : G.IsRealisation vert) (σ : Tet) (S : Set (Fin 4))
    (p q : Bool × LocalFlag) :
    G.Agree vert S (G.flagAt σ p) (G.flagAt σ q) ↔ LocalAgree (G.pos σ) S p q := by
  simp only [Agree, LocalAgree, cellSupport, cellPair, cellVertex, flagAt,
    Equiv.apply_symm_apply, Prod.mk.injEq, true_and,
    Finset.image_inj (hr.injective σ), (hr.injective σ).eq_iff]

/-- A change within a tetrahedron is a change of the flag or none. -/
theorem flagAt_localMove (σ : Tet) (i : Fin 4) (p : Bool × LocalFlag) :
    G.flagAt σ (localMove (G.pos σ) i p) = G.dualCurves.change i (G.flagAt σ p) ∨
      localMove (G.pos σ) i p = p := by
  have he : G.flagEquiv (G.flagAt σ p) = ((σ, p.1), p.2) := G.flagEquiv.apply_symm_apply _
  cases i using Fin.cases with
  | zero =>
    by_cases h : p.2.1.1.1 = 0
    · left
      refine G.flagEquiv.injective ?_
      refine Eq.trans ?_ (G.flagEquiv_otherEnd_inner (G.flagAt σ p) (by rw [he]; exact h)).symm
      simp [flagAt, localMove, h]
    · right
      simp [localMove, h]
  | succ k =>
    left
    refine G.flagEquiv.injective ?_
    rw [G.flagEquiv_change_succ]
    simp [flagAt, localMove]

/-- Changes within a tetrahedron join the flags of the dual cellulation. -/
theorem changeSetoid_flagAt {σ : Tet} {S : Set (Fin 4)} {p q : Bool × LocalFlag}
    (h : changeSetoid (localMove (G.pos σ)) S p q) :
    changeSetoid G.dualCurves.change S (G.flagAt σ p) (G.flagAt σ q) := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    rcases G.flagAt_localMove σ i a with h | h <;> rw [h]
    exact changeSetoid_change _ hi _
  | refl a => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂

variable {vert}

/-- Across a triangle the vertices of edge, two-cell and three-cell are kept. -/
theorem agree_otherEnd_leg (hr : G.IsRealisation vert) (f : G.dualCurves.Flag)
    (h : (G.flagEquiv f).2.1.1.1 ≠ 0) :
    G.Agree vert {j | j ≠ 0} (G.dualCurves.otherEnd f) f := by
  obtain ⟨σ', g, he, hk, hb, hi, hf⟩ := G.exists_flagEquiv_otherEnd_leg f h
  generalize hy : G.flagEquiv f = y at h he hb hi hf
  obtain ⟨⟨σ, s⟩, p⟩ := y
  dsimp only at h he hb hi hf
  have hv := hr.vert_eq _ _ _ _ hf
  have himg : ∀ {A B : Finset (Fin 4)}, legFace (G.pos σ) s p.1.1.1 ∉ A →
      legFace (G.pos σ') (!s) g.1.1.1 ∉ B →
      (∀ r : Fin 3, (legFace (G.pos σ) s p.1.1.1).succAbove r ∈ A ↔
        (legFace (G.pos σ') (!s) g.1.1.1).succAbove r ∈ B) →
      B.image (vert σ') = A.image (vert σ) := by
    intro A B hA hB hAB
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem ha hB)
      exact ⟨_, (hAB r).2 ha, hv r⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem ha hA)
      exact ⟨_, (hAB r).1 ha, (hv r).symm⟩
  have hsupp : ∀ pos s (q : LocalFlag), q.1.1.1 ≠ 0 →
      flagSupport pos s q = Finset.univ.erase (legFace pos s q.1.1.1) := fun pos s q hq => by
    simp [flagSupport, flagFace, hq]
  have hnot : ∀ pos s (q : LocalFlag), q.1.1.1 ≠ 0 → legFace pos s q.1.1.1 ∉ flagPair pos s q :=
    fun pos s q hq hm => by
      have := (flagPair_subset pos s q).1 hm
      rw [hsupp pos s q hq] at this
      exact Finset.notMem_erase _ _ this
  refine ⟨fun h0 => absurd rfl h0, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · simp only [cellSupport, hy, he, hsupp _ _ _ h, hsupp _ _ _ hk]
    exact himg (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) fun r => by
      simp [Fin.succAbove_ne]
  · simp only [cellPair, hy, he]
    exact himg (hnot _ _ _ h) (hnot _ _ _ hk) (flagPair_across _ _ _ _ _ h hk hi)
  · simp only [cellVertex, hy, he]
    obtain ⟨r, hr'⟩ : ∃ r, (legFace (G.pos σ) s p.1.1.1).succAbove r =
        flagCorner (G.pos σ) s p :=
      Fin.exists_succAbove_eq (ne_of_mem_of_not_mem (flagPair_subset _ _ p).2.2 (hnot _ _ _ h))
    rw [flagCorner_across _ (G.pos σ') _ _ g h hk hi hb r hr'.symm, ← hr', hv r]

/-- A change keeps every entry other than its own. -/
theorem agree_change (hr : G.IsRealisation vert) (i : Fin 4) (f : G.dualCurves.Flag) :
    G.Agree vert {j | j ≠ i} (G.dualCurves.change i f) f := by
  have hlocal : ∀ (g : G.dualCurves.Flag) σ p q, G.flagEquiv f = ((σ, p.1), p.2) →
      G.flagEquiv g = ((σ, q.1), q.2) → LocalAgree (G.pos σ) {j | j ≠ i} q p →
      G.Agree vert {j | j ≠ i} g f := by
    intro g σ p q hf hg hl
    have hf' : f = G.flagAt σ p := by rw [flagAt, ← hf, Equiv.symm_apply_apply]
    have hg' : g = G.flagAt σ q := by rw [flagAt, ← hg, Equiv.symm_apply_apply]
    rw [hf', hg']
    exact (G.agree_flagAt_iff vert hr σ _ q p).2 hl
  generalize hy : G.flagEquiv f = y
  obtain ⟨⟨σ, s⟩, p⟩ := y
  cases i using Fin.cases with
  | zero =>
    by_cases h : p.1.1.1 = 0
    · refine hlocal _ σ (s, p) (!s, localOtherEnd p) hy
        ((G.flagEquiv_otherEnd_inner f (by rw [hy]; exact h)).trans (by rw [hy])) ?_
      exact ⟨fun h0 => absurd rfl h0, fun _ => (flagSupport_otherEnd _ _ p h).1,
        fun _ => (flagSupport_otherEnd _ _ p h).2, fun _ => (localOtherEnd_spec _ _ p h).2.2⟩
    · exact G.agree_otherEnd_leg hr f (by rw [hy]; exact h)
  | succ k =>
    refine hlocal _ σ (s, p) (s, localChange (G.pos σ) k p) hy
      ((G.flagEquiv_change_succ f k).trans (by rw [hy])) ?_
    have hcong : ∀ q : LocalFlag, flagFace (G.pos σ) s q = flagFace (G.pos σ) s p →
        flagSupport (G.pos σ) s q = flagSupport (G.pos σ) s p := fun q e => by
      simp only [flagSupport, e]
    have hpair : ∀ q : LocalFlag, facePair (G.pos σ) s q.1.1 = facePair (G.pos σ) s p.1.1 →
        flagPair (G.pos σ) s q = flagPair (G.pos σ) s p := fun q e => by
      simp only [flagPair, e]
    fin_cases k
    · exact ⟨fun _ => rfl, fun h1 => absurd rfl h1,
        fun _ => hpair _ (localOtherEdge_spec _ _ p).2.1,
        fun _ => (localOtherEdge_spec _ _ p).2.2⟩
    · exact ⟨fun _ => rfl, fun _ => hcong _ (localOtherCell_spec _ _ p).1,
        fun h2 => absurd rfl h2, fun _ => (localOtherCell_spec _ _ p).2.2⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h3 => absurd rfl h3⟩

end

end LatticeConjectures.DualCellulation.Gluing
