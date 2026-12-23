/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Isomorphisms of unions of marks

An isomorphism out of the mark of a disjoint union is given on the two pieces.  So isomorphisms of
the pieces give one of the unions, exchanging the pieces and changing the brackets are
isomorphisms, and an empty piece may be dropped; the bijections of the colourings are the expected
ones.

## Main definitions

* `HQFT.StateSum.Mark.isoOfUnion`: an isomorphism given on the pieces.
* `HQFT.StateSum.Mark.Iso.union`, `HQFT.StateSum.Mark.unionSwap`, `HQFT.StateSum.Mark.unionAssoc`,
  `HQFT.StateSum.Mark.unionEmpty`: the isomorphisms of unions.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L P : XManifold.{u} X x 2}

/-- A point of the realisation of a union has the coordinates of a point of one of the pieces. -/
theorem Mark.union_realization_cases (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N)
    (y : (a.union D b).T.complex.stdRealization) :
    (∃ z : a.T.complex.stdRealization, ∀ v, y.1 (a.unionInl D b v) = z.1 v) ∨
      ∃ z : b.T.complex.stdRealization, ∀ v, y.1 (a.unionInr D b v) = z.1 v := by
  obtain ⟨q, rfl⟩ := (a.T.bijective_sumRealizationMap b.T).2 y
  rcases q with z | z
  · exact Or.inl ⟨z, fun v => Fin.append_left (z.1) 0 v⟩
  · exact Or.inr ⟨z, fun v => Fin.append_right 0 (z.1) v⟩

/-- An isomorphism out of a union of marks, given on the two pieces. -/
def Mark.isoOfUnion {D : M.DisjointUnion N L} {a : Mark x M} {b : Mark x N} {f : L.XHomeomorph P}
    {m : Mark x P} (e : Fin (a.union D b).T.numVertices ≃ Fin m.T.numVertices)
    (hlt₁ : ∀ u v, u < v → {u, v} ∈ a.T.faces → e (a.unionInl D b u) < e (a.unionInl D b v))
    (hlt₂ : ∀ u v, u < v → {u, v} ∈ b.T.faces → e (a.unionInr D b u) < e (a.unionInr D b v))
    (hfaces : ∀ s, s ∈ m.T.faces ↔ (∃ t ∈ a.T.faces, t.image (e ∘ a.unionInl D b) = s) ∨
      ∃ t ∈ b.T.faces, t.image (e ∘ a.unionInr D b) = s)
    (happly₁ : ∀ (y : a.T.complex.stdRealization) (y' : m.T.complex.stdRealization),
      (∀ v, y'.1 (e (a.unionInl D b v)) = y.1 v) →
        m.T.toHomeomorph y' = f.toDiffeomorph (D.i (a.T.toHomeomorph y)))
    (happly₂ : ∀ (y : b.T.complex.stdRealization) (y' : m.T.complex.stdRealization),
      (∀ v, y'.1 (e (a.unionInr D b v)) = y.1 v) →
        m.T.toHomeomorph y' = f.toDiffeomorph (D.j (b.T.toHomeomorph y)))
    (hpath₁ : ∀ v, ∃ h : M.charMap (a.T.vertex v) =
        P.charMap (m.T.vertex (e (a.unionInl D b v))),
      ((m.path (e (a.unionInl D b v))).cast h rfl).Homotopic (a.path v))
    (hpath₂ : ∀ v, ∃ h : N.charMap (b.T.vertex v) =
        P.charMap (m.T.vertex (e (a.unionInr D b v))),
      ((m.path (e (a.unionInr D b v))).cast h rfl).Homotopic (b.path v)) :
    Mark.Iso f (a.union D b) m where
  e := e
  lt u v huv h := by
    obtain ⟨e' | e', he⟩ := (a.bijective_unionEdge D b).2 ⟨(u, v), huv, h⟩
    · have h₁ : a.unionInl D b e'.1.1 = u := congrArg (fun p => p.1.1) he
      have h₂ : a.unionInl D b e'.1.2 = v := congrArg (fun p => p.1.2) he
      rw [← h₁, ← h₂]
      exact hlt₁ _ _ e'.2.1 e'.2.2
    · have h₁ : a.unionInr D b e'.1.1 = u := congrArg (fun p => p.1.1) he
      have h₂ : a.unionInr D b e'.1.2 = v := congrArg (fun p => p.1.2) he
      rw [← h₁, ← h₂]
      exact hlt₂ _ _ e'.2.1 e'.2.2
  mem_iff s := by
    rw [hfaces, a.mem_union_faces D b]
    simp only [← Finset.image_image, (Finset.image_injective e.injective).eq_iff]
  apply y y' h := by
    rcases Mark.union_realization_cases D a b y with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [happly₁ z y' fun v => (h _).trans (hz v)]
      exact congrArg f.toDiffeomorph (unionTriangulation_apply_inl D a b z y hz).symm
    · rw [happly₂ z y' fun v => (h _).trans (hz v)]
      exact congrArg f.toDiffeomorph (unionTriangulation_apply_inr D a b z y hz).symm
  path v := by
    rcases a.union_vertex_cases D b v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨h, hp⟩ := hpath₁ w
      obtain ⟨h', hq⟩ := a.union_path_inl D b w
      exact ⟨h'.symm.trans h, homotopic_cast_trans hp (homotopic_cast_symm hq)⟩
    · obtain ⟨h, hp⟩ := hpath₂ w
      obtain ⟨h', hq⟩ := a.union_path_inr D b w
      exact ⟨h'.symm.trans h, homotopic_cast_trans hp (homotopic_cast_symm hq)⟩

section Congr

variable {M' N' L' : XManifold.{u} X x 2} (D : M.DisjointUnion N L)
  (D' : M'.DisjointUnion N' L') {a : Mark x M} {b : Mark x N} {a' : Mark x M'} {b' : Mark x N'}

/-- The renaming of the vertices of a union given by renamings of the pieces. -/
def Mark.unionCongrEquiv (ea : Fin a.T.numVertices ≃ Fin a'.T.numVertices)
    (eb : Fin b.T.numVertices ≃ Fin b'.T.numVertices) :
    Fin (a.union D b).T.numVertices ≃ Fin (a'.union D' b').T.numVertices :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr ea eb).trans finSumFinEquiv)

/-- The renaming of a union on the first piece. -/
theorem Mark.unionCongrEquiv_inl (ea : Fin a.T.numVertices ≃ Fin a'.T.numVertices)
    (eb : Fin b.T.numVertices ≃ Fin b'.T.numVertices) (v : Fin a.T.numVertices) :
    Mark.unionCongrEquiv D D' ea eb (a.unionInl D b v) = a'.unionInl D' b' (ea v) := by
  show finSumFinEquiv (Equiv.sumCongr ea eb (finSumFinEquiv.symm (Fin.castAdd _ v))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The renaming of a union on the second piece. -/
theorem Mark.unionCongrEquiv_inr (ea : Fin a.T.numVertices ≃ Fin a'.T.numVertices)
    (eb : Fin b.T.numVertices ≃ Fin b'.T.numVertices) (v : Fin b.T.numVertices) :
    Mark.unionCongrEquiv D D' ea eb (a.unionInr D b v) = a'.unionInr D' b' (eb v) := by
  show finSumFinEquiv (Equiv.sumCongr ea eb (finSumFinEquiv.symm (Fin.natAdd _ v))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

variable {D D'} {f : M.XHomeomorph M'} {g : N.XHomeomorph N'}

/-- Isomorphisms of marks of the pieces give one of the unions. -/
def Mark.Iso.union (h : L.XHomeomorph L')
    (hi : ∀ p, h.toDiffeomorph (D.i p) = D'.i (f.toDiffeomorph p))
    (hj : ∀ p, h.toDiffeomorph (D.j p) = D'.j (g.toDiffeomorph p))
    (i : Mark.Iso f a a') (j : Mark.Iso g b b') :
    Mark.Iso h (a.union D b) (a'.union D' b') :=
  Mark.isoOfUnion (Mark.unionCongrEquiv D D' i.e j.e)
    (fun u v huv hf => by
      rw [Mark.unionCongrEquiv_inl, Mark.unionCongrEquiv_inl]
      exact a'.strictMono_unionInl D' b' (i.lt u v huv hf))
    (fun u v huv hf => by
      rw [Mark.unionCongrEquiv_inr, Mark.unionCongrEquiv_inr]
      exact a'.strictMono_unionInr D' b' (j.lt u v huv hf))
    (fun s => by
      have h₁ : ∀ t : Finset (Fin a.T.numVertices), (t.image i.e).image (a'.unionInl D' b') =
          t.image (Mark.unionCongrEquiv D D' i.e j.e ∘ a.unionInl D b) := fun t => by
        rw [Finset.image_image]
        exact Finset.image_congr fun v _ => (Mark.unionCongrEquiv_inl D D' i.e j.e v).symm
      have h₂ : ∀ t : Finset (Fin b.T.numVertices), (t.image j.e).image (a'.unionInr D' b') =
          t.image (Mark.unionCongrEquiv D D' i.e j.e ∘ a.unionInr D b) := fun t => by
        rw [Finset.image_image]
        exact Finset.image_congr fun v _ => (Mark.unionCongrEquiv_inr D D' i.e j.e v).symm
      rw [a'.mem_union_faces D' b']
      refine or_congr ?_ ?_
      · constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨t, rfl⟩ : ∃ t', Finset.image i.e t' = t :=
            ⟨t.image i.e.symm, by simp [Finset.image_image]⟩
          exact ⟨t, (i.mem_iff t).1 ht, (h₁ t).symm⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.image i.e, (i.mem_iff t).2 ht, h₁ t⟩
      · constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨t, rfl⟩ : ∃ t', Finset.image j.e t' = t :=
            ⟨t.image j.e.symm, by simp [Finset.image_image]⟩
          exact ⟨t, (j.mem_iff t).1 ht, (h₂ t).symm⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t.image j.e, (j.mem_iff t).2 ht, h₂ t⟩)
    (fun y y' hy => by
      obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization i.e.injective
        (fun s hs => (i.mem_iff s).2 hs) y
      have hz' : ∀ v, z.1 (i.e v) = y.1 v := fun v => by
        rw [hz]
        exact i.e.injective.extend_apply _ _ v
      refine (unionTriangulation_apply_inl D' a' b' z y' fun w => ?_).trans ?_
      · obtain ⟨v, rfl⟩ := i.e.surjective w
        exact ((congrArg y'.1 (Mark.unionCongrEquiv_inl D D' i.e j.e v).symm).trans (hy v)).trans
          (hz' v).symm
      · rw [i.apply y z hz', hi])
    (fun y y' hy => by
      obtain ⟨z, hz⟩ := exists_extend_mem_stdRealization j.e.injective
        (fun s hs => (j.mem_iff s).2 hs) y
      have hz' : ∀ v, z.1 (j.e v) = y.1 v := fun v => by
        rw [hz]
        exact j.e.injective.extend_apply _ _ v
      refine (unionTriangulation_apply_inr D' a' b' z y' fun w => ?_).trans ?_
      · obtain ⟨v, rfl⟩ := j.e.surjective w
        exact ((congrArg y'.1 (Mark.unionCongrEquiv_inr D D' i.e j.e v).symm).trans (hy v)).trans
          (hz' v).symm
      · rw [j.apply y z hz', hj])
    (fun v => by
      obtain ⟨h₁, hp⟩ := i.path v
      obtain ⟨h₂, hq⟩ := a'.union_path_inl D' b' (i.e v)
      rw [Mark.unionCongrEquiv_inl]
      exact ⟨h₁.trans h₂, homotopic_cast_trans hq hp⟩)
    (fun v => by
      obtain ⟨h₁, hp⟩ := j.path v
      obtain ⟨h₂, hq⟩ := a'.union_path_inr D' b' (j.e v)
      rw [Mark.unionCongrEquiv_inr]
      exact ⟨h₁.trans h₂, homotopic_cast_trans hq hp⟩)

end Congr

section Swap

variable (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L) (a : Mark x M) (b : Mark x N)

/-- The renaming of the vertices that exchanges the pieces of a union. -/
def Mark.swapEquiv : Fin (a.union D b).T.numVertices ≃ Fin (b.union D' a).T.numVertices :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

/-- Exchanging sends the first piece to the second. -/
theorem Mark.swapEquiv_inl (v : Fin a.T.numVertices) :
    Mark.swapEquiv D D' a b (a.unionInl D b v) = b.unionInr D' a v := by
  show finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm (Fin.castAdd _ v))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Exchanging sends the second piece to the first. -/
theorem Mark.swapEquiv_inr (v : Fin b.T.numVertices) :
    Mark.swapEquiv D D' a b (a.unionInr D b v) = b.unionInl D' a v := by
  show finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm (Fin.natAdd _ v))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Exchanging the pieces of a union is an isomorphism of marks. -/
def Mark.unionSwap (hi : ∀ q, D'.i q = D.j q) (hj : ∀ p, D'.j p = D.i p) :
    Mark.Iso (XManifold.XHomeomorph.refl L) (a.union D b) (b.union D' a) :=
  Mark.isoOfUnion (Mark.swapEquiv D D' a b)
    (fun u v huv _ => by
      rw [Mark.swapEquiv_inl, Mark.swapEquiv_inl]
      exact b.strictMono_unionInr D' a huv)
    (fun u v huv _ => by
      rw [Mark.swapEquiv_inr, Mark.swapEquiv_inr]
      exact b.strictMono_unionInl D' a huv)
    (fun s => by
      rw [b.mem_union_faces D' a, or_comm]
      refine or_congr (exists_congr fun t => and_congr_right fun _ => ?_)
        (exists_congr fun t => and_congr_right fun _ => ?_)
      · rw [show t.image (Mark.swapEquiv D D' a b ∘ a.unionInl D b) = t.image (b.unionInr D' a)
          from Finset.image_congr fun v _ => Mark.swapEquiv_inl D D' a b v]
      · rw [show t.image (Mark.swapEquiv D D' a b ∘ a.unionInr D b) = t.image (b.unionInl D' a)
          from Finset.image_congr fun v _ => Mark.swapEquiv_inr D D' a b v])
    (fun y y' hy => (unionTriangulation_apply_inr D' b a y y' fun v =>
      (congrArg y'.1 (Mark.swapEquiv_inl D D' a b v).symm).trans (hy v)).trans (hj _))
    (fun y y' hy => (unionTriangulation_apply_inl D' b a y y' fun v =>
      (congrArg y'.1 (Mark.swapEquiv_inr D D' a b v).symm).trans (hy v)).trans (hi _))
    (fun v => by
      rw [Mark.swapEquiv_inl]
      exact b.union_path_inr D' a v)
    (fun v => by
      rw [Mark.swapEquiv_inr]
      exact b.union_path_inl D' a v)

end Swap

/-- A mark of an empty surface has no vertices. -/
theorem Mark.isEmpty_vertices [IsEmpty N.M] (b : Mark x N) : IsEmpty (Fin b.T.numVertices) :=
  ⟨fun v => IsEmpty.false (b.T.vertex v)⟩

/-- An empty piece of a union may be dropped. -/
def Mark.unionEmpty (D : M.DisjointUnion N L) [IsEmpty N.M] (f : M.XHomeomorph L)
    (hf : ∀ p, f.toDiffeomorph p = D.i p) (a : Mark x M) (b : Mark x N) :
    Mark.Iso f a (a.union D b) where
  e := Equiv.ofBijective (a.unionInl D b)
    ⟨(a.strictMono_unionInl D b).injective, fun v => by
      rcases a.union_vertex_cases D b v with h | ⟨w, -⟩
      · exact h
      · exact b.isEmpty_vertices.elim w⟩
  lt _ _ h _ := a.strictMono_unionInl D b h
  mem_iff s := by
    refine ⟨fun h => ?_, fun h => a.image_unionInl_mem D b h⟩
    rcases (a.mem_union_faces D b).1 h with ⟨t, ht, hts⟩ | ⟨t, ht, -⟩
    · rwa [← Finset.image_injective (a.strictMono_unionInl D b).injective hts]
    · exact b.isEmpty_vertices.elim (b.T.nonempty_of_mem t ht).choose
  apply y y' h := (unionTriangulation_apply_inl D a b y y' h).trans (hf _).symm
  path v := a.union_path_inl D b v

section Assoc

variable {Q R' : XManifold.{u} X x 2} (D₁ : M.DisjointUnion N Q) (D₂ : Q.DisjointUnion P L)
  (E₁ : N.DisjointUnion P R') (E₂ : M.DisjointUnion R' L)
  (h₁ : ∀ p, D₂.i (D₁.i p) = E₂.i p) (h₂ : ∀ p, D₂.i (D₁.j p) = E₂.j (E₁.i p))
  (h₃ : ∀ p, D₂.j p = E₂.j (E₁.j p)) (a : Mark x M) (b : Mark x N) (c : Mark x P)

/-- The renaming of the vertices that changes the brackets of a union. -/
def Mark.assocEquiv :
    Fin ((a.union D₁ b).union D₂ c).T.numVertices ≃
      Fin (a.union E₂ (b.union E₁ c)).T.numVertices :=
  finCongr (Nat.add_assoc _ _ _)

/-- Changing the brackets keeps the vertices of the first of three pieces. -/
theorem Mark.assocEquiv_first (v : Fin a.T.numVertices) :
    Mark.assocEquiv D₁ D₂ E₁ E₂ a b c
        ((a.union D₁ b).unionInl D₂ c (a.unionInl D₁ b v)) =
      a.unionInl E₂ (b.union E₁ c) v :=
  Fin.ext rfl

/-- Changing the brackets keeps the vertices of the second of three pieces. -/
theorem Mark.assocEquiv_second (v : Fin b.T.numVertices) :
    Mark.assocEquiv D₁ D₂ E₁ E₂ a b c
        ((a.union D₁ b).unionInl D₂ c (a.unionInr D₁ b v)) =
      a.unionInr E₂ (b.union E₁ c) (b.unionInl E₁ c v) :=
  Fin.ext rfl

/-- Changing the brackets keeps the vertices of the third of three pieces. -/
theorem Mark.assocEquiv_third (v : Fin c.T.numVertices) :
    Mark.assocEquiv D₁ D₂ E₁ E₂ a b c ((a.union D₁ b).unionInr D₂ c v) =
      a.unionInr E₂ (b.union E₁ c) (b.unionInr E₁ c v) :=
  Fin.ext (Nat.add_assoc _ _ _)

/-- Changing the brackets of a union is an isomorphism of marks. -/
def Mark.unionAssoc :
    Mark.Iso (XManifold.XHomeomorph.refl L) ((a.union D₁ b).union D₂ c)
      (a.union E₂ (b.union E₁ c)) :=
  Mark.isoOfUnion (Mark.assocEquiv D₁ D₂ E₁ E₂ a b c)
    (fun u v huv _ => huv) (fun u v huv _ => Nat.add_lt_add_left huv _)
    (fun s => by
      simp only [a.mem_union_faces, b.mem_union_faces]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩)
        · refine Or.inl ⟨t.image (a.unionInl D₁ b), Or.inl ⟨t, ht, rfl⟩, ?_⟩
          rw [Finset.image_image]
          exact Finset.image_congr fun v _ => Mark.assocEquiv_first D₁ D₂ E₁ E₂ a b c v
        · refine Or.inl ⟨r.image (a.unionInr D₁ b), Or.inr ⟨r, hr, rfl⟩, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun v _ => Mark.assocEquiv_second D₁ D₂ E₁ E₂ a b c v
        · refine Or.inr ⟨r, hr, ?_⟩
          rw [Finset.image_image]
          exact Finset.image_congr fun v _ => Mark.assocEquiv_third D₁ D₂ E₁ E₂ a b c v
      · rintro (⟨t, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩, rfl⟩ | ⟨r, hr, rfl⟩)
        · refine Or.inl ⟨r, hr, ?_⟩
          rw [Finset.image_image]
          exact Finset.image_congr fun v _ => (Mark.assocEquiv_first D₁ D₂ E₁ E₂ a b c v).symm
        · refine Or.inr ⟨r.image (b.unionInl E₁ c), Or.inl ⟨r, hr, rfl⟩, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun v _ => (Mark.assocEquiv_second D₁ D₂ E₁ E₂ a b c v).symm
        · refine Or.inr ⟨r.image (b.unionInr E₁ c), Or.inr ⟨r, hr, rfl⟩, ?_⟩
          rw [Finset.image_image]
          exact Finset.image_congr fun v _ => (Mark.assocEquiv_third D₁ D₂ E₁ E₂ a b c v).symm)
    (fun y y' hy => by
      rcases Mark.union_realization_cases D₁ a b y with ⟨z, hz⟩ | ⟨z, hz⟩
      · refine (unionTriangulation_apply_inl E₂ a (b.union E₁ c) z y' fun v => ?_).trans ?_
        · exact (congrArg y'.1 (Mark.assocEquiv_first D₁ D₂ E₁ E₂ a b c v).symm).trans
            ((hy _).trans (hz v))
        · exact (h₁ _).symm.trans
            (congrArg D₂.i (unionTriangulation_apply_inl D₁ a b z y hz).symm)
      · obtain ⟨q, hq⟩ := exists_extend_mem_stdRealization
          (T := b.T) (T' := (b.union E₁ c).T) (b.strictMono_unionInl E₁ c).injective
          (fun s hs => b.image_unionInl_mem E₁ c hs) z
        have hq' : ∀ v, q.1 (b.unionInl E₁ c v) = z.1 v := fun v => by
          rw [hq]
          exact (b.strictMono_unionInl E₁ c).injective.extend_apply _ _ v
        refine (unionTriangulation_apply_inr E₂ a (b.union E₁ c) q y' fun w => ?_).trans ?_
        · rcases b.union_vertex_cases E₁ c w with ⟨v, rfl⟩ | ⟨v, rfl⟩
          · rw [hq', ← hz v, ← hy (a.unionInr D₁ b v), Mark.assocEquiv_second]
            rfl
          · rw [hq, Function.extend_apply' _ _ _
              fun ⟨v', hv'⟩ => b.unionInl_ne_unionInr E₁ c v' v hv']
            refine apply_eq_zero_of_sum_eq_one y'
              ((Mark.assocEquiv D₁ D₂ E₁ E₂ a b c).injective.comp
                ((a.union D₁ b).strictMono_unionInl D₂ c).injective) ?_ fun p hp => ?_
            · obtain ⟨s', -, hys'⟩ := Set.mem_iUnion₂.1 y.2
              exact (Finset.sum_congr rfl fun w _ => hy w).trans hys'.1.2
            · exact (a.union D₁ b).unionInl_ne_unionInr D₂ c p v ((Equiv.injective _)
                (hp.trans (Mark.assocEquiv_third D₁ D₂ E₁ E₂ a b c v).symm))
        · exact (congrArg E₂.j (unionTriangulation_apply_inl E₁ b c z q hq')).trans
            ((h₂ _).symm.trans
              (congrArg D₂.i (unionTriangulation_apply_inr D₁ a b z y hz).symm)))
    (fun y y' hy => by
      obtain ⟨q, hq⟩ := exists_extend_mem_stdRealization
        (T := c.T) (T' := (b.union E₁ c).T) (b.strictMono_unionInr E₁ c).injective
        (fun s hs => b.image_unionInr_mem E₁ c hs) y
      have hq' : ∀ v, q.1 (b.unionInr E₁ c v) = y.1 v := fun v => by
        rw [hq]
        exact (b.strictMono_unionInr E₁ c).injective.extend_apply _ _ v
      refine (unionTriangulation_apply_inr E₂ a (b.union E₁ c) q y' fun w => ?_).trans ?_
      · rcases b.union_vertex_cases E₁ c w with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · rw [hq, Function.extend_apply' _ _ _
            fun ⟨v', hv'⟩ => b.unionInl_ne_unionInr E₁ c v v' hv'.symm]
          refine apply_eq_zero_of_sum_eq_one y'
            ((Mark.assocEquiv D₁ D₂ E₁ E₂ a b c).injective.comp
              ((a.union D₁ b).strictMono_unionInr D₂ c).injective) ?_ fun p hp => ?_
          · obtain ⟨s', -, hys'⟩ := Set.mem_iUnion₂.1 y.2
            exact (Finset.sum_congr rfl fun w _ => hy w).trans hys'.1.2
          · exact (a.union D₁ b).unionInl_ne_unionInr D₂ c _ p ((Equiv.injective _)
              ((Mark.assocEquiv_second D₁ D₂ E₁ E₂ a b c v).trans hp.symm))
        · rw [hq', ← hy v, Mark.assocEquiv_third]
          rfl
      · exact (congrArg E₂.j (unionTriangulation_apply_inr E₁ b c y q hq')).trans (h₃ _).symm)
    (fun v => by
      rcases a.union_vertex_cases D₁ b v with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨k₁, hk₁⟩ := a.union_path_inl D₁ b w
        obtain ⟨k₂, hk₂⟩ := a.union_path_inl E₂ (b.union E₁ c) w
        rw [Mark.assocEquiv_first]
        exact ⟨k₁.symm.trans k₂, homotopic_cast_trans hk₂ (homotopic_cast_symm hk₁)⟩
      · obtain ⟨k₁, hk₁⟩ := a.union_path_inr D₁ b w
        obtain ⟨k₂, hk₂⟩ := b.union_path_inl E₁ c w
        obtain ⟨k₃, hk₃⟩ := a.union_path_inr E₂ (b.union E₁ c) (b.unionInl E₁ c w)
        rw [Mark.assocEquiv_second]
        exact ⟨k₁.symm.trans (k₂.trans k₃), homotopic_cast_trans
          (homotopic_cast_trans hk₃ hk₂) (homotopic_cast_symm hk₁)⟩)
    (fun v => by
      obtain ⟨k₂, hk₂⟩ := b.union_path_inr E₁ c v
      obtain ⟨k₃, hk₃⟩ := a.union_path_inr E₂ (b.union E₁ c) (b.unionInr E₁ c v)
      rw [Mark.assocEquiv_third]
      exact ⟨k₂.trans k₃, homotopic_cast_trans hk₃ hk₂⟩)

end Assoc

end HQFT.StateSum

end
