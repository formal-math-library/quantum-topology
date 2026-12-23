import Canon.Lemmas.Manifold3.KKT.Stokes.FaceExchange
import Canon.Published3.ConfigurationSpace.CollisionFace

/-!
# The faces of the compactified configuration space

The proofs describe what happens at the boundary of the space of configurations of points by a
division of the points and `∞` into blocks.  The official faces of codimension one are the divisions
with one block of more than one member, which consists of the points that come together.

## Main results

* `Published3.Links.CollisionFace.existsUnique_hasBlocks`: the division of a face.
* `Published3.Links.CollisionFace.existsUnique_face_iff`: the divisions that belong to a face.
* `Published3.Links.CollisionFace.isPairFace_iff`: the principal faces.
* `Published3.Links.CollisionFace.isFullFace_iff`: the anomalous face.
-/

open Manifold3.KKT

namespace Published3.Links.CollisionFace

variable {m : ℕ} {ι : Type*} {cl : Option (Fin m) → ι} {f : BlockMap cl} {F : CollisionFace (Fin m)}

/-- Two points are in one block of `f` exactly when they are equal or come together in the face
`F`. -/
def HasBlocks (f : BlockMap cl) (F : CollisionFace (Fin m)) : Prop :=
  ∀ a b, f.first a = f.first b ↔ a = b ∨ a ∈ F.colliding ∧ b ∈ F.colliding

/-- **The division into blocks of a face** exists and is unique, if the points that come together
lie in one cluster. -/
theorem existsUnique_hasBlocks (h : ∀ a ∈ F.colliding, ∀ b ∈ F.colliding, cl a = cl b) :
    ∃! f : BlockMap cl, HasBlocks f F :=
  BlockMap.exists_of_setoid
    { r := fun a b => a = b ∨ a ∈ F.colliding ∧ b ∈ F.colliding
      iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, by
        rintro a b c (rfl | h) (rfl | h')
        · exact Or.inl rfl
        · exact Or.inr h'
        · exact Or.inr h
        · exact Or.inr ⟨h.1, h'.2⟩⟩ } fun a b hab => by
    rcases hab with rfl | hab
    · rfl
    · exact h a hab.1 b hab.2

/-- A point and the first member of its block are equal or come together in the face. -/
theorem HasBlocks.first (h : HasBlocks f F) (a : Option (Fin m)) :
    f.first a = a ∨ f.first a ∈ F.colliding ∧ a ∈ F.colliding :=
  (h _ _).1 (f.idem a)

/-- **The face of a division into blocks** exists exactly when one block and no other has more than
one member, and then it is unique. -/
theorem existsUnique_face_iff : (∃! F : CollisionFace (Fin m), HasBlocks f F) ↔
    f.Nontrivial ∧ ∀ a b, f.first a ≠ a → f.first b ≠ b → f.first a = f.first b := by
  constructor
  · rintro ⟨F, h, -⟩
    refine ⟨?_, fun a b ha hb => (h _ _).2 (.inr ⟨((h.first a).resolve_left ha).2,
      ((h.first b).resolve_left hb).2⟩)⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 F.one_lt_card
    by_contra hn
    simp only [BlockMap.Nontrivial, not_exists, not_not] at hn
    exact hab ((hn a).symm.trans (((h a b).2 (.inr ⟨ha, hb⟩)).trans (hn b)))
  · rintro ⟨⟨a, ha⟩, h1⟩
    have hone {x y} (hxy : f.first x = f.first y) (hne : x ≠ y) : f.first x = f.first a := by
      by_cases hx : f.first x = x
      · exact hxy.trans (h1 y a (fun hy => hne (hx.symm.trans (hxy.trans hy))) ha)
      · exact h1 x a hx ha
    let F : CollisionFace (Fin m) := ⟨Finset.univ.filter fun x => f.first x = f.first a,
      Finset.one_lt_card.2 ⟨a, by simp, f.first a, by simp [f.idem], ha.symm⟩⟩
    have hF : ∀ x, x ∈ F.colliding ↔ f.first x = f.first a := fun x => by simp [F]
    refine ⟨F, fun x y => ⟨fun hxy => ?_, ?_⟩, fun F' h =>
      CollisionFace.ext (Finset.ext fun b => ?_)⟩
    · by_cases hne : x = y
      · exact .inl hne
      · exact .inr ⟨(hF x).2 (hone hxy hne), (hF y).2 (hone hxy.symm (Ne.symm hne))⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · exact ((hF x).1 hx).trans ((hF y).1 hy).symm
    · rw [hF]
      constructor
      · intro hb
        obtain ⟨c, hc, hne⟩ := F'.colliding.exists_mem_ne F'.one_lt_card b
        exact hone ((h b c).2 (.inr ⟨hb, hc⟩)) hne.symm
      · intro hb
        rcases (h b a).1 hb with rfl | hb'
        · exact ((h.first b).resolve_left ha).2
        · exact hb'.1

/-- **Principal faces.**  The block of the points `v` and `w`, of which `v` is the first, is the
only one with more than one member exactly when the face is the official principal face of `v`
and `w`. -/
theorem isPairFace_iff (h : HasBlocks f F) {v w : Fin m} :
    f.IsPairFace v w ↔ v < w ∧ F.IsPrincipal v w := by
  constructor
  · rintro ⟨hne, h1, h2⟩
    have hvw : v < w := by
      have h3 := f.least (some w)
      rw [h1] at h3
      exact lt_of_le_of_ne (Nat.le_of_add_le_add_right h3) hne
    refine ⟨hvw, fun a => ?_⟩
    have hv : f.first (some v) = some v := by rw [← h1, f.idem]
    obtain ⟨hv', hw'⟩ := ((h _ _).1 (hv.trans h1.symm)).resolve_left fun e =>
      hvw.ne (Option.some_inj.1 e)
    refine ⟨fun ha => ?_, by rintro (rfl | rfl) <;> assumption⟩
    by_cases haw : f.first a = a
    · exact Or.inl (haw.symm.trans (((h _ _).2 (Or.inr ⟨ha, hw'⟩)).trans h1))
    · exact Or.inr (h2 a haw)
  · rintro ⟨hvw, hF⟩
    have hv := (hF (some v)).2 (Or.inl rfl)
    have hw := (hF (some w)).2 (Or.inr rfl)
    have hfirst : f.first (some w) = some v := by
      rcases h.first (some w) with e | ⟨e, -⟩
      · have h1 := f.least (some v)
        rw [(h _ _).2 (Or.inr ⟨hv, hw⟩), e] at h1
        exact absurd (Nat.le_of_add_le_add_right h1) (not_le.2 hvw)
      · refine ((hF _).1 e).resolve_right fun e => ?_
        have h1 := f.least (some v)
        rw [(h _ _).2 (Or.inr ⟨hv, hw⟩), e] at h1
        exact absurd (Nat.le_of_add_le_add_right h1) (not_le.2 hvw)
    refine ⟨hvw.ne, hfirst, fun a ha => ?_⟩
    have ha' := ((h.first a).resolve_left ha).2
    refine ((hF a).1 ha').resolve_left ?_
    rintro rfl
    exact ha (((h _ _).2 (Or.inr ⟨hv, hw⟩)).trans hfirst)

/-- **The anomalous face.**  All points except `∞` make up one block exactly when the face is the
official anomalous face. -/
theorem isFullFace_iff (h : HasBlocks f F) : f.IsFullFace ↔ F.IsAnomalous := by
  constructor
  · rintro ⟨v, hv⟩
    have hnone : none ∉ F.colliding := fun h0 => by
      obtain ⟨a, ha, hne⟩ := F.colliding.exists_mem_ne F.one_lt_card none
      obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 hne
      have h1 := (h _ _).2 (Or.inr ⟨h0, ha⟩)
      rw [f.first_none, hv] at h1
      exact Option.some_ne_none v h1.symm
    intro a
    refine ⟨fun ha => ne_of_mem_of_not_mem ha hnone, fun ha => ?_⟩
    obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨b, hb, hne⟩ := F.colliding.exists_mem_ne F.one_lt_card (some u)
    obtain ⟨w, rfl⟩ := Option.ne_none_iff_exists'.1 (ne_of_mem_of_not_mem hb hnone)
    exact (((h _ _).1 ((hv u).trans (hv w).symm)).resolve_left hne.symm).1
  · intro hF
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.zero_lt_one.trans F.one_lt_card)
    obtain ⟨u, rfl⟩ := Option.ne_none_iff_exists'.1 ((hF a).1 ha)
    have hmem : f.first (some u) ∈ F.colliding := by
      rcases h.first (some u) with e | e
      · rwa [e]
      · exact e.1
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((hF _).1 hmem)
    exact ⟨v, fun w => ((h _ _).2 (Or.inr ⟨(hF _).2 (Option.some_ne_none w), ha⟩)).trans hv⟩

end Published3.Links.CollisionFace
