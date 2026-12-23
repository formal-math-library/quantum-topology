import Canon.Lemmas.InfinityCat.LeftAnodyne
import Canon.Lemmas.InfinityCat.TwistedArrow.ToggleAnodyne

/-!
# Left anodyne subcomplexes by toggling a vertex

Let `Y` be a simplicial set with a monomorphism to a simplex `Δ[N]`, so that a nondegenerate
simplex of `Y` is a set of vertices.  If the nondegenerate simplices outside a subcomplex of `Y`
are paired by toggling a vertex which is never the last one, in a well-founded way, then the
inclusion of the subcomplex is left anodyne.

Unlike `SSet.Toggle`, the ambient simplicial set need not be a simplex and the toggled vertex may
be the first one.

## Main results

* `SSet.LeftToggle.leftAnodyne`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

open stdSimplex

variable {Y : SSet.{u}} {N : ℕ} (φ : Y ⟶ Δ[N])

/-- The vertex set in `Δ[N]` of a simplex of `Y`. -/
def imageVertexSet {d : ℕ} (y : Y _⦋d⦌) : Finset (Fin (N + 1)) :=
  vertexSet (φ.app _ y)

/-- Toggle data for a subcomplex `A` of a simplicial set `Y` inside `Δ[N]`: the vertex sets
`Missing` of the nondegenerate simplices outside `A`, a vertex `pivot s` that can be added to or
removed from a missing set without leaving the missing sets or changing the pivot and that is
never last, and a rank that decreases along the faces of a set with its pivot added. -/
structure LeftToggle (A : Y.Subcomplex) where
  /-- the vertex sets of the missing simplices -/
  Missing : Finset (Fin (N + 1)) → Prop
  /-- the toggled vertex -/
  pivot : Finset (Fin (N + 1)) → Fin (N + 1)
  /-- the rank -/
  rank : Finset (Fin (N + 1)) → ℕ
  missing_iff : ∀ {d : ℕ} (y : Y _⦋d⦌), y ∈ Y.nonDegenerate d →
    (Missing (imageVertexSet φ y) ↔ y ∉ A.obj _)
  exists_simplex : ∀ {s}, Missing s → ∀ {d : ℕ}, s.card = d + 1 →
    ∃ y : Y _⦋d⦌, y ∈ Y.nonDegenerate d ∧ imageVertexSet φ y = s
  insert_mem : ∀ {s}, Missing s → pivot s ∉ s →
    Missing (insert (pivot s) s) ∧ pivot (insert (pivot s) s) = pivot s
  erase_mem : ∀ {s}, Missing s → pivot s ∈ s →
    Missing (s.erase (pivot s)) ∧ pivot (s.erase (pivot s)) = pivot s
  exists_gt : ∀ {s}, Missing s → ∃ j ∈ s, pivot s < j
  rank_lt : ∀ {s t}, Missing s → Missing t → pivot s ∉ s → pivot t ∉ t → s ≠ t →
    s.card = t.card → s ⊆ insert (pivot t) t → rank s < rank t

namespace LeftToggle

variable {φ} [Mono φ] {A : Y.Subcomplex} (T : LeftToggle φ A)

omit [Mono φ] in
/-- The vertices of a face are vertices of the simplex. -/
lemma imageVertexSet_δ {d : ℕ} (y : Y _⦋d + 1⦌) (hy : φ.app _ y ∈ (Δ[N] : SSet.{u}).nonDegenerate _)
    (i : Fin (d + 2)) :
    imageVertexSet φ (Y.δ i y) = (imageVertexSet φ y).erase (φ.app _ y i) := by
  rw [imageVertexSet, show φ.app _ (Y.δ i y) = (Δ[N] : SSet.{u}).δ i (φ.app _ y) from
    NatTrans.naturality_apply φ _ y]
  exact vertexSet_δ hy i

/-- Nondegenerate simplices with the same vertices are equal. -/
lemma mk_eq_mk {d d' : ℕ} {x : Y _⦋d⦌} {y : Y _⦋d'⦌} (hx : x ∈ Y.nonDegenerate d)
    (hy : y ∈ Y.nonDegenerate d') (h : imageVertexSet φ x = imageVertexSet φ y) :
    S.mk x = S.mk y := by
  have e := mk_eq_mk_of_vertexSet_eq ((nonDegenerate_iff_of_mono φ x).2 hx)
    ((nonDegenerate_iff_of_mono φ y).2 hy) h
  obtain rfl : d = d' := congrArg S.dim e
  rw [S.ext_iff'] at e ⊢
  obtain ⟨_, e⟩ := e
  refine ⟨rfl, ?_⟩
  have hinj : Function.Injective (φ.app (op ⦋d⦌)) :=
    (mono_iff_injective _).1 (inferInstanceAs (Mono (φ.app (op ⦋d⦌))))
  exact hinj (by simpa only [S.cast, cast_eq] using! e)

/-- The missing sets without their pivot. -/
abbrev Index := {s : Finset (Fin (N + 1)) // T.Missing s ∧ T.pivot s ∉ s}

variable {T}

omit [Mono φ] in
lemma Index.card_insert (s : T.Index) :
    (insert (T.pivot s.1) s.1).card = s.1.card - 1 + 1 + 1 := by
  obtain ⟨j, hj, -⟩ := T.exists_gt s.2.1
  rw [Finset.card_insert_of_notMem s.2.2]
  have := Finset.card_pos.2 ⟨j, hj⟩
  omega

/-- The simplex with the pivot. -/
noncomputable def Index.simplex (s : T.Index) : Y _⦋s.1.card - 1 + 1⦌ :=
  (T.exists_simplex (T.insert_mem s.2.1 s.2.2).1 s.card_insert).choose

omit [Mono φ] in
lemma Index.simplex_mem (s : T.Index) : s.simplex ∈ Y.nonDegenerate _ :=
  (T.exists_simplex (T.insert_mem s.2.1 s.2.2).1 s.card_insert).choose_spec.1

omit [Mono φ] in
lemma Index.vertexSet_simplex (s : T.Index) :
    imageVertexSet φ s.simplex = insert (T.pivot s.1) s.1 :=
  (T.exists_simplex (T.insert_mem s.2.1 s.2.2).1 s.card_insert).choose_spec.2

omit [Mono φ] in
lemma Index.exists_position (s : T.Index) :
    ∃ i, φ.app _ s.simplex i = T.pivot s.1 :=
  mem_vertexSet.1 (show T.pivot s.1 ∈ imageVertexSet φ s.simplex by
    rw [s.vertexSet_simplex]
    exact Finset.mem_insert_self _ _)

/-- The position of the pivot. -/
noncomputable def Index.position (s : T.Index) : Fin (s.1.card - 1 + 2) :=
  s.exists_position.choose

omit [Mono φ] in
lemma Index.simplex_position (s : T.Index) : φ.app _ s.simplex s.position = T.pivot s.1 :=
  s.exists_position.choose_spec

lemma Index.vertexSet_δ_simplex (s : T.Index) :
    imageVertexSet φ (Y.δ s.position s.simplex) = s.1 := by
  rw [imageVertexSet_δ _ ((nonDegenerate_iff_of_mono φ _).2 s.simplex_mem), s.simplex_position,
    s.vertexSet_simplex, Finset.erase_insert s.2.2]

lemma Index.δ_simplex_mem (s : T.Index) :
    Y.δ s.position s.simplex ∈ Y.nonDegenerate _ :=
  have := Nonsingular.of_mono φ
  nonDegenerate_δ s.simplex_mem _

variable (T)

/-- The pairing core of toggle data. -/
noncomputable def pairingCore : A.PairingCore where
  ι := T.Index
  dim s := s.1.card - 1
  simplex s := s.simplex
  index s := s.position
  nonDegenerate₁ s := s.simplex_mem
  nonDegenerate₂ s := s.δ_simplex_mem
  notMem₁ s := (T.missing_iff _ s.simplex_mem).1
    (s.vertexSet_simplex.symm ▸ (T.insert_mem s.2.1 s.2.2).1)
  notMem₂ s := (T.missing_iff _ s.δ_simplex_mem).1 (s.vertexSet_δ_simplex.symm ▸ s.2.1)
  injective_type₁' {s t} h := by
    have h' : insert (T.pivot s.1) s.1 = insert (T.pivot t.1) t.1 := by
      have := congrArg (fun z : Y.S => imageVertexSet φ z.simplex) h
      simpa only [Index.vertexSet_simplex] using this
    have hp : T.pivot s.1 = T.pivot t.1 := by
      rw [← (T.insert_mem s.2.1 s.2.2).2, h', (T.insert_mem t.2.1 t.2.2).2]
    apply Subtype.ext
    rw [← Finset.erase_insert s.2.2, h', hp, Finset.erase_insert t.2.2]
  injective_type₂' {s t} h := by
    have := congrArg (fun z : Y.S => imageVertexSet φ z.simplex) h
    exact Subtype.ext (s.vertexSet_δ_simplex.symm.trans (this.trans t.vertexSet_δ_simplex))
  type₁_ne_type₂' s t h := by
    have := congrArg (fun z : Y.S => imageVertexSet φ z.simplex) h
    have h' : insert (T.pivot s.1) s.1 = t.1 :=
      s.vertexSet_simplex.symm.trans (this.trans t.vertexSet_δ_simplex)
    refine t.2.2 ?_
    rw [← h', (T.insert_mem s.2.1 s.2.2).2]
    exact Finset.mem_insert_self _ _
  surjective' x := by
    have hx := (T.missing_iff _ x.nonDegenerate).2 x.notMem
    set u := imageVertexSet φ x.simplex with hu
    by_cases hp : T.pivot u ∈ u
    · obtain ⟨h₁, h₂⟩ := T.erase_mem hx hp
      refine ⟨⟨u.erase (T.pivot u), h₁, by rw [h₂]; exact Finset.notMem_erase _ _⟩,
        Or.inl (mk_eq_mk (φ := φ) x.nonDegenerate (Index.simplex_mem _) ?_)⟩
      rw [Index.vertexSet_simplex]
      simp only [h₂, Finset.insert_erase hp, ← hu]
    · refine ⟨⟨u, hx, hp⟩, Or.inr (mk_eq_mk (φ := φ) x.nonDegenerate (Index.δ_simplex_mem _) ?_)⟩
      rw [Index.vertexSet_δ_simplex]

omit [Mono φ] in
lemma index_ne_last (s : T.Index) : s.position ≠ Fin.last _ := fun h => by
  obtain ⟨j, hj, hlt⟩ := T.exists_gt s.2.1
  obtain ⟨l, hl⟩ := mem_vertexSet.1
    (show j ∈ imageVertexSet φ s.simplex by
      rw [s.vertexSet_simplex]; exact Finset.mem_insert_of_mem hj)
  rw [← hl, ← s.simplex_position] at hlt
  have : l ≤ s.position := by rw [h]; exact Fin.le_last l
  exact absurd hlt (not_lt.2 (stdSimplex.monotone_apply (φ.app _ s.simplex) this))

lemma isRegular_pairingCore : T.pairingCore.IsRegular := by
  have := Nonsingular.of_mono φ
  rw [Subcomplex.PairingCore.isRegular_iff_nonempty_weakRankFunction]
  refine ⟨⟨fun s => T.rank s.1, fun {s t} hst hd => ?_⟩⟩
  have hne : s.1 ≠ t.1 := fun h => hst.1 (Subtype.ext h)
  refine T.rank_lt s.2.1 t.2.1 s.2.2 t.2.2 hne ?_ ?_
  · obtain ⟨a, ha, -⟩ := T.exists_gt s.2.1
    obtain ⟨b, hb, -⟩ := T.exists_gt t.2.1
    have := Finset.card_pos.2 ⟨a, ha⟩
    have := Finset.card_pos.2 ⟨b, hb⟩
    have : s.1.card - 1 = t.1.card - 1 := hd
    omega
  · intro j hj
    rw [← s.vertexSet_δ_simplex] at hj
    obtain ⟨l, rfl⟩ := mem_vertexSet.1 hj
    obtain ⟨f, -, hf⟩ := SSet.N.le_iff_exists_mono.1
      (hst.2.le : (T.pairingCore.type₂ s).toN ≤ (T.pairingCore.type₁ t).toN)
    have e : φ.app _ (Y.δ s.position s.simplex) l = φ.app _ t.simplex (f.toOrderHom l) := by
      have h := congrArg (fun z : Y _⦋s.1.card - 1⦌ => φ.app _ z) hf.symm
      exact (congrArg (fun z : (Δ[N] : SSet.{u}) _⦋s.1.card - 1⦌ => z l)
        (h.trans (NatTrans.naturality_apply φ f.op t.simplex)))
    rw [e, ← t.vertexSet_simplex]
    exact mem_vertexSet.2 ⟨_, rfl⟩

include T in
/-- A subcomplex with toggle data is a left anodyne extension. -/
theorem leftAnodyne : SSet.leftAnodyne A.ι := by
  have := T.isRegular_pairingCore
  exact llp_leftFibrations_of_pairing T.pairingCore.pairing
    (T.pairingCore.indexNeLast_pairing T.index_ne_last)

end LeftToggle

end SSet
