/-
Cocycles on complexes of edges and triangles, and the coverings that they determine.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedComplex
import Canon.Published2.SimplicialCocycle

/-!
# Cocycles on complexes of edges and triangles

The proofs give a two-dimensional complex by the set `K` of its edges and triangles.  A labelling of
the edges by a group that is trivial round the triangles is a 1-cocycle of the simplicial complex,
and the lift of the complex along such a labelling is the covering complex of the cocycle.

## Main definitions and results

* `Published2.Links.FinePattern.complex`: the simplicial complex of a set of edges and triangles.
* `Published2.Links.FinePattern.isCocycle_iff`: the cocycles agree.
* `Published2.Links.FinePattern.complex_liftFaces`: the lifted complex is the covering complex.
-/

namespace Published2.Links.FinePattern

open _root_.FinePattern (IsClosedComplex IsCocycle liftFaces isClosedComplex_liftFaces)

/-- The simplicial complex of a set `K` of edges and triangles that contains the sides of its
triangles: its simplices are the points, the edges in `K` and the triangles in `K`. -/
def complex {V : Type*} (K : Set (Finset V)) (hK : IsClosedComplex K) :
    AbstractSimplicialComplex V where
  faces := {s | s.card = 1 ∨ (s.card = 2 ∨ s.card = 3) ∧ s ∈ K}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.card_pos.1 (by rcases hs with h | ⟨h | h, -⟩ <;> omega), fun t hts ht => ?_⟩
    have h1 := Finset.card_pos.2 ht
    have h2 := Finset.card_le_card hts
    rcases hs with h | ⟨h, hs⟩
    · exact Or.inl (by omega)
    by_cases h3 : t.card = s.card
    · obtain rfl := Finset.eq_of_subset_of_card_le hts h3.ge
      exact Or.inr ⟨h, hs⟩
    by_cases h4 : t.card = 1
    · exact Or.inl h4
    · exact Or.inr ⟨Or.inl (by omega), hK s hs (by omega) t hts (by omega)⟩
  singleton_mem v := Or.inl (Finset.card_singleton v)

section Faces

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {hK : IsClosedComplex K} {a b c : V}

/-- Two points of an edge or triangle in `K` span an edge in `K`. -/
theorem pair_mem (hK : IsClosedComplex K) {t : Finset V} (ht : t ∈ K)
    (h3 : t.card = 2 ∨ t.card = 3) (hab : a ≠ b) (ha : a ∈ t) (hb : b ∈ t) : {a, b} ∈ K := by
  have hsub := Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  have h2 := Finset.card_pair hab
  rcases h3 with h | h
  · rwa [Finset.eq_of_subset_of_card_le hsub (by omega)]
  · exact hK t ht h _ hsub h2

/-- The edges of the complex are those in `K`. -/
theorem pair_mem_complex (hab : a ≠ b) : {a, b} ∈ complex K hK ↔ {a, b} ∈ K := by
  have h := Finset.card_pair hab
  change (_ ∨ _ ∧ _) ↔ _
  simp [h]

/-- The triangles of the complex are those in `K`. -/
theorem triple_mem_complex (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {a, b, c} ∈ complex K hK ↔ {a, b, c} ∈ K := by
  have h : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  change (_ ∨ _ ∧ _) ↔ _
  simp [h]

end Faces

variable {V : Type} [DecidableEq V] {K : Set (Finset V)} {hK : IsClosedComplex K}
  {H : Type} [Group H] {ω : V → V → H}

open Classical in
/-- The lattice gauge field with the values of a cocycle on the edges. -/
noncomputable def gauge (hK : IsClosedComplex K) (h : IsCocycle K ω) :
    (complex K hK).LatticeGaugeField H where
  toFun a b := if a ≠ b ∧ {a, b} ∈ K then ω a b else 1
  map_self a := if_neg fun h => h.1 rfl
  map_swap a b := by
    by_cases hab : a ≠ b ∧ {a, b} ∈ K
    · rw [if_pos hab, if_pos ⟨hab.1.symm, Finset.pair_comm a b ▸ hab.2⟩]
      exact eq_inv_of_mul_eq_one_right (h.mul_symm a b hab.1 hab.2)
    · rw [if_neg hab, if_neg, inv_one]
      rwa [ne_comm, Finset.pair_comm]
  map_of_notMem a b hab := if_neg fun h => hab ((pair_mem_complex h.1).2 h.2)

/-- The gauge field has the given values on the edges. -/
theorem gauge_apply (hK : IsClosedComplex K) (h : IsCocycle K ω) {a b : V} (hab : a ≠ b)
    (hK' : {a, b} ∈ K) : gauge hK h a b = ω a b :=
  if_pos ⟨hab, hK'⟩

/-- The official cocycle with the values of a cocycle of the proofs on the edges. -/
noncomputable def ofCocycle (hK : IsClosedComplex K) (h : IsCocycle K ω) :
    SimplicialCocycle (complex K hK) H where
  toLatticeGaugeField := gauge hK h
  isFlat a b c habc := by
    set g := gauge hK h
    change g a b * g b c * g c a = 1
    by_cases hab : a = b
    · subst hab
      rw [g.map_self, one_mul, g.map_swap a c, mul_inv_cancel]
    by_cases hbc : b = c
    · subst hbc
      rw [g.map_self, mul_one, g.map_swap a b, mul_inv_cancel]
    by_cases hac : a = c
    · subst hac
      rw [g.map_self, mul_one, g.map_swap a b, mul_inv_cancel]
    have hmem := (triple_mem_complex hab hac hbc).1 habc
    have hsub {x y : V} := pair_mem (a := x) (b := y) hK hmem
      (Or.inr (Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩))
    rw [gauge_apply hK h hab (hsub hab (by simp) (by simp)),
      gauge_apply hK h hbc (hsub hbc (by simp) (by simp)),
      gauge_apply hK h (Ne.symm hac) (hsub (Ne.symm hac) (by simp) (by simp))]
    exact h.triangle a b c hab hbc hac hmem

/-- **The cocycles agree**, for every set `K` of edges and triangles that contains the sides of its
triangles, and every group: a labelling `ω` is a cocycle in the sense of `FinePattern.IsCocycle`
exactly when it agrees on the edges with an official 1-cocycle of the simplicial complex, and then
with only one. -/
theorem isCocycle_iff (hK : IsClosedComplex K) (ω : V → V → H) :
    IsCocycle K ω ↔ ∃! c : SimplicialCocycle (complex K hK) H,
      ∀ a b, a ≠ b → {a, b} ∈ K → ω a b = c a b := by
  refine ⟨fun h => ⟨ofCocycle hK h, fun a b hab hK' => (gauge_apply hK h hab hK').symm,
    fun c hc => SimplicialCocycle.ext (funext fun a => funext fun b => ?_)⟩, ?_⟩
  · by_cases hab : a = b
    · subst hab
      exact (c.map_self a).trans ((gauge hK h).map_self a).symm
    by_cases hK' : {a, b} ∈ K
    · exact (hc a b hab hK').symm.trans (gauge_apply hK h hab hK').symm
    · rw [← pair_mem_complex (hK := hK) hab] at hK'
      exact (c.map_of_notMem a b hK').trans ((gauge hK h).map_of_notMem a b hK').symm
  · rintro ⟨c, hc, -⟩
    refine ⟨fun a b hab hK' => ?_, fun a b d hab hbd had hmem => ?_⟩
    · rw [hc a b hab hK', hc b a hab.symm (Finset.pair_comm a b ▸ hK'), c.map_swap a b,
        mul_inv_cancel]
    · have hsub {x y : V} := pair_mem (a := x) (b := y) hK hmem
        (Or.inr (Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩))
      rw [hc a b hab (hsub hab (by simp) (by simp)), hc b d hbd (hsub hbd (by simp) (by simp)),
        hc d a had.symm (hsub had.symm (by simp) (by simp))]
      exact c.isFlat a b d ((triple_mem_complex hab had hbd).2 hmem)

/-- **The lifted complex is the covering complex.**  For every set `K` of edges and triangles that
contains the sides of its triangles, the edges and triangles of the lift `FinePattern.liftFaces`
along a cocycle are those of the official covering complex of this cocycle. -/
theorem complex_liftFaces [DecidableEq H] (hK : IsClosedComplex K) (h : IsCocycle K ω) :
    complex (liftFaces K ω) (isClosedComplex_liftFaces hK) = (ofCocycle hK h).cover := by
  set c := gauge hK h with hc
  refine SetLike.ext fun s => ?_
  change (_ ∨ _ ∧ _) ↔ (_ ∨ _ ∧ _) ∧ ∀ x ∈ s, ∀ y ∈ s, y.1 = x.1 * c x.2 y.2
  constructor
  · rintro (h1 | ⟨h23, hs, hinj, hω⟩)
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      refine ⟨Or.inl (by simp), fun y hy z hz => ?_⟩
      rw [Finset.mem_singleton.1 hy, Finset.mem_singleton.1 hz, c.map_self, mul_one]
    · have hcard := Finset.card_image_of_injOn hinj
      refine ⟨Or.inr ⟨hcard ▸ h23, hs⟩, fun x hx y hy => ?_⟩
      by_cases hxy : x = y
      · rw [hxy, c.map_self, mul_one]
      · have hne : x.2 ≠ y.2 := fun e => hxy (hinj hx hy e)
        rw [hω x hx y hy hxy, hc, gauge_apply hK h hne (pair_mem hK hs (hcard ▸ h23) hne
          (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy))]
  · rintro ⟨h1, h2⟩
    have hinj : Set.InjOn Prod.snd (s : Set (H × V)) := fun x hx y hy e => by
      refine Prod.ext ?_ e
      rw [h2 x hx y hy, e, c.map_self, mul_one]
    have hcard := Finset.card_image_of_injOn hinj
    rcases h1 with h1 | ⟨h23, hs⟩
    · exact Or.inl (hcard ▸ h1)
    · refine Or.inr ⟨hcard ▸ h23, hs, hinj, fun x hx y hy hxy => ?_⟩
      have hne : x.2 ≠ y.2 := fun e => hxy (hinj hx hy e)
      rw [h2 x hx y hy, hc, gauge_apply hK h hne (pair_mem hK hs h23 hne
        (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy))]

end Published2.Links.FinePattern
