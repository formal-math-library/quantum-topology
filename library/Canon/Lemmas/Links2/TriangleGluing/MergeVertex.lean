import Canon.Lemmas.Links2.TriangleGluing.Merge

/-!
# Where the 3-1 move can be performed

* `exists_canMerge_iff`: the move can be performed at the vertices at which three different
  triangles meet.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} {g : TriangleGluing τ} {t : Fin 3 → τ} {e : Fin 3 → Equiv.Perm (Fin 3)}

/-- The corner of the partner at an end of a side is glued to the corner at this end. -/
theorem vertexAt_across (g : TriangleGluing τ) {x : τ} {i a : Fin 3} (hi : i ≠ a) :
    g.vertexAt ((g.partner (x, i)).1, g.vertexMap (x, i) a) = g.vertexAt (x, a) :=
  (Quot.sound ⟨i, hi, rfl⟩).symm

/-- A set of corners that contains with a corner the two corners next to it contains with a corner
all corners at the same vertex. -/
theorem mem_of_vertexAt_eq (g : TriangleGluing τ) {S : Set (τ × Fin 3)}
    (hS : ∀ x a, (x, a) ∈ S → ∀ i, i ≠ a → ((g.partner (x, i)).1, g.vertexMap (x, i) a) ∈ S)
    {c d : τ × Fin 3} (hcd : g.vertexAt c = g.vertexAt d) (hc : c ∈ S) : d ∈ S := by
  refine (congrArg (Quot.lift (· ∈ S) ?_) hcd).mp hc
  rintro ⟨x, a⟩ _ ⟨i, hi, rfl⟩
  refine propext ⟨fun h => hS x a h i hi, fun h => ?_⟩
  have h1 := hS _ _ h _ (partner_snd_ne (s := (x, i)) g hi)
  rw [g.partner_partner, g.vertexMap_partner] at h1
  simpa using h1

/-- The corners at the inner point are those of the three parts. -/
theorem CanMerge.vertexAt_eq_iff (h : g.CanMerge t e) (c : τ × Fin 3) :
    g.vertexAt c = g.vertexAt (t 0, e 0 0) ↔ ∃ k, (t k, e k k) = c := by
  refine ⟨fun hc => ?_, ?_⟩
  · have h1 := (congrArg h.vertexEquiv.symm hc).trans (h.newVertexAt_part 0 0)
    obtain ⟨x, a⟩ := c
    by_cases hx : x ∈ Set.range t
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := (e k).surjective a
      have h2 := (h.newVertexAt_part k b).symm.trans h1
      refine ⟨k, ?_⟩
      by_contra hb
      rw [if_neg fun hbk => hb (by rw [hbk]), if_pos rfl] at h2
      exact Option.some_ne_none _ h2
    · have h2 := h.newVertexAt_before (some ⟨x, hx⟩) (a := a) (i := a + 1) (by simp)
      exact (Option.some_ne_none _ (h2.symm.trans (h1.trans (if_pos rfl)))).elim
  · rintro ⟨k, rfl⟩
    exact h.vertexAt_centre k 0

/-- Let exactly the corners `(t k, a k)` have the vertex `v`, in three different triangles.  Then
each of these triangles has a side that ends at this corner and is glued to a given other one of
them. -/
theorem exists_side (g : TriangleGluing τ) {v : g.Vertex} {a : Fin 3 → Fin 3}
    (ht : Function.Injective t) (hv : ∀ c, g.vertexAt c = v ↔ ∃ k, (t k, a k) = c) {k l : Fin 3}
    (hkl : k ≠ l) : ∃ i, i ≠ a k ∧ (g.partner (t k, i)).1 = t l := by
  have hn (k i : Fin 3) (hi : i ≠ a k) : ∃ l, (g.partner (t k, i)).1 = t l ∧
      g.vertexMap (t k, i) (a k) = a l ∧ (g.partner (t k, i)).2 ≠ a l := by
    obtain ⟨l, hl⟩ := (hv _).1 ((g.vertexAt_across hi).trans ((hv _).2 ⟨k, rfl⟩))
    obtain ⟨h1, h2⟩ : t l = _ ∧ a l = _ := Prod.ext_iff.1 hl
    exact ⟨l, h1.symm, h2.symm, h2 ▸ partner_snd_ne (s := (t k, i)) g hi⟩
  -- the corners are linked with each other
  have hS (S : Set (Fin 3)) (hS : ∀ k ∈ S, ∀ i, i ≠ a k → ∃ l ∈ S, (g.partner (t k, i)).1 = t l)
      {k : Fin 3} (hk : k ∈ S) (l : Fin 3) : l ∈ S := by
    obtain ⟨l', hl', h⟩ := g.mem_of_vertexAt_eq (S := {c | ∃ l ∈ S, (t l, a l) = c}) (by
      rintro _ _ ⟨k, hk, ⟨⟩⟩ i hi
      obtain ⟨l, hl, hl'⟩ := hS k hk i hi
      obtain ⟨m, hm, hm', -⟩ := hn k i hi
      obtain rfl : m = l := ht (hm.symm.trans hl')
      exact ⟨m, hl, Prod.ext hl'.symm hm'.symm⟩)
      (((hv (t k, a k)).2 ⟨k, rfl⟩).trans ((hv (t l, a l)).2 ⟨l, rfl⟩).symm) ⟨k, hk, rfl⟩
    exact ht (congrArg Prod.fst h) ▸ hl'
  have hback {k m i : Fin 3} (h : (g.partner (t k, i)).1 = t m) :
      (g.partner (t m, (g.partner (t k, i)).2)).1 = t k := by
    rw [← h, Prod.mk.eta, g.partner_partner]
  have h3 : ∀ a i j j' : Fin 3, i ≠ a → j ≠ a → j' ≠ a → j ≠ j' → i = j ∨ i = j' := by decide
  by_contra! hne
  -- no side of `t k` at the corner is glued to another side of `t k`
  have hk (i : Fin 3) (hi : i ≠ a k) : (g.partner (t k, i)).1 ≠ t k := fun h => by
    refine hkl.symm (hS {k} (fun k' hk' j hj => ⟨k, rfl, ?_⟩) rfl l)
    rw [Set.mem_singleton_iff.1 hk'] at hj ⊢
    obtain ⟨m, hm, -, hm'⟩ := hn k i hi
    rw [← ht (h.symm.trans hm)] at hm'
    obtain hj | hj := h3 (a k) j i _ hj hi hm' fun h' =>
      g.partner_ne (t k, i) (Prod.ext h h'.symm)
    · rw [hj, h]
    · rw [hj, hback h]
  -- so both of them are glued to the third triangle, and this one has no side for `t l`
  obtain ⟨m, hmk, hml, hm⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ ∀ i, i ≠ k → i ≠ l → i = m := by
    clear hne hk
    decide +revert
  have hkm (i : Fin 3) (hi : i ≠ a k) :
      (g.partner (t k, i)).1 = t m ∧ (g.partner (t k, i)).2 ≠ a m := by
    obtain ⟨m', h, -, h'⟩ := hn k i hi
    obtain rfl := hm m' (fun h' => hk i hi (h' ▸ h)) fun h' => hne i hi (h' ▸ h)
    exact ⟨h, h'⟩
  obtain h | h := hS {k, m} (fun k' hk' i hi => by
    obtain rfl | rfl := hk'
    · exact ⟨m, .inr rfl, (hkm i hi).1⟩
    · refine ⟨k, .inl rfl, ?_⟩
      obtain ⟨h1, h1'⟩ := hkm (a k + 1) (by simp)
      obtain ⟨h2, h2'⟩ := hkm (a k + 2) (by simp)
      obtain h | h := h3 _ i _ _ hi h1' h2' fun h' => by
        have h12 := g.partner_partner (t k, a k + 1)
        rw [Prod.ext (h1.trans h2.symm) h', g.partner_partner] at h12
        simpa using congrArg Prod.snd h12
      · rw [h, hback h1]
      · rw [h, hback h2]) (.inl rfl) l
  · exact hkl h.symm
  · exact hml h.symm

/-- **The 3-1 move can be performed at the vertices at which three different triangles meet**: the
vertices with three corners, which lie in different triangles. -/
theorem exists_canMerge_iff (g : TriangleGluing τ) (v : g.Vertex) :
    (∃ t e, g.CanMerge t e ∧ g.vertexAt (t 0, e 0 0) = v) ↔
      g.degree v = 3 ∧ ∀ c d, g.vertexAt c = v → g.vertexAt d = v → c.1 = d.1 → c = d := by
  constructor
  · rintro ⟨t, e, h, rfl⟩
    refine ⟨?_, fun c d hc hd hcd => ?_⟩
    · let f (k : Fin 3) : {c // g.vertexAt c = g.vertexAt (t 0, e 0 0)} :=
        ⟨(t k, e k k), h.vertexAt_centre k 0⟩
      refine (Nat.card_eq_of_bijective f ⟨fun k l hkl => ?_, fun c => ?_⟩).symm.trans
        (Nat.card_fin 3)
      · exact h.injective (congrArg (fun c => c.1.1) hkl)
      · obtain ⟨k, hk⟩ := (h.vertexAt_eq_iff c.1).1 c.2
        exact ⟨k, Subtype.ext hk⟩
    · obtain ⟨k, rfl⟩ := (h.vertexAt_eq_iff c).1 hc
      obtain ⟨l, rfl⟩ := (h.vertexAt_eq_iff d).1 hd
      rw [h.injective hcd]
  · rintro ⟨h3, h⟩
    have : Finite {c // g.vertexAt c = v} := Nat.finite_of_card_ne_zero (h3.trans_ne (by simp))
    let f := (Finite.equivFinOfCardEq h3).symm
    let t (k : Fin 3) := (f k).1.1
    let a (k : Fin 3) := (f k).1.2
    have ht : Function.Injective t := fun k l hkl =>
      f.injective (Subtype.ext (h _ _ (f k).2 (f l).2 hkl))
    have hv (c : τ × Fin 3) : g.vertexAt c = v ↔ ∃ k, (t k, a k) = c :=
      ⟨fun hc => ⟨f.symm ⟨c, hc⟩, congrArg Subtype.val (f.apply_symm_apply ⟨c, hc⟩)⟩, by
        rintro ⟨k, rfl⟩
        exact (f k).2⟩
    choose! i hi hi' using fun k l (hkl : k ≠ l) => g.exists_side ht hv hkl
    let e (k l : Fin 3) := if k = l then a k else i k l
    have he (k l : Fin 3) (hkl : k ≠ l) : e k l = i k l := if_neg hkl
    have hek (k : Fin 3) : e k k = a k := if_pos rfl
    have hinj (k : Fin 3) : Function.Injective (e k) := fun l m hlm => by
      obtain rfl | hl := eq_or_ne k l <;> obtain rfl | hm := eq_or_ne k m
      · rfl
      · exact (hi k m hm (((he k m hm).symm.trans hlm.symm).trans (hek k))).elim
      · exact (hi k l hl (((he k l hl).symm.trans hlm).trans (hek k))).elim
      · rw [he k l hl, he k m hm] at hlm
        exact ht ((hi' k l hl).symm.trans (hlm ▸ hi' k m hm))
    have hne (k l : Fin 3) (hkl : k ≠ l) : e k l ≠ a k := (he k l hkl).trans_ne (hi k l hkl)
    have hpart (k l : Fin 3) (hkl : k ≠ l) : (g.partner (t k, e k l)).1 = t l :=
      he k l hkl ▸ hi' k l hkl
    have hmap (k l : Fin 3) (hkl : k ≠ l) : g.vertexMap (t k, e k l) (a k) = a l := by
      obtain ⟨m, hm⟩ := (hv _).1 ((g.vertexAt_across (hne k l hkl)).trans ((hv _).2 ⟨k, rfl⟩))
      obtain ⟨h1, h2⟩ : t m = _ ∧ a m = _ := Prod.ext_iff.1 hm
      exact h2.symm.trans (congrArg a (ht (h1.trans (hpart k l hkl))))
    refine ⟨t, fun k => .ofBijective (e k) (Finite.injective_iff_bijective.1 (hinj k)),
      ⟨ht, fun k l hkl => Prod.ext (hpart k l hkl) ?_, fun k l hkl => ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1 (hinj l)) (g.partner (t k, e k l)).2
      have hml : l ≠ m := by
        rintro rfl
        exact partner_snd_ne (s := (t k, e k l)) g (hne k l hkl)
          (hm.symm.trans ((hek l).trans (hmap k l hkl).symm))
      have hmk : t m = t k := by
        rw [← hpart l m hml, hm, ← hpart k l hkl, Prod.mk.eta, g.partner_partner]
      exact hm.symm.trans (congrArg (e l) (ht hmk))
    · exact (congrArg _ (hek k)).trans ((hmap k l hkl).trans (hek l).symm)
    · exact (hv _).2 ⟨0, Prod.ext rfl (hek 0).symm⟩

end Published2.TriangleGluing
