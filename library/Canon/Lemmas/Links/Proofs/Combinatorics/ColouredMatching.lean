import Canon.Lemmas.Combinatorics.ColouredNoncrossingMatching
import Canon.Published.Combinatorics.ColouredMatching

/-!
# Noncrossing matchings of coloured points

A noncrossing matching of coloured points on a line joins the points in pairs of one colour by arcs
that do not cross.  It is given by the map that sends each point to its partner
(`NoncrossingMatching.IsColouredMatching`), or by the partition of the points into the pairs
(`Published.Combinatorics.IsColouredMatching`).  The two notions correspond.

## Main results

* `Published.Links.ColouredMatching.equiv`: the matchings of both kinds are in bijection.
* `Published.Links.ColouredMatching.equiv_rel`: two different points lie in one block exactly when
  they are partners.
* `Published.Links.ColouredMatching.isColouredMatching_iff`: a map is a coloured matching exactly
  when it sends each point to its partner in a coloured matching given as a partition.
* `Published.Links.ColouredMatching.equivOfOrderIso`: the same bijection for the points of any
  finite linearly ordered set.
-/

namespace Published.Links.ColouredMatching

variable {n : ℕ} {κ : Type*}

/-- The partition of the points into the orbits of an involution. -/
def orbits (g : Fin n → Fin n) (hg : ∀ i, g (g i) = i) : Setoid (Fin n) where
  r i j := j = i ∨ j = g i
  iseqv :=
    { refl := fun i => .inl rfl
      symm := by
        rintro i j (rfl | rfl)
        exacts [.inl rfl, .inr (hg i).symm]
      trans := by
        rintro i j k (rfl | rfl) (rfl | rfl)
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl (hg i)] }

/-- Two points lie in one orbit of an involution when they are equal or it exchanges them. -/
theorem orbits_iff {g : Fin n → Fin n} {hg : ∀ i, g (g i) = i} {i j : Fin n} :
    orbits g hg i j ↔ j = i ∨ j = g i :=
  Iff.rfl

/-- The pairs of a noncrossing matching form a noncrossing partition. -/
theorem isNoncrossing_orbits {g : Fin n → Fin n} (hg : NoncrossingMatching.IsNoncrossing g) :
    (orbits g hg.1).IsNoncrossing := by
  intro a b x d hab hbx hxd hax hbd
  obtain rfl := (orbits_iff.1 hax).resolve_left (hab.trans hbx).ne'
  obtain rfl := (orbits_iff.1 hbd).resolve_left (hbx.trans hxd).ne'
  exact (hg.2.2 a b hab hbx hxd).elim

variable {c : Fin n → κ} {p : NoncrossingPartition n}

/-- The pairs of a coloured matching form a coloured matching in the second sense. -/
theorem isColouredMatching_orbits {g : Fin n → Fin n}
    (hg : NoncrossingMatching.IsColouredMatching c g) :
    Combinatorics.IsColouredMatching c ⟨orbits g hg.1.1, isNoncrossing_orbits hg.1⟩ := by
  refine ⟨fun i => ⟨g i, ⟨hg.1.2.1 i, .inr rfl⟩, fun j hj => hj.2.resolve_left hj.1⟩, ?_⟩
  rintro i j (rfl | rfl)
  exacts [rfl, (hg.2 i).symm]

/-- The partner of a point in a coloured matching that is given as a partition. -/
noncomputable def partner (hp : Combinatorics.IsColouredMatching c p) (i : Fin n) : Fin n :=
  (hp.1 i).choose

/-- A point differs from its partner. -/
theorem partner_ne (hp : Combinatorics.IsColouredMatching c p) (i : Fin n) : partner hp i ≠ i :=
  (hp.1 i).choose_spec.1.1

/-- A point and its partner lie in one block. -/
theorem rel_partner (hp : Combinatorics.IsColouredMatching c p) (i : Fin n) :
    p.1 i (partner hp i) :=
  (hp.1 i).choose_spec.1.2

/-- A block consists of a point and its partner. -/
theorem rel_iff (hp : Combinatorics.IsColouredMatching c p) {i j : Fin n} :
    p.1 i j ↔ j = i ∨ j = partner hp i := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hj : j = i
    · exact .inl hj
    · exact .inr ((hp.1 i).choose_spec.2 j ⟨hj, h⟩)
  · rintro (rfl | rfl)
    exacts [p.1.refl _, rel_partner hp i]

/-- Taking partners is a coloured matching. -/
theorem isColouredMatching_partner (hp : Combinatorics.IsColouredMatching c p) :
    NoncrossingMatching.IsColouredMatching c (partner hp) := by
  refine ⟨⟨fun i => ?_, partner_ne hp, fun i j hij hji hlt => ?_⟩,
    fun i => (hp.2 _ _ (rel_partner hp i)).symm⟩
  · exact (((rel_iff hp).1 (p.1.symm (rel_partner hp i))).resolve_left (partner_ne hp i).symm).symm
  · have h := p.2 i j _ _ hij hji hlt (rel_partner hp i) (rel_partner hp j)
    exact hji.ne (((rel_iff hp).1 h).resolve_left hij.ne')

variable (c) in
/-- **Noncrossing matchings of coloured points.** The maps that are coloured matchings in the sense
of `NoncrossingMatching.IsColouredMatching` are in bijection with the noncrossing partitions that
are coloured matchings in the sense of `Published.Combinatorics.IsColouredMatching`: the map `g`
corresponds to the partition into the pairs of `i` and `g i`. -/
noncomputable def equiv :
    {g : Fin n → Fin n // NoncrossingMatching.IsColouredMatching c g} ≃
      {p : NoncrossingPartition n // Combinatorics.IsColouredMatching c p} where
  toFun g := ⟨_, isColouredMatching_orbits g.2⟩
  invFun p := ⟨partner p.2, isColouredMatching_partner p.2⟩
  left_inv g := Subtype.ext <| funext fun i =>
    ((orbits_iff (hg := g.2.1.1)).1 (rel_partner (isColouredMatching_orbits g.2) i)).resolve_left
      (partner_ne (isColouredMatching_orbits g.2) i)
  right_inv p := Subtype.ext <| Subtype.ext <| Setoid.ext fun _ _ => (rel_iff p.2).symm

/-- Two points lie in one block of the partition exactly when they are equal or partners. -/
theorem equiv_rel (g : {g : Fin n → Fin n // NoncrossingMatching.IsColouredMatching c g})
    (i j : Fin n) : (equiv c g).1.1 i j ↔ j = i ∨ j = g.1 i :=
  Iff.rfl

/-- A map `g` is a coloured matching in the sense of `NoncrossingMatching.IsColouredMatching`
exactly when it has no fixed point and the sets `{i, g i}` are the blocks of a noncrossing partition
that is a coloured matching in the sense of `Published.Combinatorics.IsColouredMatching`. -/
theorem isColouredMatching_iff (g : Fin n → Fin n) :
    NoncrossingMatching.IsColouredMatching c g ↔ (∀ i, g i ≠ i) ∧
      ∃ p : NoncrossingPartition n, Combinatorics.IsColouredMatching c p ∧
        ∀ i j, p.1 i j ↔ j = i ∨ j = g i := by
  constructor
  · intro hg
    exact ⟨hg.1.2.1, (equiv c ⟨g, hg⟩).1, (equiv c ⟨g, hg⟩).2, equiv_rel ⟨g, hg⟩⟩
  · rintro ⟨hne, p, hp, h⟩
    obtain rfl : partner hp = g := funext fun i =>
      ((h i _).1 (rel_partner hp i)).resolve_left (partner_ne hp i)
    exact isColouredMatching_partner hp

variable {α : Type*} [LinearOrder α]

/-- The bijection for the coloured points of a finite linearly ordered set, which are numbered in
increasing order. -/
noncomputable def equivOfOrderIso (e : α ≃o Fin n) (c : α → κ) :
    {g : α → α // NoncrossingMatching.IsColouredMatching c g} ≃
      {p : NoncrossingPartition n // Combinatorics.IsColouredMatching (fun i => c (e.symm i)) p} :=
  (NoncrossingMatching.colouredCongr e c _ fun x => congrArg c (e.symm_apply_apply x)).trans
    (equiv _)

/-- The points numbered `e x` and `e y` lie in one block exactly when `x` and `y` are equal or
partners. -/
theorem equivOfOrderIso_rel (e : α ≃o Fin n) (c : α → κ)
    (g : {g : α → α // NoncrossingMatching.IsColouredMatching c g}) (x y : α) :
    (equivOfOrderIso e c g).1.1 (e x) (e y) ↔ y = x ∨ y = g.1 x := by
  refine (equiv_rel _ _ _).trans (or_congr e.injective.eq_iff ?_)
  change e y = e (g.1 (e.symm (e x))) ↔ _
  rw [e.symm_apply_apply, e.injective.eq_iff]

end Published.Links.ColouredMatching
