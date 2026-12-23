import Canon.Lemmas.KLR.StendhalDiagramAlgebra

/-!
# Crossings on different strands in the algebra of Stendhal diagrams up to isotopy

Everything here is a helper; no notion of the library is defined in this file.

In a block of the algebra `T̃̃` of Stendhal diagrams up to isotopy, two crossings without a
common strand exchange their heights: two crossings of black strands, a crossing of black
strands and a crossing of a black strand with a red strand, and two crossings of black strands
with different red strands.
-/

universe u v

namespace KLR

namespace StendhalDiagramAlgebra

open StendhalAlgebra (Gen idemF dotF crossF upF downF IsotopyRel DotRedRel)
open KLRAlgebra (lo hi)

variable {I : Type u} (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- In `T̃̃` two crossings of four different black strands exchange their heights. -/
theorem cross_mul_cross_far {a b : Fin (Multiset.card ν - 1)} (s : StendhalTriple lam ν)
    (ha : s.Adjacent a) (hb : s.Adjacent b) (hab : a ≠ b) (h1 : hi a ≠ lo b)
    (h2 : hi b ≠ lo a) :
    mk k lam (crossF a (s.swap b) ha) * mk k lam (crossF b s hb) =
      mk k lam (crossF b (s.swap a) hb) * mk k lam (crossF a s ha) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam
    (Or.inr (Or.inr (Or.inl ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩))) ?_
  rintro (⟨m, s', t', h', hp, -⟩ | ⟨m, s', t', h', hp, -⟩)
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))

/-- In `T̃̃` a crossing of two black strands passes the crossing of another black strand with a
red strand, towards the left. -/
theorem cross_mul_up_far {a : Fin (Multiset.card ν - 1)} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (h' : (s.swap a).Step m (t.swap a))
    (hs : s.Adjacent a) (ht : t.Adjacent a) :
    mk k lam (crossF a t ht) * mk k lam (upF h) =
      mk k lam (upF h') * mk k lam (crossF a s hs) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩)))))) ?_
  rintro (⟨m', s', t', h'', hp, -⟩ | ⟨m', s', t', h'', hp, -⟩)
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))

/-- In `T̃̃` a crossing of two black strands passes the crossing of another black strand with a
red strand, towards the right. -/
theorem cross_mul_down_far {a : Fin (Multiset.card ν - 1)} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (h' : (s.swap a).Step m (t.swap a))
    (hs : s.Adjacent a) (ht : t.Adjacent a) :
    mk k lam (crossF a s hs) * mk k lam (downF h) =
      mk k lam (downF h') * mk k lam (crossF a t ht) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩))))))) ?_
  rintro (⟨m', s', t', h'', hp, -⟩ | ⟨m', s', t', h'', hp, -⟩)
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))
  · exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj (ι_mul_ι_inj.1 hp).1))

/-- In `T̃̃` two black strands that pass to the left of different red strands exchange the
heights of their crossings. -/
theorem up_mul_up_far {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (upF h2) * mk k lam (upF h1) = mk k lam (upF h2') * mk k lam (upF h1') := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩)))))))) ?_
  rintro (⟨m'', s', t'', h'', hp, -⟩ | ⟨m'', s', t'', h'', hp, -⟩)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)

/-- In `T̃̃` two black strands that pass to the right of different red strands exchange the
heights of their crossings. -/
theorem down_mul_down_far {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (downF h1) * mk k lam (downF h2) =
      mk k lam (downF h1') * mk k lam (downF h2') := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩))))))))) ?_
  rintro (⟨m'', s', t'', h'', hp, -⟩ | ⟨m'', s', t'', h'', hp, -⟩)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)

/-- In `T̃̃` a black strand that passes to the left of a red strand and a black strand that
passes to the right of another red strand exchange the heights of their crossings. -/
theorem down_mul_up_far {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : u.Step m' t) (h1' : t'.Step m' s) (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (downF h2) * mk k lam (upF h1) = mk k lam (upF h2') * mk k lam (downF h1') := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (subsingleton_of_subsingleton k lam).elim _ _
  rw [← map_mul, ← map_mul]
  refine mk_isotopyRel k lam (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩))))))))) ?_
  rintro (⟨m'', s', t'', h'', hp, -⟩ | ⟨m'', s', t'', h'', hp, -⟩)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)
  · exact Sum.inr_ne_inl (Sum.inr.inj (ι_mul_ι_inj.1 hp).2)

end StendhalDiagramAlgebra

end KLR
