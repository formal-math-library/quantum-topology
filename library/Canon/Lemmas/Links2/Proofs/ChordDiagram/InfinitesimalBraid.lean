import Canon.Lemmas.Links2.Proofs.ChordDiagram.Horizontal
import Canon.Published2.ChordDiagram.InfinitesimalBraid

/-!
# The infinitesimal pure braid relations

The proofs on associators and on the Kontsevich integral have a formal chord `(i, j)` for every
ordered pair of strands.  To the official relations they add that `(i, j)` and `(j, i)` are the same
chord and that `(i, i)` is zero.  Each of the two versions is determined here by the other, for
families in an algebra, for the relations between polynomials in the chords and for the equalities
that follow from these.

## Main results

* `Published2.Links.ChordDiagram.isInfinitesimalBraidFamily_iff`,
  `Published2.Links.ChordDiagram.isInfinitesimalBraidFamily_iff_ite`: the relations for a family.
* `Published2.Links.ChordDiagram.infinitesimalBraidRel_iff`: the relations in the proofs, from the
  official ones.
* `Published2.Links.ChordDiagram.infinitesimalBraidRel_iff_map`: the official relations, from those
  in the proofs.
* `Published2.Links.ChordDiagram.mkAlgHom_eq_iff`: the equalities that follow from them.
-/

noncomputable section

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram FreeAlgebra

/-- **The infinitesimal pure braid relations for a family.**  The condition in the proofs is the
official one together with the vanishing of the elements `t i i`. -/
theorem isInfinitesimalBraidFamily_iff {m : ℕ} {A : Type*} [Semiring A] {t : Fin m → Fin m → A} :
    Canon.IsInfinitesimalBraidFamily t ↔ IsInfinitesimalBraidFamily t ∧ ∀ i, t i i = 0 := by
  refine ⟨fun h => ⟨⟨fun _ => h.symm _ _, h.fourTerm, h.disjoint⟩, h.diag⟩, fun ⟨h, h0⟩ =>
    ⟨fun i j => ?_, h0, h.commute, h.commute_add⟩⟩
  by_cases hij : i = j
  exacts [hij ▸ rfl, h.symm hij]

/-- The official relations for a family, from those in the proofs: these hold once the elements
`t i i`, which play no role, are replaced by zero. -/
theorem isInfinitesimalBraidFamily_iff_ite {m : ℕ} {A : Type*} [Semiring A]
    {t : Fin m → Fin m → A} :
    IsInfinitesimalBraidFamily t ↔
      Canon.IsInfinitesimalBraidFamily fun i j => if i = j then 0 else t i j := by
  rw [isInfinitesimalBraidFamily_iff]
  refine ⟨fun h => ⟨⟨fun hij => ?_, fun hij hik hjk => ?_, fun hij hkl hik hil hjk hjl => ?_⟩,
    fun i => if_pos rfl⟩, fun ⟨h, _⟩ => ⟨fun hij => ?_, fun hij hik hjk => ?_,
      fun hij hkl hik hil hjk hjl => ?_⟩⟩
  · simpa [hij, hij.symm] using h.symm hij
  · simpa [hij, hik, hjk] using h.commute_add hij hik hjk
  · simpa [hij, hkl] using h.commute hij hkl hik hil hjk hjl
  · simpa [hij, hij.symm] using h.symm hij
  · simpa [hij, hik, hjk] using h.commute_add hij hik hjk
  · simpa [hij, hkl] using h.commute hij hkl hik hil hjk hjl

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The formal chord of a pair of strands, with zero for a strand and itself. -/
def toChords : FreeAlgebra R (Fin m × Fin m) →ₐ[R] FreeAlgebra R (Chord m) :=
  lift R fun p => if h : p.1 ≠ p.2 then ι R (Chord.mk p.1 p.2 h) else 0

variable {R m}

/-- The chord of two different strands. -/
theorem toChords_of_ne {i j : Fin m} (h : i ≠ j) :
    toChords R m (ι R (i, j)) = ι R (Chord.mk i j h) :=
  (lift_ι_apply _ _).trans (dif_pos h)

/-- The chord from a strand to itself is zero. -/
theorem toChords_self (i : Fin m) : toChords R m (ι R (i, i)) = 0 :=
  (lift_ι_apply _ _).trans (dif_neg fun h => h rfl)

open scoped Classical in
/-- The coefficients of the product of a letter with a sum of letters. -/
theorem coeff_ι_mul_sum {X : Type*} (c d y : X) (s : Finset X) :
    (equivMonoidAlgebraFreeMonoid (R := R) (ι R c * ∑ x ∈ s, ι R x)).coeff (.of d * .of y) =
      if c = d ∧ y ∈ s then 1 else 0 := by
  have h (x : X) : equivMonoidAlgebraFreeMonoid (R := R) (ι R x) = .single (.of x) 1 :=
    lift_ι_apply _ _
  have h' (x : X) : FreeMonoid.of c * FreeMonoid.of x = .of d * .of y ↔ c = d ∧ x = y := by
    rw [← FreeMonoid.toList.injective.eq_iff]
    simp
  simp only [map_mul, map_sum, h, Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply, h']
  by_cases hc : c = d <;> simp [hc]

/-- A product of a letter with a sum of different letters determines the letters. -/
theorem ι_mul_sum_inj [Nontrivial R] {X : Type*} {c c' : X} {s s' : Finset X}
    (hs : s.Nonempty) (h : ι R c * ∑ x ∈ s, ι R x = ι R c' * ∑ x ∈ s', ι R x) :
    c = c' ∧ s = s' := by
  classical
  have key (d y : X) : (c = d ∧ y ∈ s) ↔ c' = d ∧ y ∈ s' := by
    have := coeff_ι_mul_sum (R := R) c d y s
    rw [h, coeff_ι_mul_sum] at this
    split_ifs at this with h1 h2 h2
    exacts [iff_of_true h2 h1, absurd this one_ne_zero, absurd this.symm one_ne_zero,
      iff_of_false h2 h1]
  obtain ⟨x, hx⟩ := hs
  obtain rfl := ((key c x).1 ⟨rfl, hx⟩).1
  exact ⟨rfl, Finset.ext fun y => by simpa using key c' y⟩

/-- **The relations in the proofs, from the official ones.**  Two polynomials in the formal chords
`(i, j)` are related in the proofs in exactly three cases: they are the chords `(i, j)` and
`(j, i)`; they are a chord `(i, i)` and zero; or they are the two products of one chord with a sum
of chords that end on one strand, and become related officially when `(i, j)` and `(j, i)` are
taken for the same chord. -/
theorem infinitesimalBraidRel_iff {a b : FreeAlgebra R (Fin m × Fin m)} :
    Canon.InfinitesimalBraidRel R m a b ↔
      (∃ i j, a = ι R (i, j) ∧ b = ι R (j, i)) ∨ (∃ i, a = ι R (i, i) ∧ b = 0) ∨
        infinitesimalBraidRel R m (toChords R m a) (toChords R m b) ∧
          ∃ p l, ∃ s : Finset (Fin m), l ∉ s ∧ a = ι R p * ∑ i ∈ s, ι R (i, l) ∧
            b = (∑ i ∈ s, ι R (i, l)) * ι R p := by
  classical
  constructor
  · rintro (⟨i, j⟩ | ⟨i⟩ | ⟨hij, hkl, hik, hil, hjk, hjl⟩ | ⟨hij, hik, hjk⟩)
    · exact .inl ⟨i, j, rfl, rfl⟩
    · exact .inr (.inl ⟨i, rfl, rfl⟩)
    · rename_i i j k l
      refine .inr (.inr ⟨?_, (i, j), l, {k}, by simpa using hkl.symm, by simp, by simp⟩)
      rw [map_mul, map_mul, toChords_of_ne hij, toChords_of_ne hkl]
      exact .inr ⟨_, _, _, _, hij, hkl, hik, hil, hjk, hjl, rfl, rfl⟩
    · rename_i i j k
      refine .inr (.inr ⟨?_, (i, j), k, {i, j}, by simp [hik.symm, hjk.symm], ?_, ?_⟩)
      · rw [map_mul, map_mul, map_add, toChords_of_ne hij, toChords_of_ne hik, toChords_of_ne hjk]
        exact .inl ⟨_, _, _, hij, hik, hjk, rfl, rfl⟩
      all_goals rw [Finset.sum_pair hij]
  · rintro (⟨i, j, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨h, ⟨i, j⟩, l, s, hl, rfl, rfl⟩)
    · exact .symm i j
    · exact .diag i
    obtain hR | hR := subsingleton_or_nontrivial R
    · have := Module.subsingleton R (FreeAlgebra R (Fin m × Fin m))
      exact (congrArg₂ (Canon.InfinitesimalBraidRel R m) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _)).mp (.diag i)
    have hs (r : s) : r.1 ≠ l := fun h => hl (h ▸ r.2)
    have key {c : Chord m} {t : Finset (Chord m)} (ht : t.Nonempty)
        (h : toChords R m (ι R (i, j) * ∑ r ∈ s, ι R (r, l)) = ι R c * ∑ x ∈ t, ι R x) :
        s(i, j) = c.1 ∧ ∀ x, (∃ r ∈ s, s(r, l) = x) ↔ ∃ y ∈ t, y.1 = x := by
      have h0 : toChords R m (∑ r ∈ s, ι R (r, l)) =
          ∑ x ∈ s.attach.image fun r => Chord.mk r.1 l (hs r), ι R x := by
        rw [map_sum, Finset.sum_image, ← Finset.sum_attach]
        · exact Finset.sum_congr rfl fun r _ => toChords_of_ne (hs r)
        · exact fun r _ r' _ h => Subtype.ext (Sym2.congr_left.1 (congrArg Subtype.val h))
      rw [map_mul, h0] at h
      by_cases hij : i = j
      · rw [hij, toChords_self, zero_mul, ← mul_zero (ι R c), ← Finset.sum_empty (f := ι R)] at h
        exact absurd (ι_mul_sum_inj ht h.symm).2 ht.ne_empty
      rw [toChords_of_ne hij] at h
      obtain ⟨rfl, rfl⟩ := ι_mul_sum_inj ht h.symm
      refine ⟨rfl, fun x => ⟨fun ⟨r, hr, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_⟩⟩
      · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach s ⟨r, hr⟩), h⟩
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨r, r.2, h⟩
    obtain ⟨i', j', k, hij, hik, hjk, h, -⟩ | ⟨i', j', k, k', hij, hkl, hik, hil, hjk, hjl, h, -⟩ :=
      h
    · rw [← Finset.sum_pair] at h
      · obtain ⟨h1, h2⟩ := key (Finset.insert_nonempty ..) h
        have h3 := h2 s(i', k)
        have h4 := h2 s(j', k)
        simp [Chord.mk] at h1 h2 h3 h4
        obtain rfl : l = k := by grind
        obtain rfl : s = {i', j'} := by
          ext r
          have := h2 s(r, l)
          grind
        rw [Finset.sum_pair hij]
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h1
        · exact .fourTerm hij hik hjk
        · rw [add_comm]
          exact .fourTerm hij.symm hjk hik
      · exact fun h => hij (Sym2.congr_left.1 (congrArg Subtype.val h))
    · obtain ⟨h1, h2⟩ := key (Finset.singleton_nonempty _) (h.trans (by rw [Finset.sum_singleton]))
      have h3 := h2 s(k, k')
      simp [Chord.mk] at h1 h2 h3
      obtain ⟨r, hr, h3⟩ := h3
      obtain rfl : s = {r} := by
        ext r'
        have := h2 s(r', l)
        grind
      rw [Finset.sum_singleton]
      grind [Canon.InfinitesimalBraidRel.disjoint]

/-- A letter does not commute with a sum of other letters. -/
theorem ι_mul_sum_ne [Nontrivial R] {X : Type*} {c : X} {t : Finset X} (ht : t.Nonempty)
    (hc : c ∉ t) : ι R c * ∑ x ∈ t, ι R x ≠ (∑ x ∈ t, ι R x) * ι R c := by
  classical
  obtain ⟨d, hd⟩ := ht
  intro h
  have hdc : d ≠ c := fun h => hc (h ▸ hd)
  let f : X → Matrix (Fin 2) (Fin 2) R := fun x =>
    if x = c then !![0, 1; 0, 0] else if x = d then !![0, 0; 1, 0] else 0
  have hf : ∑ x ∈ t, f x = f d := Finset.sum_eq_single_of_mem d hd fun x hx hxd => by
    simp [f, hxd, show x ≠ c from fun h => hc (h ▸ hx)]
  have h1 := congrArg (lift R f) h
  rw [map_mul, map_mul, map_sum] at h1
  simp_rw [lift_ι_apply] at h1
  rw [hf] at h1
  simpa [f, hdc] using congrFun₂ h1 0 0

/-- **The official relations, from those in the proofs.**  Over a nonzero ring two polynomials in
the official chords are related exactly if they are different and come from two that are related in
the proofs. -/
theorem infinitesimalBraidRel_iff_map [Nontrivial R] {a b : FreeAlgebra R (Chord m)} :
    infinitesimalBraidRel R m a b ↔
      a ≠ b ∧ Relation.Map (Canon.InfinitesimalBraidRel R m) (toChords R m) (toChords R m) a b := by
  classical
  constructor
  · rintro (⟨i, j, l, hij, hil, hjl, rfl, rfl⟩ |
      ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, rfl, rfl⟩)
    · refine ⟨?_, _, _, .fourTerm hij hil hjl, ?_, ?_⟩
      · rw [← Finset.sum_pair fun h => hij (Sym2.congr_left.1 (congrArg Subtype.val h))]
        refine ι_mul_sum_ne (Finset.insert_nonempty ..) ?_
        simp [Chord.mk, hil, hjl, hij]
      all_goals rw [map_mul, map_add, toChords_of_ne hij, toChords_of_ne hil, toChords_of_ne hjl]
    · refine ⟨?_, _, _, .disjoint hij hkl hik hil hjk hjl, ?_, ?_⟩
      · rw [← Finset.sum_singleton (ι R) (Chord.mk k l hkl)]
        refine ι_mul_sum_ne (Finset.singleton_nonempty _) ?_
        simp [Chord.mk, hik, hil]
      all_goals rw [map_mul, toChords_of_ne hij, toChords_of_ne hkl]
  · rintro ⟨hab, _, _, h, rfl, rfl⟩
    obtain ⟨i, j, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨h, -⟩ := infinitesimalBraidRel_iff.1 h
    · refine absurd ?_ hab
      by_cases h : i = j
      · rw [h]
      · rw [toChords_of_ne h, toChords_of_ne (Ne.symm h)]
        exact congrArg (ι R) (Subtype.ext Sym2.eq_swap)
    · exact absurd ((toChords_self i).trans (map_zero _).symm) hab
    · exact h

/-- Over the zero ring, where all polynomials are equal, the official relations hold exactly if
there are three strands. -/
theorem infinitesimalBraidRel_iff_of_subsingleton [Subsingleton R] {a b : FreeAlgebra R (Chord m)} :
    infinitesimalBraidRel R m a b ↔ 3 ≤ m := by
  have := Module.subsingleton R (FreeAlgebra R (Chord m))
  refine ⟨?_, fun h => .inl ⟨⟨0, by lia⟩, ⟨1, by lia⟩, ⟨2, by lia⟩, by simp, by simp, by simp,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rintro (⟨i, j, l, hij, hil, hjl, -⟩ | ⟨i, j, l, _, hij, -, hil, -, hjl, -⟩) <;> lia

/-- The same equalities follow from the two families of relations. -/
theorem mkAlgHom_eq_iff (a b : FreeAlgebra R (Fin m × Fin m)) :
    RingQuot.mkAlgHom R (Canon.InfinitesimalBraidRel R m) a =
        RingQuot.mkAlgHom R (Canon.InfinitesimalBraidRel R m) b ↔
      RingQuot.mkAlgHom R (infinitesimalBraidRel R m) (toChords R m a) =
        RingQuot.mkAlgHom R (infinitesimalBraidRel R m) (toChords R m b) := by
  let q := RingQuot.mkAlgHom R (infinitesimalBraidRel R m)
  have h : (horizontalEquiv R m).toAlgHom.comp (RingQuot.mkAlgHom R _) = q.comp (toChords R m) := by
    refine FreeAlgebra.hom_ext (funext fun ⟨i, j⟩ => ?_)
    by_cases hij : i = j
    · subst hij
      exact ((congrArg (horizontalEquiv R m) (Canon.chord_self i)).trans (map_zero _)).trans
        ((congrArg q (toChords_self i)).trans (map_zero q)).symm
    · exact (horizontalEquiv_chord R hij).trans (congrArg q (toChords_of_ne hij)).symm
  exact (horizontalEquiv R m).injective.eq_iff.symm.trans
    (Eq.congr (DFunLike.congr_fun h a) (DFunLike.congr_fun h b))

end Published2.Links.ChordDiagram

end
