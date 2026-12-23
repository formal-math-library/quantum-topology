import Canon.Lemmas.AlgebraicTopology.RelativeLittleCubes

/-!
# The relation of `CₙX` restricted to the admitted pairs

`Eₙ(X, A)` is a set of classes in `CₙX`.  It is also the quotient of the admitted pairs by the
restriction of the relation of `CₙX`: two admitted pairs with the same class in `CₙX` are joined
by a chain of deletions, insertions and permutations that passes through admitted pairs alone.
-/

open RelLittleCubes

namespace FoundationalLemmas.RelativeLittleCubes

variable {n : ℕ} [NeZero n] {X : Type*} {x₀ : X} {A : Set X}

/-- A pair of a tuple of cubes and a tuple of labels is admitted when the region to the right of
every cube with a label outside `A` misses the other cubes. -/
def IsAdmitted (A : Set X) (p : Σ j, Config n j × (Fin j → X)) : Prop :=
  ∀ r s, s ≠ r → p.2.2 r ∉ A → Disjoint (p.2.1.1 r).shadow (p.2.1.1 s).image

/-- A subfamily of an admitted pair is admitted. -/
theorem IsAdmitted.comp {j k : ℕ} {c : Config n j} {y : Fin j → X} (h : IsAdmitted A ⟨j, c, y⟩)
    {f : Fin k → Fin j} (hf : Function.Injective f) : IsAdmitted A ⟨k, c.comp f hf, y ∘ f⟩ :=
  fun r s hsr hr => h (f r) (f s) (hf.ne hsr) hr

/-- Every admitted pair is joined through admitted pairs to one without the base point among its
labels. -/
theorem exists_eqvGen_reduced (x₀ : X) : ∀ {j : ℕ} (c : Config n j) (y : Fin j → X)
    (h : IsAdmitted A ⟨j, c, y⟩), ∃ q : {p // IsAdmitted (n := n) A p},
      Relation.EqvGen (fun p q => FreeSpace.Rel n x₀ p.1 q.1) ⟨⟨j, c, y⟩, h⟩ q ∧
        ∀ r, q.1.2.2 r ≠ x₀ := by
  intro j
  induction j with
  | zero => exact fun c y h => ⟨⟨⟨0, c, y⟩, h⟩, .refl _, fun r => r.elim0⟩
  | succ j ih =>
    intro c y h
    by_cases hy : ∃ i, y i = x₀
    · obtain ⟨i, hi⟩ := hy
      obtain ⟨q, hq, hq'⟩ := ih _ _ (h.comp (Fin.succAbove_right_injective (p := i)))
      exact ⟨q, .trans _ _ _ (.rel _ _ (Or.inl ⟨j, c, y, i, hi, rfl, rfl⟩)) hq, hq'⟩
    · push Not at hy
      exact ⟨⟨⟨j + 1, c, y⟩, h⟩, .refl _, hy⟩

omit [NeZero n] in
/-- Two pairs with the same class and without the base point among their labels differ by a
permutation. -/
theorem exists_perm_of_mk_eq {j k : ℕ} {d : Config n j} {v : Fin j → X} {d' : Config n k}
    {v' : Fin k → X} (h : FreeSpace.mk x₀ d v = FreeSpace.mk x₀ d' v') (hv : ∀ r, v r ≠ x₀)
    (hv' : ∀ r, v' r ≠ x₀) : FreeSpace.Rel n x₀ ⟨j, d, v⟩ ⟨k, d', v'⟩ := by
  obtain ⟨h1, h2⟩ := FreeSpace.mk_eq_mk_iff.1 h
  choose e he using fun r => h1 r (hv r)
  choose e' he' using fun s => h2 s (hv' s)
  have hee' : ∀ s, e (e' s) = s := fun s => d'.injective ((he (e' s)).1.trans (he' s).1)
  have he'e : ∀ r, e' (e r) = r := fun r => d.injective ((he' (e r)).1.trans (he r).1)
  have hjk : j = k := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ⟨e, e', he'e, hee'⟩
  subst hjk
  refine Or.inr ⟨j, d', v', ⟨e, e', he'e, hee'⟩, ?_, rfl⟩
  have hd : d = d'.comp (⟨e, e', he'e, hee'⟩ : Equiv.Perm (Fin j)) (Equiv.injective _) :=
    Subtype.ext (funext fun r => (he r).1.symm)
  have hvv : v = v' ∘ (⟨e, e', he'e, hee'⟩ : Equiv.Perm (Fin j)) := funext fun r => (he r).2.symm
  rw [hd, hvv]

/-- Two admitted pairs have the same class in `CₙX` exactly when they are joined by the relation
of `CₙX` restricted to the admitted pairs. -/
theorem mk_eq_mk_iff_eqvGen (p q : {p // IsAdmitted (n := n) A p}) :
    FreeSpace.mk x₀ p.1.2.1 p.1.2.2 = FreeSpace.mk x₀ q.1.2.1 q.1.2.2 ↔
      Relation.EqvGen (fun p q => FreeSpace.Rel n x₀ p.1 q.1) p q := by
  have sound : ∀ {p q : {p // IsAdmitted (n := n) A p}},
      Relation.EqvGen (fun p q => FreeSpace.Rel n x₀ p.1 q.1) p q →
        FreeSpace.mk x₀ p.1.2.1 p.1.2.2 = FreeSpace.mk x₀ q.1.2.1 q.1.2.2 := fun h => by
    induction h with
    | rel a b hab => exact Quot.sound hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨fun h => ?_, sound⟩
  obtain ⟨⟨j, c, y⟩, hp⟩ := p
  obtain ⟨⟨k, d, v⟩, hq⟩ := q
  obtain ⟨p', hpp', hp'⟩ := exists_eqvGen_reduced x₀ c y hp
  obtain ⟨q', hqq', hq'⟩ := exists_eqvGen_reduced x₀ d v hq
  exact .trans _ _ _ hpp' (.trans _ _ _
    (.rel _ _ (exists_perm_of_mk_eq (((sound hpp').symm.trans h).trans (sound hqq')) hp' hq'))
    (.symm _ _ hqq'))

end FoundationalLemmas.RelativeLittleCubes
