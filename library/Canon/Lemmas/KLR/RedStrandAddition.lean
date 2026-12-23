import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# A red strand added on the right of Stendhal diagrams

For a list `lam = (λ₁, …, λ_{ℓ+1})` of weights, a diagram of `T̃^{λ⁻}`, where
`λ⁻ = (λ₁, …, λ_ℓ)` is `Fin.init lam`, can be drawn with one more vertical red strand, of weight
`λ_{ℓ+1}`, on the right of all its strands. The triple at the bottom or at the top of the new
diagram is `KLR.StendhalTriple.addRed lam s`. Every generating diagram goes to the generating
diagram with the same picture, and every defining relation to a defining relation, except that
the unit goes to the sum `KLR.StendhalAlgebra.lastRedIdem Q lam` of the idempotents of the triples
whose last strand is red. This gives the non-unital homomorphism
`KLR.StendhalAlgebra.addRed : T̃^{λ⁻} → T̃^λ`, which preserves the degrees and sends the
idempotents of violated triples to idempotents of violated triples.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u} {l : ℕ}

section Generators

variable (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}

namespace StendhalTriple

/-- The triple `(i, κ')` with one more red strand on the right of all strands: the labels of
the black strands are those of `s = (i, κ)`, the old red strands have the same black strands on
their left as before, and the new red strand, the last one, has all black strands on its
left. -/
def addRed (s : StendhalTriple (Fin.init lam) ν) : StendhalTriple lam ν where
  seq := s.seq
  kappa := ⟨Fin.snoc (α := fun _ => Fin (Multiset.card ν + 1)) s.kappa (Fin.last _), by
    intro i j hij
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact Fin.le_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact s.kappa.monotone (Fin.castSucc_le_castSucc_iff.1 hij)⟩

/-- The black strands keep their labels. -/
@[simp]
theorem addRed_seq (s : StendhalTriple (Fin.init lam) ν) : (s.addRed lam).seq = s.seq :=
  rfl

/-- The old red strands have the same black strands on their left as before. -/
@[simp]
theorem addRed_kappa_castSucc (s : StendhalTriple (Fin.init lam) ν) (m : Fin l) :
    (s.addRed lam).kappa m.castSucc = s.kappa m :=
  Fin.snoc_castSucc (α := fun _ => Fin (Multiset.card ν + 1)) _ _ m

/-- The new red strand has all black strands on its left. -/
@[simp]
theorem addRed_kappa_last (s : StendhalTriple (Fin.init lam) ν) :
    (s.addRed lam).kappa (Fin.last l) = Fin.last (Multiset.card ν) :=
  Fin.snoc_last (α := fun _ => Fin (Multiset.card ν + 1)) _ _

/-- Different triples stay different when the red strand is added. -/
theorem addRed_injective :
    Function.Injective (addRed lam : StendhalTriple (Fin.init lam) ν → StendhalTriple lam ν) := by
  intro s t h
  have h0 : (s.addRed lam).seq = (t.addRed lam).seq := congrArg StendhalTriple.seq h
  refine StendhalTriple.ext h0 (OrderHom.ext _ _ (funext fun m => ?_))
  have h1 := congrArg (fun u : StendhalTriple lam ν => u.kappa m.castSucc) h
  simpa using h1

/-- Adding the red strand commutes with the exchange of two neighbouring black strands. -/
theorem addRed_swap (s : StendhalTriple (Fin.init lam) ν) (a : Fin (Multiset.card ν - 1)) :
    (s.swap a).addRed lam = (s.addRed lam).swap a :=
  rfl

/-- Neighbours with no red strand between them stay neighbours with no red strand between
them. -/
theorem addRed_adjacent {s : StendhalTriple (Fin.init lam) ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) : (s.addRed lam).Adjacent a := fun m => by
  induction m using Fin.lastCases with
  | last =>
    rw [addRed_kappa_last]
    have h1 := a.isLt
    change Multiset.card ν ≠ (a : ℕ) + 1
    omega
  | cast m =>
    rw [addRed_kappa_castSucc]
    exact h m

/-- A step across an old red strand stays a step across the same red strand. -/
theorem Step.addRed {s t : StendhalTriple (Fin.init lam) ν} {m : Fin l} (h : s.Step m t) :
    (s.addRed lam).Step m.castSucc (t.addRed lam) := by
  refine ⟨h.1, ?_, fun m' hm' => ?_⟩
  · rw [addRed_kappa_castSucc, addRed_kappa_castSucc]
    exact h.2.1
  · induction m' using Fin.lastCases with
    | last => rw [addRed_kappa_last, addRed_kappa_last]
    | cast m' =>
      rw [addRed_kappa_castSucc, addRed_kappa_castSucc]
      exact h.2.2 m' fun e => hm' (congrArg Fin.castSucc e)

/-- The strand that crosses in the new step is the strand that crosses in the old one. -/
@[simp]
theorem Step.addRed_strand {s t : StendhalTriple (Fin.init lam) ν} {m : Fin l}
    (h : s.Step m t) : (h.addRed lam).strand = h.strand :=
  Fin.ext (show ((s.addRed lam).kappa m.castSucc : ℕ) = s.kappa m from
    congrArg Fin.val (addRed_kappa_castSucc lam s m))

/-- Violated triples stay violated. -/
theorem IsViolated.addRed {s : StendhalTriple (Fin.init lam) ν} (h : s.IsViolated) :
    (s.addRed lam).IsViolated := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m => ?_⟩
  induction m using Fin.lastCases with
  | last =>
    rw [addRed_kappa_last]
    exact a.isLt
  | cast m =>
    rw [addRed_kappa_castSucc]
    exact ha m

/-- A triple whose last red strand has all black strands on its left arises by adding a red
strand. -/
theorem exists_addRed_eq {t : StendhalTriple lam ν}
    (h : t.kappa (Fin.last l) = Fin.last (Multiset.card ν)) :
    ∃ s : StendhalTriple (Fin.init lam) ν, s.addRed lam = t := by
  refine ⟨⟨t.seq, ⟨fun m => t.kappa m.castSucc, fun m m' hm =>
    t.kappa.monotone (Fin.castSucc_le_castSucc_iff.2 hm)⟩⟩,
    StendhalTriple.ext rfl (OrderHom.ext _ _ (funext fun m => ?_))⟩
  induction m using Fin.lastCases with
  | last => rw [addRed_kappa_last, h]
  | cast m => rw [addRed_kappa_castSucc]; rfl

end StendhalTriple

open StendhalAlgebra

/-- The generator of `T̃^λ` with the same picture as a generator of `T̃^{λ⁻}` and one more red
strand on the right. -/
def addRedGen : Gen (Fin.init lam) ν → Gen lam ν
  | Sum.inl s => Sum.inl (s.addRed lam)
  | Sum.inr (Sum.inl (a, s)) => Sum.inr (Sum.inl (a, s.addRed lam))
  | Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)) =>
    Sum.inr (Sum.inr (Sum.inl ⟨(a, s.addRed lam), StendhalTriple.addRed_adjacent lam h⟩))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m.castSucc, s.addRed lam, t.addRed lam), h.addRed lam⟩)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))) =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m.castSucc, s.addRed lam, t.addRed lam), h.addRed lam⟩)))

variable {k : Type v} [CommRing k]

/-- The homomorphism of free algebras that sends each generator to the generator with the same
picture and one more red strand. -/
noncomputable def addRedFree :
    FreeAlgebra k (Gen (Fin.init lam) ν) →ₐ[k] FreeAlgebra k (Gen lam ν) :=
  FreeAlgebra.lift k fun g => FreeAlgebra.ι k (addRedGen lam g)

/-- The map `addRedFree` sends the idempotent generator of a triple `s` to that of the triple
`s.addRed lam`, with one more red strand. -/
@[simp]
theorem addRedFree_idemF (s : StendhalTriple (Fin.init lam) ν) :
    addRedFree lam (idemF s : FreeAlgebra k (Gen (Fin.init lam) ν)) = idemF (s.addRed lam) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `addRedFree` sends the dot generator on the strand `a` of a triple `s` to the dot on the
same strand of `s.addRed lam`. -/
@[simp]
theorem addRedFree_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple (Fin.init lam) ν) :
    addRedFree lam (dotF a s : FreeAlgebra k (Gen (Fin.init lam) ν)) = dotF a (s.addRed lam) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `addRedFree` sends the crossing generator of two neighbouring strands of a triple `s` to
the crossing of the same strands of `s.addRed lam`. -/
@[simp]
theorem addRedFree_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple (Fin.init lam) ν)
    (h : s.Adjacent a) :
    addRedFree lam (crossF a s h : FreeAlgebra k (Gen (Fin.init lam) ν)) =
      crossF a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `addRedFree` sends the generator `upF h` of a step `h` between two triples to the
generator `upF` of the same step with one more red strand. -/
@[simp]
theorem addRedFree_upF {m : Fin l} {s t : StendhalTriple (Fin.init lam) ν} (h : s.Step m t) :
    addRedFree lam (upF h : FreeAlgebra k (Gen (Fin.init lam) ν)) = upF (h.addRed lam) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The map `addRedFree` sends the generator `downF h` of a step `h` between two triples to the
generator `downF` of the same step with one more red strand. -/
@[simp]
theorem addRedFree_downF {m : Fin l} {s t : StendhalTriple (Fin.init lam) ν} (h : s.Step m t) :
    addRedFree lam (downF h : FreeAlgebra k (Gen (Fin.init lam) ν)) = downF (h.addRed lam) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The images of the relations of composition are relations of composition, except for the
relation that the idempotents add up to `1`. -/
theorem addRedFree_idemRel {p q : FreeAlgebra k (Gen (Fin.init lam) ν)} (h : IdemRel p q) :
    IdemRel (addRedFree lam p) (addRedFree lam q) ∨
      (p = ∑ᶠ s : StendhalTriple (Fin.init lam) ν, idemF s ∧ q = 1) := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | h | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · exact Or.inl (Or.inl ⟨s.addRed lam, by simp, by simp⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨s.addRed lam, t.addRed lam,
      (StendhalTriple.addRed_injective lam).ne hst, by simp, by simp⟩))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam, by simp, by simp⟩))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam,
      StendhalTriple.addRed_adjacent lam h, by simp [StendhalTriple.addRed_swap], by simp⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.castSucc, s.addRed lam,
      t.addRed lam, h.addRed lam, by simp, by simp⟩))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m.castSucc, s.addRed lam,
      t.addRed lam, h.addRed lam, by simp, by simp⟩))))))

/-- The images of the isotopy relations are isotopy relations. -/
theorem addRedFree_isotopyRel {p q : FreeAlgebra k (Gen (Fin.init lam) ν)}
    (h : IsotopyRel p q) : IsotopyRel (addRedFree lam p) (addRedFree lam q) := by
  have hne : ∀ {m m' : Fin l}, m ≠ m' → m.castSucc ≠ m'.castSucc := fun h e =>
    h (Fin.castSucc_injective l e)
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ | ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
  · exact Or.inl ⟨a, b, s.addRed lam, by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨a, b, s.addRed lam, StendhalTriple.addRed_adjacent lam h, hb1, hb2,
      by simp, by simp [StendhalTriple.addRed_swap]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, s.addRed lam, StendhalTriple.addRed_adjacent lam ha,
      StendhalTriple.addRed_adjacent lam hb, hab, h1, h2,
      by simp [StendhalTriple.addRed_swap], by simp [StendhalTriple.addRed_swap]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m.castSucc, s.addRed lam, t.addRed lam,
      h.addRed lam, by simp, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m.castSucc, s.addRed lam, t.addRed lam,
      h.addRed lam, by simp, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m.castSucc, s.addRed lam,
      t.addRed lam, h.addRed lam, h'.addRed lam, StendhalTriple.addRed_adjacent lam hs,
      StendhalTriple.addRed_adjacent lam ht, by simp,
      by simp [StendhalTriple.addRed_swap]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m.castSucc,
      s.addRed lam, t.addRed lam, h.addRed lam, h'.addRed lam,
      StendhalTriple.addRed_adjacent lam hs, StendhalTriple.addRed_adjacent lam ht, by simp,
      by simp [StendhalTriple.addRed_swap]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.castSucc,
      m'.castSucc, s.addRed lam, t.addRed lam, t'.addRed lam, u.addRed lam, h1.addRed lam,
      h2.addRed lam, h1'.addRed lam, h2'.addRed lam, hne hm, by simp, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m.castSucc,
      m'.castSucc, s.addRed lam, t.addRed lam, t'.addRed lam, u.addRed lam, h1.addRed lam,
      h2.addRed lam, h1'.addRed lam, h2'.addRed lam, hne hm, by simp, by simp⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m.castSucc,
      m'.castSucc, s.addRed lam, t.addRed lam, t'.addRed lam, u.addRed lam, h1.addRed lam,
      h2.addRed lam, h1'.addRed lam, h2'.addRed lam, hne hm, by simp, by simp⟩))))))))

/-- The images of the relations of the Khovanov–Lauda–Rouquier algebra are relations of the
same kind. -/
theorem addRedFree_blackRel (Q : I → I → MvPolynomial (Fin 2) k)
    {p q : FreeAlgebra k (Gen (Fin.init lam) ν)} (h : BlackRel Q p q) :
    BlackRel Q (addRedFree lam p) (addRedFree lam q) := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hn, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
  · exact Or.inl ⟨a, s.addRed lam, StendhalTriple.addRed_adjacent lam h, hne,
      by simp, by simp [StendhalTriple.addRed_swap]⟩
  · exact Or.inr (Or.inl ⟨a, s.addRed lam, StendhalTriple.addRed_adjacent lam h, hne,
      by simp, by simp [StendhalTriple.addRed_swap]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam, StendhalTriple.addRed_adjacent lam h, heq,
      by simp, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam,
      StendhalTriple.addRed_adjacent lam h, heq, by simp, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam,
      StendhalTriple.addRed_adjacent lam h, heq, by simp [StendhalTriple.addRed_swap],
      by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s.addRed lam,
      StendhalTriple.addRed_adjacent lam h, hne, by simp [StendhalTriple.addRed_swap],
      by simp [KLRAlgebra.map_evalTwo]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, s.addRed lam,
      StendhalTriple.addRed_adjacent lam ha, StendhalTriple.addRed_adjacent lam hb, hab, hn,
      by simp [StendhalTriple.addRed_swap], by simp [StendhalTriple.addRed_swap]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, s.addRed lam,
      StendhalTriple.addRed_adjacent lam ha, StendhalTriple.addRed_adjacent lam hb, hab, h1, h2,
      by simp [StendhalTriple.addRed_swap],
      by simp [KLRAlgebra.map_divDiff, StendhalTriple.addRed_swap]⟩))))))

/-- The images of the relations with a red strand are relations with the same red strand. -/
theorem addRedFree_redRel {p q : FreeAlgebra k (Gen (Fin.init lam) ν)}
    (h : RedRel (Fin.init lam) p q) : RedRel lam (addRedFree lam p) (addRedFree lam q) := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, heq, rfl, rfl⟩
  · exact Or.inl ⟨m.castSucc, s.addRed lam, t.addRed lam, h.addRed lam, by simp,
      by rw [h.addRed_strand lam]; simp; rfl⟩
  · exact Or.inr (Or.inl ⟨m.castSucc, s.addRed lam, t.addRed lam, h.addRed lam, by simp,
      by rw [h.addRed_strand lam]; simp; rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, m.castSucc, s.addRed lam, t.addRed lam, u.addRed lam,
      h1.addRed lam, h2.addRed lam, h1'.addRed lam, h2'.addRed lam,
      StendhalTriple.addRed_adjacent lam hs, StendhalTriple.addRed_adjacent lam hu,
      (h1.addRed_strand lam).trans hstr, by simp [StendhalTriple.addRed_swap], by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m.castSucc, s.addRed lam, t.addRed lam,
      u.addRed lam, h1.addRed lam, h2.addRed lam, h1'.addRed lam, h2'.addRed lam,
      StendhalTriple.addRed_adjacent lam hs, StendhalTriple.addRed_adjacent lam hu,
      (h1.addRed_strand lam).trans hstr, by simp [StendhalTriple.addRed_swap], by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, m.castSucc, r.addRed lam, s.addRed lam,
      t.addRed lam, h1.addRed lam, h2.addRed lam, h1'.addRed lam, h2'.addRed lam,
      StendhalTriple.addRed_adjacent lam hr, StendhalTriple.addRed_adjacent lam ht,
      (h1.addRed_strand lam).trans hstr, hne, by simp [StendhalTriple.addRed_swap],
      by simp [StendhalTriple.addRed_swap]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, m.castSucc, r.addRed lam, s.addRed lam,
      t.addRed lam, h1.addRed lam, h2.addRed lam, h1'.addRed lam, h2'.addRed lam,
      StendhalTriple.addRed_adjacent lam hr, StendhalTriple.addRed_adjacent lam ht,
      (h1.addRed_strand lam).trans hstr, heq, by simp [StendhalTriple.addRed_swap],
      by simp [StendhalTriple.addRed_swap]; rfl⟩))))

/-- The images of the defining relations of `T̃^{λ⁻}` are defining relations of `T̃^λ`, except
for the relation that the idempotents add up to `1`. -/
theorem addRedFree_rel (Q : I → I → MvPolynomial (Fin 2) k)
    {p q : FreeAlgebra k (Gen (Fin.init lam) ν)} (h : Rel Q (Fin.init lam) ν p q) :
    Rel Q lam ν (addRedFree lam p) (addRedFree lam q) ∨
      (p = ∑ᶠ s : StendhalTriple (Fin.init lam) ν, idemF s ∧ q = 1) := by
  rcases h with h | h | h | h
  · exact (addRedFree_idemRel lam h).imp Or.inl id
  · exact Or.inl (Or.inr (Or.inl (addRedFree_isotopyRel lam h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (addRedFree_blackRel lam Q h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (addRedFree_redRel lam h))))

end Generators

namespace StendhalAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}

/-- The sum of the idempotents of the triples with one more red strand on the right: the image
of the unit when the red strand is added. -/
noncomputable def lastRedIdem : StendhalAlgebra Q lam ν :=
  ∑ s : StendhalTriple (Fin.init lam) ν, idem Q lam (s.addRed lam)

/-- The image of the unit is the sum of the idempotents of the triples whose last red strand
has all black strands on its left. -/
theorem lastRedIdem_eq_sum_filter [DecidableEq (Fin (Multiset.card ν + 1))] :
    lastRedIdem Q lam (ν := ν) =
      ∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ν =>
        t.kappa (Fin.last l) = Fin.last (Multiset.card ν), idem Q lam t := by
  classical
  rw [lastRedIdem, ← Finset.sum_image fun s _ t _ h => StendhalTriple.addRed_injective lam h]
  refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨s, -, rfl⟩
    exact ⟨Finset.mem_univ _, StendhalTriple.addRed_kappa_last lam s⟩
  · rintro ⟨-, h⟩
    obtain ⟨s, rfl⟩ := StendhalTriple.exists_addRed_eq lam h
    exact ⟨s, Finset.mem_univ s, rfl⟩

/-- The idempotent of a new triple absorbs the image of the unit on the right. -/
@[simp]
theorem idem_mul_lastRedIdem (s : StendhalTriple (Fin.init lam) ν) :
    idem Q lam (s.addRed lam) * lastRedIdem Q lam = idem Q lam (s.addRed lam) := by
  classical
  calc idem Q lam (s.addRed lam) * lastRedIdem Q lam
      = ∑ t : StendhalTriple (Fin.init lam) ν,
          idem Q lam (s.addRed lam) * idem Q lam (t.addRed lam) := Finset.mul_sum _ _ _
    _ = idem Q lam (s.addRed lam) * idem Q lam (s.addRed lam) :=
        Finset.sum_eq_single s
          (fun t _ hts => idem_mul_idem_of_ne Q lam
            ((StendhalTriple.addRed_injective lam).ne hts.symm))
          (fun h => absurd (Finset.mem_univ s) h)
    _ = idem Q lam (s.addRed lam) := idem_mul_idem Q lam _

/-- The idempotent of a new triple absorbs the image of the unit on the left. -/
@[simp]
theorem lastRedIdem_mul_idem (s : StendhalTriple (Fin.init lam) ν) :
    lastRedIdem Q lam * idem Q lam (s.addRed lam) = idem Q lam (s.addRed lam) := by
  classical
  calc lastRedIdem Q lam * idem Q lam (s.addRed lam)
      = ∑ t : StendhalTriple (Fin.init lam) ν,
          idem Q lam (t.addRed lam) * idem Q lam (s.addRed lam) := Finset.sum_mul _ _ _
    _ = idem Q lam (s.addRed lam) * idem Q lam (s.addRed lam) :=
        Finset.sum_eq_single s
          (fun t _ hts => idem_mul_idem_of_ne Q lam
            ((StendhalTriple.addRed_injective lam).ne hts))
          (fun h => absurd (Finset.mem_univ s) h)
    _ = idem Q lam (s.addRed lam) := idem_mul_idem Q lam _

/-- The image of the unit is an idempotent. -/
theorem lastRedIdem_mul_self :
    lastRedIdem Q lam (ν := ν) * lastRedIdem Q lam = lastRedIdem Q lam := by
  calc lastRedIdem Q lam (ν := ν) * lastRedIdem Q lam
      = ∑ t : StendhalTriple (Fin.init lam) ν, idem Q lam (t.addRed lam) * lastRedIdem Q lam :=
        Finset.sum_mul _ _ _
    _ = lastRedIdem Q lam := Finset.sum_congr rfl fun t _ => idem_mul_lastRedIdem Q lam t

/-- The image of a generator when the red strand is added: the class of the generator with
the same picture. -/
noncomputable def addRedGenImage (g : Gen (Fin.init lam) ν) : StendhalAlgebra Q lam ν :=
  mk Q lam (FreeAlgebra.ι k (addRedGen lam g))

/-- The image of a generator absorbs the image of the unit on the right. -/
theorem addRedGenImage_mul_lastRedIdem (g : Gen (Fin.init lam) ν) :
    addRedGenImage Q lam g * lastRedIdem Q lam = addRedGenImage Q lam g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact idem_mul_lastRedIdem Q lam s
  · change dot Q lam a (s.addRed lam) * _ = dot Q lam a (s.addRed lam)
    rw [← dot_mul_idem, mul_assoc, idem_mul_lastRedIdem]
  · change cross Q lam a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h) * _ =
      cross Q lam a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h)
    rw [← cross_mul_idem, mul_assoc, idem_mul_lastRedIdem]
  · change up Q lam (h.addRed lam) * _ = up Q lam (h.addRed lam)
    rw [← up_mul_idem, mul_assoc, idem_mul_lastRedIdem]
  · change down Q lam (h.addRed lam) * _ = down Q lam (h.addRed lam)
    rw [← down_mul_idem, mul_assoc, idem_mul_lastRedIdem]

/-- The image of a generator absorbs the image of the unit on the left. -/
theorem lastRedIdem_mul_addRedGenImage (g : Gen (Fin.init lam) ν) :
    lastRedIdem Q lam * addRedGenImage Q lam g = addRedGenImage Q lam g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact lastRedIdem_mul_idem Q lam s
  · change _ * dot Q lam a (s.addRed lam) = dot Q lam a (s.addRed lam)
    rw [← idem_mul_dot, ← mul_assoc, lastRedIdem_mul_idem]
  · change _ * cross Q lam a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h) =
      cross Q lam a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h)
    rw [← idem_mul_cross, ← mul_assoc, ← StendhalTriple.addRed_swap, lastRedIdem_mul_idem]
  · change _ * up Q lam (h.addRed lam) = up Q lam (h.addRed lam)
    rw [← idem_mul_up, ← mul_assoc, lastRedIdem_mul_idem]
  · change _ * down Q lam (h.addRed lam) = down Q lam (h.addRed lam)
    rw [← idem_mul_down, ← mul_assoc, lastRedIdem_mul_idem]

/-- The images of the generators extend to words: the value of a word is the class of the word
of the generators with the same pictures. -/
theorem lift_addRedGenImage (p : FreeAlgebra k (Gen (Fin.init lam) ν)) :
    FreeAlgebra.lift k (addRedGenImage Q lam) p = mk Q lam (addRedFree lam p) := by
  have h : FreeAlgebra.lift k (addRedGenImage Q lam (ν := ν)) =
      (mk Q lam).comp (addRedFree lam) := by
    apply FreeAlgebra.hom_ext
    funext g
    simp [addRedGenImage, addRedFree]
  rw [h]
  rfl

/-- The images of the generators satisfy the relations of `T̃^{λ⁻}` after multiplication with
the image of the unit. -/
theorem lift_addRedGenImage_rel ⦃p q : FreeAlgebra k (Gen (Fin.init lam) ν)⦄
    (h : Rel Q (Fin.init lam) ν p q) :
    FreeAlgebra.lift k (addRedGenImage Q lam) p * lastRedIdem Q lam =
      FreeAlgebra.lift k (addRedGenImage Q lam) q * lastRedIdem Q lam := by
  rw [lift_addRedGenImage, lift_addRedGenImage]
  rcases addRedFree_rel lam Q h with h | ⟨rfl, rfl⟩
  · rw [mk_rel Q lam h]
  · rw [map_one, map_one, one_mul, finsum_eq_sum_of_fintype, map_sum, map_sum]
    simp only [addRedFree_idemF, mk_idemF]
    exact lastRedIdem_mul_self Q lam

/-- The non-unital homomorphism `T̃^{λ⁻} → T̃^λ` that adds a red strand on the right of all
strands: it sends each generator to the generator with the same picture, and the unit to the
sum of the idempotents of the triples whose last strand is red. -/
noncomputable def addRed :
    StendhalAlgebra Q (Fin.init lam) ν →ₙₐ[k] StendhalAlgebra Q lam ν :=
  (KLRAlgebra.quotLift (Rel Q (Fin.init lam) ν)
    (KLRAlgebra.freeCut (addRedGenImage Q lam) (lastRedIdem Q lam) (lastRedIdem_mul_self Q lam)
      fun g => by rw [addRedGenImage_mul_lastRedIdem, lastRedIdem_mul_addRedGenImage])
    (lift_addRedGenImage_rel Q lam) :)

/-- The map that adds a red strand sends the class of a word to the class of the word with the
same pictures, times the image of the unit. -/
theorem addRed_mk (p : FreeAlgebra k (Gen (Fin.init lam) ν)) :
    addRed Q lam (mk Q (Fin.init lam) p) = mk Q lam (addRedFree lam p) * lastRedIdem Q lam := by
  rw [← lift_addRedGenImage]
  exact KLRAlgebra.quotLift_mk (Rel Q (Fin.init lam) ν) _ _ p

/-- The map that adds a red strand sends the unit to the sum of the idempotents of the new
triples. -/
@[simp]
theorem addRed_one : addRed Q lam (1 : StendhalAlgebra Q (Fin.init lam) ν) = lastRedIdem Q lam := by
  rw [← map_one (mk Q (Fin.init lam)), addRed_mk, map_one, map_one, one_mul]

/-- The map that adds a red strand sends `e(s)` to the idempotent of the new triple. -/
@[simp]
theorem addRed_idem (s : StendhalTriple (Fin.init lam) ν) :
    addRed Q lam (idem Q (Fin.init lam) s) = idem Q lam (s.addRed lam) := by
  rw [idem, addRed_mk, addRedFree_idemF]
  exact idem_mul_lastRedIdem Q lam s

/-- The map that adds a red strand sends a dot to the dot on the same strand. -/
@[simp]
theorem addRed_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple (Fin.init lam) ν) :
    addRed Q lam (dot Q (Fin.init lam) a s) = dot Q lam a (s.addRed lam) := by
  rw [dot, addRed_mk, addRedFree_dotF]
  exact addRedGenImage_mul_lastRedIdem Q lam (Sum.inr (Sum.inl (a, s)))

/-- The map that adds a red strand sends a crossing of two black strands to the crossing of the
same strands. -/
@[simp]
theorem addRed_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple (Fin.init lam) ν)
    (h : s.Adjacent a) :
    addRed Q lam (cross Q (Fin.init lam) a s h) =
      cross Q lam a (s.addRed lam) (StendhalTriple.addRed_adjacent lam h) := by
  rw [cross, addRed_mk, addRedFree_crossF]
  exact addRedGenImage_mul_lastRedIdem Q lam (Sum.inr (Sum.inr (Sum.inl ⟨(a, s), h⟩)))

/-- The map that adds a red strand sends a crossing `up` to the crossing `up` of the new
step. -/
@[simp]
theorem addRed_up {m : Fin l} {s t : StendhalTriple (Fin.init lam) ν} (h : s.Step m t) :
    addRed Q lam (up Q (Fin.init lam) h) = up Q lam (h.addRed lam) := by
  rw [up, addRed_mk, addRedFree_upF]
  exact addRedGenImage_mul_lastRedIdem Q lam
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m, s, t), h⟩))))

/-- The map that adds a red strand sends a crossing `down` to the crossing `down` of the new
step. -/
@[simp]
theorem addRed_down {m : Fin l} {s t : StendhalTriple (Fin.init lam) ν} (h : s.Step m t) :
    addRed Q lam (down Q (Fin.init lam) h) = down Q lam (h.addRed lam) := by
  rw [down, addRed_mk, addRedFree_downF]
  exact addRedGenImage_mul_lastRedIdem Q lam
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m, s, t), h⟩))))

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

/-- A generator and its image when the red strand is added have the same degree. -/
theorem genDegree_addRedGen (g : Gen (Fin.init lam) ν) :
    genDegree c d lam (addRedGen lam g) = genDegree c d (Fin.init lam) g := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · rfl
  · rfl
  · change d ((s.addRed lam).seq (h.addRed lam).strand) *
        lam m.castSucc ((s.addRed lam).seq (h.addRed lam).strand) =
      d (s.seq h.strand) * lam m.castSucc (s.seq h.strand)
    rw [h.addRed_strand lam, StendhalTriple.addRed_seq]
  · change d ((s.addRed lam).seq (h.addRed lam).strand) *
        lam m.castSucc ((s.addRed lam).seq (h.addRed lam).strand) =
      d (s.seq h.strand) * lam m.castSucc (s.seq h.strand)
    rw [h.addRed_strand lam, StendhalTriple.addRed_seq]

/-- The image of the unit has degree `0`. -/
theorem lastRedIdem_mem_grading : lastRedIdem Q lam ∈ grading c d Q lam ν 0 :=
  Submodule.sum_mem _ fun s _ => idem_mem_grading Q lam c d (s.addRed lam)

/-- Adding a red strand keeps the degrees. -/
theorem addRed_mem_grading {x : StendhalAlgebra Q (Fin.init lam) ν} {n : ℤ}
    (hx : x ∈ grading c d Q (Fin.init lam) ν n) : addRed Q lam x ∈ grading c d Q lam ν n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have h1 : (w.map fun g => mk Q (Fin.init lam) (FreeAlgebra.ι k g)).prod =
        mk Q (Fin.init lam) ((w.map (FreeAlgebra.ι k)).prod) := by
      rw [map_list_prod, List.map_map]
      rfl
    have h2 : mk Q lam (addRedFree lam ((w.map (FreeAlgebra.ι k)).prod)) =
        ((w.map (addRedGen lam)).map fun g => mk Q lam (FreeAlgebra.ι k g)).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
      simp [addRedFree]
    have h3 : ((w.map (addRedGen lam)).map (genDegree c d lam)).sum = n := by
      rw [List.map_map, ← hw]
      exact congrArg List.sum (List.map_congr_left fun g _ => genDegree_addRedGen lam c d g)
    rw [h1, addRed_mk, h2, ← add_zero n, ← h3]
    exact mul_mem_grading Q lam c d (prod_mem_grading Q lam c d (w.map (addRedGen lam)))
      (lastRedIdem_mem_grading Q lam c d)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end Grading

end StendhalAlgebra

end KLR
