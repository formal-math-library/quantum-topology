import Canon.JonesRep.Universal
import Canon.Lemmas.JonesRep.Density
import Canon.Lemmas.JonesRep.PermRep
import Mathlib.Algebra.DirectSum.Module

/-!
# Braiding universality: first lemmas

* If the closed image of a representation contains the special unitary group, every irreducible
  subrepresentation is the whole space, and it satisfies the condition as well.
* Degenerate cases: the irreducible subrepresentations of a trivial representation are lines,
  which satisfy the condition.
* The condition on all irreducible subrepresentations, and the existence of an irreducible
  subrepresentation that is not a line, pass along equivalences of representations, and they
  may be read in a direct sum of representations or in its summands.
* An irreducible subrepresentation on which an intertwining map does not vanish is equivalent
  to its image.
* A property of the numbers of strands that holds at some `m + n` for every `m` holds at
  arbitrarily large numbers.
* Obstruction: for `n ≥ 3` the permutation representation of the braid group `B_n` has an
  irreducible subrepresentation of dimension at least two with finite image.
-/

namespace JonesRep

open Representation

section Subrepresentations

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {V' : Type*} [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ G V} {σ : Representation ℂ G V'}

/-- If the closed image of a representation contains the special unitary group, then every
irreducible subrepresentation is the whole space. -/
theorem toSubmodule_eq_top_of_closureContainsSU (h : ClosureContainsSU ρ)
    (W : Subrepresentation ρ) (hW : W.toRepresentation.IsIrreducible) : W.toSubmodule = ⊤ := by
  have hne := toSubmodule_ne_bot_of_isIrreducible W hW
  obtain ⟨m, b, -, -⟩ := id h
  have : Module.Finite ℂ V := Module.Finite.of_basis b
  rcases Nat.lt_or_ge (Module.finrank ℂ V) 2 with h2 | h2
  · apply Submodule.eq_top_of_finrank_eq
    have h1 : 1 ≤ Module.finrank ℂ W.toSubmodule := Submodule.one_le_finrank_iff.mpr hne
    have h3 := Submodule.finrank_le W.toSubmodule
    omega
  · have := h.isIrreducible h2
    rcases eq_bot_or_eq_top W with hb | ht
    · exact absurd (congrArg Subrepresentation.toSubmodule hb) hne
    · exact congrArg Subrepresentation.toSubmodule ht

/-- If the closed image of a representation contains the special unitary group, then the same
holds for each of its irreducible subrepresentations. -/
theorem closureContainsSU_subrepresentation (h : ClosureContainsSU ρ)
    (W : Subrepresentation ρ) (hW : W.toRepresentation.IsIrreducible) :
    ClosureContainsSU W.toRepresentation :=
  ClosureContainsSU.of_equiv
    (equivOfToSubmoduleEqTop W (toSubmodule_eq_top_of_closureContainsSU h W hW)).symm h

/-- A representation on a line on which every element acts as the identity satisfies
`ClosureContainsSU`: the special unitary group of a line is trivial. -/
theorem closureContainsSU_of_forall_eq_id_of_finrank_eq_one (hρ : ∀ g, ρ g = LinearMap.id)
    (h1 : Module.finrank ℂ V = 1) : ClosureContainsSU ρ := by
  have : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  exact closureContainsSU_of_unitary_of_le_one ρ (Module.finBasisOfFinrankEq ℂ V h1)
    (fun g => by
      rw [hρ g, LinearMap.toMatrix_id]
      exact one_mem _) le_rfl

/-- Every irreducible subrepresentation of a representation on which every element acts as the
identity satisfies `ClosureContainsSU`: it is a line. -/
theorem closureContainsSU_subrepresentation_of_forall_eq_id (hρ : ∀ g, ρ g = LinearMap.id)
    (W : Subrepresentation ρ) (hW : W.toRepresentation.IsIrreducible) :
    ClosureContainsSU W.toRepresentation :=
  closureContainsSU_of_forall_eq_id_of_finrank_eq_one
    (fun g => by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change ρ g v = v
      rw [hρ g]
      rfl)
    (finrank_eq_one_of_isIrreducible_of_forall_eq_id hρ W hW)

/-- For `n ≥ 3` the closed image of the braid group `B_n` on the vectors of `ℂ^n` with
coordinate sum zero does not contain the special unitary group: the image is finite. -/
theorem not_closureContainsSU_sumZero {n : ℕ} (hn : 3 ≤ n) :
    ¬ ClosureContainsSU (sumZero n).toRepresentation :=
  not_closureContainsSU_of_finite_range (finite_range_sumZero n)
    (le_trans (by omega) (le_finrank_sumZero n))

/-- A subrepresentation of a representation with finite image has finite image. -/
theorem finite_range_toRepresentation (W : Subrepresentation ρ) (h : (Set.range ρ).Finite) :
    (Set.range W.toRepresentation).Finite := by
  classical
  let F : Module.End ℂ V → Module.End ℂ W.toSubmodule := fun φ =>
    if hφ : ∃ g, ρ g = φ then W.toRepresentation hφ.choose else 0
  refine (h.image F).subset ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨ρ g, ⟨g, rfl⟩, ?_⟩
  have hg : ∃ g', ρ g' = ρ g := ⟨g, rfl⟩
  change (if hφ : ∃ g', ρ g' = ρ g then W.toRepresentation hφ.choose else 0) = _
  rw [dif_pos hg]
  refine LinearMap.ext fun v => Subtype.ext ?_
  change ρ hg.choose v = ρ g v
  rw [hg.choose_spec]

end Subrepresentations

section Equiv

variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {V' : Type*} [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ G V} {σ : Representation ℂ G V'}

/-- Equivalent representations have the same dimension. -/
theorem finrank_eq_of_equiv (φ : ρ.Equiv σ) : Module.finrank ℂ V = Module.finrank ℂ V' :=
  φ.toLinearEquiv.finrank_eq

/-- If the closed image of a representation contains the special unitary group of each of its
irreducible subrepresentations, the same holds for every equivalent representation. -/
theorem closureContainsSU_subrepresentation_of_equiv (φ : ρ.Equiv σ)
    (h : ∀ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible →
      ClosureContainsSU W.toRepresentation)
    (W : Subrepresentation σ) (hW : W.toRepresentation.IsIrreducible) :
    ClosureContainsSU W.toRepresentation := by
  have e := equivMapSubrepresentation φ.symm W
  exact ClosureContainsSU.of_equiv e.symm
    (h (mapSubrepresentation φ.symm W) (isIrreducible_of_equiv e hW))

/-- An irreducible subrepresentation that is not a line passes along an equivalence of
representations. -/
theorem exists_isIrreducible_finrank_ne_one_of_equiv (φ : ρ.Equiv σ)
    (h : ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1) :
    ∃ W : Subrepresentation σ, W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1 := by
  obtain ⟨W, hW, h1⟩ := h
  have e := equivMapSubrepresentation φ W
  exact ⟨mapSubrepresentation φ W, isIrreducible_of_equiv e hW,
    fun h => h1 ((finrank_eq_of_equiv e).trans h)⟩

/-- An irreducible subrepresentation of dimension greater than one passes along an equivalence
of representations. -/
theorem exists_isIrreducible_one_lt_finrank_of_equiv (φ : ρ.Equiv σ)
    (h : ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible ∧
      1 < Module.finrank ℂ W.toSubmodule) :
    ∃ W : Subrepresentation σ, W.toRepresentation.IsIrreducible ∧
      1 < Module.finrank ℂ W.toSubmodule := by
  obtain ⟨W, hW, h2⟩ := h
  have e := equivMapSubrepresentation φ W
  exact ⟨mapSubrepresentation φ W, isIrreducible_of_equiv e hW, (finrank_eq_of_equiv e) ▸ h2⟩

/-- An irreducible subrepresentation on which the closed image contains the special unitary
group has positive dimension: it has a finite basis and is not zero. -/
theorem finrank_pos_of_closureContainsSU (W : Subrepresentation ρ)
    (hW : W.toRepresentation.IsIrreducible) (hc : ClosureContainsSU W.toRepresentation) :
    0 < Module.finrank ℂ W.toSubmodule := by
  obtain ⟨k, b, -, -⟩ := id hc
  have : Module.Finite ℂ W.toSubmodule := Module.Finite.of_basis b
  exact Submodule.one_le_finrank_iff.mpr (toSubmodule_ne_bot_of_isIrreducible W hW)

/-- An irreducible subrepresentation that is not a line and on which the closed image contains
the special unitary group has dimension greater than one. -/
theorem one_lt_finrank_of_closureContainsSU_of_ne_one (W : Subrepresentation ρ)
    (hW : W.toRepresentation.IsIrreducible) (hc : ClosureContainsSU W.toRepresentation)
    (h1 : Module.finrank ℂ W.toSubmodule ≠ 1) : 1 < Module.finrank ℂ W.toSubmodule := by
  have := finrank_pos_of_closureContainsSU W hW hc
  omega

/-- A representation of dimension at least two whose closed image contains the special unitary
group has an irreducible subrepresentation that is not a line: the whole space. -/
theorem exists_isIrreducible_finrank_ne_one_of_closureContainsSU (h : ClosureContainsSU ρ)
    (h2 : 2 ≤ Module.finrank ℂ V) :
    ∃ W : Subrepresentation ρ, W.toRepresentation.IsIrreducible ∧
      Module.finrank ℂ W.toSubmodule ≠ 1 := by
  have e := equivOfToSubmoduleEqTop (⊤ : Subrepresentation ρ) rfl
  refine ⟨⊤, isIrreducible_of_equiv e.symm (h.isIrreducible h2), fun h1 => ?_⟩
  have := finrank_eq_of_equiv e
  omega

/-- An irreducible subrepresentation on which an intertwining map does not vanish is equivalent
to a subrepresentation of the target: its image. -/
theorem exists_equiv_subrepresentation_of_intertwiningMap (f : IntertwiningMap ρ σ)
    (W : Subrepresentation ρ) (hW : W.toRepresentation.IsIrreducible) {w : V}
    (hw : w ∈ W.toSubmodule) (hfw : f w ≠ 0) :
    ∃ W' : Subrepresentation σ, Nonempty (W.toRepresentation.Equiv W'.toRepresentation) := by
  let f' : IntertwiningMap W.toRepresentation σ :=
    { toLinearMap := f.toLinearMap ∘ₗ W.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        exact LinearMap.congr_fun (f.isIntertwining' g) v }
  have hf : Function.Injective f' := by
    rcases IsIrreducible.injective_or_eq_zero f' with hinj | h0
    · exact hinj
    · exfalso
      apply hfw
      have := congrArg (fun φ : IntertwiningMap W.toRepresentation σ => φ ⟨w, hw⟩) h0
      exact this
  exact ⟨f'.range, ⟨equivRangeOfInjective f' hf⟩⟩

end Equiv

section DirectSum

variable {G : Type*} [Monoid G] {L : Type*} [DecidableEq L] {V : L → Type*}
  [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)] (ρ : ∀ t, Representation ℂ G (V t))

/-- A subrepresentation of a summand is equivalent to a subrepresentation of the direct sum:
its image under the inclusion of the summand. -/
theorem exists_equiv_subrepresentation_directSum (t : L) (W : Subrepresentation (ρ t)) :
    ∃ W' : Subrepresentation (Representation.directSum ρ),
      Nonempty (W.toRepresentation.Equiv W'.toRepresentation) := by
  let f : IntertwiningMap W.toRepresentation (Representation.directSum ρ) :=
    { toLinearMap := DirectSum.lof ℂ L V t ∘ₗ W.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        change DirectSum.lof ℂ L V t (ρ t g v) =
          DirectSum.lmap (fun i => ρ i g) (DirectSum.lof ℂ L V t v)
        rw [DirectSum.lmap_lof] }
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (DirectSum.of_injective (β := V) t hxy)
  exact ⟨f.range, ⟨equivRangeOfInjective f hf⟩⟩

omit [DecidableEq L] in
/-- An irreducible subrepresentation of a direct sum is equivalent to a subrepresentation of
one of the summands: its image under a projection that does not vanish on it. -/
theorem exists_equiv_subrepresentation_summand
    (W : Subrepresentation (Representation.directSum ρ))
    (hW : W.toRepresentation.IsIrreducible) :
    ∃ (t : L) (W' : Subrepresentation (ρ t)),
      Nonempty (W.toRepresentation.Equiv W'.toRepresentation) := by
  -- a label on which `W` has a nonzero component
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 (toSubmodule_ne_bot_of_isIrreducible W hW)
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (DirectSum.ext (fun i => by rw [hcon i]; rfl))
  -- the projection to the summand of label `t`, restricted to `W`
  let f : IntertwiningMap W.toRepresentation (ρ t) :=
    { toLinearMap := DirectSum.component ℂ L V t ∘ₗ W.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        rfl }
  have hf : Function.Injective f := by
    rcases IsIrreducible.injective_or_eq_zero f with hinj | h0
    · exact hinj
    · exfalso
      apply ht
      have := congrArg (fun φ : IntertwiningMap W.toRepresentation (ρ t) => φ ⟨w, hw⟩) h0
      exact this
  exact ⟨t, f.range, ⟨equivRangeOfInjective f hf⟩⟩

/-- The irreducible subrepresentations may be taken in the direct sum of the spaces of all
labels: the closed image contains the special unitary group of every irreducible
subrepresentation of the direct sum exactly when it does so for every irreducible
subrepresentation of every summand. -/
theorem closureContainsSU_subrepresentation_directSum_iff :
    (∀ W : Subrepresentation (Representation.directSum ρ), W.toRepresentation.IsIrreducible →
      ClosureContainsSU W.toRepresentation) ↔
      ∀ (t : L) (W : Subrepresentation (ρ t)), W.toRepresentation.IsIrreducible →
        ClosureContainsSU W.toRepresentation := by
  constructor
  · intro h t W hW
    obtain ⟨W', ⟨e⟩⟩ := exists_equiv_subrepresentation_directSum ρ t W
    exact ClosureContainsSU.of_equiv e.symm (h W' (isIrreducible_of_equiv e hW))
  · intro h W hW
    obtain ⟨t, W', ⟨e⟩⟩ := exists_equiv_subrepresentation_summand ρ W hW
    exact ClosureContainsSU.of_equiv e.symm (h t W' (isIrreducible_of_equiv e hW))

/-- The direct sum has an irreducible subrepresentation of dimension greater than one exactly
when one of the summands has one. -/
theorem exists_isIrreducible_one_lt_finrank_directSum_iff :
    (∃ W : Subrepresentation (Representation.directSum ρ), W.toRepresentation.IsIrreducible ∧
      1 < Module.finrank ℂ W.toSubmodule) ↔
      ∃ (t : L) (W : Subrepresentation (ρ t)), W.toRepresentation.IsIrreducible ∧
        1 < Module.finrank ℂ W.toSubmodule := by
  constructor
  · rintro ⟨W, hW, h1⟩
    obtain ⟨t, W', ⟨e⟩⟩ := exists_equiv_subrepresentation_summand ρ W hW
    exact ⟨t, W', isIrreducible_of_equiv e hW, (finrank_eq_of_equiv e) ▸ h1⟩
  · rintro ⟨t, W, hW, h1⟩
    obtain ⟨W', ⟨e⟩⟩ := exists_equiv_subrepresentation_directSum ρ t W
    exact ⟨W', isIrreducible_of_equiv e hW, (finrank_eq_of_equiv e) ▸ h1⟩

end DirectSum

section Sequences

/-- A property that holds at some number `m + n` for every `m` holds at arbitrarily large
numbers. -/
theorem forall_exists_add_iff {P : ℕ → Prop} :
    (∀ m : ℕ, ∃ n : ℕ, P (m + n)) ↔ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ P n :=
  ⟨fun h m => (h m).elim fun n hn => ⟨m + n, Nat.le_add_right m n, hn⟩,
    fun h m => (h m).elim fun n hn => ⟨n - m, (Nat.add_sub_cancel' hn.1).symm ▸ hn.2⟩⟩

end Sequences

end JonesRep
