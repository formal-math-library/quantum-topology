/-
The class of a generator that spans the homology of a subcomplex is carried along up to sign.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Subcomplexes

/-!
# Generators that are carried along up to sign

Over the integers an isomorphism that carries the classes on one generator to those on another one
carries the class of the first to a multiple of that of the second.  The multiple is a unit if the
two generators span the homology of corresponding subcomplexes.  A generator spans the homology of
the subcomplex on it, and isomorphisms that restrict to subcomplexes carry this property along.

## Main definition

* `FurtherProofs.ContactClass.Spans c T v`: the cycle `v` spans the homology of the subcomplex on
  the generators in `T`, freely.

## Main results

* `FurtherProofs.ContactClass.spans_hatChain`: the subcomplex on one generator.
* `FurtherProofs.ContactClass.RestrictsTo.exists_spans`,
  `FurtherProofs.ContactClass.RestrictsTo.spans_hatChain`: cycles that span are carried along.
* `FurtherProofs.ContactClass.RestrictsTo.eq_or_eq_neg`: the class of a generator that spans.
-/

open FloerAnalysis HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {G G' ι : Type*} [Preorder ι] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}

/-- The generator `x` as a chain of the hat complex. -/
abbrev hatChain (x : G) : G × Flavour.hat.levels →₀ ℤ :=
  Finsupp.single (x, ⟨0, rfl⟩) 1

/-- The cycle `v` on the generators in `T` *spans* the homology of the subcomplex on them, which is
free of rank one. -/
structure Spans (c : G → G → ℤ → ℤ) (T : Set G) (v : G × Flavour.hat.levels →₀ ℤ) : Prop where
  /-- It is a cycle on the generators. -/
  mem : v ∈ cyclesOn c T
  /-- Every cycle there is a multiple of it up to a boundary there. -/
  exists_smul : ∀ w ∈ cyclesOn c T, ∃ k : ℤ, w - k • v ∈ boundariesOn c T
  /-- No multiple of it is a boundary there. -/
  eq_zero : ∀ k : ℤ, k • v ∈ boundariesOn c T → k = 0

/-- The chains on one generator are its multiples. -/
theorem exists_eq_smul_hatChain {x : G} {v : G × Flavour.hat.levels →₀ ℤ} {T : Set G}
    (hv : v ∈ chainsOn ℤ T) (hT : T ⊆ {x}) : ∃ k : ℤ, v = k • hatChain x := by
  refine ⟨v (x, ⟨0, rfl⟩), ?_⟩
  rw [Finsupp.smul_single_one]
  refine Finsupp.eq_single_iff.2 ⟨fun p hp => Finset.mem_singleton.2 (Prod.ext (hT (hv hp)) ?_), rfl⟩
  exact Subtype.ext p.2.2

/-- A generator that is a cycle spans the homology of the subcomplex on it. -/
theorem spans_hatChain {x : G} (hx : levelDifferential c Flavour.hat.levels (hatChain x) = 0) :
    Spans c {x} (hatChain x) := by
  refine ⟨⟨Finsupp.single_mem_supported ℤ 1 rfl, hx⟩, fun w hw => ?_, fun k hk => ?_⟩
  · obtain ⟨k, rfl⟩ := exists_eq_smul_hatChain hw.1 subset_rfl
    exact ⟨k, by simp⟩
  · obtain ⟨b, hb, h1⟩ := hk
    obtain ⟨l, rfl⟩ := exists_eq_smul_hatChain hb subset_rfl
    rw [map_smul, hx, smul_zero] at h1
    simpa using h1.symm

/-- The negative of a cycle has the negative class. -/
theorem HasClass.neg {v : G × Flavour.hat.levels →₀ ℤ} {h : levelHomology c Flavour.hat.levels}
    (hv : HasClass v h) : HasClass (-v) (-h) := by
  obtain ⟨hv, rfl⟩ := hv
  exact ⟨map_neg (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)) v ▸ neg_mem hv,
    (congrArg Submodule.Quotient.mk (Subtype.ext (map_neg _ v))).trans (Submodule.Quotient.mk_neg _)⟩

theorem Spans.neg {T : Set G} {v : G × Flavour.hat.levels →₀ ℤ} (hv : Spans c T v) :
    Spans c T (-v) :=
  ⟨neg_mem hv.mem, fun w hw => (hv.exists_smul w hw).imp' Neg.neg fun k hk => by simpa using hk,
    fun k hk => hv.eq_zero k (by simpa using hk)⟩

/-- Two cycles that span the homology of a subcomplex agree up to sign and a boundary. -/
theorem Spans.sub_mem_or_add_mem {T : Set G} {v w : G × Flavour.hat.levels →₀ ℤ} (hv : Spans c T v)
    (hw : Spans c T w) : w - v ∈ boundariesOn c T ∨ w + v ∈ boundariesOn c T := by
  obtain ⟨k, hk⟩ := hv.exists_smul w hw.mem
  obtain ⟨l, hl⟩ := hw.exists_smul v hv.mem
  have h1 := hv.eq_zero (1 - l * k) (by
    convert add_mem hl (Submodule.smul_mem _ l hk) using 1
    module)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' (sub_eq_zero.1 h1).symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl (by simpa using hk)
  · exact .inr (by simpa using hk)

variable {T : ι → Set G} {T' : ι → Set G'}
  {F : levelHomology c Flavour.hat.levels ≃ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}

/-- A cycle that spans the homology of a subcomplex is carried to such a cycle. -/
theorem RestrictsTo.exists_spans (h : RestrictsTo T T' F) {i j : ι} (hij : i ≤ j)
    {v : G × Flavour.hat.levels →₀ ℤ} (hv : Spans c (T j) v) (hvi : v ∈ cyclesOn c (T i)) :
    ∃ w ∈ cyclesOn c' (T' i), Spans c' (T' j) w ∧ ∀ a, HasClass v a → HasClass w (F a) := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨w, hw⟩ := (h i).1 v hvi
  have hwj := hρ hij hw
  refine ⟨w, ((h i).2.2 _ _ hw).2.1, ⟨((h j).2.2 _ _ hwj).2.1, fun u hu => ?_, fun k hk => ?_⟩,
    fun a => (((h j).2.2 _ _ hwj).2.2.2 a).1⟩
  · obtain ⟨t, ht⟩ := (h j).2.1 u hu
    obtain ⟨k, hk⟩ := hv.exists_smul t ((h j).2.2 _ _ ht).1
    exact ⟨k, ((h j).2.2 _ _ (sub_mem ht ((ρ j).smul_mem k hwj))).2.2.1.1 hk⟩
  · exact hv.eq_zero k (((h j).2.2 _ _ ((ρ j).smul_mem k hwj)).2.2.1.2 hk)

/-- **A generator spans** the homology of a subcomplex if a cycle that does so is carried to it. -/
theorem RestrictsTo.spans_hatChain (h : RestrictsTo T T' F) {i j : ι} (hij : i ≤ j)
    {v : G × Flavour.hat.levels →₀ ℤ} (hv : Spans c (T j) v) (hvi : v ∈ cyclesOn c (T i)) {x' : G'}
    (hx' : T' i ⊆ {x'}) (hc' : hatChain x' ∈ cyclesOn c' (T' j)) :
    Spans c' (T' j) (hatChain x') := by
  obtain ⟨w, hw, hwj, -⟩ := h.exists_spans hij hv hvi
  obtain ⟨k, rfl⟩ := exists_eq_smul_hatChain hw.1 hx'
  obtain ⟨l, hl⟩ := hwj.exists_smul _ hc'
  have h1 := hwj.eq_zero (1 - l * k) (by
    convert Submodule.smul_mem _ k hl using 1
    module)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' (sub_eq_zero.1 h1).symm with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simpa using hwj
  · simpa using hwj.neg

/-- **The class of a generator that spans** the homology of a subcomplex is carried to that of a
generator that spans the homology of the corresponding subcomplex, up to sign. -/
theorem RestrictsTo.eq_or_eq_neg (h : RestrictsTo T T' F) {i : ι} {x : G} {x' : G'}
    (hx : Spans c (T i) (hatChain x)) (hx' : Spans c' (T' i) (hatChain x'))
    {a : levelHomology c Flavour.hat.levels} {a' : levelHomology c' Flavour.hat.levels}
    (ha : IsGeneratorClass x a) (ha' : IsGeneratorClass x' a') : F a = a' ∨ F a = -a' := by
  obtain ⟨w, hw, hwi, h1⟩ := h.exists_spans le_rfl hx hx.mem
  have h2 : HasClass w (F a) := h1 a ha
  have h3 : HasClass (hatChain x') a' := ha'
  rcases hx'.sub_mem_or_add_mem hwi with h4 | h4
  · exact .inl (h2.unique ((h3.iff_of_cycle hw.2).2 (LinearMap.map_le_range h4)))
  · exact .inr (h2.unique ((h3.neg.iff_of_cycle hw.2).2 (by
      simpa using LinearMap.map_le_range h4)))

end FurtherProofs.ContactClass

end
