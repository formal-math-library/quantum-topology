import Canon.Lemmas.KazhdanWenzl.WordPieri
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.Links3.KazhdanWenzl.PieriRule
import Canon.Lemmas.FieldTheoryResults.Spherical.Dualizable.SemisimpleObjects

/-!
# The Pieri rule for the vector comodule

The proof of the theorem of Kazhdan and Wenzl decomposes the comodules of words over `O_q(SL_n)`.
The objects that it finds, one for every Young diagram with at most `n` rows, obey the official
Pieri rule for the vector comodule.

## Main result

* `Published3.Links.exists_isPieriFamily_wordPieri`
-/

open CategoryTheory KazhdanWenzl QuantumGroup QuantumGroup.OqSL

universe u

namespace Published3.Links

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)
  (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2))

/-- The objects of the Pieri system of the vector comodule are simple. -/
theorem simple_wordPieri (m : ℕ) (l : YDn n m) : Simple ((wordPieri q n ht).T m l) := by
  have : TensorCat.IsLocallyFinite k (FDComod k (OqSL k q n).1) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have := isSemisimple_fdComod q n ht
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k (FDComod k (OqSL k q n).1)
  refine FieldTheoryResults.Spherical.simple_of_finrank_end_eq_one (k := k) ?_
  rw [finrank_eq_one_iff_of_nonzero' (𝟙 _) ((wordPieri q n ht).ne_zero m l)]
  exact fun f => ((wordPieri q n ht).scalar m l f).imp fun _ h => h.symm

/-- **The Pieri rule for the vector comodule of `O_q(SL_n)`.**  The objects of the Pieri system of
the proof, for `q ^ 2` admissible, obey the official Pieri rule. -/
theorem exists_isPieriFamily_wordPieri : ∃ T : YoungDiagram → FDComod k (OqSL k q n).1,
    IsPieriFamily n (vectorComodule q n) T ∧
      ∀ m (l : YDn n m), Nonempty (T l.1 ≅ (wordPieri q n ht).T m l) :=
  ⟨_, PieriRule.isPieriFamily (wordPieri q n ht) (simple_wordPieri q n ht),
    fun _ l => ⟨PieriRule.objIso _ l.1 l.2.1 l.2.2⟩⟩

end Published3.Links
