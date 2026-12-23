import Canon.Kirby.CobordismCategory.BoundaryFunctor

/-!
# Relative cobordisms as morphisms of their category

A compact connected oriented 3-manifold whose boundary is made of two surfaces with one boundary
circle has a class in `Kirby.CobordismCat`.  Its identities, its composition and its tensor product
are those of the manifolds: cylinders, gluing along the common surface, and boundary connected sum.

## Main results

* `Kirby.CobordismCat.exists_cobordism_class`
-/

open CategoryTheory MonoidalCategory FiniteTypeFoundations StatementNotions.RelativeCobordismCat

namespace Kirby.CobordismCat

/-- **The category of relative cobordisms up to homeomorphism.**  Its objects are the compact
connected oriented surfaces with one boundary circle, one for each genus.  Every compact connected
oriented 3-manifold whose boundary is identified with `F_t` and the reversed `F_s`, joined along
their circles, has a class from `F_s` to `F_t`, and each morphism is such a class.  Two have the
same one exactly when a homeomorphism that preserves the orientations respects the identifications
of the boundaries.  The identities are the classes of the cylinders, the composition is gluing, and
the tensor product is the boundary connected sum. -/
theorem exists_cobordism_class :
    Function.Bijective (of : ℕ → CobordismCat) ∧
    ∃ c : ∀ {s t : ℕ}, Cobordism t s → ((of s : CobordismCat) ⟶ of t),
      (∀ {s t : ℕ} (f : (of s : CobordismCat) ⟶ of t), ∃ M : Cobordism t s, c M = f) ∧
      (∀ {s t : ℕ} (M M' : Cobordism t s), c M = c M' ↔ M.Equivalent M') ∧
      (∀ s : ℕ, c (Cobordism.identity s) = 𝟙 (of s : CobordismCat)) ∧
      (∀ {s t u : ℕ} (M : Cobordism t s) (M' : Cobordism u t) (N : Cobordism u s),
        Cobordism.IsComposite M' M N → c N = c M ≫ c M') ∧
      ∀ {s t s' t' : ℕ} (M : Cobordism t s) (M' : Cobordism t' s')
        (N : Cobordism (t + t') (s + s')), Cobordism.IsTensor M M' N → c N = c M ⊗ₘ c M' :=
  ⟨Function.bijective_id, fun M => CobordismClass.mk M, fun f => Quot.exists_rep f,
    fun _ _ => ⟨Cobordism.equivalent_of_mk_eq, fun h => Quot.sound h⟩, fun _ => rfl,
    fun _ _ _ h => (CobordismClass.comp_mk h).symm,
    fun _ _ _ h => (CobordismClass.tensor_mk h).symm⟩

end Kirby.CobordismCat
