/-
Functors induced on a composite with the regular module category by a translation.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors

/-!
# Translations of a composite with a free factor

A composite of the regular module category of `E` with a bimodule category `N` is `N` itself. An
endofunctor of the regular module category is a translation by the image `b` of the unit, and the
functor that it induces together with an endofunctor `g` of `N` is, on objects, `n ↦ b ⊙ g n`.
So the two sides of a boundary square act on the composite by the action of `E` on `N`.

* `FusionFieldTheory.Boundary.nonempty_induced_pure_unit_iso`: the induced functor on the
  generating pure tensors.
* `FusionFieldTheory.Boundary.exists_equivalence_induced`: the same through the equivalence of
  the composite with `N`.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

namespace FusionFieldTheory.Boundary

universe w

variable {k : Type w} [Field k] {A E : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k E A}
  {Q Q' : FinBimodCat k (FinTensorCat.vect k) A}

/-- The functor induced by `f` and `g` sends the generating pure tensor of `n` to that of
`f 𝟙 ⊙ g n`. -/
theorem nonempty_induced_pure_unit_iso (c : Composite (vectRegular E) N Q)
    (c' : Composite (vectRegular E) N' Q') {f : vectRegular E ⟶ vectRegular E} {g : N ⟶ N'}
    {H : Q ⟶ Q'} (h : c.IsInduced c' f g H) (n : N.carrier) {b : E.carrier}
    (eb : f.toFunctor.obj (𝟙_ E.carrier) ≅ b) :
    Nonempty (H.toFunctor.obj (Dualizable.pureTensor c (𝟙_ E.carrier) n) ≅
      Dualizable.pureTensor c' (𝟙_ E.carrier) (b ⊙ₗ g.toFunctor.obj n)) := by
  obtain ⟨e, -⟩ := h
  refine ⟨e (𝟙_ E.carrier) n ≪≫ Dualizable.pureTensorIso c' (eb ≪≫ (λ_ b).symm) (Iso.refl _) ≪≫
    ?_⟩
  exact c'.functor.balancing (𝟙_ E.carrier) b (g.toFunctor.obj n)

/-- A composite with the regular module category is the second factor, compatibly with induced
functors: a pair of endofunctors acts by the image of the unit followed by the second one. -/
theorem exists_equivalence_induced (c : Composite (vectRegular E) N Q) :
    ∃ Φ : N.carrier ≌ Q.carrier,
      (∀ n, Nonempty (Φ.functor.obj n ≅ Dualizable.pureTensor c (𝟙_ E.carrier) n)) ∧
      ∀ {f : vectRegular E ⟶ vectRegular E} {g : N ⟶ N} {H : Q ⟶ Q},
        c.IsInduced c f g H → ∀ (n : N.carrier) {b : E.carrier},
          Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅ b) →
            Nonempty (H.toFunctor.obj (Φ.functor.obj n) ≅
              Φ.functor.obj (b ⊙ₗ g.toFunctor.obj n)) := by
  obtain ⟨Φ, -, h⟩ := Dualizable.exists_equivalence_composite_vectRegular c
  have h' : ∀ n, Nonempty (Φ.functor.obj n ≅ Dualizable.pureTensor c (𝟙_ E.carrier) n) :=
    fun n => ⟨Φ.functor.mapIso (λₗ n).symm ≪≫ (h _ _).some⟩
  refine ⟨Φ, h', fun hH n b hb => ?_⟩
  obtain ⟨eb⟩ := hb
  obtain ⟨i⟩ := nonempty_induced_pure_unit_iso c c hH n eb
  exact ⟨_root_.CategoryTheory.Functor.mapIso _ (h' n).some ≪≫ i ≪≫ (h' _).some.symm⟩

end FusionFieldTheory.Boundary
