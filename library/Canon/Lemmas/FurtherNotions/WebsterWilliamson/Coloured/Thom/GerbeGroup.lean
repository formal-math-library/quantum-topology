import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Gerbe

/-!
# The group of a trivial gerbe

If the group of a quotient stack is connected and has a universal point, then so does the group of
the trivial gerbe.

## Main results

* `WebsterWilliamson.QuotientStack.gerbe.hasConnectedGroup`: the group is connected.
* `WebsterWilliamson.QuotientStack.gerbe.existsUnique_mapGroup`: the universal point.
* `WebsterWilliamson.QuotientStack.gerbe.smooth_laurent`: its ring is smooth.
-/

open CategoryTheory LaurentPolynomial

noncomputable section

namespace WebsterWilliamson.QuotientStack.gerbe

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The Laurent polynomials over a smooth algebra are a smooth algebra. -/
theorem smooth_laurent {H : Type*} [CommRing H] [Algebra k H] [Algebra.Smooth k H] :
    Algebra.Smooth k H[T;T⁻¹] := by
  have : IsScalarTower H (Polynomial H) H[T;T⁻¹] :=
    .of_algebraMap_eq fun a ↦ (Polynomial.toLaurent_C a).symm
  have h₁ : Algebra.FinitePresentation (Polynomial H) H[T;T⁻¹] :=
    IsLocalization.Away.finitePresentation Polynomial.X
  have h₂ : Algebra.FinitePresentation H H[T;T⁻¹] := .trans H (Polynomial H) H[T;T⁻¹]
  have h₃ : Algebra.Smooth H H[T;T⁻¹] := ⟨formallySmooth_laurent H, h₂⟩
  exact .comp k H H[T;T⁻¹]

/-- The group of a trivial gerbe is connected, if the group of the quotient stack is. -/
theorem hasConnectedGroup (h : S.HasConnectedGroup) : S.gerbe.HasConnectedGroup := by
  intro L _ _ t
  obtain ⟨t, u⟩ : S.Group L × Lˣ := t
  obtain ⟨D, _, _, _, i, s, a, b, ha, hb, has, hbs⟩ := h L t
  let j : D →ₐ[k] D[T;T⁻¹] := IsScalarTower.toAlgHom k D _
  have key (c : D →ₐ[k] L) (v : Lˣ) : (laurentLift c v).comp j = c := AlgHom.ext (laurentLift_C c v)
  have key' (c : D →ₐ[k] L) (v : Lˣ) : mapGroup (S := S.gerbe) (laurentLift c v)
      ((mapGroup j s, laurentUnit D) : S.Group D[T;T⁻¹] × D[T;T⁻¹]ˣ) = (mapGroup c s, v) :=
    Prod.ext ((mapGroup_comp _ _ _).symm.trans (congrArg (mapGroup · s) (key c v)))
      (map_laurentLift c v)
  refine ⟨D[T;T⁻¹], _, inferInstance, _, j.comp i, ((mapGroup j s, laurentUnit D) : S.Group _ × _ˣ),
    laurentLift a 1, laurentLift b u, ?_, ?_, ?_, ?_⟩
  · rw [← AlgHom.comp_assoc, key, ha]
  · rw [← AlgHom.comp_assoc, key, hb]
  · exact (key' a 1).trans (Prod.ext has rfl)
  · exact (key' b u).trans (Prod.ext hbs rfl)

variable {H : Type} [CommRing H] [Algebra k H] {g : S.Group H}
  (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B), ∃! f : H →ₐ[k] B, mapGroup f g = y)

include hg

/-- The group of a trivial gerbe has a universal point, if the group of the quotient stack has
one. -/
theorem existsUnique_mapGroup (B : Type) [CommRing B] [Algebra k B] (y : S.gerbe.Group B) :
    ∃! f : H[T;T⁻¹] →ₐ[k] B, mapGroup (S := S.gerbe) f
      ((mapGroup (IsScalarTower.toAlgHom k H _) g, laurentUnit H) : S.Group _ × _ˣ) = y := by
  obtain ⟨y, u⟩ : S.Group B × Bˣ := y
  obtain ⟨f, hf, hf'⟩ := hg B y
  have key (c : H →ₐ[k] B) (v : Bˣ) : (laurentLift c v).comp (IsScalarTower.toAlgHom k H _) = c :=
    AlgHom.ext (laurentLift_C c v)
  refine ⟨laurentLift f u, Prod.ext ?_ (map_laurentLift f u),
    fun f' h ↦ laurent_hom_ext (fun a ↦ ?_) ?_⟩
  · exact (mapGroup_comp _ _ _).symm.trans ((congrArg (mapGroup · g) (key f u)).trans hf)
  · have h₁ := hf' (f'.comp (IsScalarTower.toAlgHom k H _))
      ((mapGroup_comp _ _ _).trans (congrArg Prod.fst h))
    exact congr($h₁ a).trans (laurentLift_C f u a).symm
  · exact (congrArg Prod.snd h).trans (map_laurentLift f u).symm

end WebsterWilliamson.QuotientStack.gerbe
