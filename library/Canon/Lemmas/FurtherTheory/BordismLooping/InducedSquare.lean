import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels

/-!
# The square of a functor that a morphism induces

A functor on homotopy categories that is induced by a morphism of symmetric monoidal Segal spaces
which extends a map `c` along `i` extends the functor of `c` along that of `i`.

## Main results

* `HigherBord.IsInducedBySymmetricMonoidalMap.nonempty_iso`
-/

open CategoryTheory HigherCat

namespace HigherBord

variable {P A T : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {i : P ⟶ A} {c : P ⟶ T}
  {G : hoCat (A.obj (1 : ℕ)) ⥤ hoCat (T.obj (1 : ℕ))}

/-- The functor of a morphism that extends `c` along `i` extends, up to isomorphism, the functor of
`c` along that of `i`. -/
theorem IsInducedBySymmetricMonoidalMap.nonempty_iso
    (h : IsInducedBySymmetricMonoidalMap i c G) (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) :
    Nonempty (hoCat.map (i.app (1 : ℕ)) ⋙ G ≅ hoCat.map (c.app (1 : ℕ))) := by
  obtain ⟨T', w, Z, β, hT', hw, h₀, h₁, ⟨γ⟩⟩ := h
  have hT : IsSymmetricMonoidal T :=
    (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise w kT
      (fun m K => (hT'.1 m).1.kanComplex_obj 0 K.unop) hw).2 hT'
  have := FurtherTheory.isEquivalence_hoCat_map_app hT hT' w hw
  obtain ⟨ε⟩ := FurtherTheory.nonempty_hoCat_map_iso_ev hT' β
  rw [h₀, h₁, NatTrans.comp_app, NatTrans.comp_app, hoCat.map_comp, hoCat.map_comp] at ε
  exact ⟨((Functor.whiskeringRight _ _ _).obj (hoCat.map (w.app (1 : ℕ)))).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ γ ≪≫ ε)⟩

end HigherBord
