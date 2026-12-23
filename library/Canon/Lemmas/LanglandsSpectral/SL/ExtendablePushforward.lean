import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.LanglandsSpectral.SL.ExtendableStrict

/-!
# Pushforwards extend along enlargements

Let `r : A ⥤ Z` be pullback to a space over the finite subsets, `rM` that to the enlargements
pulled back along the larger end, `t` pullback along that base change and `χ` along restriction to
the smaller end, all commuting strictly and trivial on trivial enlargements.  If pushforward
commutes with pullback along the larger end at `O` and `O` has the same pullbacks along `t` and
`χ`, its pushforward extends along enlargements.

## Main results

* `LanglandsSpectral.isExtendable_rightAdjoint`: the statement.
-/

namespace LanglandsSpectral

open CategoryTheory

variable {A M Z ZM : Type*} [Category* A] [Category* M] [Category* Z] [Category* ZM]

/-- **Pushforward along a space with restrictions to smaller ends extends.** -/
theorem isExtendable_rightAdjoint {src tgt : A ⥤ M} {s : M ⥤ A} {a : src ⋙ s ≅ 𝟭 A}
    {b : tgt ⋙ s ≅ 𝟭 A} {r : A ⥤ Z} {R : Z ⥤ A} (adj : r ⊣ R) {rM : M ⥤ ZM} {RM : ZM ⥤ M}
    (adjM : rM ⊣ RM) {χ t : Z ⥤ ZM} {sZ : ZM ⥤ Z} (eS : src ⋙ rM ≅ r ⋙ χ)
    (eT : tgt ⋙ rM ≅ r ⋙ t) (eτ : s ⋙ r ≅ rM ⋙ sZ) (aχ : χ ⋙ sZ ≅ 𝟭 Z) (at' : t ⋙ sZ ≅ 𝟭 Z)
    (ha : ∀ X, ∃ h, a.hom.app X = eqToHom h) (hb : ∀ X, ∃ h, b.hom.app X = eqToHom h)
    (hS : ∀ X, ∃ h, eS.hom.app X = eqToHom h) (hT : ∀ X, ∃ h, eT.hom.app X = eqToHom h)
    (hτ : ∀ X, ∃ h, eτ.hom.app X = eqToHom h) (hχ : ∀ X, ∃ h, aχ.hom.app X = eqToHom h)
    (ht : ∀ X, ∃ h, at'.hom.app X = eqToHom h)
    {O : Z} (hbc : IsIso (adj.exchangeMap adjM eT.hom O)) (κ : χ.obj O ⟶ t.obj O)
    (hκ : sZ.map κ ≫ at'.hom.app O = aχ.hom.app O) :
    IsExtendable a b (R.obj O) := by
  let B := R.obj O
  let ω : rM.obj (src.obj B) ⟶ t.obj O :=
    eS.hom.app B ≫ χ.map (adj.counit.app O) ≫ κ
  let ξ : src.obj B ⟶ tgt.obj B :=
    adjM.homEquiv _ _ ω ≫ inv (adj.exchangeMap adjM eT.hom O)
  have hξ : rM.map ξ ≫ eT.hom.app B ≫ t.map (adj.counit.app O) = ω := by
    refine (adjM.homEquiv _ _).injective ?_
    rw [Adjunction.homEquiv_naturality_left]
    change ξ ≫ adj.exchangeMap adjM eT.hom O = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl
  refine ⟨ξ, (adj.homEquiv B O).symm.injective ?_⟩
  rw [adj.homEquiv_counit, adj.homEquiv_counit, r.map_id, Category.id_comp]
  obtain ⟨_, ha'⟩ := ha B
  obtain ⟨_, hb'⟩ := hb B
  obtain ⟨_, hS'⟩ := hS B
  obtain ⟨_, hT'⟩ := hT B
  obtain ⟨_, hτ₁⟩ := hτ (src.obj B)
  obtain ⟨_, hτ₂⟩ := hτ (tgt.obj B)
  obtain ⟨_, ht'⟩ := ht (r.obj B)
  obtain ⟨_, hχ'⟩ := hχ (r.obj B)
  have hb₂ : r.map (b.hom.app B) =
      eτ.hom.app (tgt.obj B) ≫ sZ.map (eT.hom.app B) ≫ at'.hom.app (r.obj B) := by
    simp [hb', hT', hτ₂, ht', eqToHom_map]
  have hn := eτ.hom.naturality ξ
  have hnt := at'.hom.naturality (adj.counit.app O)
  have hnχ := aχ.hom.naturality (adj.counit.app O)
  dsimp at hn hnt hnχ
  calc r.map (a.inv.app B ≫ s.map ξ ≫ b.hom.app B) ≫ adj.counit.app O
      = r.map (a.inv.app B) ≫ eτ.hom.app (src.obj B) ≫
          sZ.map (rM.map ξ ≫ eT.hom.app B ≫ t.map (adj.counit.app O)) ≫ at'.hom.app O := by
        simp only [Functor.map_comp, Category.assoc, hb₂, reassoc_of% hn]
        rw [hnt]
    _ = r.map (a.inv.app B) ≫ eτ.hom.app (src.obj B) ≫ sZ.map (eS.hom.app B) ≫
          aχ.hom.app (r.obj B) ≫ adj.counit.app O := by
        rw [hξ]
        simp only [ω, Functor.map_comp, Category.assoc, hκ]
        rw [hnχ]
    _ = adj.counit.app O := by
        simp [inv_app_eq_eqToHom ha', hτ₁, hS', hχ', eqToHom_map]

end LanglandsSpectral
