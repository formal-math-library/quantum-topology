import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis

/-!
# Extension of sections from an object of a site

Let `Y` be an object of a site. If the sections of a sheaf over `U ⨯ Y` extend uniquely to `U` for
sufficiently many `U`, then they do so for all `U`.
-/

universe v

open CategoryTheory Limits Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (v + 1)} [Category.{v} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v + 1}} {M : SheafOfModules.{v + 1} R} {Y : C}

/-- If the sections of a sheaf over `W ⨯ Y` extend uniquely to `W` for sufficiently many objects
`W`, then they do so for all objects. -/
theorem bijective_restrictHom_fst_of_forall {P : C → Prop}
    (hP : ∀ (U : C) (S : Sieve U), (∀ (W : C) (g : W ⟶ U), P W → S g) → S ∈ J U)
    (h : ∀ W, P W → Function.Bijective (restrictHom M (prod.fst : W ⨯ Y ⟶ W))) (U : C) :
    Function.Bijective (restrictHom M (prod.fst : U ⨯ Y ⟶ U)) := by
  have hg {W Z : C} (g : W ⟶ Z) (s : M.val.obj (op Z)) :
      restrictHom M (prod.fst : W ⨯ Y ⟶ W) (restrictHom M g s) =
        restrictHom M (prod.map g (𝟙 Y)) (restrictHom M prod.fst s) := by simp
  have hinj (U : C) : Function.Injective (restrictHom M (prod.fst : U ⨯ Y ⟶ U)) := fun s t hst ↦ by
    let S : Sieve U :=
      { arrows := fun W g ↦ restrictHom M g s = restrictHom M g t
        downward_closed := fun {W Z g} hg k ↦ by
          simpa using congrArg (restrictHom M k) hg }
    exact eq_of_restrictHom_eq M (hP U S fun W g hW ↦ (h W hW).1 (by rw [hg, hg, hst]))
      fun W g hg ↦ hg
  refine ⟨hinj U, fun t ↦ ?_⟩
  let S : Sieve U :=
    { arrows := fun W g ↦ ∃ s,
        restrictHom M (prod.fst : W ⨯ Y ⟶ W) s = restrictHom M (prod.map g (𝟙 Y)) t
      downward_closed := fun {W Z g} ⟨s, hs⟩ k ↦ ⟨restrictHom M k s, by simp [hg, hs]⟩ }
  have hS : S ∈ J U := hP U S fun W g hW ↦ (h W hW).2 _
  choose s hs using fun W g (hg : S.arrows (Y := W) g) ↦ hg
  obtain ⟨s', hs'⟩ := exists_restrictHom_eq M hS s fun W Z g hg' k ↦ hinj _ (by simp [hg, hs])
  refine ⟨s', eq_of_restrictHom_eq M (J.pullback_stable prod.fst hS) fun Z k hk ↦ ?_⟩
  have h₁ := congrArg (restrictHom M (prod.lift (𝟙 Z) (k ≫ prod.snd))) (hs Z _ hk)
  have h₂ : prod.lift (𝟙 Z) (k ≫ prod.snd) ≫ prod.map (k ≫ prod.fst) (𝟙 Y) = k := by
    rw [prod.lift_map, Category.id_comp, Category.comp_id, ← prod.comp_lift, prod.lift_fst_snd,
      Category.comp_id]
  rw [restrictHom_restrictHom, restrictHom_restrictHom, h₂, prod.lift_fst, restrictHom_id] at h₁
  rw [restrictHom_restrictHom, hs' _ hk, h₁]

/-- If the sections of the sheaf of rings over `U ⨯ Y` extend uniquely to `U`, then so do those of
the sheaves of modules with a finite basis over `U`. -/
theorem IsLocalBasis.bijective_restrictHom_fst {U : C} {I : Type*} [Fintype I]
    {e : I → M.val.obj (op U)} (he : IsLocalBasis e)
    (h : Function.Bijective (restrictHom (SheafOfModules.unit R) (prod.fst : U ⨯ Y ⟶ U))) :
    Function.Bijective (restrictHom M (prod.fst : U ⨯ Y ⟶ U)) := by
  refine (Function.Bijective.of_comp_iff _ (isLocalBasis_iff.1 he (𝟙 U))).1 ?_
  refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr
    ((isLocalBasis_iff.1 he (prod.fst : U ⨯ Y ⟶ U)).comp (Function.Bijective.piMap fun _ : I ↦ h))
  refine (restrictHom_sum_smul M _ a _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [restrictHom_id]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
