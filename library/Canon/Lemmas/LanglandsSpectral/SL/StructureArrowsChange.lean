import Canon.Lemmas.LanglandsSpectral.SL.PushforwardExistence

/-!
# Structure maps along maps of fibrations

A map `φ : E ⟶ E'` over `ψ : D ⟶ D'` that carries a section `s` to a section `s'` carries
structure maps to structure maps.  If it carries Cartesian edges to Cartesian ones, composites
that are Cartesian go to composites that are Cartesian, so pushforwards of units go to
pushforwards of units: for the algebras in modules and the underlying modules, the pushforward of
the algebra of functions has the pushforward of the structure sheaf as its underlying sheaf.

## Main results

* `LanglandsSpectral.StructureArrows.exists_change`: the structure map of the images.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace LanglandsSpectral.StructureArrows

variable {E E' D D' K T : SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'} {s : D ⟶ E} {s' : D' ⟶ E'}
  {φ : E ⟶ E'} {ψ : D ⟶ D'} {v : K ⟶ D} {v' : K ⟶ D'} {C : K ⟶ E} {C' : K ⟶ E'} {h : T ⟶ K}

/-- **Structure maps go along maps of fibrations with sections.** -/
theorem exists_change [InnerFibration p] [InnerFibration p'] [Quasicategory D']
    (hφ : φ ≫ p' = p ≫ ψ) (hs' : s ≫ φ = ψ ≫ s') (hC : C ≫ p = v) (hC' : C ≫ φ = C')
    (hv : v ≫ ψ = v') (hcart : ∀ e, SSet.IsCartesianEdge p e →
      SSet.IsCartesianEdge p' (φ.app _ e))
    (mC : T ⟶ sectionArrows p C (v ≫ s)) (hmC : mC ≫ sectionArrows.proj p C (v ≫ s) = h) :
    ∃ (mC' : T ⟶ sectionArrows p' C' (v' ≫ s'))
      (hmC' : mC' ≫ sectionArrows.proj p' C' (v' ≫ s') = h),
      sectionArrows.arrow mC' = sectionArrows.arrow mC ≫ φ ∧
        ∀ (y : K _⦋0⦌) (u : (Δ[0] : SSet.{u}) ⟶ underObjects h y),
          HasCartesianComposites (u ≫ structureUnder mC hmC y) →
            HasCartesianComposites (u ≫ structureUnder mC' hmC' y) := by
  subst hC' hv
  obtain ⟨mC', hmC', harr⟩ := sectionArrows.exists_lift (q := p') (a := C ≫ φ)
    (b := (v ≫ ψ) ≫ s') h (sectionArrows.arrow mC ≫ φ)
    (by
      rw [← Category.assoc, sectionArrows.endIncl_zero_arrow, reassoc_of% hmC]
      simp only [Category.assoc])
    (by
      rw [← Category.assoc, sectionArrows.endIncl_one_arrow, reassoc_of% hmC]
      simp only [Category.assoc, hs'])
    (by
      rw [Category.assoc, hφ, ← Category.assoc, sectionArrows.arrow_comp_proj, Category.assoc,
        reassoc_of% hmC]
      simp only [Category.assoc, hφ])
  refine ⟨mC', hmC', harr, fun y u hu => ?_⟩
  have hsnd : (u ≫ structureUnder mC' hmC' y) ≫ pullback.snd _ _ =
      (u ≫ structureUnder mC hmC y) ≫ pullback.snd _ _ := by
    simp only [structureUnder, Category.assoc, pullback.lift_snd]
  obtain ⟨π, hπ, -, -⟩ := exists_isComposite (p := p) hC (u ≫ structureUnder mC hmC y)
  refine hasCartesianComposites_of_isComposite (π := π ≫ φ) ⟨?_, ?_, ?_⟩ ?_
  · rw [← Category.assoc, hπ.d₂, first, first, hsnd, Category.assoc]
  · rw [← Category.assoc, hπ.d₀, second, second]
    simp only [structureUnder, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc u (underObjects.base h y) mC,
      ← Category.assoc u (underObjects.base h y) mC', sectionArrows.arrow_comp _ mC,
      sectionArrows.arrow_comp _ mC', harr]
    simp only [Category.assoc]
  · rw [Category.assoc, hφ, reassoc_of% hπ.comp, hsnd]
    simp only [Category.assoc]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hcart _ (hu π hπ)

end LanglandsSpectral.StructureArrows

end
