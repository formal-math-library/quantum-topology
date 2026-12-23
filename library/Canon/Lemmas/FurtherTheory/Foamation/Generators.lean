/-
The generators of Queffelec and Rose and the generating diagrams of the library.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.Foamation.Matrices

/-!
# The generators of Queffelec and Rose under a linear 2-functor

A generator of Queffelec and Rose is a unit times a generating diagram, and its foam is that unit
times the foam of the diagram, so a linear 2-functor sends the generating diagrams to their foams
exactly when it sends the generators to theirs.

* `FurtherTheory.Foamation.conj_generator_iff`: a linear 2-functor sends a generator to its foam
  exactly when it sends the generating diagram to its foam.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat

noncomputable section

namespace FurtherTheory.Foamation

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The class of a unit multiple of a combination of diagrams. -/
theorem glDiagram_units_smul
    {a b : KacMoody.U k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m)} (f g : a ⟶ b) (c : kˣ) (γ : GlCell k m) :
    glDiagram f g ((c : k) • γ) = (c : k) • glDiagram f g γ := by
  classical
  unfold glDiagram KacMoody.Presented.cellOf
  by_cases h : γ ∈ glCells k a.as f.1 g.1
  · rw [dif_pos h, dif_pos (Submodule.smul_mem _ (c : k) h)]
    exact cell_smul (c : k) h
  · rw [dif_neg h, dif_neg fun e => h ((Submodule.smul_mem_iff_of_isUnit _ c.isUnit).1 e)]
    exact (smul_zero (A := f ⟶ g) (c : k)).symm

/-- The class of a unit multiple of a combination of foams. -/
theorem foam_units_smul {v : Bool} {a b : FoamTwoCategory k n v} (f g : a ⟶ b) (c : kˣ)
    (ρ : FoamCell k) :
    FoamTwoCategory.foam f g ((c : k) • ρ) = (c : k) • FoamTwoCategory.foam f g ρ := by
  by_cases h : ρ ∈ FoamTwoCategory.cellsBetween f g
  · exact FoamTwoCategory.foam_smul _ h
  · have h' : (c : k) • ρ ∉ FoamTwoCategory.cellsBetween f g := fun e =>
      h ((Submodule.smul_mem_iff_of_isUnit _ c.isUnit).1 e)
    rw [FoamTwoCategory.foam_eq_zero_of_notMem h', FoamTwoCategory.foam_eq_zero_of_notMem h,
      smul_zero]

/-- The entries of the matrix of a unit multiple of a combination of diagrams. -/
theorem glMatrix_units_smul {a b : CategorifiedGl k m} (F G : a ⟶ b) (c : kˣ) (γ : GlCell k m)
    (p : F.ι) (q : G.ι) :
    (glMatrix ((c : k) • γ) F G p q).1 = (c : k) • (glMatrix γ F G p q).1 := by
  classical
  have hc := glDiagram_units_smul (F.X p).1 (G.X q).1 c γ
  by_cases h : glDiagram (F.X p).1 (G.X q).1 γ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)
  · have h' := hc.symm ▸ Submodule.smul_mem _ (c : k) h
    refine (congrArg Subtype.val (dif_pos h')).trans (hc.trans ?_)
    have e : glMatrix γ F G p q = ⟨_, h⟩ := dif_pos h
    exact congrArg (fun x => (c : k) • x) (congrArg Subtype.val e).symm
  · refine (congrArg Subtype.val (dif_neg fun e => h
      ((Submodule.smul_mem_iff_of_isUnit _ c.isUnit).1 (hc ▸ e)))).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => (c : k) • x) (congrArg Subtype.val (dif_neg h)).symm)
    exact (smul_zero (c : k)).symm

/-- The entries of the matrix of a unit multiple of a combination of foams. -/
theorem foamMatrix_units_smul {a b : NFoam k n} (F G : a ⟶ b) (c : kˣ) (ρ : FoamCell k)
    (p : F.ι) (q : G.ι) :
    (foamMatrix ((c : k) • ρ) F G p q).1 = (c : k) • (foamMatrix ρ F G p q).1 := by
  classical
  unfold foamMatrix
  have hc := foam_units_smul (F.X p).1 (G.X q).1 c ρ
  by_cases h : FoamTwoCategory.foam (F.X p).1 (G.X q).1 ρ ∈
      Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2)
  · have h' : FoamTwoCategory.foam (F.X p).1 (G.X q).1 ((c : k) • ρ) ∈
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) :=
      hc.symm ▸ smul_mem_foamDegree (c : k) h
    rw [dif_pos h, dif_pos h']
    exact hc
  · have h' : FoamTwoCategory.foam (F.X p).1 (G.X q).1 ((c : k) • ρ) ∉
        Grading.deg (F.X p).1 (G.X q).1 ((F.X p).2 - (G.X q).2) := fun e => h (by
      rw [hc] at e
      simpa [smul_smul] using smul_mem_foamDegree (↑c⁻¹ : k) e)
    rw [dif_neg h, dif_neg h']
    exact (smul_zero (c : k)).symm

/-- The foam of a generator of Queffelec and Rose is its scalar times the foam of the diagram. -/
theorem sourceFoam_eq (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) :
    sourceFoam k g = (sourceScalar k g : k) • generatorFoam k g := by
  obtain _ | _ | _ | _ | _ | _ := g <;>
    simp [sourceFoam, sourceScalar, generatorFoam, smul_smul, ← Units.val_mul, glBubble,
      ← mul_zpow]

/-- A matrix of entries multiplied by a scalar is sent to the multiplied image. -/
theorem map₂_smul_apply {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hlin : ∀ {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
      (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
        ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1)
    {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η ψ : F ⟶ G)
    (h : ∀ p q, (ψ p q).1 = r • (η p q).1) (p : (Φ.map F).ι) (q : (Φ.map G).ι) :
    (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 := by
  have h₀ := hlin 1 (0 : F ⟶ G) 0 0
    (fun _ _ => ((congrArg (· + _) (one_smul k _)).trans (add_zero _)).symm) p q
  simp only [one_smul, left_eq_add] at h₀
  rw [hlin r η 0 ψ (fun p q => (h p q).trans (add_zero _).symm) p q, h₀, add_zero]

/-- Between two fixed maps a linear 2-functor sends a generator to its foam exactly when it
sends the generating diagram to its foam. -/
theorem conj_generator_iff {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hlin : ∀ {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
      (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
        ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1)
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    {x y : CategorifiedGl k m} {F G : x ⟶ y} {M N : Φ.obj x ⟶ Φ.obj y} (α : M ⟶ Φ.map F)
    (β : Φ.map G ⟶ N) :
    α ≫ Φ.map₂ (glMatrix (sourceDiagram k g) F G) ≫ β = foamMatrix (sourceFoam k g) M N ↔
      α ≫ Φ.map₂ (glMatrix (FreeAlgebra.ι k ([], g, [])) F G) ≫ β =
        foamMatrix (generatorFoam k g) M N := by
  let _ : Linear k (Φ.obj x ⟶ Φ.obj y) :=
    Shifted.formalSumsHomLinear k (NFoamDiagrams k n) smul_mem_foamDegree _ _
  have e₁ : Φ.map₂ (glMatrix (sourceDiagram k g) F G) =
      (sourceScalar k g : k) • Φ.map₂ (glMatrix (FreeAlgebra.ι k ([], g, [])) F G) :=
    funext fun p => funext fun q => Subtype.ext (map₂_smul_apply hlin _ _ _
      (glMatrix_units_smul F G (sourceScalar k g) _) p q)
  have e₂ : foamMatrix (sourceFoam k g) M N =
      (sourceScalar k g : k) • foamMatrix (generatorFoam k g) M N :=
    funext fun p => funext fun q => Subtype.ext (by
      rw [sourceFoam_eq]
      exact foamMatrix_units_smul M N (sourceScalar k g) _ p q)
  rw [e₁, e₂, Linear.smul_comp, Linear.comp_smul]
  exact (sourceScalar k g).isUnit.smul_left_cancel

end FurtherTheory.Foamation
