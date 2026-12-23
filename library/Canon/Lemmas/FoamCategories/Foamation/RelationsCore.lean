/-
The relations common to both 2-categories of Kac and Moody go to relations of foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.RelationsMixedThree
import Canon.Lemmas.FoamCategories.Foamation.RelationsSameColour
import Canon.Lemmas.FoamCategories.Foamation.RelationsZigzag

/-!
# The quiver Hecke and duality relations in foams

* `FoamCat.diagramFoam_coreRel`: the foams of the relations of `coreRel` at words through bounded
  weights are relations of foams.
* `FoamCat.genFoam_coreRel`: the same with any further generators, if the foams of dots, crossings,
  units and counits are those of a foamation.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ}

/-- The relations of `coreRel` go to relations of foams at words through bounded weights. -/
theorem diagramFoam_coreRel {x y : List (Letter (Fin (m - 1)))} {ρ : GlCell k m}
    (hx : WordBounded n x lam) (hy : WordBounded n y lam)
    (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) lam x y) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam)
      (diagramFoam n k lam ρ) 0 := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hne, rfl, rfl, rfl⟩ |
    ⟨i, j, hne, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, l, hne, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · by_cases h : i = j
    · subst h
      exact doubleCrossing_same hx
    · exact doubleCrossing_of_ne h
  · exact dotSlide_first_of_ne hne
  · exact dotSlide_second_of_ne hne
  · exact dotSlide_first_same hx
  · exact dotSlide_second_same hx
  · exact braid_of_ne hne hx hy
  · by_cases h : i = j
    · subst h
      exact braid_same hx
    · exact braid_sameEnds h hx
  · exact zigzag_E hx
  · exact zigzag_F hx

section Transfer

variable {Ex : Type*} {domEx codEx : Ex → List (Letter (Fin (m - 1)))}
  {img : Gen (Fin (m - 1)) (Fin m → ℤ) Ex → FoamCell k}
  (hd : ∀ l mu, img (Gen.dot l mu) = generatorFoam k (Gen.dot l mu))
  (hx : ∀ l l' mu, img (Gen.cross l l' mu) = generatorFoam k (Gen.cross l l' mu))
  (hu : ∀ l mu, img (Gen.unit l mu) = generatorFoam k (Gen.unit l mu))
  (hc : ∀ l mu, img (Gen.counit l mu) = generatorFoam k (Gen.counit l mu))

include hd in
/-- A layer with a dot has the foam of a foamation. -/
theorem genFoam_gen_dot (u v : List (Letter (Fin (m - 1)))) (l : Fin (m - 1)) :
    genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam
        (gen k (glRoot m) lam u (Gen.dot l) v) =
      diagramFoam n k lam (gen k (glRoot m) lam u (Gen.dot l) v) := by
  simp only [gen, genFoam_ι, hd]
  rfl

include hx in
/-- A layer with a crossing has the foam of a foamation. -/
theorem genFoam_gen_cross (u v : List (Letter (Fin (m - 1)))) (l l' : Fin (m - 1)) :
    genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam
        (gen k (glRoot m) lam u (Gen.cross l l') v) =
      diagramFoam n k lam (gen k (glRoot m) lam u (Gen.cross l l') v) := by
  simp only [gen, genFoam_ι, hx]
  rfl

include hu in
/-- A layer with a unit has the foam of a foamation. -/
theorem genFoam_gen_unit (u v : List (Letter (Fin (m - 1)))) (l : Fin (m - 1)) :
    genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam
        (gen k (glRoot m) lam u (Gen.unit l) v) =
      diagramFoam n k lam (gen k (glRoot m) lam u (Gen.unit l) v) := by
  simp only [gen, genFoam_ι, hu]
  rfl

include hc in
/-- A layer with a counit has the foam of a foamation. -/
theorem genFoam_gen_counit (u v : List (Letter (Fin (m - 1)))) (l : Fin (m - 1)) :
    genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam
        (gen k (glRoot m) lam u (Gen.counit l) v) =
      diagramFoam n k lam (gen k (glRoot m) lam u (Gen.counit l) v) := by
  simp only [gen, genFoam_ι, hc]
  rfl

include hd hx hu hc

/-- A relation of `coreRel` in any further generators has the foam of one of the relations of
the categorified quantum group. -/
theorem exists_coreRel_diagramFoam_eq {x y : List (Letter (Fin (m - 1)))}
    {ρ : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) Ex)}
    (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) lam x y) :
    ∃ σ : GlCell k m, σ ∈ coreRel k (glRoot m) (glQ k m) lam x y ∧
      genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam ρ = diagramFoam n k lam σ := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hne, rfl, rfl, rfl⟩ |
    ⟨i, j, hne, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, j, l, hne, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩
  · refine ⟨_, .inl ⟨i, j, rfl, rfl, rfl⟩, ?_⟩
    simp only [map_sub, map_mul, map_one, KLRAlgebra.map_evalTwo, genFoam_gen_dot hd,
      genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inl ⟨i, j, hne, rfl, rfl, rfl⟩), ?_⟩
    simp only [map_sub, map_mul, genFoam_gen_dot hd, genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inl ⟨i, j, hne, rfl, rfl, rfl⟩)), ?_⟩
    simp only [map_sub, map_mul, genFoam_gen_dot hd, genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))), ?_⟩
    simp only [map_sub, map_mul, map_one, genFoam_gen_dot hd, genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))), ?_⟩
    simp only [map_add, map_sub, map_mul, map_one, genFoam_gen_dot hd, genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, l, hne, rfl, rfl, rfl⟩))))), ?_⟩
    simp only [map_sub, map_mul, genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))))), ?_⟩
    simp only [map_sub, map_mul, map_one, KLRAlgebra.map_divDiff, genFoam_gen_dot hd,
      genFoam_gen_cross hx]
  · refine ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))))), ?_⟩
    simp only [map_sub, map_mul, map_one, genFoam_gen_unit hu, genFoam_gen_counit hc]
  · refine ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl, rfl, rfl⟩))))))), ?_⟩
    simp only [map_sub, map_mul, map_one, genFoam_gen_unit hu, genFoam_gen_counit hc]

/-- The relations of `coreRel` in any further generators go to relations of foams at words
through bounded weights, if the common generators have the foams of a foamation. -/
theorem genFoam_coreRel {x y : List (Letter (Fin (m - 1)))}
    {ρ : PreCell k (Letter (Fin (m - 1))) (Gen (Fin (m - 1)) (Fin m → ℤ) Ex)}
    (hbx : WordBounded n x lam) (hby : WordBounded n y lam)
    (hρ : ρ ∈ coreRel k (glRoot m) (glQ k m) lam x y) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam)
      (genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam ρ) 0 := by
  obtain ⟨σ, hσ, e⟩ :=
    exists_coreRel_diagramFoam_eq (n := n) (domEx := domEx) (codEx := codEx) hd hx hu hc hρ
  rw [e]
  exact diagramFoam_coreRel hbx hby hσ

end Transfer

end FoamCat
