/-
The homology of a diagram at zero is Khovanov's homology.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovComparison
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Khovanov's complex and homology

Khovanov's complex `F(D)` of a diagram, one degree at a time, is the complex of the diagram at
`x₁ = x₂ = x₃ = 0`, so its homology is the homology of the diagram.

## Main definitions

* `GlFoam.DrawnDiagram.khovanovComplex`: the part of degree `j` of `F(D)`.

## Main results

* `GlFoam.DrawnDiagram.nonempty_specialComplex_iso_khovanovComplex`: the complexes.
* `GlFoam.DrawnDiagram.nonempty_specialHomology_equiv_khovanovComplex`: the homology.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open CategoryTheory

namespace GlFoam.DrawnDiagram

/-- The homology at zero in degree `j` is that of the complex in degree `j`. -/
theorem nonempty_specialHomology_equiv_homology (D : DrawnDiagram) (N : ℕ) (k : Type) [CommRing k]
    (L : Type) [CommRing L] [Algebra k L] (i j : ℤ) :
    Nonempty (D.specialHomology N k L i j ≃ₗ[L] (D.specialComplex N k L j).homology i) := by
  have hd : ∀ a b, a + 1 = b → ∀ x : D.specialPart N k L a j,
      Subtype.val (((D.specialComplex N k L j).d a b).hom x) =
        D.specialDifferential N k L a b x.1 := by
    rintro a b rfl x
    simp only [specialComplex, CochainComplex.of_d]
    rfl
  let S := (D.specialComplex N k L j).sc' (i - 1) i (i + 1)
  let g := (HomologicalComplex.homologyIsoSc' (D.specialComplex N k L j) (i - 1) i (i + 1)
    (by simp) (by simp)).trans S.moduleCatHomologyIso
  let φ : ↥(D.specialPart N k L i j ⊓ LinearMap.ker (D.specialDifferential N k L i (i + 1))) ≃ₗ[L]
      ↥(LinearMap.ker S.g.hom) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext ((hd i _ rfl _).trans x.2.2)⟩
      invFun := fun x => ⟨x.1.1, x.1.2, (hd i _ rfl x.1).symm.trans (congrArg Subtype.val x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(Submodule.Quotient.equiv _ (LinearMap.range S.moduleCatToCycles) φ
    (le_antisymm ?_ fun y hy => ?_)).trans g.toLinearEquiv.symm⟩
  · rintro _ ⟨x, ⟨w, hw, he⟩, rfl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext ((hd _ _ (by omega) _).trans he))⟩
  · obtain ⟨w, rfl⟩ := hy
    exact ⟨φ.symm (S.moduleCatToCycles w), ⟨w.1, w.2, (hd _ _ (by omega) w).symm⟩,
      φ.apply_symm_apply _⟩

variable (D : DrawnDiagram) (h : D.IsUncoloured)

/-- The term of Khovanov's complex `F(D)` in homological degree `i` and degree `j`: the sum, over
the sets `J` of `i + p₋` crossings, of the parts of degree `j` of `F(D_J){3 p₋ - 2 p₊ - |J|}`. -/
abbrev KhovanovTerm (i j : ℤ) : Type :=
  ∀ J : {J : Finset (Fin D.numCrossings) // (J.card : ℤ) = i + D.numPositive},
    KhovanovFoam.Space.part (D.flattening h J.1)
      (j - (3 * D.numPositive - 2 * D.numNegative - J.1.card))

variable {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ} (hs : IsCubeSign s)

/-- The differential of `F(D)`: the sum of the maps of the basic cobordisms, with the signs `s`. -/
noncomputable def khovanovDifferential (i j : ℤ) :
    D.KhovanovTerm h i j →ₗ[ℤ] D.KhovanovTerm h (i + 1) j where
  toFun x J := ⟨∑ b : {b // b ∈ J.1}, s (J.1.erase b) b •
      KhovanovFoam.Space.map (D.basicFoam h b.2) (x (eraseIndex J b)), by
    obtain ⟨e, he⟩ := D.exists_specialComplex_equiv_khovanov h hs j
    obtain ⟨y, rfl⟩ := (e i).surjective x
    rw [← he]
    exact Subtype.prop _⟩
  map_add' x y := funext fun J => Subtype.ext <| by
    simp [Finset.sum_add_distrib]
  map_smul' n x := funext fun J => Subtype.ext <| by
    simp [Finset.smul_sum, smul_comm n]

theorem khovanovDifferential_comp (i j : ℤ) : D.khovanovDifferential h hs (i + 1) j ∘ₗ
    D.khovanovDifferential h hs i j = 0 := by
  obtain ⟨e, he⟩ := D.exists_specialComplex_equiv_khovanov h hs j
  have hd : ∀ i x, D.khovanovDifferential h hs i j (e i x) =
      e (i + 1) ((D.specialComplex 3 ℤ ℤ j).d i (i + 1) x) := fun i x =>
    funext fun J => Subtype.ext (he i x J).symm
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (e i).surjective y
  rw [LinearMap.comp_apply, hd, hd, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  exact map_zero _

/-- **Khovanov's complex** `F(D)` of an uncoloured diagram (*sl(3) link homology*, Section 4) in
degree `j`.  Its term in homological degree `i - p₋` is the sum, over the sets `J` of `i` crossings,
of the parts of degree `j` of his groups `F(D_J){3 p₋ - 2 p₊ - i}`, and its differential is the sum
of the maps of the basic cobordisms with the signs `s`, any for which the squares of the cube
anticommute. -/
noncomputable def khovanovComplex (j : ℤ) : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of ℤ (D.KhovanovTerm h i j))
    (fun i => ModuleCat.ofHom (D.khovanovDifferential h hs i j))
    fun i => ModuleCat.hom_ext (D.khovanovDifferential_comp h hs i j)

/-- **The complex at `x₁ = x₂ = x₃ = 0` is Khovanov's complex** `F(D)`, for `N = 3`, `k = L = ℤ` and
an uncoloured diagram, in every degree `j`. -/
theorem nonempty_specialComplex_iso_khovanovComplex (j : ℤ) :
    Nonempty (D.specialComplex 3 ℤ ℤ j ≅ D.khovanovComplex h hs j) := by
  obtain ⟨e, he⟩ := D.exists_specialComplex_equiv_khovanov h hs j
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => (e i).toModuleIso) ?_⟩
  rintro i _ rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [khovanovComplex, CochainComplex.of_d]
  exact funext fun J => Subtype.ext (he i x J).symm

/-- **The homology at `x₁ = x₂ = x₃ = 0` is Khovanov's homology**, that of his complex `F(D)`, for
`N = 3`, `k = L = ℤ` and an uncoloured diagram, in every bidegree. -/
theorem nonempty_specialHomology_equiv_khovanovComplex (i j : ℤ) :
    Nonempty (D.specialHomology 3 ℤ ℤ i j ≃ₗ[ℤ] (D.khovanovComplex h hs j).homology i) := by
  obtain ⟨e⟩ := D.nonempty_specialComplex_iso_khovanovComplex h hs j
  obtain ⟨f⟩ := D.nonempty_specialHomology_equiv_homology 3 ℤ ℤ i j
  exact ⟨f.trans ((HomologicalComplex.homologyFunctor _ _ i).mapIso e).toLinearEquiv⟩

end GlFoam.DrawnDiagram
