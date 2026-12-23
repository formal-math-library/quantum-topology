/-
The six-valent maps are realised on the frames of resolutions by matrices with their coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylSixMatrices

/-!
# The six-valent maps in frames

Resolutions with the words of the two sides of a six-valent map below any letters and an integral
matrix of degree zero between them whose entries against the gauges are the coefficients of the
map below these letters realise it.

* `GlFoam.Vinyl.braid_mem_homogeneousPart`, `GlFoam.Vinyl.braidBack_mem_homogeneousPart`: the
  degree.
* `GlFoam.BraidDrawing.hasRealisation_braid`, `GlFoam.BraidDrawing.hasRealisation_braidBack`.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

attribute [local instance 2000] OreLocalization.instAlgebra

namespace Vinyl

variable {k : ℕ} {a : ℕ} (h : a + 1 + 1 < k) (v : List ℕ) {d : ℤ}

/-- The six-valent map keeps the degree. -/
theorem braid_mem_homogeneousPart {x : bottSamelson k (a :: (a + 1) :: a :: v)}
    (hx : x ∈ homogeneousPart (a :: (a + 1) :: a :: v) d) :
    (consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
      ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
        (by simp) (by simp) (by simp; omega)).comp
        (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap) x ∈
      homogeneousPart ((a + 1) :: a :: (a + 1) :: v) d := by
  refine (mem_homogeneousPart_cons₃ h (by omega) h).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact braidMap_mem_thickPart (variable_smul_mem_homogeneousPart v) _ _ _
    ((mem_homogeneousPart_cons₃ (by omega) h (by omega)).1 hx)

/-- So does the map back. -/
theorem braidBack_mem_homogeneousPart {x : bottSamelson k ((a + 1) :: a :: (a + 1) :: v)}
    (hx : x ∈ homogeneousPart ((a + 1) :: a :: (a + 1) :: v) d) :
    (consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
      ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson k v)
        (by simp) (by simp) (by simp; omega)).comp
        (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap) x ∈
      homogeneousPart (a :: (a + 1) :: a :: v) d := by
  refine (mem_homogeneousPart_cons₃ (by omega) h (by omega)).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact braidMapBack_mem_thickPart _ _ _ ((mem_homogeneousPart_cons₃ h (by omega) h).1 hx)

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m N : ℕ}

/-- A placed map with coefficients on invariant elements and of degree zero is realised by
matrices of degree zero with these coefficients below the letters above it. -/
theorem hasRealisation_of_closedMatrix {v v' : List ℕ}
    {f : bottSamelson m v →ₗ[Sides m] bottSamelson m v'}
    {L : (Fin m → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasClosedMatrix f L)
    (hdeg : ∀ {d : ℤ} {x}, x ∈ homogeneousPart v d → f x ∈ homogeneousPart v' d)
    {v₁ v₂ : List ℕ} {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂} (hg : Placed f g)
    (hM : ∀ u, v₁ = u ++ v → ∃ (w w' : List (Fin (m - 1) × Bool)) (r : (diagram w).State)
      (r' : (diagram w').State)
      (M : Matrix (Fin ((diagram w).resolution r).numEdges → Finset (Fin N))
        (Fin ((diagram w').resolution r').numEdges → Finset (Fin N))
        (FractionRing (MvPolynomial (Fin N) ℤ))),
      wideWord w r = u ++ v ∧ wideWord w' r' = u ++ v' ∧ IsMatrixOfDegree 0 (rationalMatrix M) ∧
      ∀ (x : LevelColouring w N r) (y : LevelColouring w' N r'),
        ratFunMap N ℚ (M (levelColouringEquiv w N r x).1 (levelColouringEquiv w' N r' y).1 *
            colouringGauge x) =
          if x.1 0 = y.1 0 then ratFunMap N ℚ (colouringGauge y) *
            prefixMatrix u L (y.1 0) (choicesOf (wide w' r') y.1) (choicesOf (wide w r) x.1)
          else 0) :
    HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, -, hd⟩ := hg.exists_prefix (N := N)
  obtain ⟨w, w', r, r', M, hw, hw', hdegM, hentry⟩ := hM u rfl
  exact ⟨_, resolutionFrame_mem w N r hw, _, resolutionFrame_mem w' N r' hw', 0,
    fun D x hx => hd 0 (fun hy => by rw [add_zero]; exact hdeg hy) hx, _, hdegM,
    row_invariantsMap_of_colourMatrix hw hw' (hg.hasClosedMatrix hf rfl).hasValueMatrix hentry⟩

/-- **The six-valent map**, given matrices with its entries. -/
theorem hasRealisation_braid {a : ℕ} (h : a + 1 + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₃ v h (by omega) h).symm.toLinearMap.comp
        ((braidMap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson m v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a) (b := a + 1) v (by omega) h (by omega)).toLinearMap)) g)
    (hM : ∀ u, v₁ = u ++ a :: (a + 1) :: a :: v →
      ∃ (w w' : List (Fin (m - 1) × Bool)) (r : (diagram w).State) (r' : (diagram w').State)
        (M : Matrix (Fin ((diagram w).resolution r).numEdges → Finset (Fin N))
          (Fin ((diagram w').resolution r').numEdges → Finset (Fin N))
          (FractionRing (MvPolynomial (Fin N) ℤ))),
      wideWord w r = u ++ a :: (a + 1) :: a :: v ∧
      wideWord w' r' = u ++ (a + 1) :: a :: (a + 1) :: v ∧
      IsMatrixOfDegree 0 (rationalMatrix M) ∧
      ∀ (x : LevelColouring w N r) (y : LevelColouring w' N r'),
        ratFunMap N ℚ (M (levelColouringEquiv w N r x).1 (levelColouringEquiv w' N r' y).1 *
            colouringGauge x) =
          if x.1 0 = y.1 0 then ratFunMap N ℚ (colouringGauge y) *
            prefixMatrix u (sixMatrix
              (fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1 + 1, h⟩) /
                (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩))
              fun z => (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, h⟩) /
                (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩))
              (y.1 0) (choicesOf (wide w' r') y.1) (choicesOf (wide w r) x.1)
          else 0) :
    HasRealisation (resolutionFrames N m) g :=
  hasRealisation_of_closedMatrix (hasClosedMatrix_braid h v)
    (fun hx => braid_mem_homogeneousPart h v hx) hg hM

/-- **The six-valent map back**, given matrices with its entries. -/
theorem hasRealisation_braidBack {a : ℕ} (h : a + 1 + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₃ v (by omega) h (by omega)).symm.toLinearMap.comp
        ((braidMapBack ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ⟨a + 1 + 1, h⟩ (bottSamelson m v)
          (by simp) (by simp) (by simp; omega)).comp
          (consEquiv₃ (a := a + 1) (b := a) v h (by omega) h).toLinearMap)) g)
    (hM : ∀ u, v₁ = u ++ (a + 1) :: a :: (a + 1) :: v →
      ∃ (w w' : List (Fin (m - 1) × Bool)) (r : (diagram w).State) (r' : (diagram w').State)
        (M : Matrix (Fin ((diagram w).resolution r).numEdges → Finset (Fin N))
          (Fin ((diagram w').resolution r').numEdges → Finset (Fin N))
          (FractionRing (MvPolynomial (Fin N) ℤ))),
      wideWord w r = u ++ (a + 1) :: a :: (a + 1) :: v ∧
      wideWord w' r' = u ++ a :: (a + 1) :: a :: v ∧
      IsMatrixOfDegree 0 (rationalMatrix M) ∧
      ∀ (x : LevelColouring w N r) (y : LevelColouring w' N r'),
        ratFunMap N ℚ (M (levelColouringEquiv w N r x).1 (levelColouringEquiv w' N r' y).1 *
            colouringGauge x) =
          if x.1 0 = y.1 0 then ratFunMap N ℚ (colouringGauge y) *
            prefixMatrix u (sixMatrix
              (fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1 + 1, h⟩) /
                (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, h⟩))
              fun z => (levelPoint z ⟨a, by omega⟩ - levelPoint z ⟨a + 1, by omega⟩) /
                (levelPoint z ⟨a + 1, by omega⟩ - levelPoint z ⟨a + 1 + 1, h⟩))
              (y.1 0) (choicesOf (wide w' r') y.1) (choicesOf (wide w r) x.1)
          else 0) :
    HasRealisation (resolutionFrames N m) g :=
  hasRealisation_of_closedMatrix (hasClosedMatrix_braidBack h v)
    (fun hx => braidBack_mem_homogeneousPart h v hx) hg hM

end BraidDrawing

end GlFoam
