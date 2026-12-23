/-
Knots with lens space surgeries and one Alexander polynomial share their knot Floer homology.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceOfTriangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FloerLinks.Staircase.GridHomology
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Knot Floer homology of knots with lens space surgeries

A knot with an L-space among its surgeries of positive integer slope has a staircase, so its hat
grid homology is that of every such knot with the same normalised Alexander polynomial.  Lens
spaces are L-spaces.

## Main results

* `FloerLinks.Staircase.exists_isStaircaseOf`: the staircase of a knot with an L-space surgery.
* `FloerLinks.Staircase.nonempty_gridHomology_equiv_of_lensSurgery`: two knots with lens space
  surgeries of positive slope and one Alexander polynomial.
-/

open Set Function Module HeegaardFloer KnotFloer
open scoped Manifold ContDiff LaurentPolynomial ENNReal

open Metric (sphere)

noncomputable section

namespace FloerLinks.Staircase

open FloerAnalysis FloerAnalysis.Surgery

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The staircase of a knot with an L-space surgery of positive integer slope.** -/
theorem exists_isStaircaseOf
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) {p : ℤ}
    (hp : 1 ≤ p) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    ∃ (G : Type) (_ : Fintype G) (C : KnotComplex G),
      IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have htri := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface)
      (hA : M.IsAdmissible) => Δ.holdsForGenericPaths_triangleFacts (z := z) hA
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4)
      (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath h2 h3 hij hjl hil 1
  exact exists_isStaircaseOf_of_isLSpace
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm h2 h3 hfred))
    (fun D D' z z' hz hD hD' h => HS.areEquivalent_of_triangles h2 h3 hfred htri D D' z z' hz hD
      hD' h)
    (fun _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ h₁ =>
      (exists_hat_triangle_of_fredholm h2 h3 hfred htri h₀ h₁).2)
    (exists_linearEquiv_hatSurgeryHomology_of_triangles htri
      (MinusLaws.exists_minusComplex_invariant_of_triangles htri K))
    hp hY hL

/-- A knot with a lens space surgery of positive integer slope has a staircase. -/
theorem exists_isStaircaseOf_of_lensSurgery
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {n : ℤ} (hn : 1 ≤ n)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {p : ℕ} (hp : 0 < p) {q : ℤ} (hq : IsCoprime (p : ℤ) q)
    (e : M ≃ₜ Manifold3.LensSpace p q) :
    ∃ (G : Type) (_ : Fintype G) (C : KnotComplex G),
      IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov := by
  have : NeZero p := ⟨hp.ne'⟩
  have := HeegaardFloer.LensTorus.t2Space_lensSpace (p := p) (q := q)
  have : T2Space M := e.symm.t2Space
  refine exists_isStaircaseOf T hn (Y := M) ⟨hT, oM, ?_⟩
    (Knot.isLSpace_lensSpace_of_homeomorph hp hq e.symm)
  have hc : ∀ c : ℤ, (fun _ : Fin 1 => c) = ![c] := fun c => funext fun i => by
    fin_cases i
    rfl
  rw [hc n, hc 1]
  exact hM

/-- **Knots with lens space surgeries of positive integer slopes and one normalised Alexander
polynomial have isomorphic hat grid homology** in every bidegree. -/
theorem nonempty_gridHomology_equiv_of_lensSurgery
    {K B : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {T' : Knot.Tube B} (hT : T.IsZeroFramed) (hT' : T'.IsZeroFramed) {n n' : ℤ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n'] ![1] oM')
    {p p' : ℕ} (hp : 0 < p) (hp' : 0 < p') {q q' : ℤ} (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p' : ℤ) q') (e : M ≃ₜ Manifold3.LensSpace p q)
    (e' : M' ≃ₜ Manifold3.LensSpace p' q') {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial ↥B.complement Δ) :
    (∃ (a : ℕ) (E : Grid.Diagram a), E.Presents K) ∧
      (∃ (b : ℕ) (E' : Grid.Diagram b), E'.Presents B) ∧
      ∀ (a b : ℕ) (E : Grid.Diagram a) (E' : Grid.Diagram b), E.Presents K → E'.Presents B →
        ∀ (i : Fin a) (j : Fin b) (d s : ℤ),
          Nonempty (E.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
            E'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  obtain ⟨G, _, C, h⟩ := exists_isStaircaseOf_of_lensSurgery hT hn hM hp hq e
  obtain ⟨G', _, C', h'⟩ := exists_isStaircaseOf_of_lensSurgery hT' hn' hM' hp' hq' e'
  exact ⟨h.model.1, h'.model.1, fun a b E E' hE hE' i j d s =>
    nonempty_gridHomology_equiv_of_isStaircaseOf h h' hΔ hΔ' hE hE' i j d s⟩

end FloerLinks.Staircase
