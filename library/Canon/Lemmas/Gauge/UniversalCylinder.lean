/-
Universality of a connection applied to the products of a bundle with lines and circles.
-/
import Canon.Lemmas.Gauge.ClassifyingHomotopy
import Canon.Lemmas.Gauge.BundleProduct

/-!
# Universal connections and families of classifying maps

Suppose that every connection on a bundle over a manifold of dimension at most four is the
pullback of `Θ` by an equivariant map, and that over manifolds of dimension at most three two
such maps are homotopic through such maps.  For a bundle over a surface this gives maps of the
products with the plane and with a line, and homotopies over lines and circles.

## Main results

* `PrincipalBundle.exists_plane_of_universal`: a map of `ℂ × Q`.
* `PrincipalBundle.exists_homotopy_prod_of_universal`: homotopies of maps of `X × Q`.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] [T2Space X] [SecondCountableTopology X]
  {Θ : ∀ x : P.E, TangentSpace IP x →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ x : Q.E, TangentSpace IQ x →L[ℝ] GroupLieAlgebra I G}
  {hQ : Q.IsSmooth IY I IQ} (hA : Q.IsConnection I IQ hQ A)

include hA

/-- Universality gives a map of `ℂ × Q` over a surface. -/
theorem exists_plane_of_universal
    (hex : ∀ {EX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX']
      {HX' : Type} [TopologicalSpace HX'] {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type}
      [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X'] [T2Space X']
      [SecondCountableTopology X'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
      (R : PrincipalBundle.{0} G X') [ChartedSpace H' R.E] [IsManifold I' ∞ R.E]
      (hR : R.IsSmooth IX' I I') (C : ∀ x : R.E, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G),
      R.IsConnection I I' hR C → Module.finrank ℝ EX' ≤ 4 →
      ∃ F : R.E → P.E, ContMDiff I' IP ∞ F ∧ (∀ (g : G) r, F (op g • r) = op g • F r) ∧
        ∀ r, Θ (F r) ∘L mfderiv I' IP F r = C r)
    (hdim : Module.finrank ℝ EY ≤ 2) :
    ∃ L : ℂ × Q.E → P.E, PullsBackToProd 𝓘(ℝ, ℂ) Θ A L := by
  let _ := Q.prodTotalChartedSpace (H' := HQ) (HX := ℂ) ℂ
  have := Q.isManifold_prodTotal IQ 𝓘(ℝ, ℂ) ℂ
  obtain ⟨F, hF, hFg, hFA⟩ := hex (Q.prod ℂ (Homeomorph.refl (ℂ × Y))) (hQ.prod 𝓘(ℝ, ℂ) ℂ) _
    (hA.prod 𝓘(ℝ, ℂ) ℂ) (by rw [Module.finrank_prod, Complex.finrank_real_complex]; omega)
  exact ⟨F, hF, fun g x q => hFg g (x, q), hFA⟩

/-- Universality gives homotopies of maps of `X × Q` when `X × Y` has dimension at most three. -/
theorem exists_homotopy_prod_of_universal
    (hhom : ∀ {EX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [FiniteDimensional ℝ EX']
      {HX' : Type} [TopologicalSpace HX'] {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type}
      [TopologicalSpace X'] [ChartedSpace HX' X'] [IsManifold IX' ∞ X'] [T2Space X']
      [SecondCountableTopology X'] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
      (R : PrincipalBundle.{0} G X') [ChartedSpace H' R.E] [IsManifold I' ∞ R.E]
      (hR : R.IsSmooth IX' I I') (C : ∀ x : R.E, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G),
      R.IsConnection I I' hR C → Module.finrank ℝ EX' ≤ 3 → ∀ F F' : R.E → P.E,
      (ContMDiff I' IP ∞ F ∧ (∀ (g : G) r, F (op g • r) = op g • F r) ∧
        ∀ r, Θ (F r) ∘L mfderiv I' IP F r = C r) →
      (ContMDiff I' IP ∞ F' ∧ (∀ (g : G) r, F' (op g • r) = op g • F' r) ∧
        ∀ r, Θ (F' r) ∘L mfderiv I' IP F' r = C r) →
      ∃ K : ℝ × R.E → P.E, PullsBackToProd 𝓘(ℝ, ℝ) Θ C K ∧
        (∀ r, K (0, r) = F r) ∧ ∀ r, K (1, r) = F' r)
    (hdim : Module.finrank ℝ EX + Module.finrank ℝ EY ≤ 3) {L L' : X × Q.E → P.E}
    (hL : PullsBackToProd IX Θ A L) (hL' : PullsBackToProd IX Θ A L') :
    ∃ T : (ℝ × X) × Q.E → P.E, PullsBackToProd (𝓘(ℝ, ℝ).prod IX) Θ A T ∧
      (∀ z q, T ((0, z), q) = L (z, q)) ∧ ∀ z q, T ((1, z), q) = L' (z, q) := by
  let _ := Q.prodTotalChartedSpace (H' := HQ) (HX := HX) X
  have := Q.isManifold_prodTotal IQ IX X
  obtain ⟨K, hK, hK0, hK1⟩ := hhom (Q.prod X (Homeomorph.refl (X × Y))) (hQ.prod IX X) _
    (hA.prod IX X) (by rwa [Module.finrank_prod]) L L'
    ⟨hL.1, fun g r => hL.2.1 g r.1 r.2, hL.2.2⟩ ⟨hL'.1, fun g r => hL'.2.1 g r.1 r.2, hL'.2.2⟩
  exact ⟨_, pullsBackToProd_reassoc (IT := 𝓘(ℝ, ℝ)) (T := ℝ) (IX := IX) hK.1
    (fun g t x q => hK.2.1 g t (x, q))
    (fun w => (hK.2.2 w).trans (comp_mfderiv_snd_snd (A := A) w)),
    fun z q => hK0 (z, q), fun z q => hK1 (z, q)⟩

end PrincipalBundle
