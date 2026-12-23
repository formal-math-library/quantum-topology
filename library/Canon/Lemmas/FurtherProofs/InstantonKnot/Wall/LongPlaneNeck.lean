/-
Regular solutions on closed four-manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SlowTimes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneWindow

/-!
# Long necks with odd tori

A closed four-manifold which is locally the product of a surface and a flat plane contains a long
piece of a cylinder, whose slices are filled by tori in the directions of the plane.  If a bundle is
odd over these tori, then all anti-self-dual connections of bounded charge are regular, whatever the
curvature of the surface is.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasOddOrbits.exists_isRegularTo`: the connections
  are regular.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [Nonempty N] {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {ℓ ℓ' : ℝ}
  {θ : ℝ × ℝ → N → N}

/-- **Anti-self-dual connections on closed manifolds with a long neck** are regular, if the bundle
is odd over flat tori which fill the neck. -/
theorem QuaternionBundle.HasOddOrbits.exists_isRegularTo (h : F'.HasOddOrbits 1 2 ℓ ℓ' θ) (c : ℝ) :
    ∃ r > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
      [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
      {T : MetricFrame I M 4} {F : QuaternionBundle T} {j : OpenPartialHomeomorph (ℝ × N) M}
      {a b : ℝ} {κ : M → ℝ}, T.HasPlaneFactor κ →
      F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j → a + r ≤ b →
      Ioo a b ×ˢ univ ⊆ j.source → ∀ d,
        (0 : Perturbation F).problem.IsRegularTo {z | F.charge z.2 ≤ c} d := by
  set δ : ℝ := (4 * (ℓ ^ 2 + ℓ' ^ 2) + 1)⁻¹
  have hδ : 0 < δ := by positivity
  have hℓ : 4 * (ℓ ^ 2 + ℓ' ^ 2) * δ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_add_one _
  obtain ⟨r, hr, h1⟩ := F'.exists_curvature_le_of_charge (I := I) c hδ
  refine ⟨r, hr, fun {M} _ _ _ _ _ _ _ _ {T F j a b κ} hT hj hab hs d z hz L hL hF _ => ?_⟩
  obtain ⟨⟨⟩, A⟩ := z
  have hA : F.IsSolution 0 A := Perturbation.isSolution_of_problem hz.1
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨a', b', ha, hab', hb, h2⟩ := h1 hj hab hs hA
    ((QuaternionBundle.continuous_chargeDensity hA.isConnection).integrable_of_hasCompactSupport
      (.of_compactSpace _)) hz.2
  exact Perturbation.surjective_of_forall_inner (fun _ _ => rfl) (F.imaginaryForms.isEmbedded hC)
    hA.isConnection hz.1.isField.2 (fun q hq => hT.eq_zero_of_hasOddOrbits T.isExhaustion_zero hA
      hz.1.isField.2 h hj hab' ((prod_mono_left (Ioo_subset_Ioo ha hb)).trans hs)
      (fun t ht y => h2 t ht y 1 2) hℓ hq) hL hF

end FurtherProofs.InstantonKnot
