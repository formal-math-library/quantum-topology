/-
Sobolev norms of one-forms over a cobordism of links for a connection that is static on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RecentredOrder
import Canon.Lemmas.FurtherProofs.SingularCobordism.Recentred
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevNorm

/-!
# Sobolev norms for the reference connection of a cobordism

The norms of the Sobolev spaces of one-forms over a cobordism of links are given by the covariant
derivatives for a smooth connection that does not depend on the time far out on the ends.  They are
those over the orbifold, up to constants.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.exists_sobolevNormSq_le`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open SingularInstanton MeasureTheory
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ A : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {a : X → FormSpace}

/-- **The Sobolev norms** for a connection that does not depend on the time far out on the ends. -/
theorem IsCobordism.exists_sobolevNormSq_le (h : IsCobordism V G A₀ R F r) (W : F.Ends N ε)
    (ha : F.IsConnection a) (haA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
    (hs : ∃ R, ∀ k y s t, R < ε k * s → R < ε k * t →
      a ((W.endAt k).map (s, y)) = a ((W.endAt k).map (t, y))) (m : ℕ) :
    ∃ K : ℝ≥0, ∀ (u : PairPath) (b : X → FormSpace), F.forms.IsSmooth b →
      (∀ μ, IsSmoothOver V (component u μ)) →
      (∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) →
        sobolevNormSq G A V m u ≤ K * ∫⁻ x, F.forms.orderSize m b x ^ 2 ∂T.volume ∧
          ∫⁻ x, F.forms.orderSize m b x ^ 2 ∂T.volume ≤ K * sobolevNormSq G A V m u := by
  obtain ⟨C, hC⟩ := W.exists_orderSize_le_of_static ha.1
    (fun k => (W.endAt k).isIdentification.forms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms) hs m
  obtain ⟨K, hK⟩ := QuaternionBundle.exists_orderSize_recentre ha.1 m hC
  have h' := h.recentre ha haA
  have key {f g : X → ℝ≥0∞} (hfg : ∀ x, f x ≤ K * g x) :
      ∫⁻ x, f x ^ 2 ∂T.volume ≤ K ^ 2 * ∫⁻ x, g x ^ 2 ∂T.volume := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono fun x => (pow_le_pow_left' (hfg x) 2).trans_eq (mul_pow _ _ _)
  refine ⟨(m + 1) * K ^ 2, fun u b hb hu hbu => ⟨?_, ?_⟩⟩
  · refine ((h'.sobolevNormSq_le hb hu hbu m).trans (key fun x => (hK b hb x).1)).trans ?_
    push_cast
    gcongr
    exact le_mul_of_one_le_left' le_add_self
  · refine (key fun x => (hK b hb x).2).trans ((mul_le_mul' le_rfl
      (h'.lintegral_orderSize_le hb hu hbu m)).trans_eq ?_)
    push_cast
    ring

end FurtherProofs.Orbifold
