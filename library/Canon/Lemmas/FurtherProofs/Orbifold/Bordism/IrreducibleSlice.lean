/-
Data of instanton homology over a bundle whose flat connections are irreducible.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideClocks
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideDetects
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideFull
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideRegularSeries
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists

/-!
# Instanton homology of a bundle over an orbifold

Let a bundle of quaternion algebras over a closed connected orbifold of dimension three be given
whose flat connections have no parallel sections, and let the orbifold have a one-form without
zeros.  Then there are data of instanton homology over the orbifold with its metric and this bundle.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.exists_datum_eq`: the data.
* `FurtherProofs.Orbifold.FloerSlice.exists_isIdentification_of_irreducible`: the bundle is
  identified with the given one.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}

/-- Critical connections without a perturbation are flat. -/
private theorem SliceTerm.IsCritical.curvature_eq_zero [MeasurableSpace X] [BorelSpace X]
    {F : QuaternionBundle T} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (0 : SliceTerm F).IsCritical a) (i m : Fin 3) (x : X) : F.curvature a i m x = 0 := by
  have h1 (i : Fin 3) : F.curvature a (i + 1) (i + 2) x = 0 := (add_zero _).symm.trans (ha.2 i x)
  have h2 : ∀ i m : Fin 3, i = m ∨ (∃ k, k + 1 = i ∧ k + 2 = m) ∨ ∃ k, k + 1 = m ∧ k + 2 = i := by
    decide
  obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ := h2 i m
  · have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (F.curvature_swap a i i x)
  · exact h1 k
  · rw [F.curvature_swap, h1, neg_zero]

namespace FloerSlice

variable [IsNearlyDouble (𝓡 3) X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (hd : IsLocallyDouble (𝓡 3) X) (F : QuaternionBundle T)
  (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ)
  {w : X → PiLp 2 fun _ : Fin 3 => ℝ} (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w)
  (hw0 : ∀ x, w x ≠ 0)
  (h0 : ∀ a, F.IsConnection a → (∀ i m x, F.curvature a i m x = 0) → ∀ f, F.IsSmooth f →
    (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
include hd hX hw hw0 h0

/-- **Data of instanton homology** exist for each bundle whose flat connections have no parallel
sections, if the singular points have codimension two and there is a one-form without zeros. -/
theorem exists_datum_eq :
    ∃ (K : FloerSlice) (S : letI := borel X; haveI : BorelSpace X := ⟨rfl⟩; SliceTerm F),
      K.datum = { Slice := X, frame := T, bundle := F, term := S } := by
  let _ := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := secondCountableTopology_quotient (𝓡 3) X
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization hX fun _ : Unit => F
  obtain ⟨V⟩ := hV ()
  have hV := V.isWide hU
  obtain ⟨D, hD⟩ := hV.exists_regular_series (S := 0) (SliceTerm.isSmoothTerm_ofField .zero)
    fun a ha => h0 a ha.1 ha.curvature_eq_zero
  obtain ⟨-, P, -, hP, hPr, -, ht⟩ := hD 0
  let N : SliceDatum (𝓡 3) := { Slice := X, frame := T, bundle := F, term := P }
  have : ConnectedSpace N.Slice := ‹ConnectedSpace X›
  have hw' : (MetricBundle.trivial T ℝ).forms.IsSmooth fun x => ‖w x‖⁻¹ • w x :=
    InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
      (InstantonKnot.MetricBundle.IsSmoothAt.inv_norm_smul
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hw y) (hw0 _)).2
  obtain ⟨u, hu⟩ := SliceDatum.exists_unitForm_of_isSmooth (N := N) hw' fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 x))]
  obtain ⟨M, hM⟩ := SliceDatum.exists_floerSlice (N := N) hd hP hPr ht hV.exists_countable_detects
    (SliceDatum.exists_isClock hX hPr) (u := u) (by rwa [SliceDatum.UnitForm.IsSmooth, hu])
  exact ⟨M, P, congrArg Sigma.fst hM⟩

/-- **Instanton homology of a bundle** whose flat connections have no parallel sections. -/
theorem exists_isIdentification_of_irreducible : ∃ (K : FloerSlice) (q : K.Space ≃ₜ X),
    K.bundle.toMetricBundle.IsIdentification F.toMetricBundle q.toOpenPartialHomeomorph := by
  obtain ⟨K, S, hK⟩ := exists_datum_eq hd F hX hw hw0 h0
  have h (N : SliceDatum (𝓡 3)) (hN : N = { Slice := X, frame := T, bundle := F, term := S }) :
      ∃ q : N.Slice ≃ₜ X, N.bundle.toMetricBundle.IsIdentification F.toMetricBundle
        q.toOpenPartialHomeomorph := by
    subst hN
    exact ⟨.refl X, by simpa using F.toMetricBundle.isIdentification_refl⟩
  exact ⟨K, h _ hK⟩

end FloerSlice

end FurtherProofs.Orbifold
