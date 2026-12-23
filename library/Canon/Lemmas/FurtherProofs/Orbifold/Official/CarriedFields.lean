/-
Terms and almost complex structures over models of isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsField

/-!
# Terms and almost complex structures for isomorphic bundles

An isomorphism of bundles over a bifold with cylindrical ends which is the identity on the ends
carries the model of the first bundle to that of the second.  The terms of the equation on the ends
and the two-forms of almost complex structures are the same for both models.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsTermOf.carry`
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsFormOf.carry`
-/

open scoped Manifold Quaternion
open Set InstantonWeb GaugeAnalysis.Marking
open FarTopology.Excision (ComplexField OrbifoldField)
open FarTopology.Excision.FrameHolonomy (carries_star isBundleIso_star)
open FurtherProofs.InstantonKnot (formMap formMap_apply formMap_formMap formProduct
  formProduct_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {R : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W R} {κ : Type} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ} {m : D.Model ho hA S δ} {Q : BifoldBundle A}
  (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e))
  {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) (h1 : ∀ e i t, ρ e + δ < ε e * t →
    ∀ x ∈ (N e).atlas.domain i, τ (D.index e i) (timeCons t x) = 1)

/-- **The terms on the ends** are the same. -/
theorem Model.IsTermOf.carry {Q₀ : (Bifold A → FormSpace) → Bifold A → FormSpace}
    {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} (h : m.IsTermOf Q₀ V) :
    (m.carry hQ hτ h1).IsTermOf Q₀ V := fun B' hB' => by
  have h2 := isBundleIso_star hτ
  have h3 := isConnection_carriedForm h2 hB'
  have h4 : Carries τ (carriedForm (fun i x => star (τ i x)) B') B' := by
    simpa using carries_star h2 (carries_carriedForm h2)
  rw [m.read_carry hQ hτ h1 h3 h4]
  refine ⟨(h _ h3).1, fun e p hp => ((h _ h3).2 e p hp).trans ?_⟩
  have h5 : slicePart (D.index e) (carriedForm (fun i x => star (τ i x)) B') (D.time δ e p.1) =
      slicePart (D.index e) B' (D.time δ e p.1) := by
    refine funext₂ fun i x => funext fun μ => congrFun (D.carriedForm_eq_of_eq_one (δ := δ) hB'.2.1
      (fun t ht x hx => ?_) (by linarith [D.sign_mul_time δ e p.1]) x) μ.succ
    rw [h1 e i t ht x hx, star_one]
  rw [h5]
  rfl

/-- Changes of the fibres commute with the products with a two-form. -/
private theorem formMap_trans_eq {C : Matrix (Fin 4) (Fin 4) ℝ} {U V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {w : PiLp 2 fun _ : Fin 4 => ℝ} {a b : FormSpace}
    (h : formMap C (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
      -formProduct ℍ[ℝ] w (formMap C (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b)) :
    formMap C ((U.trans V).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
      -formProduct ℍ[ℝ] w (formMap C ((U.trans V).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b) := by
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (U.trans (V.symm.trans U.symm) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
  have h2 (a : FormSpace) : formMap C ((U.trans V).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
      formMap 1 L (formMap C (U.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a) := by
    rw [formMap_formMap, one_mul]
    congr 2
    ext1 q
    simp [L]
  rw [h2, h2, h]
  refine PiLp.ext fun i => ?_
  simp [formMap_apply, formProduct_apply, Matrix.one_apply]

variable [MeasurableSpace W] [BorelSpace W]

/-- **The two-form of an almost complex structure** is the same. -/
theorem Model.IsFormOf.carry {J : ComplexField g} {ξ : ∀ e, OrbifoldField (N e).metric}
    {w : m.bundle.TwoForm} (h : m.IsFormOf J ξ w) : (m.carry hQ hτ h1).IsFormOf J ξ w where
  isSmooth := h.isSmooth
  isAtEnds := h.isAtEnds
  read_oneFormI u x := formMap_trans_eq (h.read_oneFormI u x)
  readPair_valueI v hv x := formMap_trans_eq (h.readPair_valueI v hv x)

end FurtherProofs.Orbifold.Official.BifoldEnds
