/-
The weights of smeared straight simplices are values of the smeared chain.
-/
import Canon.Manifold3.GromovNorm.Proofs.Smearing.LowerBound
import Canon.Published3.Hyperbolic.Smearing

/-!
# Smeared weights and the smeared chain

Let `M = H³/Γ` be a complete hyperbolic 3-manifold.  The proof sorts the straight simplices of `M`
by a `Γ`-invariant function `φ` of their vertices and gives each value `τ` of `φ` a weight: the
Haar measure of the isometries that take a fixed simplex `σ` to a simplex with the value `τ`, less
the same measure for the mirror image of `σ`.  The simplices with the value `τ` form a Borel set of
singular simplices of `M`, and the weight is the value of `smear_M(σ)` on this set less the value of
the smeared chain of the mirror image, up to the normalisation of the Haar measure.

## Main results

* `Published3.Links.SmearedWeight.measurableSet_simplicesOver`: the set is a Borel set.
* `Published3.Links.SmearedWeight.smearWeight_eq`: the weight in terms of the smeared chains.
-/

noncomputable section

open MeasureTheory Measure Set Metric SingularSubdivision
open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.GromovThurston Manifold3.Straighten
open Published3.Hyperbolic
open scoped MatrixGroups

namespace Published3.Links.SmearedWeight

attribute [local instance] Canon.UpperHalfSpace3.borelSpecialLinear

variable {X T : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
  {φ : (Fin (k + 1) → Canon.UpperHalfSpace3) → T}

/-- The straight simplex of hyperbolic space on points of the second model. -/
def simplexOn (x : Fin (k + 1) → Canon.UpperHalfSpace3) :
    C(stdSimplex ℝ (Fin (k + 1)), UpperHalfSpace) :=
  straightSimplex fun l => toOther.symm (x l)

/-- The projected straight simplices on configurations with a given value. -/
def simplicesOver (φ : (Fin (k + 1) → Canon.UpperHalfSpace3) → T) (τ : T) :
    Set C(stdSimplex ℝ (Fin (k + 1)), X) :=
  baseSimplex S '' (φ ⁻¹' {τ})

/-- The isometric copies of a straight simplex are the projections of its translates. -/
theorem isometricCopy_simplexOn (x : Fin (k + 1) → Canon.UpperHalfSpace3) (g : SL(2, ℂ)) :
    isometricCopy S (simplexOn x) g = baseSimplex S fun l => g • x l := by
  refine ContinuousMap.ext fun t => congrArg S.proj ?_
  have h : (fun l => toOther.symm (g • x l)) = fun l => moebius g (toOther.symm (x l)) :=
    funext fun l => toOther.injective (by
      rw [toOther.apply_symm_apply]
      exact (congrArg (g • ·) (toOther.apply_symm_apply (x l))).symm.trans (toOther_smul g _).symm)
  show _ = straightPoint (fun l => toOther.symm (g • x l)) t
  rw [h, straightPoint_isometryEquiv]
  rfl

/-- Configurations with the same projected simplex differ by an element of the group. -/
theorem exists_eq_of_baseSimplex_eq {v w : Fin (k + 1) → Canon.UpperHalfSpace3}
    (h : baseSimplex S v = baseSimplex S w) : ∃ γ ∈ otherGroup S.Γ, w = fun l => γ (v l) := by
  have hc := S.proj_isQuotientCoveringMap
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  obtain ⟨γ, hγ⟩ := hc.apply_eq_iff_mem_orbit.1
    (DFunLike.congr_fun h (stdSimplex.vertex 0)).symm
  have heq : (fun t => γ.1 (simplexOn v t)) = simplexOn w := by
    refine hc.isCoveringMap.eq_of_comp_eq (γ.1.continuous.comp (simplexOn v).continuous)
      (simplexOn w).continuous (funext fun t => ?_) (stdSimplex.vertex 0) hγ
    exact (hc.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).trans (DFunLike.congr_fun h t)
  refine ⟨isometryGroupEquiv γ.1, Subgroup.mem_map_of_mem _ γ.2, funext fun l => ?_⟩
  have h1 : γ.1 (toOther.symm (v l)) = toOther.symm (w l) := by
    have h2 := congrFun heq (stdSimplex.vertex l)
    simpa only [simplexOn, straightSimplex_apply, straightPoint_vertex] using h2
  rw [← toOther.apply_symm_apply (v l), isometryGroupEquiv_apply, h1, toOther.apply_symm_apply]

variable {S}

/-- The isometric copies of a straight simplex in the set of a value. -/
theorem isometricCopy_mem_simplicesOver (hφ : IsConfigMap (otherGroup S.Γ) φ)
    (x : Fin (k + 1) → Canon.UpperHalfSpace3) (τ : T) (g : SL(2, ℂ)) :
    isometricCopy S (simplexOn x) g ∈ simplicesOver S φ τ ↔ φ (fun l => g • x l) = τ := by
  rw [isometricCopy_simplexOn]
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨v, rfl, hv⟩
  obtain ⟨γ, hγ, h⟩ := exists_eq_of_baseSimplex_eq S hv
  rw [h]
  exact hφ.invariant γ hγ v

variable (S) in
/-- Projected straight simplices depend continuously on their vertices. -/
theorem continuous_baseSimplex :
    Continuous (baseSimplex S : (Fin (k + 1) → Canon.UpperHalfSpace3) → C(Splx k, X)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h : Continuous fun y : (Fin (k + 1) → Canon.UpperHalfSpace3) × Splx k =>
      ((fun l => toOther.symm (y.1 l) : Fin (k + 1) → UpperHalfSpace), y.2) :=
    (continuous_pi fun l => toOther.symm.continuous.comp
      ((continuous_apply l).comp continuous_fst)).prodMk continuous_snd
  have h' := @Continuous.comp _ _ _ _ _ _ _ _ continuous_straightPoint h
  exact (projMap S).continuous.comp h'

variable [MeasurableSpace C(stdSimplex ℝ (Fin (k + 1)), X)]
  [BorelSpace C(stdSimplex ℝ (Fin (k + 1)), X)]

/-- The projected straight simplices with a given value form a Borel set. -/
theorem measurableSet_simplicesOver (hφ : IsConfigMap (otherGroup S.Γ) φ) (τ : T) :
    MeasurableSet (simplicesOver S φ τ) := by
  obtain ⟨F, hFm, hF⟩ := S.isUniformizingGroup.exists_measurableSet_existsUnique
  have : T2Space X := by
    have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
    have : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
      properlyDiscontinuousSMul_of_finite_closedBall fun c r =>
        ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
          fun g hg => ⟨g.2, hg⟩
    exact S.homeomorph.symm.t2Space
  have heq : simplicesOver S φ τ = baseSimplex S '' (φ ⁻¹' {τ} ∩ {v | v 0 ∈ F}) := by
    refine (image_mono inter_subset_left).antisymm' ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨γ, hγ, -⟩ := hF (v 0)
    exact ⟨fun l => γ.1 (v l), ⟨(hφ.invariant γ.1 γ.2 v).trans hv, hγ⟩, baseSimplex_smul S γ.2 v⟩
  rw [heq]
  refine MeasurableSet.image_of_continuousOn_injOn
    ((hφ.measurableSet_fibre τ).inter (hFm.preimage (measurable_pi_apply 0)))
    (continuous_baseSimplex S).continuousOn ?_
  rintro v ⟨-, hv⟩ w ⟨-, hw⟩ h
  obtain ⟨γ, hγ, rfl⟩ := exists_eq_of_baseSimplex_eq S h
  have h1 : (⟨γ, hγ⟩ : otherGroup S.Γ) = 1 :=
    (hF (v 0)).unique hw (by rw [one_smul]; exact hv)
  rw [show γ = 1 from congrArg Subtype.val h1]
  rfl

/-- The smeared chain of a straight simplex on the set of the simplices with a given value. -/
theorem smear_simplicesOver (hφ : IsConfigMap (otherGroup S.Γ) φ) (hS : S.IsOriented)
    {D : Set UpperHalfSpace} (hD : IsFundamentalDomain S.Γ D)
    (x : Fin (k + 1) → Canon.UpperHalfSpace3) (τ : T) :
    (haar : Measure SL(2, ℂ)).real smallMotions *
        (smear hS hD (simplexOn x)).real (simplicesOver S φ τ) =
      volume.real (closedBall basePoint 1) *
        windowIntegral (toOther '' D) ((φ ⁻¹' {τ}).indicator fun _ => 1) x := by
  have := Hyperbolic.FrameFlow.secondCountableTopology_G
  have := Hyperbolic.FrameFlow.locallyCompactSpace_G
  have hB := measurableSet_simplicesOver hφ τ
  have hc : Measurable (isometricCopy S (simplexOn x)) := by
    rw [funext (isometricCopy_simplexOn S x)]
    exact ((continuous_baseSimplex S).comp (continuous_translate x)).measurable
  have hA : MeasurableSet {g : SL(2, ℂ) | φ (fun l => g • x l) = τ} :=
    (hφ.measurableSet_fibre τ).preimage (continuous_translate x).measurable
  have hpre : isometricCopy S (simplexOn x) ⁻¹' simplicesOver S φ τ =
      {g : SL(2, ℂ) | φ (fun l => g • x l) = τ} :=
    ext fun g => isometricCopy_mem_simplicesOver hφ x τ g
  have hwin : orbitWindow (toOther '' D) = {g : SL(2, ℂ) | g • basePoint ∈ D} := by
    ext g
    show g • (default : Canon.UpperHalfSpace3) ∈ toOther '' D ↔ g • basePoint ∈ D
    rw [show (default : Canon.UpperHalfSpace3) = toOther basePoint from rfl, ← toOther_smul,
      toOther.injective.mem_set_image]
  have hint : windowIntegral (toOther '' D) ((φ ⁻¹' {τ}).indicator fun _ => 1) x =
      ((haar : Measure SL(2, ℂ)).restrict {g | g • basePoint ∈ D}).real
        {g | φ (fun l => g • x l) = τ} := by
    rw [← hwin, ← integral_indicator_one hA]
    rfl
  rw [hint]
  simp only [measureReal_def]
  rw [smear, Measure.map_apply hc hB, hpre, isometryMeasure,
    haarMeasure_unique (haar : Measure SL(2, ℂ)) smallMotions]
  simp only [restrict_smul, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, haarMeasure_self,
    mul_one]
  ring

/-- **The weight is a value of the smeared chain.** The weight of a value `τ` for the simplex on `x`
is the smeared chain of this simplex on the set of the simplices with the value `τ`, less the
smeared chain of the mirror image, up to the normalisation of the Haar measure. -/
theorem smearWeight_eq (hφ : IsConfigMap (otherGroup S.Γ) φ) (hS : S.IsOriented)
    {D : Set UpperHalfSpace} (hD : IsFundamentalDomain S.Γ D)
    (x : Fin (k + 1) → Canon.UpperHalfSpace3) (τ : T) :
    volume.real (closedBall basePoint 1) * smearWeight (toOther '' D) φ x τ =
      (haar : Measure SL(2, ℂ)).real smallMotions *
        ((smear hS hD (simplexOn x)).real (simplicesOver S φ τ) -
          (smear hS hD (simplexOn (mirror x))).real (simplicesOver S φ τ)) := by
  rw [mul_sub, smear_simplicesOver hφ, smear_simplicesOver hφ, ← mul_sub]
  rfl

end Published3.Links.SmearedWeight
