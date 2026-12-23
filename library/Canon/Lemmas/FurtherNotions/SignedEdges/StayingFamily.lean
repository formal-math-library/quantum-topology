/-
The maps over the integers of the family that stays at a generic path.
-/
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.Lemmas.FurtherNotions.SignedEdges.ConstantStrip
import Canon.Lemmas.FurtherNotions.SignedEdges.GenericConstant
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems
import Canon.Lemmas.StatementNotions.StepMap.Genus

/-!
# The maps over the integers of the family that stays at a path

The family over the strip that stays at a generic path is regular and its signed count is that of
the constant strips.  So the identity and its negative are maps over the integers of the change from
the path to itself, and of the change of analytic data that leaves them as they are, on every
diagram, in every flavour and for every system of orientations.

## Main results

* `FurtherNotions.SignedEdges.isSignedContinuation_smul_id`: changes of path.
* `FurtherNotions.SignedEdges.isSignedDeformation_smul_id`: changes of analytic data.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

noncomputable section

namespace FurtherNotions.SignedEdges

/-- Coefficients that are `k` from each generator to itself at multiplicity zero and zero otherwise
give `k` times the identity. -/
theorem levelMap_eq_smul_id {G : Type*} [DecidableEq G] {c : G → G → ℤ → ℤ} {k : ℤ}
    (hc : ∀ x y n, c x y n = if y = x ∧ n = 0 then k else 0) (L : Set ℤ) :
    levelMap c L = k • LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ p, hc,
    if_pos ⟨rfl, sub_self _⟩]
  · simp [mul_comm]
  · intro q hq
    rw [hc, if_neg, Finsupp.single_zero]
    exact fun h => hq (Prod.ext h.1 (Subtype.ext (by have := h.2; omega)))

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  (hJ : J ∈ GenericPaths D) (o : D.Orientations) (f : Flavour)
  (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (u : ℤˣ)

/-- A sign times the identity of chains induces the same multiple of the identity of homology. -/
private theorem inducesOnHomology_smul_id :
    InducesOnHomology
      ((u : ℤ) • LinearMap.id :
        (D.spinGenerators s × f.levels →₀ ℤ) →ₗ[ℤ] (D.spinGenerators s × f.levels →₀ ℤ))
      ((u : ℤ) • LinearMap.id : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
        D.integralHomology o J f (D.spinGenerators s)) := by
  have key : ∀ (g : (D.spinGenerators s × f.levels →₀ ℤ) →ₗ[ℤ]
        (D.spinGenerators s × f.levels →₀ ℤ))
      (e : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
        D.integralHomology o J f (D.spinGenerators s)),
      (g = LinearMap.id ∧ e = LinearMap.id) ∨ (g = -LinearMap.id ∧ e = -LinearMap.id) →
        InducesOnHomology g e := by
    rintro g e (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨LinearMap.ext fun x => by simp, LinearMap.ext fun x => by simp,
        fun v hv => ⟨hv, rfl⟩⟩
    · refine ⟨LinearMap.ext fun x => by simp, LinearMap.ext fun x => by simp,
        fun v hv => ⟨?_, rfl⟩⟩
      rw [LinearMap.neg_apply, map_neg]
      exact neg_mem hv
  refine key _ _ ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine Or.inl ⟨?_, ?_⟩ <;> first | exact one_smul ℤ _ | simp
  · refine Or.inr ⟨?_, ?_⟩ <;> first | exact neg_one_smul ℤ _ | simp

include hJ in
/-- A system is carried to itself with one sign at all generators. -/
theorem carriesOrientation_refl : CarriesOrientation univ id (fun _ => J) J o o fun _ => u := by
  have h := (StatementNotions.carriesSigns_of_continuousOn o
    (FloerAnalysis.Orientation.hasTransports_of_analyticDiagram D) (L := fun _ => J)
    (fun _ _ => hJ.1) continuousOn_const).carriesOrientation hJ.1.1
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact h
  · simpa [CarriesOrientation] using h

/-- The family that stays at a nearly symmetric path is a family from the path to itself. -/
theorem isStripFamily_const
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U) (T : ℝ) :
    IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J T
      fun r _ => J r :=
  ⟨GenericPaths.isAlmostComplexFamily_const_iff.2 h.1, fun r hr _ =>
    ⟨⟨⟨D.exists_isNearlySymmetric.choose_spec.1, ⟨fun _ _ => h.1.1 r hr,
      h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn fun _ _ => ⟨hr, mem_univ _⟩⟩,
      fun _ _ => h.2.1 r hr, fun _ _ => h.2.2 r hr⟩, hU r hr⟩, fun _ => rfl, fun _ => rfl⟩⟩

include hJ in
/-- The family that stays at a generic path is a deformation of analytic data that leaves them as
they are. -/
theorem isGenericDeformation_const :
    IsGenericDeformation D J D J 0 (fun _ => D) (fun _ => id) id fun r _ => J r := by
  obtain ⟨U, hU, hJU⟩ := hJ.2.1
  obtain ⟨hK, hS⟩ := isStripFamily_const hJ.1 hJU 0
  have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := D.isDiagram.complexStructure.contMDiff
  refine ⟨⟨fun _ => U, fun _ => hU, hK, fun t ht => ⟨rfl, fun _ _ => rfl⟩,
    fun t ht => ⟨rfl, fun s hs x v => ?_⟩, fun _ => id,
    fun _ => ⟨Homeomorph.refl _, rfl, StatementNotions.isImageDiagram_refl D⟩,
    ⟨fun _ => id, fun t => ⟨contMDiff_id, Function.bijective_id, fun x => ?_,
        fun x => (carries_id_iff _ _).2 rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩,
      continuous_snd, contMDiffOn_snd⟩, ?_,
    fun t s hs => ⟨J s, (hS s hs t).1.2, (hS s hs t).1.1, fun x v => ?_⟩⟩,
    isRegularStripFamily_const hJ⟩
  · erw [mfderiv_id]
    rfl
  · erw [mfderiv_id]
    exact Function.bijective_id
  · refine ((hi.continuous_tangentMap (by simp)).comp
      (ComplexStructurePath.contMDiff_tangent_smul_I (E := ℂ) (X := D.Surface)).continuous).comp
        continuous_snd |>.congr fun q => ?_
    show _ = (⟨_, _⟩ : TangentBundle (𝓡 3) X.carrier)
    erw [mfderiv_id]
    rfl
  · erw [mfderiv_id]
    rfl

include hJ in
/-- **The identity and its negative are signed maps of the change from a generic path to
itself.** -/
theorem isSignedContinuation_smul_id :
    IsSignedContinuation o o f s J J ((u : ℤ) • LinearMap.id) := by
  classical
  refine ⟨0, fun r _ => J r, fun _ => u, isStripFamily_const hJ.1 (fun _ _ => mem_univ _) 0,
    isRegularStripFamily_const hJ, carriesOrientation_refl hJ o u,
    (congrArg (fun g => InducesOnHomology g _) (levelMap_eq_smul_id (fun x y n => ?_) _)).mpr
      (inducesOnHomology_smul_id o f s u)⟩
  rw [signedStripCount_const hJ.1 (constantInIndexZero_of_mem_genericPaths hJ)]
  simp [Subtype.ext_iff]

include hJ in
/-- **The identity and its negative are signed maps of the change of analytic data that leaves the
diagram and a generic path as they are.** -/
theorem isSignedDeformation_smul_id :
    IsSignedDeformation o o f s J J ((u : ℤ) • LinearMap.id) := by
  classical
  refine ⟨0, fun _ => D, fun _ => id, id, fun r _ => J r, fun _ => u,
    isGenericDeformation_const hJ, carriesOrientation_refl hJ o u,
    (congrArg (fun g => InducesOnHomology g _) (levelMap_eq_smul_id (fun x y n => ?_) _)).mpr
      (inducesOnHomology_smul_id o f s u)⟩
  refine (finsum_eq_single _ (y.1 : D.Generator) fun x' hx' =>
    finsum_eq_if.trans (if_neg fun h => hx' (Subtype.ext h))).trans ?_
  refine (finsum_eq_if.trans (if_pos rfl)).trans ?_
  rw [signedStripCount_const hJ.1 (constantInIndexZero_of_mem_genericPaths hJ)]
  simp [Subtype.ext_iff]

end FurtherNotions.SignedEdges

end
