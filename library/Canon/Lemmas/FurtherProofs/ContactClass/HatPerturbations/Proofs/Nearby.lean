/-
Nearby complex structures are small perturbations for the hat complex.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDeformation
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Carried
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.HatLimits
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.GenericWay

/-!
# Nearby complex structures and the hat complex

In a smooth family of complex structures without spheres through generators on a weakly admissible
diagram those near the time zero are joined to the one there by a way of paths with generic ends,
on which the discs into which a disc of the hat complex can break stay regular.  So its ends are
small perturbations of each other for the hat complex.

## Main definitions

* `StatementNotions.AreHatPerturbations s E E'`: small perturbations for generic paths.

## Main results

* `StatementNotions.eventually_areHatPerturbations`: nearby times.
-/

open scoped Manifold ENNReal Topology
open Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality FurtherProofs.ContactClass

noncomputable section

namespace FurtherProofs.ContactClass

/-- A domain antichain is kept by another complex structure. -/
theorem hasDomainAntichain_marked {D : PointedDiagram} (X : MarkedSurface D.Surface)
    {S : Set D.Generator} (h : FlavourLevels.HasDomainAntichain D S) :
    FlavourLevels.HasDomainAntichain (markedDiagram D X) (markedGenerator D X '' S) :=
  h.pushforward X.map X.isOrientationPreservingOn fun _ =>
    (markedGenerator D X).injective.mem_set_image.symm

variable {N : BasedThreeManifold} {D : AnalyticDiagram N.orientation} {hd : 0 < D.genus + 1 - 1}
  {Z : ℝ → MarkedSurface D.Surface} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Regularity in hat pieces is carried to nearby surfaces of a smooth family. -/
theorem hasRegularHatSolutions_carried (T : NearbyProducts D hd Z) (b : ℝ)
    {S : Set (AnalyticBridge.pointed D hd).Generator}
    {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (h : HasRegularHatSolutions (range ∘ (recordDiagram D hd (Z 0)).lower)
      (range ∘ (recordDiagram D hd (Z 0)).upper) ((Z 0).map D.basepoint)
      (Subtype.val '' (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' S)) p J) :
    HasRegularHatSolutions (range ∘ (recordDiagram D hd (Z (T.time b))).lower)
      (range ∘ (recordDiagram D hd (Z (T.time b))).upper) ((Z (T.time b)).map D.basepoint)
      (Subtype.val '' (markedGenerator (AnalyticBridge.pointed D hd) (Z (T.time b)) '' S)) p
      (pullbackPath (T.map b).symm J) := by
  have hh : IsOrientationPreservingOn ((Z 0).map.symm.trans (Z (T.time b)).map) univ :=
    T.isTrivialisedFamily.isOrientationPreservingOn (mem_univ b)
      (recordData D hd (Z 0)).toNearlySymmetricData.metric_mul_I
  have hball : b ∈ ball (0 : ℝ) (|b| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have h1 := h.carried T.isTrivialisedFamily T.support_subset (subset_univ _) hball hh
  have hc : ∀ c : Circle → D.Surface, (Z (T.time b)).map ∘ c =
      (Z 0).map.symm.trans (Z (T.time b)).map ∘ ((Z 0).map ∘ c) := fun c =>
    funext fun t => congrArg (Z (T.time b)).map ((Z 0).map.symm_apply_apply (c t)).symm
  convert h1 using 1
  · rfl
  · exact congrArg (range ∘ ·) (funext fun i => hc (D.lower i))
  · exact congrArg (range ∘ ·) (funext fun i => hc (D.upper i))
  · exact congrFun (hc fun _ => D.basepoint) 1
  · rw [image_image, image_image, image_image]
    exact image_congr fun x _ => (pushGenerator_markedGenerator _ _ hh x).symm

end FurtherProofs.ContactClass

namespace StatementNotions

variable {N : BasedThreeManifold} {D : AnalyticDiagram N.orientation}
  {Z : ℝ → MarkedSurface D.Surface} {s : Manifold.VectorFieldClass (𝓡 3) N.carrier}

/-- The diagrams are small perturbations of each other for the hat complex, with some generic
paths. -/
def AreHatPerturbations (s : Manifold.VectorFieldClass (𝓡 3) N.carrier)
    (E E' : AnalyticDiagram N.orientation) : Prop :=
  ∃ J ∈ GenericPaths E, ∃ J' ∈ GenericPaths E',
    IsHatPerturbation s E J E' J' ∧ IsHatPerturbation s E' J' E J

/-- **Nearby complex structures are small perturbations for the hat complex.**  In a smooth family
of complex structures without spheres through generators on a weakly admissible diagram those near
the time zero are, with some generic paths, such perturbations of the one there. -/
theorem eventually_areHatPerturbations (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.hat s) (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)) :
    ∀ᶠ t in 𝓝 0, AreHatPerturbations s (record D hd (Z 0) (hs 0)) (record D hd (Z t) (hs t)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hS := isClassClosed_marked (D := AnalyticBridge.pointed D hd) (Z 0)
    fun x hx y h => (isClassClosed_spinGenerators' hd s x y h).1 hx
  have hanti := hasDomainAntichain_marked (D := AnalyticBridge.pointed D hd) (Z 0)
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd hadm)
  set R : ℝ → AnalyticDiagram N.orientation := fun t => record D hd (Z t) (hs t)
  show ∀ᶠ t in 𝓝 0, AreHatPerturbations s (R 0) (R t)
  filter_upwards [eventually_exists_way hd hZ hs hp hp' (S := D.spinGenerators s)
    (Q := fun t => HasRegularHatSolutions (range ∘ (recordDiagram D hd (Z t)).lower)
      (range ∘ (recordDiagram D hd (Z t)).upper) ((Z t).map D.basepoint)
      (Subtype.val '' (markedGenerator (AnalyticBridge.pointed D hd) (Z t) '' D.spinGenerators s))
      4) fun T J₀ hJ₀ hreg ι l _ τ J H => (eventually_hasRegularHatSolutions H T.isTrivialisedFamily
        T.support_subset hJ₀ rfl (0 : Fin 1) hp hp' hS (.of_isLowRegular hreg _) hanti).mono
          fun i hi b =>
          hasRegularHatSolutions_carried T b hi] with a ⟨c, K, hc, hc0, hc1, hK, hsm, h0, h1⟩
  obtain ⟨m1, m2⟩ := isHatPerturbation_record D hd (s := s) (c := fun t => Z (c t))
    (hZ.comp hc.contDiffOn (mapsTo_univ _ _)) (fun t => hs _) (K := K)
    (fun t _ => ⟨(hK t).1, (hK t).2.hasRegularHatDiscs hp hp' (hK t).1⟩) hsm
  have key : AreHatPerturbations s (R (c 0)) (R (c 1)) := ⟨_, h0, _, h1, m1, m2⟩
  rwa [hc0, hc1] at key

end StatementNotions
