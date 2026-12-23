/-
The Euler characteristics of the two fillings of `S² × S¹`.
-/
import Canon.Bordism.EulerTheory
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Lemmas.Bordism.PuncturedSphereDisc
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.Manifold.CircleProdPair

/-!
# The two fillings of `S² × S¹` have different weights

A bordism realised as `D³ × S¹` has Euler characteristic zero and one realised as `S² × D²` has
Euler characteristic two.  So the Euler characteristic theory tells their vectors apart: in it the
surgery which exchanges them costs a point operator other than the unit.  A bordism realised as
`S² × D²` is cut out of `D³ × S¹`, along the boundary of a copy inside it.

## Main results

* `BordismB.HandleCalculus.exists_sphereDisc`: `S² × D²` is a bordism.
* `BordismB.HandleCalculus.eulerWeight_ne_of_range_eq`: the two weights differ.
-/

open Set Filter Topology Metric AlgebraicTopology
open BordismB.SphereDiscModel Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus

/-- **`S² × D²` is a bordism** from the empty manifold to `S² × S¹`, realised as this domain of
`S² × ℝ²` with the product orientation. -/
theorem exists_sphereDisc :
    ∃ (Q : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold)
      (κ : Q.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)),
      IsDomain ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) Q κ ∧
        range κ = univ ×ˢ closedBall 0 1 ∧
        ∀ y, κ (Q.outEnd y) = ((SphereCircle.prod y).1,
          Complex.orthonormalBasisOneI.repr ((SphereCircle.prod y).2 : ℂ)) := by
  obtain ⟨A, ι, hAi, hAs, hAu, hAo, hAr, hAe⟩ := exists_thickenedCircle
  have hA : IsDomain ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) A ι :=
    ⟨hAi, hAs, hAu, hAo⟩
  obtain ⟨σ, -, hσd, hσi, -, hσr, hσo, -⟩ := Manifold.exists_neckShrink (n := 1) one_pos
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
    Prod.map id (discMap ∘ σ)
  have hw : ∀ q, 0 < ‖(a q).2‖ ∧ ‖(a q).2‖ < 1 := fun q => by
    have hc : ‖discCentre‖ = 1 / 2 := by simp [discCentre]
    have h1 : ‖(1 / 8 : ℝ) • σ q.2‖ < 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 (hσr.subset ⟨q.2, rfl⟩)]
    have h2 := norm_add_le discCentre ((1 / 8 : ℝ) • σ q.2)
    have h3 := norm_sub_norm_le discCentre (-((1 / 8 : ℝ) • σ q.2))
    rw [norm_neg, sub_neg_eq_add] at h3
    show 0 < ‖discCentre + _‖ ∧ ‖discCentre + _‖ < 1
    constructor <;> linarith
  have hne : ∀ q, (a q).2 ≠ 0 := fun q => norm_pos_iff.1 (hw q).1
  have had : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ a := fun q =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q.1)
      (IsLocalDiffeomorphAt.comp _ _ (hσd q.2) (discMap_spec _).1)
  have hai : Function.Injective a := Function.injective_id.prodMap
    (((add_right_injective discCentre).comp
      (smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 8 : ℝ) ≠ 0))).comp hσi)
  let F := exchangeInv ∘ a
  have hF : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ F := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (had q) (exchangeInv_spec (hne q)).1
  have hFi : Function.Injective F := fun p q e => hai (by
    rw [← exchange_exchangeInv (hne p), ← exchange_exchangeInv (hne q)]
    exact congrArg exchange e)
  have hFo : ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) F := fun q =>
    Manifold.Orientation.PreservesAt.comp (exchangeInv_spec (hne q)).2
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Manifold.Orientation.PreservesAt.comp (discMap_spec _).2 (hσo q.2)
          ((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp))
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))) mdifferentiableAt_id
        (((discMap_spec _).1.contMDiffAt.mdifferentiableAt (by simp)).comp q.2
          ((hσd q.2).contMDiffAt.mdifferentiableAt (by simp))))
      ((exchangeInv_spec (hne q)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((had q).contMDiffAt.mdifferentiableAt (by simp))
  have hmem : ∀ q, range ι ∈ 𝓝 (F q) := fun q => by
    rw [hAr]
    refine mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨?_, mem_univ _⟩)
      (prod_mono ball_subset_closedBall subset_rfl)
    rw [mem_ball_zero_iff, show F q = exchangeInv (a q) from rfl, norm_exchangeInv_fst]
    exact (hw q).2
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  obtain ⟨Q, -, κ, -, -, hQ, -, hr, -, hout, -⟩ :=
    hA.exists_cut_tube isRadialCollar_discCollar hF hFi hFo (fun q _ _ => hmem q)
      (fun x => isEmptyElim x)
      (fun b q _ e => by
        have h1 := congrArg (fun x => ‖x.1‖) (e.trans (hAe b))
        simp only [show F q = exchangeInv (a q) from rfl, norm_exchangeInv_fst,
          norm_eq_of_mem_sphere] at h1
        linarith [(hw q).2])
  refine ⟨Q, κ, hQ, ?_, fun y => ?_⟩
  · rw [hr]
    ext q
    simpa using fun _ => mem_of_mem_nhds (hmem q)
  · rw [hout, collar_eq (by norm_num), add_zero, one_smul]
    rfl

variable {A B : ClosedOrientedManifold 3}

/-- A bordism carried injectively and continuously onto `D³ × S¹` has Euler characteristic
zero. -/
theorem eulerCharacteristic_eq_zero_of_range_eq {W : BordismB A B}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hc : Continuous ι)
    (hi : Function.Injective ι) (hr : range ι = closedBall 0 1 ×ˢ univ) :
    eulerCharacteristic W.carrier = 0 := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  rw [eulerCharacteristic_eq_of_homeomorph
    (((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      ((Homeomorph.Set.prod _ _).trans (((Homeomorph.refl _).prodCongr
        (Homeomorph.Set.univ Circle)).trans (Homeomorph.prodComm _ _))))]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero isHomologyFinite_of_contractibleSpace).2

/-- A bordism carried injectively and continuously onto `S² × D²` has Euler characteristic
two. -/
theorem eulerCharacteristic_eq_two_of_range_eq {W : BordismB A B}
    {ι : W.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hc : Continuous ι) (hi : Function.Injective ι) (hr : range ι = univ ×ˢ closedBall 0 1) :
    eulerCharacteristic W.carrier = 2 := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  rw [eulerCharacteristic_eq_of_homeomorph
    (((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      ((Homeomorph.Set.prod _ _).trans (((Homeomorph.Set.univ _).prodCongr
        (Homeomorph.refl _)).trans (Homeomorph.prodComm _ _)))),
    (isHomologyFinite_of_contractibleSpace.prod_sphere 2).2,
    eulerCharacteristic_eq_one_of_contractibleSpace]
  norm_num

/-- Bordisms with the same ends carried onto `D³ × S¹` and onto `S² × D²` have different weights
in the Euler characteristic theory with `κ = 1`. -/
theorem eulerWeight_ne_of_range_eq (ℓ : ℂ) {W Q : BordismB A B}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    {κ : Q.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hc : Continuous ι) (hi : Function.Injective ι) (hr : range ι = closedBall 0 1 ×ˢ univ)
    (hc' : Continuous κ) (hi' : Function.Injective κ) (hr' : range κ = univ ×ˢ closedBall 0 1) :
    eulerWeight 1 ℓ W ≠ eulerWeight 1 ℓ Q := fun h => by
  rw [eulerWeight, eulerWeight, eulerCharacteristic_eq_zero_of_range_eq hc hi hr,
    eulerCharacteristic_eq_two_of_range_eq hc' hi' hr', Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 := congrArg Complex.re hn
  simp at h2
  linarith

end HandleCalculus

end BordismB
