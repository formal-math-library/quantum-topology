/-
The minus complex under diffeomorphisms from the persistence of the counts near a parameter.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CONT.Proofs.MinusCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Biholomorphism
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.Diffeomorphism

/-!
# Nearby parameters of a deformation

The symmetric products at parameters near a given one are identified with the one there,
entrywise off a neighbourhood of the diagonal inside `V`.  As the paths pulled back from nearby
parameters have eventually the minus differential of a good path, some good path at every nearby
parameter has an equivalent minus complex, so diffeomorphic diagrams have equivalent minus
complexes (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FloerAnalysis.MinusMoves.eventually_exists_good_areRelativelyEquivalent`: nearby parameters.
* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_diffeomorphism`: diffeomorphic diagrams.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed (IsGood)

variable (hgeneric : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
    A.HoldsForGenericPath (P.IsGood A))
  (hrefl : ∀ P : DoublyPointed, P.IsValid → P.AreEquivalentForGoodPaths DoublyPointed.IsGood P)

include hgeneric hrefl

/-- **Locally one complex.**  Near a parameter with a good path every parameter has a good path
with a minus complex equivalent up to shifts. -/
theorem eventually_exists_good_areRelativelyEquivalent {P : DoublyPointed} (hP : P.IsValid)
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    (F : Beltrami.Deformation P.D.Surface S') (A₀ : AnalyticData P.D) {t₀ : ℝ}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin P.D.d → ℂ) (SymmetricProductSpace (F.At t₀) P.D.d)}
    (hJ₀ : IsGood (F.doublyPointedAt t₀) (F.dataAt A₀ t₀) J₀) :
    ∀ᶠ t in 𝓝 t₀, ∃ J, IsGood (F.doublyPointedAt t) (F.dataAt A₀ t) J ∧
      (F.doublyPointedAt t₀).AreRelativelyEquivalent J₀ (F.doublyPointedAt t) J := by
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsmooth⟩ :=
    F.exists_product_family (d := P.D.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hv : ∀ t, (F.doublyPointedAt t).IsValid := fun t => hP.of_isMove (P.isMove_pushforward _ _)
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin (F.diagramAt t₀).k) :=
    Fin.subsingleton_iff_le_one.2 (F.doublyPointedAt t₀).k_eq_one.le
  obtain ⟨M, _, hrel⟩ := (hv t₀).exists_isRelativeGrading
  have hcount := F.eventually_minusDifferential_eq_nearbyPullbacks A₀ hWV hid
    (F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsmooth) hJ₀.1
    (fun f hf _ q hq => (hv t₀).periodic_null f hf q hq.2)
    (AnalyticData.maslovDifference_of_subsingleton (F.doublyPointedAt t₀).m hrel.sub_two_mul_eq)
    (by norm_num : (2 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top hJ₀.2
    (fun _ : Fin 1 => (F.diagramAt t₀).w (F.doublyPointedAt t₀).m)
  have h := F.eventually_exists_areRelativelyEquivalent A₀ hW hWV hτ₀ hid hcont hbase h₀ hsmooth
    hJ₀.1 (fun t => IsGood (F.doublyPointedAt t) (F.dataAt A₀ t))
    (fun t => hgeneric _ (hv t) _) (hrefl _ (hv t₀) _ _ _ _ hJ₀ hJ₀)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [h, Metric.ball_mem_nhds t₀ hε] with a ha hab
  rw [hτ a hab] at ha
  obtain ⟨J, -, hJ, he⟩ := ha
  exact ⟨J, hJ, he⟩

/-- **Diffeomorphic diagrams.**  Valid diffeomorphic doubly pointed diagrams have equivalent minus
complexes for good paths. -/
theorem areEquivalentForGoodPaths_of_diffeomorphism {P Q : DoublyPointed} (hP : P.IsValid)
    (hQ : Q.IsValid) (h : P.D.AreDiffeomorphic {P.z} Q.D {Q.z}) :
    P.AreEquivalentForGoodPaths IsGood Q :=
  areEquivalentForGoodPaths_of_areDiffeomorphic hgeneric
    (fun _ hP => hP.exists_isRelativeGrading) hrefl
    (areEquivalentForGoodPaths_of_biholomorphism hrefl) hP hQ
    (fun F A₀ _ _ hJ₀ => eventually_exists_good_areRelativelyEquivalent hgeneric hrefl hP F A₀ hJ₀)
    h

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
