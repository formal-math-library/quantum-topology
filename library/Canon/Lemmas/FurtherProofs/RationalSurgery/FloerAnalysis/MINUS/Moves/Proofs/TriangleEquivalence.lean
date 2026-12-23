/-
Triangles through a top generator give equivalences of minus complexes at good paths.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TriangleEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TrianglePositive
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Continuation.Relative
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.TopDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.TriangleRigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# Equivalence by triangles

On a quadruple whose pairs `(0, 1)` and `(0, 2)` are valid let `θ` have periodic classes of all
jumps, be a hat cycle at generic paths and have the greatest degree of its pair.  Then at generic
paths and families whose triangles count into the minus complexes the facts of a handleslide and
the rank inequality backwards make the minus complexes of good paths of the two pairs equivalent,
provided their squares vanish.

## Main results

* `FloerAnalysis.DoublyPointed.IsValid.isFilteredComplex`: filtered complexes at good paths.
* `FloerAnalysis.MinusMoves.hasTriangleEquivalence_of_top`: the generic condition of a model.
-/

open Set HeegaardFloer
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- At a good path of a valid diagram the minus complex is filtered for every relative grading
once its square vanishes. -/
theorem DoublyPointed.IsValid.isFilteredComplex {P : DoublyPointed} (hP : P.IsValid)
    {A : AnalyticData P.D} {J : P.Path} (hJ : P.IsGood A J)
    (hsq : P.differential J ∘ₗ P.differential J = 0) {M : P.D.Generator → ℤ}
    {L : P.D.Generator → Fin 1 → ℚ} (h : P.IsRelativeGrading M L) :
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
  refine h.isFilteredComplex hP.mem_offCurves A hJ.1 (fun x y => ?_) hsq
  exact A.finite_indexOneDiscs_of_isMinusRegular (by norm_num : (2 : ℝ≥0∞) < 3)
    ENNReal.ofNat_ne_top hJ.1 hJ.2 P.m
    (fun x y φ μ n hμ hn => h.sub_two_mul_eq x y φ μ n hμ hn) hP.periodic_null x y

namespace MinusMoves

open _root_.FloerAnalysis.MinusMoves

variable {M : MultiDiagram 4} {m : Fin M.k} {q : M.Surface} {θ : M.Generator 1 2}

/-- **The condition of a model.**  On a quadruple with valid pairs `(0, 1)` and `(0, 2)` whose
generator `θ` has periodic classes of all jumps, is a hat cycle at generic paths and has greatest
degree, the triangles that count into the minus complexes give the equivalences at good paths
with vanishing squares. -/
theorem hasTriangleEquivalence_of_top (hk : M.k = 1)
    (h₁ : (DoublyPointed.ofPair M m hk q 0 1 (by decide)).IsValid)
    (h₂ : (DoublyPointed.ofPair M m hk q 0 2 (by decide)).IsValid)
    (hq : ∀ i k, q ∉ range (M.curve i k)) (hjumps : HS.HasPrescribedJumps M θ)
    (Δ : MultiAnalyticData M)
    (hcycle : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
    (htop : IsTopOfDegree M θ)
    (hends : Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
      MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
        (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => M.w m))
    (hsquare : ∀ (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path), P.IsValid →
      P.IsGood A J → P.differential J ∘ₗ P.differential J = 0) :
    HasTriangleEquivalence DoublyPointed.IsGood hk m q Δ θ := by
  classical
  obtain ⟨S, hS, hends⟩ := hends
  obtain ⟨G, hGδ, hGd, hG⟩ := hcycle
  refine ⟨fun i j J => S i j J ∧ ((i = 1 ∧ j = 2) →
      (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0), fun i j h => ?_,
    fun J hJ => ?_⟩
  · have h12 : (Δ.pairData i j h.ne).HoldsForGenericPath fun J => (i = 1 ∧ j = 2) →
        (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0 := by
      by_cases e : i = 1 ∧ j = 2
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨G, hGδ, hGd, fun J hJ _ => hG J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J e' => absurd e' e
    obtain ⟨U, hU, hUd, hUP⟩ :=
      (Δ.pairData i j h.ne).toNearlySymmetricData.holdsForGenericPath_forall
      (P := fun b : Bool => cond b (S i j) fun J => (i = 1 ∧ j = 2) →
        (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
      (Bool.forall_bool.2 ⟨h12, hS i j h⟩)
    exact ⟨U, hU, hUd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩
  obtain ⟨F, hF, hK⟩ := hends J fun i j h => (hJ i j h).1
  refine ⟨fun i j l K => F i j l K ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T K,
    fun i j l hij hjl T hT => ?_, fun K K' hKF hKF' hf hrev hg₁ hg₂ => ?_⟩
  · obtain ⟨hex, U, hU, hUd, hUP⟩ := hF i j l hij hjl T hT
    exact ⟨hex, U, hU, hUd, fun K hK => ⟨hUP K hK, T, K.2⟩⟩
  obtain ⟨-, T, hfam⟩ := hKF 0 1 2 (by decide) (by decide)
  have he := hK K K' (fun i j l a b => (hKF i j l a b).1) fun i j l a b => (hKF' i j l a b).1
  have hθ := minusDifferential_eq_zero_of_isTopOfDegree hk m hjumps htop
    ((hJ 1 2 (by decide)).2 ⟨rfl, rfl⟩)
  exact DoublyPointed.areRelativelyEquivalent_of_validQuadruple hk h₁ h₂ hq hjumps hf hrev he hθ
    (fun _ _ h => h₁.isFilteredComplex hg₁ (hsquare _ _ _ h₁ hg₁) h)
    (fun _ _ h => h₂.isFilteredComplex hg₂ (hsquare _ _ _ h₂ hg₂) h)
    fun x v ψ _ hne n hn => Δ.nonneg_of_triangleModuli hfam hne (hq 0) (hq 1) (hq 2) hn

end MinusMoves

end FurtherProofs.RationalSurgery.FloerAnalysis
