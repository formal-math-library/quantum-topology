/-
Framings with as many equations as unknowns of operators that are invertible for small weights.
-/
import Canon.Lemmas.InstantonFloer.BijectiveFraming
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations

/-!
# Borders with as many equations as unknowns

## Main definitions

* `SingularInstanton.squareBorder`: borders whose vectors are images of smooth sections with compact
  support.

## Main results

* `SingularInstanton.SobolevData.squareBorder_of_bijOn`: over an invertible operator they are
  framings when a matrix of integrals is invertible, and their sign is that of its determinant.
-/

open scoped Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- The border with the vectors `D (u j)`, the functions that integrate against the sections `η i`
and the matrix `M`. -/
def squareBorder (D : PairPath → PairPath) {k : ℕ} (u η : Fin k → PairPath)
    (M : Matrix (Fin k) (Fin k) ℝ) : Border PairPath PairPath :=
  ⟨k, k, fun j => D (u j), fun v i => integralAgainst (η i) v, M⟩

/-- The matrix `M` without the integrals of the sections `u j` against the sections `η i`. -/
def pairingMatrix {k : ℕ} (u η : Fin k → PairPath) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  M - Matrix.of fun i j => integralAgainst (η i) (u j)

namespace SobolevData

variable {S : SobolevData} {D : PairPath → PairPath} (hN : S.IsQuadratic S.norm)
  (hV : S.IsQuadratic S.valueNorm) (hD : S.IsClosable D)
  (hm : ∀ φ ∈ S.testSections, D φ ∈ S.testSections) {k : ℕ} {u η : Fin k → PairPath}
  (hu : ∀ j, u j ∈ S.testSections) (hη : ∀ i, η i ∈ S.testSections) (M : Matrix (Fin k) (Fin k) ℝ)
include hN hV hD hm hu hη

/-- Where the operator is invertible, a border with as many equations as unknowns is a framing
exactly when the matrix of its integrals is invertible, and the sign of the determinant is its
relative sign to every framing without unknowns and equations. -/
theorem squareBorder_of_bijOn {ε : ℝ}
    (hb : Set.BijOn (S.extend D ε) (S.domain D ε) (S.values ε)) :
    ((classBorder (squareBorder D u η M)).IsFraming (S.extend D ε) (S.domain D ε) (S.values ε)
      S.forms ↔ (pairingMatrix u η M).det ≠ 0) ∧
    ∀ e : Border SectionClass SectionClass,
      e.IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms → e.m = 0 ∧ e.n = 0 →
        relSign (S.extend D ε) (S.domain D ε) (S.values ε) S.forms
          (classBorder (squareBorder D u η M)) e =
            (SignType.sign (pairingMatrix u η M).det : ℤ) := by
  have hl := isLinearMap_extend hN hV hD.toIsTestOperator (ε := ε) (hD.eq_zero_of_isImage ε)
  have ht := fun j => extend_toClass hN hV hD hm ε (hu j)
  have hQ : ∀ i, (fun v : SectionClass => integralAgainst (η i) (ofClass v)) ∈ S.forms := fun i =>
    ⟨_, ⟨η i, hη i, rfl⟩, rfl⟩
  have hQl : IsLinearMap ℝ fun v : domainSubmodule hN hV hD.toIsTestOperator ε =>
      fun i => integralAgainst (η i) (ofClass v.1) := by
    have h1 : ∀ v : domainSubmodule hN hV hD.toIsTestOperator ε, S.normSq S.norm ε v.1 < ⊤ :=
      fun ⟨_, _, h⟩ => h.1.2
    have h2 := fun (v w : domainSubmodule hN hV hD.toIsTestOperator ε) c i =>
      integralAgainst_add_smul hN (hη i) (h1 v) (h1 w) c
    have h3 : ∀ v w : domainSubmodule hN hV hD.toIsTestOperator ε, ∀ i,
        integralAgainst (η i) (ofClass (v.1 + w.1)) = integralAgainst (η i) (ofClass v.1) +
          integralAgainst (η i) (ofClass w.1) := fun v w i => by
      have h4 := h2 v w 1 i
      rwa [one_smul ℝ w.1, one_mul] at h4
    have h4 : ∀ i, integralAgainst (η i) (ofClass 0) = 0 := fun i => by
      simpa using h3 0 0 i
    refine ⟨fun v w => funext fun i => h3 v w i, fun c v => funext fun i => ?_⟩
    have h5 := h2 0 v c i
    rwa [Submodule.coe_zero, zero_add, h4, zero_add] at h5
  have e : (Matrix.of fun i j => integralAgainst (η i) (ofClass (toClass (u j)))) =
      Matrix.of fun i j => integralAgainst (η i) (u j) :=
    funext fun i => funext fun j => integralAgainst_congr (η i)
      (valueAt_ofClass_toClass (aestronglyMeasurable_of_test (hu j)))
  rw [pairingMatrix, ← e]
  exact ⟨isFraming_iff_of_bijOn (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
    (T0 := hV.squareSubmodule ε) hl hb (fun j => (ht j).1) (fun j => (ht j).2) hQ hQl,
    fun e he he0 => relSign_of_bijOn (U0 := domainSubmodule hN hV hD.toIsTestOperator ε)
      (T0 := hV.squareSubmodule ε) hl hb (fun j => (ht j).1) (fun j => (ht j).2) hQ hQl he he0⟩

end SobolevData

end SingularInstanton
