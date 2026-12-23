/-
Thin diagrams of a link.
-/
import Canon.Knot.Determinant
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Thin.Oriented
import Canon.Lemmas.Knot.ArfKnotJones
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Tait.Writhe

/-!
# Thinness of diagrams as a property of links

Call a diagram thin when its sum at minus one does not vanish and its bracket homology lies on
the two diagonals given by the corner signature.  If one diagram of a link is thin, so is every
other, since the homology of an oriented diagram, the corner signature plus the writhe and the
absolute value of the sum at minus one, which is the determinant, depend on the link only.  A
crossing passes thinness on from its two smoothings when the determinant is additive there.

## Main results

* `KhovanovB.thin_congr`: all diagrams of a link are thin together;
* `KhovanovB.thin_of_resolve`: the step at a crossing;
* `KhovanovB.thin_of_isotopicB_unknot`: the unknot;
* `KhovanovB.norm_oneCircleSum_eq_of_isDeterminant`: the sum and the determinant.
-/

open scoped Manifold
open Diagram Goeritz

namespace KhovanovB

universe u

variable (R : Type u) [CommRing R]

/-- The corner signature plus the writhe is the same for all diagrams of a link. -/
theorem cornerSig_add_writhe_eq {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) : cornerSig P' + P'.writhe o' = cornerSig P + P.writhe o := by
  obtain ⟨m, hw, hs, -⟩ := Tait.linked_of_planarChain (h.planarChain h')
  dsimp only at hw hs
  omega

/-- The absolute value of the sum at minus one is the same for all diagrams of a link. -/
theorem norm_oneCircleSum_eq {k : ℕ} (hk : 0 < k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) : ‖oneCircleSum P'‖ = ‖oneCircleSum P‖ := by
  have hc : ∀ {Q : PD} {q : Q.Orientation}, Q.IsDiagramOf q L → 0 < Q.numComponentsB :=
    fun {Q q} hQ => by
      obtain ⟨E, hE, -⟩ := hQ
      rwa [hE.numComponents_eq]
  have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := Complex.I_sq
  rw [← norm_jonesAt_eq_norm_oneCircleSum o' (hc h') _ hI,
    ← norm_jonesAt_eq_norm_oneCircleSum o (hc h) _ hI, LinkPoly.jonesAt_eq_of_isDiagramOf _ h h']

/-- A determinant of a link is the absolute value of the sum at minus one of each of its
diagrams. -/
theorem norm_oneCircleSum_eq_of_isDeterminant {k : ℕ} (hk : 0 < k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOf o L) {d : ℕ} (hd : Knot.IsDeterminant L d) :
    ‖oneCircleSum P‖ = d := by
  obtain ⟨E, hE, -⟩ := id h
  have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := Complex.I_sq
  obtain ⟨r, A, hA, rfl⟩ := hd
  rw [← norm_jonesAt_eq_norm_oneCircleSum o (by rwa [hE.numComponents_eq]) _ hI]
  exact LinkPoly.norm_jonesAt_eq_natAbs_det_add_transpose hk h hA _ hI

/-- **All diagrams of a link are thin together.** -/
theorem thin_congr {k : ℕ} (hk : 0 < k) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L)
    (ht : oneCircleSum P ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings + 2 →
          Subsingleton (bracketHomology R P i j)) :
    oneCircleSum P' ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig P' - P'.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig P' - P'.numCrossings + 2 →
          Subsingleton (bracketHomology R P' i j) := by
  refine ⟨fun h0 => ht.1 ?_, (bracketHomology_thin_iff_homology R P' o').2 fun i j h₁ h₂ => ?_⟩
  · rw [← norm_eq_zero, ← norm_oneCircleSum_eq hk h h', norm_eq_zero, h0]
  · rw [cornerSig_add_writhe_eq h h'] at h₁ h₂
    have := (bracketHomology_thin_iff_homology R P o).1 ht.2 i j h₁ h₂
    obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain R (h.planarChain h') i j
    exact e.symm.injective.subsingleton

/-- **The step at a crossing.**  A diagram is thin if its two smoothings at a crossing are and
the absolute values of the sums add up there. -/
theorem thin_of_resolve {P : PD} (c : P.Crossing)
    (hadd : ‖oneCircleSum P‖ =
      ‖oneCircleSum (P.resolve c false)‖ + ‖oneCircleSum (P.resolve c true)‖)
    (h : ∀ b, oneCircleSum (P.resolve c b) ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠
          cornerSig (P.resolve c b) - (P.resolve c b).numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig (P.resolve c b) - (P.resolve c b).numCrossings + 2 →
          Subsingleton (bracketHomology R (P.resolve c b) i j)) :
    oneCircleSum P ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings + 2 →
          Subsingleton (bracketHomology R P i j) := by
  obtain ⟨h0, h1⟩ := cornerSig_resolve_of_norm_add c (h false).1 (h true).1 hadd
  have n0 := PD.numCrossings_resolve_add_one P c false
  have n1 := PD.numCrossings_resolve_add_one P c true
  refine ⟨norm_pos_iff.1 ?_, fun i j h₁ h₂ => ?_⟩
  · rw [hadd]
    exact add_pos (norm_pos_iff.2 (h false).1) (norm_pos_iff.2 (h true).1)
  · exact subsingleton_bracketHomology_of_resolve c i j
      ((h false).2 i j (by omega) (by omega)) ((h true).2 (i - 1) (j - 1) (by omega) (by omega))

/-- **The unknot.**  Every diagram of a knot isotopic to the unknot is thin. -/
theorem thin_of_isotopicB_unknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB Knot.unknot) {P : PD} {o : P.Orientation} (h : P.IsDiagramOf o K) :
    oneCircleSum P ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig P - P.numCrossings + 2 →
          Subsingleton (bracketHomology R P i j) := by
  obtain ⟨D₀, hD₀, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  let P₀ : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩
  let o₀ : P₀.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hP : P₀.IsDiagramOf o₀ Knot.unknot :=
    ⟨D₀, PD.presents_of_numCrossings_eq_zero P₀ o₀ D₀ rfl rfl
      (D₀.crossingNumber_eq_zero_iff.1 hc), hD₀⟩
  exact thin_congr R one_pos hP (h.of_isotopic hK)
    (thin_of_isAlternating R (fun d => d.1.elim0) (Or.inl ⟨rfl, rfl⟩))

end KhovanovB
