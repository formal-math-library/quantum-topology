/-
The signature of knots by induction on crossing changes.
-/
import Canon.Lemmas.Knot.Signature.Phase
import Canon.Lemmas.Knot.Signature.Unknot
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Khovanov.Thin.Links
import Canon.Lemmas.SkeinInduction.Ball

/-!
# The signature of knots from crossing changes

Assume that at a crossing change from `L₊` to `L₋` each Seifert matrix of `L₊` has the signature
of a Seifert matrix `T` of `L₊` such that `L₋` has the Seifert matrix `T + u uᵀ` for some vector
`u`, and conversely with `T - u uᵀ`.  Adding `2 u uᵀ` raises the signature by at most two and
does not lower it, half the sum of the corner signature and the writhe of a diagram falls by at
most two and does not rise, and the two agree modulo four.  So by induction on crossing changes
twice the signature of every Seifert matrix of every knot is minus the sum of the corner
signature and the writhe of each of its diagrams.

## Main results

* `Goeritz.cornerSig_add_writhe_eq_zero_of_isotopicB_unknot`: the diagrams of the unknot.
* `Knot.IsSeifertMatrix.signature_le_of_add_vecMulVec`: a change of rank one.
* `Knot.IsSeifertMatrix.signature_eq_of_crossingChange`: the induction.
-/

open scoped Manifold
open Diagram Matrix

namespace Goeritz

/-- A diagram without crossings has corner signature zero. -/
theorem cornerSig_eq_zero_of_numCrossings_eq_zero {D : PD} (h : D.numCrossings = 0) :
    cornerSig D = 0 := by
  have : IsEmpty D.Crossing := by rw [PD.Crossing, h]; infer_instance
  have : IsEmpty D.Dart := inferInstanceAs (IsEmpty (D.Crossing × ZMod 4))
  unfold cornerSig
  rw [show (cornerForm D).restrict (faceSpace D) = 0 from QuadraticMap.ext fun x => by
    simp [Subsingleton.elim x 0], sig_zero]

/-- For every diagram of a knot isotopic to the unknot the corner signature and the writhe add
up to zero. -/
theorem cornerSig_add_writhe_eq_zero_of_isotopicB_unknot
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB Knot.unknot) {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOf o K) : cornerSig P + P.writhe o = 0 := by
  obtain ⟨D₀, hD₀, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  let P₀ : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩
  let o₀ : P₀.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hP : P₀.IsDiagramOf o₀ Knot.unknot :=
    ⟨D₀, PD.presents_of_numCrossings_eq_zero P₀ o₀ D₀ rfl rfl
      (D₀.crossingNumber_eq_zero_iff.1 hc), hD₀⟩
  rw [KhovanovB.cornerSig_add_writhe_eq hP (h.of_isotopic hK),
    cornerSig_eq_zero_of_numCrossings_eq_zero rfl, zero_add]
  exact Finset.sum_eq_zero fun c _ => c.elim0

end Goeritz

namespace Knot

/-- The symmetrisation of a Seifert matrix of a knot has nonzero determinant. -/
theorem IsSeifertMatrix.det_add_transpose_ne_zero
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix K S) : (S + Sᵀ).det ≠ 0 := by
  obtain ⟨g, -, hdet⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
  have hodd : Odd (S + Sᵀ).det :=
    (LinkPoly.odd_det_add_transpose_iff S).2 (by rw [hdet]; exact odd_one)
  intro h
  rw [h] at hodd
  simp at hodd

/-- Adding `u uᵀ` to a Seifert matrix of a knot, if it gives a Seifert matrix of a knot, raises
the signature by at most two and does not lower it. -/
theorem IsSeifertMatrix.signature_le_of_add_vecMulVec
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (u : Fin r → ℤ) (hS : IsSeifertMatrix K S) (hS' : IsSeifertMatrix K' (S + vecMulVec u u)) :
    ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature ≤
        ((S + vecMulVec u u + (S + vecMulVec u u)ᵀ).map (Int.cast : ℤ → ℝ)).signature ∧
      ((S + vecMulVec u u + (S + vecMulVec u u)ᵀ).map (Int.cast : ℤ → ℝ)).signature ≤
        ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature + 2 := by
  refine signature_le_of_sub_eq_vecMulVec (isHermitian_map_add_transpose _)
    (isHermitian_map_add_transpose _) ?_ ?_ (a := 2) (by norm_num) (fun i => (u i : ℝ)) ?_
  · rw [det_map_intCast_real]
    exact Int.cast_ne_zero.2 hS.det_add_transpose_ne_zero
  · rw [det_map_intCast_real]
    exact Int.cast_ne_zero.2 hS'.det_add_transpose_ne_zero
  · ext i j
    simp [vecMulVec_apply]
    ring

/-- **The signature of knots by induction on crossing changes.**  Suppose that at every skein
triple `(L₊, L₋, L₀)` of knots `L₊`, `L₋`, each Seifert matrix of `L₊` has the signature of one,
`T`, such that `T + u uᵀ` is a Seifert matrix of `L₋` for some `u`, and each Seifert matrix of
`L₋` that of one, `T`, such that `T - u uᵀ` is a Seifert matrix of `L₊`.  Then twice the
signature of each Seifert matrix of a knot is minus the sum of the corner signature and the
writhe of each diagram. -/
theorem IsSeifertMatrix.signature_eq_of_crossingChange
    (hplus : ∀ (m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 →
      ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix Lp S →
        ∃ (r' : ℕ) (T : Matrix (Fin r') (Fin r') ℤ) (u : Fin r' → ℤ),
          IsSeifertMatrix Lp T ∧ IsSeifertMatrix Lm (T + vecMulVec u u) ∧
          ((T + T.transpose).map (Int.cast : ℤ → ℝ)).signature =
            ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature)
    (hminus : ∀ (m : ℕ) (Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Lm L0 →
      ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix Lm S →
        ∃ (r' : ℕ) (T : Matrix (Fin r') (Fin r') ℤ) (u : Fin r' → ℤ),
          IsSeifertMatrix Lm T ∧ IsSeifertMatrix Lp (T - vecMulVec u u) ∧
          ((T + T.transpose).map (Int.cast : ℤ → ℝ)).signature =
            ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix K S) (P : PD) (o : P.Orientation) (hP : P.IsDiagramOf o K) :
    ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
      -(Goeritz.cornerSig P + P.writhe o) := by
  let Q : (n : ℕ) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1) →
      Prop := fun n L => n = 0 → ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L S →
      ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o L →
        ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
          -(Goeritz.cornerSig P + P.writhe o)
  have hiso : ∀ n L L', L.IsotopicB L' → Q n L → Q n L' := by
    intro n L L' hL h hn r S hS P o hP
    obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
    exact h hn r S (exists_seifertSurface_of_isotopic hL.symm hF hint hedge hν h1 ho hon) P o
      (hP.of_isotopic hL.symm)
  refine skein_induction_ball (Q := Q) (fun n L L' hL => ⟨hiso n L L' hL, hiso n L' L hL.symm⟩)
    ?_ ?_ 0 K rfl r S hS P o hP
  · intro n hn r S hS P o hP
    subst hn
    have hu : (unlink (0 + 1)).IsotopicB unknot := by
      rw [show unlink (0 + 1) = unknot from unlink_one_eq_unknot]
      exact Link.IsotopicB.refl _
    rw [hS.signature_eq_zero_of_isotopicB_unknot hu,
      Goeritz.cornerSig_add_writhe_eq_zero_of_isotopicB_unknot hu hP, neg_zero, zero_mul]
  · rintro n m Lp Lm L0 hT -
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, hDm, -⟩ := hT.exists_isSkeinTriple_diagram
    obtain ⟨c, hc, rfl, -, -, -⟩ := hPMZ
    have key : ∀ {r : ℕ} {T : Matrix (Fin r) (Fin r) ℤ} {u : Fin r → ℤ}, n = 0 →
        IsSeifertMatrix Lp T → IsSeifertMatrix Lm (T + vecMulVec u u) →
        (((T + Tᵀ).map (Int.cast : ℤ → ℝ)).signature * 2 =
            -(Goeritz.cornerSig Pp.1 + Pp.1.writhe Pp.2) ↔
          ((T + vecMulVec u u + (T + vecMulVec u u)ᵀ).map (Int.cast : ℤ → ℝ)).signature * 2 =
            -(Goeritz.cornerSig (Pp.1.crossingChange c) +
              (Pp.1.crossingChange c).writhe (Pp.2.crossingChange c))) := by
      intro r T u hn hp hm
      subst hn
      have hle := hp.signature_le_of_add_vecMulVec u hm
      have hmp := hp.eight_dvd_two_mul_signature_add one_pos hp.det_add_transpose_ne_zero hDp
      have hmm := hm.eight_dvd_two_mul_signature_add one_pos hm.det_add_transpose_ne_zero hDm
      have h := Goeritz.cornerSig_add_writhe_crossingChange_cases Pp.2 c hc
        ((hp.oneCircleSum_ne_zero_iff one_pos hDp).2 hp.det_add_transpose_ne_zero)
        ((hm.oneCircleSum_ne_zero_iff one_pos hDm).2 hm.det_add_transpose_ne_zero)
      obtain ⟨a, ha⟩ := hmp
      obtain ⟨b, hb⟩ := hmm
      dsimp only at ha hb h
      constructor <;> intro e <;> rcases h with h | h <;> omega
    constructor
    · intro h hn r S hS P o hP
      subst hn
      obtain ⟨r', T, u, hTm, hTp, hsig⟩ := hminus (m + 1) Lp Lm L0 hT r S hS
      have hTm' : IsSeifertMatrix Lm (T - vecMulVec u u + vecMulVec u u) := by
        rwa [sub_add_cancel]
      have hk := (key rfl hTp hTm').1 (h rfl r' _ hTp _ _ hDp)
      rw [sub_add_cancel, hsig] at hk
      rw [hk, KhovanovB.cornerSig_add_writhe_eq hDm hP]
    · intro h hn r S hS P o hP
      subst hn
      obtain ⟨r', T, u, hTp, hTm, hsig⟩ := hplus (m + 1) Lp Lm L0 hT r S hS
      have hk := (key rfl hTp hTm).2 (h rfl r' _ hTm _ _ hDm)
      rw [hsig] at hk
      rw [hk, KhovanovB.cornerSig_add_writhe_eq hDp hP]

end Knot
