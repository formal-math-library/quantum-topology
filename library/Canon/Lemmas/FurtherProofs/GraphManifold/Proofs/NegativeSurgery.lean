/-
Large negative surgeries on a knot with an L-space surgery.
-/
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.FloerAnalysis.LargeSurgeryHat.Proofs
import Canon.Lemmas.FloerAnalysis.LSP.Proofs.HatRank
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceCount
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ColumnModel
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.FurtherProofs.GraphManifold.MirrorHooks
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.MirrorDiagram
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SurgeryRanks
import Canon.Lemmas.FurtherProofs.GraphManifold.ReversedTube
import Canon.Surgery.UnknotCharacterisation.Proofs.Mirror

/-!
# Large negative surgeries

Let a surgery with positive integral slope on a knot in the three-sphere be an L-space and let `g`
be the degree of the Alexander polynomial.  The complex of the knot is a staircase, that of the
mirror image its transpose, so the large surgery formula for the mirror image gives the hat rank
`n + 2 max(2 g - 1, 0)` for the surgeries with large negative slope `-n`.

## Main results

* `GraphManifold.IsSurgeryRank.exists_forall_neg`
-/

open Set Function Module HeegaardFloer FloerAnalysis FloerAnalysis.Surgery KnotFloer
open scoped Manifold ContDiff DirectSum LaurentPolynomial
open Metric (sphere)

noncomputable section

namespace FurtherProofs.GraphManifold

/-- `C` is the complex of the doubly pointed diagram for the path `J`. -/
abbrev IsComplexOf (D : MinusLaws.SphereDiagram) (z : D.Surface) (J : D.StructurePath)
    (C : KnotComplex D.Generator) : Prop :=
  C.differential = MinusLaws.knotDifferential D J ∧
    MinusLaws.IsKnotGrading D z J C.maslov fun x _ => (C.alexander x : ℚ)

variable (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **Large surgeries**: the hat rank is the sum of the ranks of the hooks. -/
theorem exists_forall_isHatRank : ∃ N : ℤ, ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface),
    0 < D.genus → MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
      (∃ C, IsComplexOf D z J C) ∧ ∀ C, IsComplexOf D z J C → ∀ n ≥ N, ∀ T : Knot.Tube K,
        T.IsZeroFramed → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
          (o : Manifold.Orientation (𝓡 3) M),
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
              (fun _ => 1) o →
            IsHatRank o (∑ s ∈ slopeWindow n, finrank (ZMod 2) (hatSurgeryHomology C s)) := by
  obtain ⟨-, N, hN⟩ := exists_linearEquiv_hatSurgeryHomology_of_large_proved K
  refine ⟨N, fun D z hg hK => AnalyticDiagram.holdsForGenericPath_mono (hN D z hg hK)
    fun J ⟨h₁, h₂⟩ => ⟨h₁, fun C hC n hn T hT M _ _ _ _ o hM D' hk hD' hA A => ?_⟩⟩
  obtain ⟨G, hG, hd, h⟩ := (h₂ C hC.1 hC.2 n hn T hT M o hM).2 D' hk hA hD' A
  refine ⟨G, hG, hd, fun J' hJ' => ?_⟩
  obtain ⟨e⟩ := h J' hJ'
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have := finite_hatSurgeryHomology C
  let _ : Fintype {s : ℤ // -n < 2 * s ∧ 2 * s ≤ n} :=
    Fintype.subtype (slopeWindow n) fun s => mem_slopeWindow
  rw [e.finrank_eq, finrank_directSum_of_subsingleton _ Finset.univ
    fun s hs => absurd (Finset.mem_univ s) hs]
  exact (Finset.sum_subtype (slopeWindow n) (fun s => mem_slopeWindow)
    fun s => finrank (ZMod 2) (hatSurgeryHomology C s)).symm

variable {K} {T : Knot.Tube K} {R : ℤ → ℕ}

/-- **Staircases.**  If the hat rank of some surgery is at most its slope, the complex of the knot
is a staircase. -/
theorem IsSurgeryRank.holdsForGenericPath_isStaircaseOf (hR : IsSurgeryRank T R)
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hstep : ∀ n, R (n + 1) ≤ R n + 1) {p : ℤ} (hp : (R p : ℤ) ≤ p) {D : MinusLaws.SphereDiagram}
    {z : D.Surface} (hg : 0 < D.genus) (hK : MinusLaws.IsDiagramOfKnot D z K) :
    D.HoldsForGenericPath fun J => ∃ C, IsComplexOf D z J C ∧ ∃ _ : Fintype D.Generator,
      IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨N, hN⟩ := exists_forall_isHatRank K
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  let _ := Fintype.ofFinite D.Generator
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_and_data hd (hN D z hg hK)
      (holdsForGenericPath_isHatKnotComplex_columnComplex (0 : Fin 1)
        hatComplex_equivalent_tensor_vPower_proved rfl
        (AnalyticBridge.isKnotDiagramOf_pointed D hd hK) (AnalyticBridge.data D hd)))
    fun J ⟨⟨⟨C, hC⟩, hall⟩, hmodel⟩ => ⟨C, hC, inferInstance, ?_⟩
  refine IsStaircaseOf.of_slopeWindow C.infinityDifferential_sq (infinityDifferential_le C)
    (infinityDifferential_translate C) (infinityDifferential_grading C) (hmodel C hC.1 hC.2)
    (N := N) hp (fun n _ => hstep n) fun n hn => ?_
  obtain ⟨X, _, _, _, _, _, o, hX⟩ := exists_isOrientedDehnSurgery_int hT' n
  have : PathConnectedSpace X := hX.pathConnectedSpace
  exact (hR n X o hX).unique (hall C hC n hn T hT X o hX)

/-- The number of levels in a large window near a given one. -/
theorem sum_slopeWindow_ite {c g n : ℤ} (hn : 2 * (|c| + |g|) < n) :
    ((∑ s ∈ slopeWindow n, if |c - s| < g then 3 else 1 : ℕ) : ℤ) = n + 2 * max (2 * g - 1) 0 := by
  have hc := abs_le.1 (le_refl |c|)
  have hg := le_abs_self g
  have hg' := abs_nonneg g
  have hc' := abs_nonneg c
  have e : (slopeWindow n).filter (fun s => |c - s| < g) = Finset.Ioo (c - g) (c + g) := by
    ext s
    rw [Finset.mem_filter, mem_slopeWindow, Finset.mem_Ioo, abs_lt]
    omega
  have h : ∀ s, (if |c - s| < g then 3 else 1) = 1 + 2 * if |c - s| < g then 1 else 0 := fun s => by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_eq_sum_ones, ← Finset.card_filter, e]
  push_cast
  rw [card_slopeWindow (by omega), Int.card_Ioo, Int.toNat_eq_max]
  congr 3
  ring

/-- **Large negative surgeries.**  If the hat rank of some surgery is at most its slope and `g` is
the degree of the Alexander polynomial, the surgery of slope `-n` has the hat rank
`n + 2 max(2 g - 1, 0)` for all large `n`. -/
theorem IsSurgeryRank.exists_forall_neg (hR : IsSurgeryRank T R)
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hstep : ∀ n, R (n + 1) ≤ R n + 1) {p : ℤ} (hp : (R p : ℤ) ≤ p) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {g : ℤ}
    (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g) :
    ∃ N, ∀ n ≥ N, (R (-n) : ℤ) = n + 2 * max (2 * g - 1) 0 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨⟨D, z, hD, hK⟩, -⟩ := exists_linearEquiv_hatSurgeryHomology_of_large_proved K
  obtain ⟨N, hN⟩ := exists_forall_isHatRank (K.reverse.mapDiffeo Braid.reflectDiffeomorph)
  obtain ⟨J, ⟨C, hC, _, hst⟩, ⟨C', hC'⟩, hall⟩ := exists_path_mirrorDiagram
    (hR.holdsForGenericPath_isStaircaseOf hT hT' hstep hp hD hK)
    (hN (mirrorDiagram D) z hD (isDiagramOfKnot_mirrorDiagram hK))
  obtain ⟨c, hc⟩ := exists_alexander_mirrorDiagram hD hK hC.2 hC'.2
  have hhook := finrank_hatSurgeryHomology_of_transpose hst hΔ hg (Reversal.reversedGenerator D)
    (C' := C') (fun x y => by rw [hC'.1, hC.1, knotDifferential_mirrorDiagram hD]) hc
  refine ⟨max N (2 * (|c| + |g|) + 1), fun n hn => ?_⟩
  obtain ⟨X, _, _, _, _, _, o, hX⟩ := exists_isOrientedDehnSurgery_int hT' (-n)
  have : PathConnectedSpace X := hX.pathConnectedSpace
  obtain ⟨V, _, _, hV⟩ := exists_isHatHomology_of_smooth o
  have hvec : ∀ a : ℤ, (fun _ : Fin 1 => a) = ![a] := fun a => by ext i; fin_cases i; rfl
  have hX' := isOrientedDehnSurgery_rev hX
  rw [hvec, hvec] at hX'
  obtain ⟨T', hz, hX'⟩ := Knot.exists_mirror_surgery (T.isZeroFramed_rev_iff.2 hT) hX'
  rw [← hvec, ← hvec, neg_neg] at hX'
  rw [(hR _ X o hX).unique (isHatRank_finrank o hV), (isHatRank_finrank (-o) hV).unique
    (hall C' hC' n (le_of_max_le_left hn) T' hz X (-o) hX'),
    Finset.sum_congr rfl fun s _ => hhook s]
  exact sum_slopeWindow_ite (le_of_max_le_right hn)

end FurtherProofs.GraphManifold

end
