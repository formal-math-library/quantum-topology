/-
The comparison from the limit of the configuration space series in a thin ring.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Assembly
import Canon.Lemmas.Jacobi.ChordSubstitution.Bridge
import Canon.Lemmas.Jacobi.ChordSubstitution.Core.RingValue
import Canon.Lemmas.Jacobi.TwoLeggedPart.Chords

/-!
# The comparison from the limit in a thin ring

Let `a` on two strands be symmetric with the chord as first term and let `Φc` on three strands
satisfy the relations of an associator with crossing `exp (a / 2)`.  If the series of configuration
space integrals of knots in thin rings tends to the closure of the image of their braid under this
pair times the value of the ring, then the anomaly is the symmetrization of a two-legged series and
putting this series in the place of the chords sends the Kontsevich integral to the corrected
series.

## Main results

* `Jacobi.exists_comparison_of_tendsto`
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid

variable {a : CompletedChordAlgebra ℂ (Fin 2)} {Φc : (CompletedChordAlgebra ℂ (Fin 3))ˣ}
  {u : CompletedChordAlgebra ℂ (Fin 1)}

/-- **The comparison from the limit.**  From the relations of the elements on two and three
strands and the limit of the configuration space series in a ring with `m` full twists, the anomaly
is the symmetrization of a two-legged series whose substitution in the Kontsevich integral of a
knot is the corrected series. -/
theorem exists_comparison_of_tendsto
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 a =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1))
    (h0 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 0 a = 0)
    (hsym : pull ℂ ![some 1, some 0] a = a)
    (hd : ∀ i : Fin 3, delete ℂ i Φc.val = 1)
    (hs : Φc.val * permute ℂ (Equiv.swap 0 2) Φc.val = 1)
    (hs' : permute ℂ (Equiv.swap 0 2) Φc.val * Φc.val = 1)
    (hp : addStrand ℂ 0 Φc.val * double ℂ 1 Φc.val * addStrand ℂ 3 Φc.val =
      double ℂ 2 Φc.val * double ℂ 0 Φc.val)
    (hh : permute ℂ (finRotate 3) Φc.val *
          double ℂ 1 (exp (algebraMap ℚ ℂ 2⁻¹ • a)) * Φc.val =
        exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 2) a) *
          permute ℂ (Equiv.swap 0 1) Φc.val *
          exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 1) a))
    {m : ℤ} (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1)
    (hu1 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0))
    (hlimit : ∀ (r : (CompletedChordAlgebra ℂ (Fin 2))ˣ) (hP : IsBraidingPair ℂ Φc r),
      r.val = exp (algebraMap ℚ ℂ 2⁻¹ • a) →
      ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
        (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
        IsClosedBraidFrom w f C →
        ∃ (L : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (P : (CompletedChordAlgebra ℂ (Fin n))ˣ),
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (L ε)) ∧
          ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
            Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (L ε)))) (𝓝[>] (0 : ℝ))
              (𝓝 (ℓ (component _ d
                (braidClosure ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                  ((P⁻¹).val * ((braidRepOfPair hP n (BraidGroup.mk n (FreeGroup.mk w) *
                      dualGarside n ^ ((n : ℤ) * -m))).left).val *
                    permute ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) P.val *
                    pull ℂ (fun _ => some 0) u)))))) :
    ∃ β : GradedCompletion (degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  obtain ⟨h, Ψ, hΨ, hΨc⟩ := exists_isAssociator_subst_eq h1 h0 hsym
    (isAssociator_evalChords hφ) hd hs hs' hp hh
  obtain ⟨β, hβ, hβ1, hins⟩ := h.exists_isTwoLegged_isInsertion h1
  set r := Units.map (subst (ι := Fin 2) h).toMonoidHom (rMatrix ℂ (0 : Fin 2) 1) with hrdef
  have hP : IsBraidingPair ℂ Φc r := by
    rw [show Φc = Units.map (subst (ι := Fin 3) h).toMonoidHom hΨ.unit from Units.ext hΨc.symm]
    exact hΨ.isBraidingPair.map_subst h
  have hr : r.val = exp (algebraMap ℚ ℂ 2⁻¹ • a) := by
    show subst h (rMatrix ℂ (0 : Fin 2) 1).val = _
    rw [subst_rMatrix h (by decide), pull_pairOn_zero_one]
  refine exists_comparison_of_braid_values h1 h0 hsym hd hs hs' hp hh hβ hβ1
    (fun h' Φ' hΦ' y => hΦ'.map_closedOfStrand hβ hins h' y) hu m
    fun h' Ψ' hΨ' hΨ'c N γ w f C hC hγ => ?_
  obtain ⟨K, hK, hval⟩ := exists_ring_value_of_tendsto h1 hP hr hu hu1 (hlimit r hP hr) h' Ψ' hΨ'
    hΨ'c (N + 1) w f C hC
  have hg : BraidGroup.mk (N + 1) (FreeGroup.mk w) *
      dualGarside (N + 1) ^ (((N + 1 : ℕ) : ℤ) * -m) = γ := by
    push_cast
    rw [hγ, mul_assoc, ← zpow_add, mul_neg, add_neg_cancel, zpow_zero, mul_one]
  have hperm : BraidGroup.toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w)) =
      BraidGroup.toPerm (N + 1) γ := by
    rw [hγ, BraidRep.toPerm_mul_dualGarside_zpow]
  have he : (ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f 0))
          (ReshetikhinTuraev.Component.mk w (f 0)) : ℤ) =
      Multiplicative.toAdd (BraidGroup.exponentSum (N + 1) γ) + (N + 1) * m * N := by
    rw [linkingMatrix_self_eq_weightedExponent hC.1 (lab := fun _ => (0 : Fin 1)) (fun _ => rfl)
        (fun d => (Subsingleton.elim d 0).symm),
      weightedExponent_one_eq_exponentSum _ (fun x y => if_pos
        ⟨Subsingleton.elim x 0, Subsingleton.elim y 0⟩), hγ, map_mul, toAdd_mul,
      toAdd_exponentSum_dualGarside_zpow, Nat.add_sub_cancel]
  rw [hg, hperm, he] at hval
  refine ⟨K, hK, ?_⟩
  rw [← hval]
  congr 3
  push_cast
  ring

end Jacobi

end
