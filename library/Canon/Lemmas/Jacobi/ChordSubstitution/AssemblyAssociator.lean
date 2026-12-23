/-
The relations of the image of the associator of configuration space integrals in chord diagrams.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.AssemblyWord
import Canon.Lemmas.Jacobi.Strands.Collision.Associator
import Canon.Lemmas.Jacobi.Strands.Symmetry.HalfTurn

/-!
# The associator of configuration space integrals among chord diagrams

The image of the slope associator in chord diagrams over `ℂ` is killed by deleting a strand and is
skew symmetric, and it satisfies the pentagon and the hexagon with crossing `exp (a / 2)`, `a` the
series of the half turn, when the slope associator satisfies them.  So the comparison follows from
the pentagon, the hexagon, the letters and the limit.

## Main results

* `Jacobi.delete_chordImage_associatorSeries`, `Jacobi.chordImage_associatorSeries_mul_permute`
* `Jacobi.pentagon_chordImage_associatorSeries`, `Jacobi.hexagon_chordImage_associatorSeries`
* `Jacobi.exists_comparison_of_associator_and_word_limit`
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid BraidGroup Strands

/-- Deleting a strand of the image of the associator gives one. -/
theorem delete_chordImage_associatorSeries (i : Fin 3) :
    delete ℂ i (chordImage ℂ (Fin 3) associatorSeries) = 1 := by
  rw [delete, pull_chordImage,
    show GradedCompletion.map (strandPull ℝ fun x => some (i.succAbove x)) _ associatorSeries = 1
      from cable_associatorSeries_delete i, map_one]

/-- The image of the associator is skew symmetric. -/
theorem chordImage_associatorSeries_mul_permute :
    chordImage ℂ (Fin 3) associatorSeries *
          permute ℂ (Equiv.swap 0 2) (chordImage ℂ (Fin 3) associatorSeries) = 1 ∧
      permute ℂ (Equiv.swap 0 2) (chordImage ℂ (Fin 3) associatorSeries) *
          chordImage ℂ (Fin 3) associatorSeries = 1 := by
  rw [permute, pull_chordImage, ← map_mul, ← map_mul,
    show (fun x : Fin 3 => some ((Equiv.swap (0 : Fin 3) 2).symm x)) =
      fun x => some (Equiv.swap (0 : Fin 3) 2 x) from funext fun x => by rw [Equiv.symm_swap]]
  exact ⟨(congrArg _ associatorSeries_mul_cable_swap.1).trans (map_one _),
    (congrArg _ associatorSeries_mul_cable_swap.2).trans (map_one _)⟩

/-- The pentagon of the associator gives that of its image. -/
theorem pentagon_chordImage_associatorSeries
    (hpent : cable ![none, some 0, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 2, none] associatorSeries =
      cable ![some 0, some 1, some 2, some 2] associatorSeries *
        cable ![some 0, some 0, some 1, some 2] associatorSeries) :
    addStrand ℂ 0 (chordImage ℂ (Fin 3) associatorSeries) *
          double ℂ 1 (chordImage ℂ (Fin 3) associatorSeries) *
          addStrand ℂ 3 (chordImage ℂ (Fin 3) associatorSeries) =
      double ℂ 2 (chordImage ℂ (Fin 3) associatorSeries) *
        double ℂ 0 (chordImage ℂ (Fin 3) associatorSeries) := by
  have e0 : (Fin.insertNth (0 : Fin 4) none fun x => some x) =
      (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) := funext (by decide)
  have e3 : (Fin.insertNth (3 : Fin 4) none fun x => some x) =
      (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) := funext (by decide)
  have d0 : (fun x => some ((0 : Fin 3).predAbove x)) =
      (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) := funext (by decide)
  have d1 : (fun x => some ((1 : Fin 3).predAbove x)) =
      (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) := funext (by decide)
  have d2 : (fun x => some ((2 : Fin 3).predAbove x)) =
      (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) := funext (by decide)
  rw [addStrand, addStrand, double, double, double, e0, e3, d0, d1, d2, pull_chordImage,
    pull_chordImage, pull_chordImage, pull_chordImage, pull_chordImage, ← map_mul, ← map_mul,
    ← map_mul]
  exact congrArg _ hpent

/-- The hexagon of the associator gives that of its image, the crossing being `exp (a / 2)`. -/
theorem hexagon_chordImage_associatorSeries
    (hhex : cable ![some 2, some 0, some 1] associatorSeries *
          cable ![some 0, some 1, some 1] (halfTurn 2 ((0 : Fin 1), true)) * associatorSeries =
      cable ![some 0, none, some 1] (halfTurn 2 ((0 : Fin 1), true)) *
        cable ![some 1, some 0, some 2] associatorSeries *
        cable ![some 0, some 1, none] (halfTurn 2 ((0 : Fin 1), true))) :
    permute ℂ (finRotate 3) (chordImage ℂ (Fin 3) associatorSeries) *
          double ℂ 1 (exp (algebraMap ℚ ℂ 2⁻¹ • halfTurnLog)) *
          chordImage ℂ (Fin 3) associatorSeries =
      exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 2) halfTurnLog) *
        permute ℂ (Equiv.swap 0 1) (chordImage ℂ (Fin 3) associatorSeries) *
        exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 1) halfTurnLog) := by
  have hexp : ∀ f : Fin 3 → Option (Fin 2),
      exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ f halfTurnLog) =
        chordImage ℂ (Fin 3) (cable f (halfTurn 2 ((0 : Fin 1), true))) := fun f => by
    rw [← map_smul, ← pull_exp, exp_half_halfTurnLog, pull_chordImage]
    rfl
  have p0 : (fun x : Fin 3 => some ((finRotate 3).symm x)) =
      (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) := funext (by decide)
  have p1 : (fun x : Fin 3 => some ((Equiv.swap (0 : Fin 3) 1).symm x)) =
      (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) := funext (by decide)
  have d1 : (fun x => some ((1 : Fin 2).predAbove x)) =
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) := funext (by decide)
  have q0 : pairOn (0 : Fin 3) 2 = (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) :=
    funext (by decide)
  have q1 : pairOn (0 : Fin 3) 1 = (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) :=
    funext (by decide)
  rw [hexp, hexp, q0, q1, exp_half_halfTurnLog, permute, permute, double, p0, p1, d1,
    pull_chordImage, pull_chordImage, pull_chordImage, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg _ hhex

variable {Φc : (CompletedChordAlgebra ℂ (Fin 3))ˣ}
  {L : ∀ n, Fin (n - 1) × Bool → BraidRep.Semi ℂ n} {E : ∀ n, (CompletedChordAlgebra ℂ (Fin n))ˣ}
  {u : CompletedChordAlgebra ℂ (Fin 1)}

/-- **The comparison from the associator and the limit.**  From the pentagon and the hexagon of
the slope associator, the half turns as conjugate letters and the limit at polygons of words, the
anomaly is the symmetrization of a two-legged series whose substitution in the Kontsevich integral
of a knot is the corrected series. -/
theorem exists_comparison_of_associator_and_word_limit
    (hpent : cable ![none, some 0, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 1, some 2] associatorSeries *
          cable ![some 0, some 1, some 2, none] associatorSeries =
      cable ![some 0, some 1, some 2, some 2] associatorSeries *
        cable ![some 0, some 0, some 1, some 2] associatorSeries)
    (hhex : cable ![some 2, some 0, some 1] associatorSeries *
          cable ![some 0, some 1, some 1] (halfTurn 2 ((0 : Fin 1), true)) * associatorSeries =
      cable ![some 0, none, some 1] (halfTurn 2 ((0 : Fin 1), true)) *
        cable ![some 1, some 0, some 2] associatorSeries *
        cable ![some 0, some 1, none] (halfTurn 2 ((0 : Fin 1), true)))
    (hΦc : Φc.val = chordImage ℂ (Fin 3) associatorSeries)
    (hright : ∀ n a, (L n a).right = adjSwap n a.1)
    (hleft : ∀ n a, (L n a).left.val = chordImage ℂ (Fin n) (halfTurn n a))
    (hconj : ∀ (r : (CompletedChordAlgebra ℂ (Fin 2))ˣ) (hP : IsBraidingPair ℂ Φc r),
      r.val = exp (algebraMap ℚ ℂ 2⁻¹ • halfTurnLog) →
      (∀ n (x : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = x.1.val →
        L (n + 1) (i, x.2) = BraidRep.conjBy (E (n + 1))
          (SemidirectProduct.inl (pullU ℂ (BraidRep.addLast n) (L n x).left) *
            SemidirectProduct.inr (adjSwap (n + 1) i))) ∧
      ∀ m b, L (m + 2) (⟨m, by omega⟩, b) =
        BraidRep.conjBy (pullU ℂ (BraidRep.addLast (m + 1)) (E (m + 1)) * E (m + 2))
          (BraidRep.signedGen hP (n := m + 2) (⟨m, by omega⟩, b)))
    {m : ℤ} (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1)
    (hu1 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0))
    (hlimit : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
      ∃ (K : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (w' : List (Fin (n - 1) × Bool)),
        BraidGroup.mk n (FreeGroup.mk w') =
          BraidGroup.mk n (FreeGroup.mk w) * dualGarside n ^ ((n : ℤ) * -m) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (K ε)) ∧
        ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
          Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (K ε)))) (𝓝[>] (0 : ℝ))
            (𝓝 (ℓ (component _ d
              (braidClosure ℂ (toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                (chordImage ℂ (Fin n) (halfTurnWord n w') *
                  pull ℂ (fun _ => some 0) u)))))) :
    ∃ β : GradedCompletion (degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  refine exists_comparison_of_word_limit hright hleft component_one_halfTurnLog
    component_zero_halfTurnLog pull_swap_halfTurnLog ?_ ?_ ?_ ?_ ?_ hconj hu hu1 hlimit
  · exact fun i => by rw [hΦc]; exact delete_chordImage_associatorSeries i
  · rw [hΦc]; exact chordImage_associatorSeries_mul_permute.1
  · rw [hΦc]; exact chordImage_associatorSeries_mul_permute.2
  · rw [hΦc]; exact pentagon_chordImage_associatorSeries hpent
  · rw [hΦc]; exact hexagon_chordImage_associatorSeries hhex

end Jacobi

end
