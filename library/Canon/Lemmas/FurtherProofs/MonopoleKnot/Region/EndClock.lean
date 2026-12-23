/-
A clock far out on an end of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndConditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularClock

/-!
# A clock at an end

A clock of trajectories may be read far out on the first end of a cobordism.  The monopoles on the
cobordism for which it shows zero are then pairs of a trajectory with this clock and a monopole
without a condition.  So their numbers are those of the composite of two maps.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_eventually_clockEntries_eq`
-/

open scoped Manifold ContDiff
open Set Filter Manifold Module
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A common factor of two matrices. -/
private theorem mapOfMatrix_eq_smul_comp {α β γ : Type*} [Finite β] [Finite γ] {f : α → β → ℤ}
    {g : β → γ → ℤ} {m : α → γ → ℤ} {e χ : ℤ} (he : e ≠ 0) (h : ∀ a c, e * m a c =
      χ * (mapOfMatrix g ∘ₗ mapOfMatrix fun a b => e * f a b) (.single a 1) c) :
    mapOfMatrix m = χ • mapOfMatrix g ∘ₗ mapOfMatrix f := by
  have := Fintype.ofFinite β
  refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun c => mul_left_cancel₀ he ?_)
  have h1 := h a c
  simp only [mapOfMatrix_comp, mapOfMatrix_single_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Finsupp.smul_apply, Finsupp.lsingle_apply, one_mul, smul_eq_mul] at h1 ⊢
  rw [h1, mul_left_comm e]
  simp only [mul_assoc, Finset.mul_sum]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N N' : CountedDatum} {V : S.Continuation N N'}

namespace SpincBundle.Continuation

/-- **A clock at an end.**  Far out on the first end a clock shows zero on pairs of a trajectory and
a monopole. -/
theorem exists_eventually_clockEntries_eq (hE : finrank ℝ E = 4) {P : S.Family Unit}
    (hP : P.IsRegularOver V (fun _ _ => ()) univ 0) : ∃ χ : ℤˣ,
    ∀ {h b : (ℝ × N.Slice → PairSpace) → ℝ}, N.IsClock h b →
      ∀ {h' b' : ℝ → (M → PairSpace) → ℝ}, (∀ R > 0, S.theory.IsCondition fun _ : Unit => h' R) →
      (∀ R > 0, S.theory.IsCondition fun _ : Unit => b' R) →
      (∀ R > 0, ∀ v u, (∀ p : ℝ × N.Slice, p.1 ≤ 0 →
        v ((Ends.toEnd V (.inl ())).map (p.1 - R, p.2)) = u p) → h' R v = h u ∧ b' R v = b u) →
      ∀ᶠ R in atTop,
        mapOfMatrix (V.clockEntries hP.hasRegularEnds.toIsCylindrical (h' R) (b' R)) = (χ : ℤ) •
          V.map hP.hasRegularEnds.toIsCylindrical ∘ₗ mapOfMatrix (N.clockEntries h b) := by
  have hP0 := hP.hasRegularEnds.toIsCylindrical
  have hQ : (P.constant (Unit × ℝ)).IsCylindrical V :=
    (hP.hasRegularEnds.comp (C := fun _ _ => ()) contDiff_const
      (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)).toIsCylindrical
  obtain ⟨χ, hχ⟩ := V.signs.exists_eventually_isRegularOver (Φ := ℝ × ℝ) hE
    (Sum.rec (fun _ => N.isCoherent_normalSigns.isInvariant)
      fun _ => N'.isCoherent_normalSigns.isInvariant) hP0 hQ hP
  refine ⟨χ, fun {h b} hN {h' b'} hh' hb' h1 => ?_⟩
  obtain ⟨r, hr⟩ := hN.exists_lt
  obtain ⟨φ, hφ, hφc, hφr⟩ := exists_border r
  have h3 := hN.isRegularOver hφ.continuous hφc fun v => (hφr _ (hr v)).2
  have hu {R} (hR : 0 < R) (v : M → PairSpace) : ∃ u, h' R v = h u ∧ b' R v = b u :=
    ⟨_, h1 R hR v (fun p => if p.1 ≤ 0 then v ((Ends.toEnd V (.inl ())).map (p.1 - R, p.2)) else 0)
      fun p hp => (if_pos hp).symm⟩
  have h2 := hχ (.inl ()) (h3.of_withLimits zero_le_one h3.hasRegularEnds fun x => ⟨x, rfl⟩)
    (hN.number_eq fun v => (hφr _ (hr v)).1) (C := fun R l v => (h' R v, b' R v - l.2))
    (fun R hR => isCondition_withValue (hh' R hR) (hb' R hR)) fun R hR l v u hu => ?_
  · have := N.isRegular.finite_criticalClass
    have := N'.isRegular.finite_criticalClass
    filter_upwards [h2, eventually_gt_atTop 0] with R h2 hR
    refine mapOfMatrix_eq_smul_comp (e := -(lastSign Unit * lastSign ℝ)) ?_ fun a c => ?_
    · exact neg_ne_zero.2 (mul_ne_zero (Int.isUnit_iff.2 (lastSign_eq Unit)).ne_zero
        (Int.isUnit_iff.2 (lastSign_eq ℝ)).ne_zero)
    · refine (Family.number_withValue (U := {l | φ l < 0}) (o := V.signs.signs hP0 (limits a c))
        (o' := V.signs.signs hQ (limits a c))
        (fun l v hv hv' p q A => V.signs.sign_eq hQ hP0 ⟨rfl, rfl⟩ _ hv hv' A)
          ((V.signs.isCoherent hP0).isInvariant _) (hh' R hR) (hb' R hR) fun v => ?_).symm.trans ?_
      · obtain ⟨u, -, h3⟩ := hu hR v
        rw [h3]
        exact (hφr _ (hr u)).1
      refine (h2.2 (limits a c)).trans (congrArg (_ * ·) ?_)
      exact lossNumber_inl (W := V) (Sum.rec (fun _ (s t : N.CriticalClass) =>
        -(lastSign Unit * lastSign ℝ) * N.clockEntries h b s t) fun _ _ _ => 0)
          (V.signs.number hP0 univ) a c
  · obtain ⟨h3, h4⟩ := h1 R hR v u fun p hp => Eq.trans (congrArg (fun t => v ((Ends.toEnd V
      (.inl ())).map (t, p.2))) (show p.1 - R = p.1 + -1 * R by ring))
        (hu p (show (0 : ℝ) ≤ -1 * p.1 by linarith))
    rw [h3, h4]

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
