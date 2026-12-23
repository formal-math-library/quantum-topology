/-
The Kontsevich integral of a tangle made of strings does not depend on two conventions of its
formula.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet
import Canon.Lemmas.Tangle.Morse

/-!
# Two conventions in the integral of a string link that do not matter

The coefficient of a chord diagram in the Kontsevich integral of a tangle made of strings is an
integral, over the decreasing sequences of regular levels, of a sum over the pairings. Two
conventions enter the formula without changing the integral.

* The sign of a point. At a regular level no point of the tangle is critical, so a sign function
  that is the opposite of `sign` at every non-critical point gives every chord the same product
  of the signs of its two points, hence the same coefficients.
* The order in which the two points of a chord are listed. If the larger point is listed first,
  the two feet of every chord exchange their names. This exchange is an isomorphism of chord
  diagrams, and the deframing is the value of the deframing operator on the class of the diagram,
  so the terms of the integral are the same.

## Main results

* `Kontsevich.stringLinkIntegral.measurableSet_levels`: the decreasing sequences of regular
  levels of a tangle form a measurable set.
* `Kontsevich.stringLinkIntegral.coefficient_eq_of_sign`: the coefficient for another sign.
* `Kontsevich.stringLinkIntegral.coefficient_flipFeet_eq_of_isChord_swap`: the coefficient for
  chords listed in the other order.
* `Kontsevich.stringLinkIntegral.deframed_flipFeet`: the deframing does not depend on the names
  of the two feet of a chord.
* `Kontsevich.stringLinkIntegral.finsum_coefficient_flipFeet_smul_deframed`: the term of the
  integral written with the feet of every chord exchanged.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi MeasureTheory Set

variable {m : ℕ}

/-! ### The regular levels -/

/-- The critical values of the height on the strands of a tangle form a closed set. -/
theorem isClosed_setOf_criticalValue (T : TangleB m 0) :
    IsClosed {t : ℝ | ∃ (i : Fin m), ∃ s ∈ Icc (0 : ℝ) 1,
      T.arcHeight i s = t ∧ deriv (T.arcHeight i) s = 0} := by
  have h : {t : ℝ | ∃ (i : Fin m), ∃ s ∈ Icc (0 : ℝ) 1,
        T.arcHeight i s = t ∧ deriv (T.arcHeight i) s = 0} =
      ⋃ i : Fin m, T.arcHeight i '' (Icc (0 : ℝ) 1 ∩ {s | deriv (T.arcHeight i) s = 0}) := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff]
    constructor
    · rintro ⟨i, s, hs, ht, hd⟩
      exact ⟨i, s, ⟨hs, hd⟩, ht⟩
    · rintro ⟨i, s, ⟨hs, hd⟩, ht⟩
      exact ⟨i, s, hs, ht, hd⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  refine IsCompact.image ?_ (T.contDiff_arcHeight i).continuous
  exact isCompact_Icc.inter_right
    (isClosed_eq ((T.contDiff_arcHeight i).continuous_deriv (by simp)) continuous_const)

/-- The regular levels of a tangle form an open set. -/
theorem isOpen_setOf_isRegularLevel (T : TangleB m 0) : IsOpen {t : ℝ | IsRegularLevel T t} := by
  have h : {t : ℝ | IsRegularLevel T t} = Ioo 0 T.height ∩
      {t : ℝ | ∃ (i : Fin m), ∃ s ∈ Icc (0 : ℝ) 1,
        T.arcHeight i s = t ∧ deriv (T.arcHeight i) s = 0}ᶜ := by
    ext t
    simp only [IsRegularLevel, mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_compl_iff, not_exists,
      not_and]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun i s hs ht => h.2.2 i s hs ht⟩,
      fun h => ⟨h.1.1, h.1.2, fun i s hs ht => h.2 i s hs ht⟩⟩
  rw [h]
  exact isOpen_Ioo.inter (isClosed_setOf_criticalValue T).isOpen_compl

/-- The decreasing sequences of regular levels of a tangle form a measurable set. -/
theorem measurableSet_levels (T : TangleB m 0) (d : ℕ) :
    MeasurableSet {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} := by
  have h : {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} =
      {τ | StrictAnti τ} ∩ ⋂ j, (fun τ : Fin d → ℝ => τ j) ⁻¹' {t | IsRegularLevel T t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (Invariance.measurableSet_strictAnti d).inter (MeasurableSet.iInter fun j =>
    measurable_pi_apply j (isOpen_setOf_isRegularLevel T).measurableSet)

/-! ### The sign of a point -/

/-- The coefficient of a chord diagram does not change when the sign of the points is replaced
by a function that takes the opposite value at every point of the strands that is not critical:
the chords of a regular level join non-critical points, and the two signs of a chord are
multiplied. -/
theorem coefficient_eq_of_sign (T : TangleB m 0) (d : ℕ) (W : Fin m → List (Fin d × Bool))
    (sgn : Fin m × ℝ → ℂ)
    (h : ∀ p : Fin m × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → deriv (T.arcHeight p.1) p.2 ≠ 0 →
      sgn p = -sign T p) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
        ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
            (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sgn (P j).1 * sgn (P j).2 * chordForm T (P j)) = coefficient T d W := by
  unfold coefficient
  congr 1
  refine setIntegral_congr_fun (measurableSet_levels T d) fun τ hτ => ?_
  refine finsum_mem_congr rfl fun P hP => Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨h1, h2, e1, e2, -⟩ := hP.1 j
  rw [h (P j).1 h1 ((hτ.2 j).2.2 _ _ h1 e1), h (P j).2 h2 ((hτ.2 j).2.2 _ _ h2 e2)]
  ring

/-! ### The order of the two points of a chord -/

/-- The family of words `W` with the names of the two feet of every chord exchanged. -/
def flipFeet {d : ℕ} (W : Fin m → List (Fin d × Bool)) : Fin m → List (Fin d × Bool) :=
  fun i => (W i).map fun f => (f.1, !f.2)

/-- Exchanging the names of the two feet of every chord twice gives the family of words back. -/
theorem flipFeet_flipFeet {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    flipFeet (flipFeet W) = W := by
  funext i
  simp [flipFeet, Function.comp_def]

/-- A foot lies on a strand of the exchanged family exactly when the other foot of its chord
lies on that strand of the family. -/
theorem mem_flipFeet_iff {d : ℕ} (W : Fin m → List (Fin d × Bool)) (i : Fin m)
    (f : Fin d × Bool) : f ∈ flipFeet W i ↔ (f.1, !f.2) ∈ W i := by
  unfold flipFeet
  rw [List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · intro hf
    exact ⟨_, hf, by simp⟩

/-- Exchanging the names of the two feet of every chord turns a list of the feet of a chord
diagram into such a list. -/
theorem IsFeetCode.flipFeet {d : ℕ} {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    IsFeetCode (flipFeet W) := by
  have hinj : Function.Injective fun f : Fin d × Bool => (f.1, !f.2) := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    simpa using h
  refine ⟨fun i => (hW.1 i).map hinj, fun i i' h => List.disjoint_map hinj (hW.2.1 i i' h),
    fun f => ?_⟩
  obtain ⟨i, hi⟩ := hW.2.2 (f.1, !f.2)
  exact ⟨i, (mem_flipFeet_iff W i f).mpr hi⟩

/-- The exchanged family lists every foot once exactly when the family does. -/
theorem isFeetCode_flipFeet_iff {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    IsFeetCode (flipFeet W) ↔ IsFeetCode W :=
  ⟨fun h => flipFeet_flipFeet W ▸ h.flipFeet, fun h => h.flipFeet⟩

/-- The class of a chord diagram on strands does not depend on the names of the two feet of its
chords. -/
theorem ofFeet_flipFeet {d : ℕ} (W : Fin m → List (Fin d × Bool)) :
    ofFeet (flipFeet W) = ofFeet W := by
  by_cases hW : IsFeetCode W
  · have hW' : IsFeetCode (flipFeet W) := hW.flipFeet
    unfold ofFeet
    rw [dif_pos hW, dif_pos hW']
    refine TangleSpace.of_iso ?_
    refine TangleDiagram.Iso.of_pair (κ := fun _ : Fin m => SiteKind.interval)
      (D := feetDiagram W hW) (E := feetDiagram _ hW')
      (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Bool.involutive_not.toPerm)
      (fun x => ?_) (fun s => ?_)
    · rcases x with ⟨v, _⟩ | ⟨j, b⟩
      · exact v.elim0
      · rfl
    · exact SiteKind.SameLegs.of_eq _ rfl
  · unfold ofFeet
    rw [dif_neg hW, dif_neg fun h => hW ((isFeetCode_flipFeet_iff W).mp h)]

/-- The deframing of a chord diagram on strands does not depend on the names of the two feet of
its chords: it is the value of the deframing operator on the class of the diagram. -/
theorem deframed_flipFeet {d : ℕ} {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    deframed (flipFeet W) = deframed W := by
  rw [← deframe_ofFeet hW, ← deframe_ofFeet hW.flipFeet, ofFeet_flipFeet]

/-- The form of a chord does not depend on the order of its two points. -/
theorem chordForm_swap (T : TangleB m 0) (q : (Fin m × ℝ) × (Fin m × ℝ)) :
    chordForm T q.swap = chordForm T q := by
  unfold chordForm
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub (slope T q.1), ← neg_sub (planar T q.1.1 q.1.2), neg_div_neg_eq]

/-- The feet of the pairing `P` with the two points of every chord exchanged are the feet of `P`
with the names of the two feet of every chord exchanged. -/
theorem isFeetOf_swap_iff {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ))
    (W : Fin m → List (Fin d × Bool)) :
    IsFeetOf (fun j => (P j).swap) W ↔ IsFeetOf P (flipFeet W) := by
  have hfoot : ∀ f : Fin d × Bool, foot (fun j => (P j).swap) f = foot P (f.1, !f.2) := by
    rintro ⟨j, b⟩
    cases b <;> rfl
  unfold IsFeetOf
  refine forall_congr' fun i => and_congr ?_ ?_
  · unfold flipFeet
    rw [List.pairwise_map]
    simp only [hfoot]
  · constructor
    · intro h f
      rw [mem_flipFeet_iff, h, hfoot]
      simp
    · intro h f
      have := h (f.1, !f.2)
      rw [mem_flipFeet_iff] at this
      simp only [Bool.not_not] at this
      rw [this, hfoot]

/-- The coefficient formula with the two points of every chord listed in the other order gives
the coefficient of the chord diagram with the names of the two feet of every chord
exchanged. -/
theorem coefficient_flipFeet_eq_of_isChord_swap (T : TangleB m 0) (d : ℕ)
    (W : Fin m → List (Fin d × Bool)) (C : ℝ → (Fin m × ℝ) × (Fin m × ℝ) → Prop)
    (hC : ∀ τ q, C τ q ↔ IsChord T τ q.swap) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)},
        ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
            (∀ j, C (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j)) =
      coefficient T d (flipFeet W) := by
  unfold coefficient
  congr 1
  refine congrArg _ (funext fun τ => ?_)
  refine finsum_mem_eq_of_bijOn (fun P j => (P j).swap) ⟨fun P hP => ?_, fun P _ Q _ h => ?_,
    fun Q hQ => ⟨fun j => (Q j).swap, ?_, ?_⟩⟩ fun P _ => Finset.prod_congr rfl fun j _ => ?_
  · exact ⟨fun j => (hC _ _).mp (hP.1 j), (isFeetOf_swap_iff _ _).mp (by simpa using hP.2)⟩
  · funext j
    simpa using congrArg Prod.swap (congrFun h j)
  · exact ⟨fun j => (hC _ _).mpr (by simpa using hQ.1 j), (isFeetOf_swap_iff Q W).mpr hQ.2⟩
  · funext j
    simp
  · rw [chordForm_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

/-- The term of the Kontsevich integral of a tangle without its framing, written with the names
of the two feet of every chord exchanged in the coefficients. -/
theorem finsum_coefficient_flipFeet_smul_deframed (T : TangleB m 0) (d : ℕ) :
    ∑ᶠ W : Fin m → List (Fin d × Bool), coefficient T d (flipFeet W) • deframed W =
      unframedTerm T d := by
  unfold unframedTerm
  have h : ∀ W : Fin m → List (Fin d × Bool),
      coefficient T d (flipFeet W) • deframed W =
        coefficient T d (flipFeet W) • deframed (flipFeet W) := by
    intro W
    by_cases hW : IsFeetCode W
    · rw [deframed_flipFeet hW]
    · rw [coefficient_eq_zero_of_not_isFeetCode T
        fun h => hW ((isFeetCode_flipFeet_iff W).mp h), zero_smul, zero_smul]
  rw [finsum_congr h]
  exact finsum_comp_equiv (Function.Involutive.toPerm flipFeet flipFeet_flipFeet)
    (f := fun W => coefficient T d W • deframed W)

end stringLinkIntegral

end Kontsevich
