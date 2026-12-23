import Canon.KZ.Holonomy
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Lemmas.Kontsevich.Closing.InsertSlab

/-!
# The holonomy of the strands of plat data

`Kontsevich.Closing.dataHol` is the series of the iterated integrals of the
Knizhnik–Zamolodchikov form along the strands of plat data, between two heights, with values in
the completed chord diagrams and the latest height on the left.  `KZ.holonomySeries` is the series
of a path on `[0, 1]` with values in the completed enveloping algebra of the Drinfeld–Kohno Lie
algebra and the earliest time on the left.  The map that sends a generator `t_ij` to the chord
between the strands `i` and `j` and reverses products takes the second to the first, the heights
being run through with constant speed.

## Main results

* `iterInt_ofFn`: the two iterated integrals agree.
* `dataHol_eq_completedReverse`: the two holonomies agree.
-/

noncomputable section

open ChordDiagram Kontsevich Kontsevich.Closing Kontsevich.Invariance StrandChord

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.Links.DataHolonomy

section IteratedIntegrals

/-- The iterated integral of a word whose first letter is at the latest time is the iterated
integral of the reversed word, whose last letter is at the latest time. -/
theorem iterInt_ofFn {Q : Type*} (g : Q → ℝ → ℂ) {k : ℕ} (w : Fin k → Q) (t b : ℝ) :
    iterInt g (List.ofFn w) t b = KZ.iteratedIntegral k (fun i => g (w i.rev)) b t := by
  induction k generalizing t with
  | zero => rw [List.ofFn_zero]; rfl
  | succ k ih =>
    have h : (Fin.init fun i : Fin (k + 1) => g (w i.rev)) = fun i => g (w i.rev.succ) :=
      funext fun i => congrArg (g ∘ w) (Fin.rev_castSucc i)
    rw [List.ofFn_succ, iterInt_cons, KZ.iteratedIntegral, h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ih, Fin.rev_last, mul_comm]

/-- The iterated integral does not change when the interval is run through with another constant
speed. -/
theorem iteratedIntegral_comp (k : ℕ) (f : Fin k → ℝ → ℂ) (b c t : ℝ) :
    KZ.iteratedIntegral k (fun i s => c * f i (b + c * s)) 0 t =
      KZ.iteratedIntegral k f b (b + c * t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := t)
      (fun s => KZ.iteratedIntegral k (Fin.init f) b s * f (Fin.last k) s) c b
    rw [mul_zero, add_zero, ← intervalIntegral.integral_smul] at h
    rw [KZ.iteratedIntegral, KZ.iteratedIntegral, ← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine (congrArg (· * _) (ih (Fin.init f) s)).trans ?_
    simp only [Complex.real_smul]
    ring

/-- A common factor of the functions comes out of the iterated integral. -/
theorem iteratedIntegral_const_mul (k : ℕ) (f : Fin k → ℝ → ℂ) (z : ℂ) (b t : ℝ) :
    KZ.iteratedIntegral k (fun i s => z * f i s) b t = z ^ k * KZ.iteratedIntegral k f b t := by
  induction k generalizing t with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ k ih =>
    rw [KZ.iteratedIntegral, KZ.iteratedIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    refine (congrArg (· * _) (ih (Fin.init f) s)).trans ?_
    ring

end IteratedIntegrals

section Reversal

variable (n : ℕ)

/-- The chords between strands satisfy the relations of the Drinfeld–Kohno Lie algebra also for
the reversed product. -/
theorem exists_lieHom_op :
    ∃ φ : DrinfeldKohnoLieAlgebra ℂ n →ₗ⁅ℂ⁆ (StrandChord.ChordAlgebra ℂ (Fin n))ᵐᵒᵖ,
      ∀ (i j : Fin n) (h : i ≠ j), φ (DrinfeldKohnoLieAlgebra.gen ℂ i j h) =
        MulOpposite.op (StrandChord.ChordAlgebra.of ℂ (Fin n) (StrandChord.Diagram.chord i j)) :=
  DrinfeldKohnoLieAlgebra.exists_lieHom ℂ _
    (fun i j h => by rw [StrandChord.Diagram.chord_comm h])
    (fun i j l m hij hlm hil him hjl hjm => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_zero, ← MulOpposite.op_mul,
        ← MulOpposite.op_mul, StrandChord.ChordAlgebra.of_chord_mul_comm hij hlm hil him hjl hjm])
    (fun i j l hij hil hjl => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_zero, ← MulOpposite.op_add,
        ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        StrandChord.ChordAlgebra.of_chord_mul_add hij hil hjl])

/-- The map of the enveloping algebra of the Drinfeld–Kohno Lie algebra to the chord diagrams that
sends `t_ij` to the chord between the strands `i` and `j` and reverses products. -/
def reverseChords : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) →ₐ[ℂ]
    (StrandChord.ChordAlgebra ℂ (Fin n))ᵐᵒᵖ :=
  UniversalEnvelopingAlgebra.lift ℂ (exists_lieHom_op n).choose

variable {n}

/-- The value at a generator. -/
theorem reverseChords_gen (i j : Fin n) (h : i ≠ j) :
    reverseChords n (UniversalEnvelopingAlgebra.ι ℂ (DrinfeldKohnoLieAlgebra.gen ℂ i j h)) =
      MulOpposite.op (StrandChord.ChordAlgebra.of ℂ (Fin n) (StrandChord.Diagram.chord i j)) := by
  rw [reverseChords, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact (exists_lieHom_op n).choose_spec i j h

/-- The linear map behind `reverseChords`. -/
def reverseL (n : ℕ) : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) →ₗ[ℂ]
    StrandChord.ChordAlgebra ℂ (Fin n) :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ (reverseChords n).toLinearMap

/-- The map reverses products. -/
theorem reverseL_mul (x y : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n)) :
    reverseL n (x * y) = reverseL n y * reverseL n x :=
  congrArg MulOpposite.unop (map_mul (reverseChords n) x y)

/-- The value at a generator. -/
theorem reverseL_gen (i j : Fin n) (h : i ≠ j) :
    reverseL n (UniversalEnvelopingAlgebra.ι ℂ (DrinfeldKohnoLieAlgebra.gen ℂ i j h)) =
      StrandChord.ChordAlgebra.of ℂ (Fin n) (StrandChord.Diagram.chord i j) :=
  congrArg MulOpposite.unop (reverseChords_gen i j h)

/-- The map respects the degrees. -/
theorem reverseL_mem (d : ℕ) : ∀ x ∈ DrinfeldKohnoLieAlgebra.envelopingPart ℂ n d,
    reverseL n x ∈ StrandChord.ChordAlgebra.degreePart ℂ (Fin n) d := by
  have h1 : DrinfeldKohnoLieAlgebra.envelopingGens ℂ n ≤
      (StrandChord.ChordAlgebra.degreePart ℂ (Fin n) 1).comap (reverseL n) := by
    rw [DrinfeldKohnoLieAlgebra.envelopingGens, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    exact Submodule.mem_comap.2 (reverseL_gen i j h ▸
      StrandChord.ChordAlgebra.of_chord_mem_degreePart ℂ i j)
  suffices h : DrinfeldKohnoLieAlgebra.envelopingPart ℂ n d ≤
      (StrandChord.ChordAlgebra.degreePart ℂ (Fin n) d).comap (reverseL n) from fun x hx => h hx
  rw [DrinfeldKohnoLieAlgebra.envelopingPart]
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h : reverseL n 1 = 1 := congrArg MulOpposite.unop (map_one (reverseChords n))
    exact Submodule.mem_comap.2 (h ▸ SetLike.GradedOne.one_mem)
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, reverseL_mul, add_comm]
    exact SetLike.mul_mem_graded (h1 hy) (ih hx)

variable (n) in
/-- The map on the completions: in each degree it sends `t_ij` to the chord between the strands
`i` and `j` and reverses products. -/
def completedReverse : GradedCompletion (DrinfeldKohnoLieAlgebra.envelopingPart ℂ n) →ₗ[ℂ]
    GradedCompletion (StrandChord.ChordAlgebra.degreePart ℂ (Fin n)) :=
  GradedCompletion.mapL (reverseL n) reverseL_mem

end Reversal

/-- The product of a word of chords is the image of the product of the generators in the reverse
order. -/
theorem wordProd_ofFn {n k : ℕ} (z : ℂ) (w : Fin k → {p : Fin n × Fin n // p.1 < p.2}) :
    wordProd (fun q => z • chordLetter n q) (List.ofFn fun i => (w i.rev).1) =
      z ^ k • reverseL n (List.ofFn fun i => KZ.pairGen n (w i)).prod := by
  induction k with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero, List.prod_nil, pow_zero, one_smul]
    exact (congrArg MulOpposite.unop (map_one (reverseChords n))).symm
  | succ k ih =>
    have hl : (List.ofFn fun i : Fin (k + 1) => (w i.rev).1) =
        (List.ofFn fun i : Fin k => (w i.rev.succ).1) ++ [(w 0).1] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.rev_castSucc, Fin.rev_last]
    have h0 : wordProd (fun q => z • chordLetter n q) [(w 0).1] =
        z • reverseL n (KZ.pairGen n (w 0)) := by
      rw [KZ.pairGen, reverseL_gen, wordProd, List.map_singleton, List.prod_singleton,
        Submodule.coe_smul, chordLetter, if_pos (w 0).2, StrandChord.ChordAlgebra.coe_chordPart,
        one_smul]
    rw [hl, wordProd_append, ih fun i => w i.succ, h0, List.ofFn_succ, List.prod_cons,
      reverseL_mul, smul_mul_smul_comm, pow_succ]

/-- **The two holonomies agree**: between the heights `b` and `a` the holonomy of smooth strands
of plat data is the image of the holonomy of the path that runs through these heights. -/
theorem dataHol_eq_completedReverse {m : ℕ} (F : Plat.DatumFamily m) (u a b : ℝ)
    (hZ : ∀ j, Differentiable ℝ (F.Z j u)) :
    dataHol F u a b = completedReverse (2 * m)
      (KZ.holonomySeries (2 * m) fun s j => F.Z j u (b + (a - b) * s)) := by
  let g : Fin (2 * m) × Fin (2 * m) → ℝ → ℂ := fun q t =>
    (deriv (F.Z q.1 u) t - deriv (F.Z q.2 u) t) / (F.Z q.1 u t - F.Z q.2 u t)
  let c : ℝ → Fin (2 * m) → ℂ := fun s j => F.Z j u (b + (a - b) * s)
  refine GradedCompletion.ext fun d => ?_
  have h1 : GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin (2 * m))) d
      (dataHol F u a b) = ∑ w : Fin d → Fin (2 * m) × Fin (2 * m), iterInt g (List.ofFn w) a b •
        wordProd (fun q => Plat.kzScalar • chordLetter (2 * m) q) (List.ofFn w) :=
    component_wordSeries _ _ d
  have h2 : GradedCompletion.component (DrinfeldKohnoLieAlgebra.envelopingPart ℂ (2 * m)) d
      (KZ.holonomySeries (2 * m) c) =
      KZ.seriesTerm (KZ.pullbackCoeff (2 * m) c) (KZ.pairGen (2 * m)) 0 1 d :=
    PowerSeries.coeff_mk d (KZ.seriesTerm _ (KZ.pairGen (2 * m)) 0 1)
  rw [h1, completedReverse, GradedCompletion.component_mapL, h2, KZ.seriesTerm, map_sum]
  symm
  refine Fintype.sum_of_injective (fun w i => (w i.rev).1) (fun w w' h => ?_) _ _ (fun w hw => ?_)
    fun w => ?_
  · funext i
    have := congrFun h i.rev
    simp only [Fin.rev_rev] at this
    exact Subtype.ext this
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (w i).1 < (w i).2 := by
      by_contra! h
      exact hw ⟨fun i => ⟨w i.rev, h _⟩, funext fun i => by simp only [Fin.rev_rev]⟩
    rw [wordProd, List.prod_eq_zero, smul_zero]
    rw [List.mem_map]
    refine ⟨w i, List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
    rw [chordLetter, if_neg hi, smul_zero, Submodule.coe_zero]
  · have hf : (fun i => KZ.pullbackCoeff (2 * m) c (w i)) = fun i s =>
        Plat.kzScalar * ((a - b : ℝ) * g (w i).1 (b + (a - b) * s)) := by
      funext i s
      have hd : ∀ j, HasDerivAt (fun s => c s j) ((a - b) • deriv (F.Z j u) (b + (a - b) * s)) s :=
        fun j => (hZ j _).hasDerivAt.scomp s
          (((hasDerivAt_id s).const_mul (a - b)).const_add b |>.congr_deriv (mul_one _))
      rw [KZ.pullbackCoeff, (hasDerivAt_pi.2 hd).deriv, ← smul_sub, Complex.real_smul,
        mul_div_assoc]
      rfl
    rw [wordProd_ofFn, iterInt_ofFn, map_smul, hf, iteratedIntegral_const_mul,
      iteratedIntegral_comp d (fun i => g (w i).1), smul_smul, mul_comm (Plat.kzScalar ^ d)]
    simp only [Fin.rev_rev, mul_one, add_sub_cancel]

end Published3.Links.DataHolonomy
