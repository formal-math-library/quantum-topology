/-
The Kontsevich integral of descending strands in the plane `y = 0` as a sum of iterated integrals
of the forms of the chords, and its multiplicativity up to degree two when the box is cut into
its upper and its lower half.
-/
import Canon.Lemmas.Kontsevich.PlanarStrands
import Canon.Lemmas.Kontsevich.PlanarStrandsLevels
import Canon.Lemmas.Kontsevich.StringLinkTerms

/-!
# The Kontsevich integral of a product of descending strands

The strands of `TangleB.planarStrands` descend at constant speed in the plane `y = 0`.  At
decreasing levels their pairings are the sequences of chords between two strands, one chord at
each level, and the diagram of such a pairing lists the chords along the strands in the order of
their levels.  So the term of degree `d` of the Kontsevich integral is a finite sum over the
sequences of `d` chords, the coefficient of a sequence being the iterated integral of the forms
of its chords.

Cut at half height, the box of height `2 h` shows the strands as the product `A · B` of their
upper half and their lower half.  The iterated integrals of degree at most two split
accordingly, and the diagram of a chord above another is the product of the two chords for the
product of stacking.  This gives `Z(A · B) = Z(A) Z(B)` up to degree two, for the factors in
this order, and in particular for the three strands of `TangleB.shearStrands`, whose chords do
not commute.

## Main definitions

* `Kontsevich.stringLinkIntegral.chordsWord`: the family of words of the diagram of a sequence
  of chords between strands.

## Main results

* `Kontsevich.stringLinkIntegral.pairing_planarStrands_iff`: the pairings and their diagrams.
* `Kontsevich.stringLinkIntegral.coefficient_planarStrands_chordsWord`,
  `Kontsevich.stringLinkIntegral.coefficient_planarStrands_eq_zero`: the coefficients.
* `Kontsevich.stringLinkIntegral.unframedTerm_planarStrands_eq_sum`: the terms as finite sums.
* `Kontsevich.stringLinkIntegral.ofFeet_chordsWord_mul`: the product of two chords.
* `Kontsevich.stringLinkIntegral.coefficient_planarStrands_double_one`,
  `Kontsevich.stringLinkIntegral.coefficient_planarStrands_double_two`: the coefficients of
  degree one and two of the product of the two halves.
* `Kontsevich.stringLinkIntegral.term_planarStrands_double`,
  `Kontsevich.stringLinkIntegral.term_shearStrands_double`: the Kontsevich integral of the
  product is the product of the Kontsevich integrals, up to degree two.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open TangleB Jacobi

variable {n d : ℕ}

/-! ### The diagram of a sequence of chords -/

/-- The strand that carries a foot of the chords `c`: the chord `j` goes from the strand
`(c j).1` to the strand `(c j).2`. -/
def footStrand (c : Fin d → Fin n × Fin n) (f : Fin d × Bool) : Fin n :=
  bif f.2 then (c f.1).2 else (c f.1).1

/-- The feet of `d` chords, chord after chord, the first foot of each chord before the
second. -/
def feetList (d : ℕ) : List (Fin d × Bool) :=
  (List.finRange d).flatMap fun j => [(j, false), (j, true)]

/-- The family of words of the chord diagram of the chords `c` on `n` strands, the chord `j`
going from the strand `(c j).1` to the strand `(c j).2` and the chords following each other
along the strands in the order of their numbers. -/
def chordsWord (c : Fin d → Fin n × Fin n) : Fin n → List (Fin d × Bool) :=
  fun k => (feetList d).filter fun f => footStrand c f = k

/-- Every foot is listed. -/
theorem mem_feetList (f : Fin d × Bool) : f ∈ feetList d := by
  rcases f with ⟨j, b⟩
  unfold feetList
  rw [List.mem_flatMap]
  exact ⟨j, List.mem_finRange j, by cases b <;> simp⟩

/-- The word of a strand lists the feet that the strand carries. -/
theorem mem_chordsWord {c : Fin d → Fin n × Fin n} {k : Fin n} {f : Fin d × Bool} :
    f ∈ chordsWord c k ↔ footStrand c f = k := by
  unfold chordsWord
  rw [List.mem_filter]
  simp [mem_feetList]

/-- The feet are listed chord after chord, the first foot of a chord before the second. -/
theorem pairwise_feetList (d : ℕ) :
    (feetList d).Pairwise fun f g => f.1 < g.1 ∨ f.1 = g.1 ∧ f.2 = false ∧ g.2 = true := by
  unfold feetList
  rw [List.pairwise_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  refine (List.pairwise_lt_finRange d).imp fun {i j} hij f hf g hg => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> exact Or.inl hij

/-- The chords `c` are determined by the family of words of their diagram. -/
theorem chordsWord_injective : Function.Injective (chordsWord (n := n) (d := d)) := by
  intro c c' hcc'
  funext j
  have h1 : footStrand c' (j, false) = (c j).1 :=
    mem_chordsWord.1 (hcc' ▸ mem_chordsWord.2 (rfl : footStrand c (j, false) = (c j).1))
  have h2 : footStrand c' (j, true) = (c j).2 :=
    mem_chordsWord.1 (hcc' ▸ mem_chordsWord.2 (rfl : footStrand c (j, true) = (c j).2))
  exact Prod.ext h1.symm h2.symm

/-- A diagram of chords between distinct strands has no chord with both feet on one strand. -/
theorem selfChords_chordsWord {c : Fin d → Fin n × Fin n} (hc : ∀ j, (c j).1 ≠ (c j).2) :
    selfChords (chordsWord c) = ∅ := by
  unfold selfChords
  rw [Finset.filter_eq_empty_iff]
  rintro j - ⟨i, h1, h2⟩
  exact hc j ((mem_chordsWord.1 h1).trans (mem_chordsWord.1 h2).symm)

/-- **The diagram of chords at increasing times.**  Let the chord `j` of the pairing `P` join two
points of the parameter `s j` on two distinct strands, the parameters increasing with `j`.  Then
the diagram of `P` is the diagram of the chords in their order. -/
theorem isFeetOf_iff_eq_chordsWord {P : Fin d → (Fin n × ℝ) × (Fin n × ℝ)} {s : Fin d → ℝ}
    (hs : StrictMono s) (hP : ∀ j, (P j).1.2 = s j ∧ (P j).2.2 = s j)
    (hne : ∀ j, (P j).1.1 ≠ (P j).2.1) (W : Fin n → List (Fin d × Bool)) :
    IsFeetOf P W ↔ W = chordsWord fun j => ((P j).1.1, (P j).2.1) := by
  have hstrand : ∀ f : Fin d × Bool,
      footStrand (fun j => ((P j).1.1, (P j).2.1)) f = (foot P f).1 := by
    rintro ⟨j, b⟩
    cases b <;> rfl
  have htime : ∀ f : Fin d × Bool, (foot P f).2 = s f.1 := by
    rintro ⟨j, b⟩
    cases b
    · exact (hP j).1
    · exact (hP j).2
  have hpar : IsFeetOf P (chordsWord fun j => ((P j).1.1, (P j).2.1)) := by
    intro k
    refine ⟨?_, fun f => by rw [mem_chordsWord, hstrand]⟩
    refine ((pairwise_feetList d).filter _).imp_of_mem fun {f g} hf hg hfg => ?_
    rw [htime, htime]
    rcases hfg with hlt | ⟨he, hf2, hg2⟩
    · exact hs hlt
    · exfalso
      have h1 := mem_chordsWord.1 hf
      have h2 := mem_chordsWord.1 hg
      rcases f with ⟨j, b⟩
      rcases g with ⟨j', b'⟩
      simp only at he hf2 hg2
      subst he hf2 hg2
      exact hne j (h1.trans h2.symm)
  refine ⟨fun hW => ?_, fun hW => hW ▸ hpar⟩
  funext k
  have : Std.Antisymm fun f g : Fin d × Bool => (foot P f).2 < (foot P g).2 :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  have : Std.Irrefl fun f g : Fin d × Bool => (foot P f).2 < (foot P g).2 :=
    ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (hW k).1 (hpar k).1
    fun f => ((hW k).2 f).trans ((hpar k).2 f).symm

/-- The diagram of one chord between two distinct strands is `Kontsevich.chordWord`. -/
theorem chordsWord_one {a : Fin n × Fin n} (ha : a.1 ≠ a.2) :
    chordsWord ![a] = chordWord a.1 a.2 := by
  have h1 : feetList 1 = [(0, false), (0, true)] := by decide
  funext k
  unfold chordsWord chordWord
  rw [h1]
  by_cases e1 : a.1 = k
  · have e2 : a.2 ≠ k := fun e2 => ha (e1.trans e2.symm)
    simp [footStrand, e1, e2]
  · by_cases e2 : a.2 = k
    · simp [footStrand, e1, e2, Ne.symm e1]
    · simp [footStrand, e1, e2, Ne.symm e1, Ne.symm e2]

/-! ### The pairings and the coefficients -/

variable (h : ℝ) (hh : 0 < h) {x : Fin n → ℝ → ℝ} (hx : IsStrandPositions x)

/-- **The pairings of descending strands.**  At decreasing regular levels of
`TangleB.planarStrands`, the pairings with the diagram `W` are given by the sequences `c` of
chords between two strands whose diagram is `W`: the chord `j` joins the points of the strands
`(c j).1 < (c j).2` at the level `τ j`. -/
theorem pairing_planarStrands_iff {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (hreg : ∀ j, 0 < τ j ∧ τ j < h) (W : Fin n → List (Fin d × Bool))
    (P : Fin d → (Fin n × ℝ) × (Fin n × ℝ)) :
    ((∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P W) ↔
      ∃ c : Fin d → Fin n × Fin n, (∀ j, (c j).1 < (c j).2) ∧ W = chordsWord c ∧
        P = fun j => (((c j).1, 1 - τ j / h), ((c j).2, 1 - τ j / h)) := by
  have hs : StrictMono fun j => 1 - τ j / h := fun i j hij => by
    have := div_lt_div_of_pos_right (hτ hij) hh
    linarith
  constructor
  · rintro ⟨hc, hf⟩
    have hP : ∀ j, (P j).1.2 = 1 - τ j / h ∧ (P j).2.2 = 1 - τ j / h ∧ (P j).1.1 < (P j).2.1 :=
      fun j => ((isChord_planarStrands_iff h hh hx _ _).1 (hc j)).2
    refine ⟨fun j => ((P j).1.1, (P j).2.1), fun j => (hP j).2.2, ?_, ?_⟩
    · exact (isFeetOf_iff_eq_chordsWord hs (fun j => ⟨(hP j).1, (hP j).2.1⟩)
        (fun j => (hP j).2.2.ne) W).1 hf
    · funext j
      exact Prod.ext (Prod.ext rfl (hP j).1) (Prod.ext rfl (hP j).2.1)
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨fun j => (isChord_planarStrands_iff h hh hx _ _).2
      ⟨⟨(hreg j).1.le, (hreg j).2.le⟩, rfl, rfl, hc j⟩, ?_⟩
    exact (isFeetOf_iff_eq_chordsWord hs (fun j => ⟨rfl, rfl⟩) (fun j => (hc j).ne) _).2 rfl

/-- The sequences of decreasing regular levels of `TangleB.planarStrands` form a measurable
set. -/
theorem measurableSet_levels_planarStrands (d : ℕ) :
    MeasurableSet {τ : Fin d → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)} := by
  have hset : {τ : Fin d → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)} =
      (⋂ i, ⋂ j, {τ : Fin d → ℝ | i < j → τ j < τ i}) ∩
        ⋂ j, {τ : Fin d → ℝ | 0 < τ j ∧ τ j < h} := by
    ext τ
    simp only [Set.mem_ofPred_eq, isRegularLevel_planarStrands, mem_inter_iff, mem_iInter]
    exact ⟨fun hτ => ⟨fun i j hij => hτ.1 hij, hτ.2⟩, fun hτ => ⟨fun i j hij => hτ.1 i j hij, hτ.2⟩⟩
  rw [hset]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter
    (MeasurableSet.iInter fun j => ?_)
  · by_cases hij : i < j
    · simp only [hij, forall_true_left]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hij, false_imp_iff, Set.ofPred_true]
      exact MeasurableSet.univ
  · exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_lt (measurable_pi_apply j) measurable_const)

/-- **The coefficients of descending strands are iterated integrals.**  The diagram of the
chords `c`, the chord `j` going from the strand `(c j).1` to the strand `(c j).2 > (c j).1`, has
in the Kontsevich integral of `TangleB.planarStrands` the coefficient `(2πi)^(-d)` times the
integral over the decreasing sequences of levels of the product of the forms
`d log (x (c j).1 - x (c j).2)` at the level `τ j`. -/
theorem coefficient_planarStrands_chordsWord {c : Fin d → Fin n × Fin n}
    (hc : ∀ j, (c j).1 < (c j).2) :
    coefficient (planarStrands h hh x hx) d (chordsWord c) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
        ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧
            ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)},
          ∏ j, (levelForm h x (c j).1 (c j).2 (τ j) : ℂ) := by
  unfold coefficient
  congr 1
  refine setIntegral_congr_fun (measurableSet_levels_planarStrands h hh hx d) fun τ hτ => ?_
  have hreg : ∀ j, 0 < τ j ∧ τ j < h := fun j =>
    (isRegularLevel_planarStrands h hh hx _).1 (hτ.2 j)
  have hset : {P : Fin d → (Fin n × ℝ) × (Fin n × ℝ) |
      (∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P (chordsWord c)} =
      {fun j => (((c j).1, 1 - τ j / h), ((c j).2, 1 - τ j / h))} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      pairing_planarStrands_iff h hh hx hτ.1 hreg]
    constructor
    · rintro ⟨c', -, hcc', rfl⟩
      rw [chordsWord_injective hcc']
    · rintro rfl
      exact ⟨c, hc, rfl, rfl⟩
  rw [hset, finsum_mem_singleton]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [sign_planarStrands, sign_planarStrands, chordForm_planarStrands]
  simp only [neg_mul_neg, one_mul]

/-- A family of words that is not the diagram of a sequence of chords between two strands, each
from a strand to a strand with a larger number, has the coefficient zero in the Kontsevich
integral of `TangleB.planarStrands`. -/
theorem coefficient_planarStrands_eq_zero {W : Fin n → List (Fin d × Bool)}
    (hW : ∀ c : Fin d → Fin n × Fin n, (∀ j, (c j).1 < (c j).2) → W ≠ chordsWord c) :
    coefficient (planarStrands h hh x hx) d W = 0 := by
  unfold coefficient
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro τ hτ
  have hreg : ∀ j, 0 < τ j ∧ τ j < h := fun j =>
    (isRegularLevel_planarStrands h hh hx _).1 (hτ.2 j)
  have hset : {P : Fin d → (Fin n × ℝ) × (Fin n × ℝ) |
      (∀ j, IsChord (planarStrands h hh x hx) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      pairing_planarStrands_iff h hh hx hτ.1 hreg]
    rintro ⟨c, hc, hWc, -⟩
    exact hW c hc hWc
  rw [hset, finsum_mem_empty]

/-- **The Kontsevich integral of descending strands, before the normalisation, as a finite
sum.**  If the family `w` lists, once each, the sequences of `d` chords from a strand to a strand
with a larger number, then the term of degree `d` is the sum of their diagrams with their
coefficients. -/
theorem unframedTerm_planarStrands_eq_sum {ι : Type*} (s : Finset ι)
    (w : ι → Fin d → Fin n × Fin n) (hinj : Set.InjOn w s)
    (hw : ∀ i ∈ s, ∀ j, (w i j).1 < (w i j).2)
    (hsurj : ∀ c : Fin d → Fin n × Fin n, (∀ j, (c j).1 < (c j).2) → ∃ i ∈ s, w i = c) :
    unframedTerm (planarStrands h hh x hx) d =
      ∑ i ∈ s, coefficient (planarStrands h hh x hx) d (chordsWord (w i)) •
        ofFeet (chordsWord (w i)) := by
  unfold unframedTerm
  rw [finsum_eq_sum_of_support_subset (s := s.image fun i => chordsWord (w i)),
    Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [deframed_of_selfChords_eq_empty (selfChords_chordsWord fun j => (hw i hi j).ne)]
  · intro i hi i' hi' hii'
    exact hinj hi hi' (chordsWord_injective hii')
  · intro W hW
    rw [Function.mem_support] at hW
    by_contra hnot
    refine hW ?_
    rw [coefficient_planarStrands_eq_zero h hh hx fun c hc hWc => hnot ?_, zero_smul]
    obtain ⟨i, hi, rfl⟩ := hsurj c hc
    rw [hWc]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)

/-! ### The product of two chords -/

/-- The diagram of chords between distinct strands lists every foot once. -/
theorem isFeetCode_chordsWord {c : Fin d → Fin n × Fin n} (hc : ∀ j, (c j).1 ≠ (c j).2) :
    IsFeetCode (chordsWord c) :=
  isFeetCode_of_isFeetOf (P := fun j => (((c j).1, ((j : ℕ) : ℝ)), ((c j).2, ((j : ℕ) : ℝ))))
    ((isFeetOf_iff_eq_chordsWord (s := fun j => ((j : ℕ) : ℝ))
      (fun _ _ hij => Nat.cast_lt.2 hij) (fun _ => ⟨rfl, rfl⟩) hc _).2 rfl)

/-- **The product of two chords.**  For the product of stacking, the chord `a` times the chord
`b` is the diagram of the chord `a` above the chord `b`. -/
theorem ofFeet_chordsWord_mul {a b : Fin n × Fin n} (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) :
    ofFeet (chordsWord ![a]) * ofFeet (chordsWord ![b]) = ofFeet (chordsWord ![a, b]) := by
  have hA : IsFeetCode (chordsWord ![a]) := isFeetCode_chordsWord fun j => by
    fin_cases j
    exact ha
  have hB : IsFeetCode (chordsWord ![b]) := isFeetCode_chordsWord fun j => by
    fin_cases j
    exact hb
  have hAB : IsFeetCode (chordsWord ![a, b]) := isFeetCode_chordsWord fun j => by
    fin_cases j
    exacts [ha, hb]
  unfold ofFeet
  rw [dif_pos hA, dif_pos hB, dif_pos hAB]
  change TangleSpace.stack ℂ _ (fun _ => Or.inl rfl) (TangleSpace.of ℂ _ _)
    (TangleSpace.of ℂ _ _) = _
  rw [TangleSpace.stack_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.symm ?_)
  let g : (Fin 1 × Bool) ⊕ (Fin 1 × Bool) ≃ Fin 2 × Bool :=
    { toFun := Sum.elim (fun p => (0, p.2)) (fun p => (1, p.2))
      invFun := fun q => if q.1 = 0 then Sum.inl (0, q.2) else Sum.inr (0, q.2)
      left_inv := by
        rintro (⟨j, b⟩ | ⟨j, b⟩) <;> fin_cases j <;> simp
      right_inv := by
        rintro ⟨j, b⟩
        fin_cases j <;> simp }
  have f : Fin 0 ⊕ Fin 0 ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine TangleDiagram.Iso.of_pair (κ := fun _ : Fin n => SiteKind.interval)
    (D := (feetDiagram _ hA).stack (feetDiagram _ hB)) (E := feetDiagram _ hAB) f g
    (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · rcases v with v | v <;> exact v.elim0
    · rcases l with ⟨j, b⟩ | ⟨j, b⟩ <;> fin_cases j <;> cases b <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    have h1 : feetList 1 = [(0, false), (0, true)] := by decide
    have h2 : feetList 2 = [(0, false), (0, true), (1, false), (1, true)] := by decide
    change chordsWord ![a, b] s =
      ((chordsWord ![a] s).map Sum.inl ++ (chordsWord ![b] s).map Sum.inr).map g
    unfold chordsWord
    rw [h1, h2]
    by_cases e1 : a.1 = s <;> by_cases e2 : a.2 = s <;> by_cases e3 : b.1 = s <;>
      by_cases e4 : b.2 = s <;>
      simp [footStrand, e1, e2, e3, e4, g]

/-! ### Degrees one and two -/

/-- The term of degree one of the Kontsevich integral of `TangleB.planarStrands`, before the
normalisation: the sum, over the pairs of strands, of the chord between them with its
coefficient. -/
theorem unframedTerm_planarStrands_one :
    unframedTerm (planarStrands h hh x hx) 1 =
      ∑ a ∈ Finset.univ.filter fun a : Fin n × Fin n => a.1 < a.2,
        coefficient (planarStrands h hh x hx) 1 (chordsWord ![a]) • ofFeet (chordsWord ![a]) := by
  refine unframedTerm_planarStrands_eq_sum h hh hx _ (fun a => ![a])
    (fun a _ a' _ haa' => congrFun haa' 0) (fun a ha j => ?_) fun c hc =>
      ⟨c 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc 0⟩, ?_⟩
  · fin_cases j
    exact (Finset.mem_filter.1 ha).2
  · funext j
    fin_cases j
    rfl

/-- The term of degree two of the Kontsevich integral of `TangleB.planarStrands`, before the
normalisation: the sum, over the pairs of chords between two strands, of the diagram of the
first chord above the second with its coefficient. -/
theorem unframedTerm_planarStrands_two :
    unframedTerm (planarStrands h hh x hx) 2 =
      ∑ a ∈ Finset.univ.filter fun a : Fin n × Fin n => a.1 < a.2,
        ∑ b ∈ Finset.univ.filter fun b : Fin n × Fin n => b.1 < b.2,
          coefficient (planarStrands h hh x hx) 2 (chordsWord ![a, b]) •
            ofFeet (chordsWord ![a, b]) := by
  refine (unframedTerm_planarStrands_eq_sum (d := 2) h hh hx
    ((Finset.univ.filter fun a : Fin n × Fin n => a.1 < a.2) ×ˢ
      (Finset.univ.filter fun b : Fin n × Fin n => b.1 < b.2)) (fun p => ![p.1, p.2])
    (fun p _ p' _ hpp' => Prod.ext (congrFun hpp' 0) (congrFun hpp' 1)) (fun p hp j => ?_)
    fun c hc => ⟨(c 0, c 1), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc 0⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hc 1⟩⟩, ?_⟩).trans
    (Finset.sum_product' _ _ fun a b : Fin n × Fin n =>
      coefficient (planarStrands h hh x hx) 2 (chordsWord ![a, b]) • ofFeet (chordsWord ![a, b]))
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    fin_cases j
    · exact (Finset.mem_filter.1 h1).2
    · exact (Finset.mem_filter.1 h2).2
  · funext j
    fin_cases j <;> rfl

/-- The coefficient of one chord between two descending strands, as an integral over the
levels. -/
theorem coefficient_planarStrands_chordsWord_one {a : Fin n × Fin n} (ha : a.1 < a.2) :
    coefficient (planarStrands h hh x hx) 1 (chordsWord ![a]) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ τ in Ioo (0 : ℝ) h, (levelForm h x a.1 a.2 τ : ℂ) := by
  rw [chordsWord_one ha.ne, coefficient_planarStrands_one_eq_integral h hh hx ha]

/-- The coefficient of one chord above another between descending strands, as an integral over
the pairs of decreasing levels. -/
theorem coefficient_planarStrands_chordsWord_two {a b : Fin n × Fin n} (ha : a.1 < a.2)
    (hb : b.1 < b.2) :
    coefficient (planarStrands h hh x hx) 2 (chordsWord ![a, b]) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 2 *
        ∫ τ in {τ : Fin 2 → ℝ | StrictAnti τ ∧
            ∀ j, IsRegularLevel (planarStrands h hh x hx) (τ j)},
          (levelForm h x a.1 a.2 (τ 0) : ℂ) * (levelForm h x b.1 b.2 (τ 1) : ℂ) := by
  rw [coefficient_planarStrands_chordsWord h hh hx (c := ![a, b]) fun j => by
    fin_cases j
    exacts [ha, hb]]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### The product of the upper half and the lower half -/

/-- **Degree one of a product.**  A chord between two descending strands has in the box of
height `2 h` the sum of its coefficients in the upper half and in the lower half. -/
theorem coefficient_planarStrands_double_one (h2 : 0 < 2 * h) {a : Fin n × Fin n}
    (ha : a.1 < a.2) :
    coefficient (planarStrands (2 * h) h2 x hx) 1 (chordsWord ![a]) =
      coefficient (planarStrands h hh (fun i t => x i (t / 2)) hx.upper) 1 (chordsWord ![a]) +
        coefficient (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower) 1
          (chordsWord ![a]) := by
  rw [coefficient_planarStrands_chordsWord_one _ _ _ ha,
    coefficient_planarStrands_chordsWord_one _ _ _ ha,
    coefficient_planarStrands_chordsWord_one _ _ _ ha, integral_levelForm_double h hh hx ha,
    mul_add]

/-- **Degree two of a product.**  The diagram of a chord `a` above a chord `b` between
descending strands has in the box of height `2 h` the coefficient

`c₂(A; a, b) + c₁(A; a) c₁(B; b) + c₂(B; a, b)`,

where `A` is the upper half, `B` the lower half, and `c₁`, `c₂` are the coefficients of degree
one and two: the coefficient of the diagram in `Z(A) Z(B)`. -/
theorem coefficient_planarStrands_double_two (h2 : 0 < 2 * h) {a b : Fin n × Fin n}
    (ha : a.1 < a.2) (hb : b.1 < b.2) :
    coefficient (planarStrands (2 * h) h2 x hx) 2 (chordsWord ![a, b]) =
      coefficient (planarStrands h hh (fun i t => x i (t / 2)) hx.upper) 2
          (chordsWord ![a, b]) +
        coefficient (planarStrands h hh (fun i t => x i (t / 2)) hx.upper) 1 (chordsWord ![a]) *
          coefficient (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower) 1
            (chordsWord ![b]) +
        coefficient (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower) 2
          (chordsWord ![a, b]) := by
  have hset : {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel
        (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower) (τ j)} =
      {τ : Fin 2 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel
        (planarStrands h hh (fun i t => x i (t / 2)) hx.upper) (τ j)} :=
    Set.ext fun τ => (mem_setOf_strictAnti_isRegularLevel_two h hh hx.lower τ).trans
      (mem_setOf_strictAnti_isRegularLevel_two h hh hx.upper τ).symm
  rw [coefficient_planarStrands_chordsWord_two _ _ _ ha hb,
    coefficient_planarStrands_chordsWord_two _ _ _ ha hb,
    coefficient_planarStrands_chordsWord_two _ _ _ ha hb,
    coefficient_planarStrands_chordsWord_one _ _ _ ha,
    coefficient_planarStrands_chordsWord_one _ _ _ hb, hset,
    integral_levelForm_two_levels_double h hh hx ha hb
      (mem_setOf_strictAnti_isRegularLevel_two (2 * h) h2 hx)
      (mem_setOf_strictAnti_isRegularLevel_two h hh hx.upper)]
  ring

/-- The normalisation does nothing to `TangleB.planarStrands`: its strands have no maxima. -/
theorem term_planarStrands :
    term (planarStrands h hh x hx) 0 = unframedTerm (planarStrands h hh x hx) :=
  term_eq_unframedTerm fun i => numMaxima_eq_zero_of_deriv_ne_zero fun s => by
    rw [deriv_arcHeight_planarStrands]
    exact neg_ne_zero.2 hh.ne'

/-- **The Kontsevich integral of a product of descending strands, up to degree two.**  The
strands of `TangleB.planarStrands` in the box of height `2 h` are the product `A · B` of their
upper half `A` and their lower half `B`, and up to degree two the Kontsevich integral of the
product is the product of the Kontsevich integrals, for the product of stacking of the diagrams
on the strands: `Z(A · B) = Z(A) Z(B)`, in this order. -/
theorem term_planarStrands_double (h2 : 0 < 2 * h) :
    ∀ d ≤ 2, term (planarStrands (2 * h) h2 x hx) 0 d =
      ∑ p ∈ Finset.antidiagonal d,
        term (planarStrands h hh (fun i t => x i (t / 2)) hx.upper) 0 p.1 *
          term (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower) 0 p.2 := by
  have a1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have a2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [term_planarStrands, term_planarStrands, term_planarStrands]
  intro d hd
  interval_cases d
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, unframedTerm_zero, unframedTerm_zero,
      unframedTerm_zero, one_mul]
  · rw [a1, Finset.sum_insert (by decide), Finset.sum_singleton, unframedTerm_zero,
      unframedTerm_zero, one_mul, mul_one, unframedTerm_planarStrands_one,
      unframedTerm_planarStrands_one, unframedTerm_planarStrands_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coefficient_planarStrands_double_one h hh hx h2 (Finset.mem_filter.1 ha).2, add_smul,
      add_comm]
  · rw [a2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      unframedTerm_zero, unframedTerm_zero, one_mul, mul_one, unframedTerm_planarStrands_two,
      unframedTerm_planarStrands_two, unframedTerm_planarStrands_two,
      unframedTerm_planarStrands_one, unframedTerm_planarStrands_one, Finset.sum_mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    rw [coefficient_planarStrands_double_two h hh hx h2 ha' hb', smul_mul_smul_comm,
      ofFeet_chordsWord_mul ha'.ne hb'.ne, add_smul, add_smul]
    abel

/-- **The Kontsevich integral of a product with chords that do not commute, up to degree two.**
`TangleB.shearStrands` is the product of its upper half, in which only the strand `0` moves,
and its lower half, in which only the strand `2` moves, and up to degree two its Kontsevich
integral is the product of the Kontsevich integrals of the two halves, in this order, for the
product of stacking of the diagrams on three strands. -/
theorem term_shearStrands_double :
    ∀ d ≤ 2, term (shearStrands h hh) 0 d =
      ∑ p ∈ Finset.antidiagonal d, term (shearUpper h hh) 0 p.1 * term (shearLower h hh) 0 p.2 :=
  term_planarStrands_double h hh isStrandPositions_shearPosition (mul_pos two_pos hh)

end stringLinkIntegral

end Kontsevich

end
