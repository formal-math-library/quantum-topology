/-
Values of a Drinfeld associator and exponentials of chords in the completed algebra of horizontal
chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.OfSingularBraid
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Published2.StrandBlocks

/-!
# Values of a Drinfeld associator at combinations of chords

Let `Φ(A, B)` be a Drinfeld associator over a commutative `ℚ`-algebra `k`.  For two combinations
`a`, `b` of chords on `n` strands the series `Φ(a, b)` and `exp(a / 2)` are invertible elements of
the completed algebra of horizontal chord diagrams.

* `Published2.AssociatorBraid.value hΦ a b`: the series `Φ(a, b)`, with inverse `Φ(b, a)`.
* `Published2.AssociatorBraid.expHalf a`: the series `exp(a / 2)`, with inverse `exp(-a / 2)`.
* `Published2.AssociatorBraid.associatorUnit hΦ f`: the associator of three blocks of strands.

For two sets `A`, `B` of strands let `t(A, B)` be the sum of the chords from a strand of `A` to a
strand of `B` (`chordSum`).  These combinations of chords of pairwise disjoint sets satisfy the
infinitesimal braid relations.  Hence the values of a Drinfeld associator at them satisfy the
pentagon relation (`value_pentagon`) and the hexagon relation (`value_hexagon`).
-/

namespace Published2.AssociatorBraid

open ChordDiagram ChordDiagram.HorizontalAlgebra PowerSeries

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The terms of the value of a series at two combinations of chords are combinations of diagrams
with the right number of chords. -/
theorem eval_mem (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (a b : gradedPart k n 1) :
    Associator.eval Φ (a : HorizontalAlgebra k n) b ∈ GradedCompletion (gradedPart k n) := by
  intro d
  rw [Associator.coeff_eval]
  refine FreeAlgebra.lift_mem_of_mem_gradedPart (fun x => ?_) d _
    (GradedCompletion.component_mem d Φ)
  fin_cases x
  · exact a.2
  · exact b.2

variable [Algebra ℚ k] {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The value `Φ(a, b)` of a Drinfeld associator at two combinations `a`, `b` of chords on `n`
strands, an invertible formal series of horizontal chord diagrams.  Its inverse is `Φ(b, a)`. -/
noncomputable def value (hΦ : Associator.IsDrinfeldAssociator μ Φ) (a b : gradedPart k n 1) :
    (GradedCompletion (gradedPart k n))ˣ where
  val := ⟨Associator.eval Φ (a : HorizontalAlgebra k n) b, eval_mem Φ a b⟩
  inv := ⟨Associator.eval Φ (b : HorizontalAlgebra k n) a, eval_mem Φ b a⟩
  val_inv := Subtype.ext (hΦ.eval_swap_mul (b : HorizontalAlgebra k n) a)
  inv_val := Subtype.ext (hΦ.eval_swap_mul (a : HorizontalAlgebra k n) b)

/-- The value of an associator at `(0, b)` is `1`. -/
theorem value_zero_left (hΦ : Associator.IsDrinfeldAssociator μ Φ) (b : gradedPart k n 1) :
    value hΦ 0 b = 1 :=
  Units.ext (Subtype.ext (hΦ.eval_right (b : HorizontalAlgebra k n)))

/-- The exponential of half a combination of chords, as a power series. -/
theorem coe_exp_half (a : gradedPart k n 1) :
    (GradedCompletion.exp (algebraMap ℚ k 2⁻¹ •
        GradedCompletion.ofHomogeneous (gradedPart k n) 1 a) :
        PowerSeries (HorizontalAlgebra k n)) =
      halfExp k (a : HorizontalAlgebra k n) := by
  ext d
  have h := GradedCompletion.component_exp_ofHomogeneous_one
    (𝒜 := gradedPart k n) (algebraMap ℚ k 2⁻¹ • a) d
  rw [map_smul, Submodule.coe_smul, smul_pow, smul_smul, ← map_pow, ← map_mul] at h
  rw [coeff_halfExp]
  refine h.trans ?_
  congr 2
  rw [mul_inv, inv_pow, mul_comm]

/-- The exponential `exp(a / 2)` of half a combination `a` of chords on `n` strands, an invertible
formal series of horizontal chord diagrams.  Its inverse is `exp(-a / 2)`. -/
noncomputable def expHalf (a : gradedPart k n 1) : (GradedCompletion (gradedPart k n))ˣ where
  val := GradedCompletion.exp
    (algebraMap ℚ k 2⁻¹ • GradedCompletion.ofHomogeneous (gradedPart k n) 1 a)
  inv := GradedCompletion.exp
    (algebraMap ℚ k 2⁻¹ • GradedCompletion.ofHomogeneous (gradedPart k n) 1 (-a))
  val_inv := Subtype.ext <| by
    rw [MulMemClass.coe_mul, coe_exp_half, coe_exp_half]
    exact halfExp_mul_neg k (a : HorizontalAlgebra k n)
  inv_val := Subtype.ext <| by
    rw [MulMemClass.coe_mul, coe_exp_half, coe_exp_half]
    exact halfExp_neg_mul k (a : HorizontalAlgebra k n)

section Blocks

variable (k : Type*) [CommRing k] {n : ℕ}

/-- The chord between two strands, and `0` if they are equal. -/
noncomputable def pairChord (a b : Fin n) : gradedPart k n 1 :=
  if h : a ≠ b then ⟨chord k a b h, chord_mem_gradedPart_one a b h⟩ else 0

/-- The sum of the chords from a strand of `A` to a strand of `B`. -/
noncomputable def chordSum (A B : Finset (Fin n)) : gradedPart k n 1 :=
  ∑ a ∈ A, ∑ b ∈ B, pairChord k a b

variable {k}

theorem coe_pairChord {a b : Fin n} (h : a ≠ b) :
    (pairChord k a b : HorizontalAlgebra k n) = chord k a b h := by
  rw [pairChord, dif_pos h]

theorem pairChord_self (a : Fin n) : pairChord k a a = 0 := by
  rw [pairChord, dif_neg (not_not.mpr rfl)]

theorem pairChord_comm (a b : Fin n) : pairChord k a b = pairChord k b a := by
  by_cases h : a = b
  · rw [h]
  · exact Subtype.ext (by rw [coe_pairChord h, coe_pairChord (Ne.symm h), chord_comm])

/-- Between two single strands there is one chord. -/
theorem chordSum_singleton {a b : Fin n} (h : a ≠ b) :
    chordSum k {a} {b} = ⟨chord k a b h, chord_mem_gradedPart_one a b h⟩ := by
  rw [chordSum, Finset.sum_singleton, Finset.sum_singleton]
  exact Subtype.ext (coe_pairChord h)

theorem chordSum_comm (A B : Finset (Fin n)) : chordSum k A B = chordSum k B A := by
  rw [chordSum, chordSum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => pairChord_comm a b

theorem chordSum_union_left {A B : Finset (Fin n)} (h : Disjoint A B) (C : Finset (Fin n)) :
    chordSum k (A ∪ B) C = chordSum k A C + chordSum k B C :=
  Finset.sum_union h

theorem chordSum_union_right (C : Finset (Fin n)) {A B : Finset (Fin n)} (h : Disjoint A B) :
    chordSum k C (A ∪ B) = chordSum k C A + chordSum k C B := by
  rw [chordSum_comm, chordSum_union_left h, chordSum_comm A, chordSum_comm B]

/-- A chord between two strands of a set commutes with the chords from this set to another strand.
-/
theorem commute_pairChord_sum {D : Finset (Fin n)} {a b c : Fin n} (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∉ D) :
    Commute (pairChord k a b : HorizontalAlgebra k n)
      (∑ d ∈ D, (pairChord k d c : HorizontalAlgebra k n)) := by
  by_cases hab : a = b
  · rw [hab, pairChord_self]
    exact Commute.zero_left _
  · have hac : a ≠ c := fun h => hc (h ▸ ha)
    have hbc : b ≠ c := fun h => hc (h ▸ hb)
    have hb' : b ∈ D.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
    rw [← Finset.add_sum_erase D _ ha, ← Finset.add_sum_erase (D.erase a) _ hb', ← add_assoc]
    refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun d hd => ?_)
    · rw [coe_pairChord hab, coe_pairChord hac, coe_pairChord hbc]
      exact chord_mul_add a b c hab hac hbc
    · obtain ⟨hdb, hd⟩ := Finset.mem_erase.mp hd
      obtain ⟨hda, hd⟩ := Finset.mem_erase.mp hd
      have hdc : d ≠ c := fun h => hc (h ▸ hd)
      rw [coe_pairChord hab, coe_pairChord hdc]
      exact chord_mul_chord_of_disjoint a b d c hab hdc (Ne.symm hda) hac (Ne.symm hdb) hbc

theorem coe_chordSum (A B : Finset (Fin n)) :
    (chordSum k A B : HorizontalAlgebra k n) =
      ∑ a ∈ A, ∑ b ∈ B, (pairChord k a b : HorizontalAlgebra k n) := by
  simp only [chordSum, AddSubmonoidClass.coe_finsetSum]

/-- The chords between two sets of strands commute with the sum of all chords from a set that
contains both to a set that is disjoint from it. -/
theorem commute_chordSum_of_subset {A B D C : Finset (Fin n)} (hA : A ⊆ D) (hB : B ⊆ D)
    (hC : Disjoint D C) :
    Commute (chordSum k A B : HorizontalAlgebra k n) (chordSum k D C) := by
  rw [chordSum_comm D C, coe_chordSum, coe_chordSum]
  refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
    Commute.sum_right _ _ _ fun c hc => ?_
  have h := commute_pairChord_sum (k := k) (hA ha) (hB hb) (Finset.disjoint_right.mp hC hc)
  simpa only [pairChord_comm _ c] using h

/-- The chords between two sets of strands commute with the chords between two other sets of
strands, if both sets of the first pair are disjoint from both sets of the second pair. -/
theorem commute_chordSum_of_disjoint {A B C D : Finset (Fin n)} (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) :
    Commute (chordSum k A B : HorizontalAlgebra k n) (chordSum k C D) := by
  rw [coe_chordSum, coe_chordSum]
  refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
    Commute.sum_right _ _ _ fun c hc => Commute.sum_right _ _ _ fun d hd => ?_
  by_cases hab : a = b
  · rw [hab, pairChord_self]
    exact Commute.zero_left _
  by_cases hcd : c = d
  · rw [hcd, pairChord_self]
    exact Commute.zero_right _
  rw [coe_pairChord hab, coe_pairChord hcd]
  exact chord_mul_chord_of_disjoint a b c d hab hcd (Finset.disjoint_iff_ne.mp hAC a ha c hc)
    (Finset.disjoint_iff_ne.mp hAD a ha d hd) (Finset.disjoint_iff_ne.mp hBC b hb c hc)
    (Finset.disjoint_iff_ne.mp hBD b hb d hd)

/-- Permuting the strands moves the sum of the chords between two sets of strands to the sum of the
chords between their images. -/
theorem permute_chordSum (π : Equiv.Perm (Fin n)) {A B A' B' : Finset (Fin n)}
    (hA : A.map π.toEmbedding = A') (hB : B.map π.toEmbedding = B') :
    permute k π (chordSum k A B : HorizontalAlgebra k n) = chordSum k A' B' := by
  rw [← hA, ← hB, coe_chordSum, coe_chordSum, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · rw [h, pairChord_self, pairChord_self]
    exact map_zero _
  · have h' : π a ≠ π b := fun e => h (π.injective e)
    rw [coe_pairChord h, permute_chord]
    exact (coe_pairChord h').symm

/-- The terms of a series with permuted strands. -/
theorem coeff_map_permute (π : Equiv.Perm (Fin n)) (x : GradedCompletion (gradedPart k n)) (d : ℕ) :
    coeff d (GradedCompletion.map (permute k π) (fun _ _ => permute_mem_gradedPart k π) x :
        PowerSeries (HorizontalAlgebra k n)) =
      permute k π (coeff d (x : PowerSeries (HorizontalAlgebra k n))) :=
  GradedCompletion.component_map (permute k π) (fun _ _ => permute_mem_gradedPart k π) d x

/-- When two strands are replaced by two sets of strands, the chord between them goes to the sum of
the chords between the two sets. -/
theorem strandMap_chord_eq {m : ℕ} {f : Fin n → Option (Fin m)} {i j : Fin m} (hij : i ≠ j)
    {A B : Finset (Fin n)} (hA : ∀ a, f a = some i ↔ a ∈ A) (hB : ∀ b, f b = some j ↔ b ∈ B) :
    HorizontalStrandMap.strandMap k f (chord k i j hij) = chordSum k A B := by
  rw [HorizontalStrandMap.strandMap_chord, coe_chordSum, Finset.filter_congr fun a _ => hA a,
    Finset.filter_congr fun b _ => hB b, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [h, pairChord_self, Submodule.coe_zero]
  · exact (coe_pairChord h).symm

end Blocks

section Series

/-- Power series with pairwise commuting coefficients commute. -/
theorem commute_of_coeff {S : Type*} [Semiring S] {f g : PowerSeries S}
    (h : ∀ i j, Commute (coeff i f) (coeff j g)) : Commute f g := by
  ext d
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => (h p.2 p.1).eq

variable {k : Type*} [CommRing k] [Algebra ℚ k] {n : ℕ}
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- Values of an associator commute when their arguments do. -/
theorem commute_value_value {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {a b c d : gradedPart k n 1} (h1 : Commute (a : HorizontalAlgebra k n) c)
    (h2 : Commute (a : HorizontalAlgebra k n) d) (h3 : Commute (b : HorizontalAlgebra k n) c)
    (h4 : Commute (b : HorizontalAlgebra k n) d) : Commute (value hΦ a b) (value hΦ c d) := by
  refine Units.ext (Subtype.ext (commute_of_coeff fun i j => ?_).eq)
  change Commute (coeff i (Associator.eval Φ (a : HorizontalAlgebra k n) b))
    (coeff j (Associator.eval Φ (c : HorizontalAlgebra k n) d))
  rw [Associator.coeff_eval, Associator.coeff_eval]
  exact Associator.commute_lift_pair h1 h2 h3 h4 _ _

/-- The underlying power series of `exp(a / 2)`. -/
theorem coe_expHalf (a : gradedPart k n 1) :
    ((expHalf a : GradedCompletion (gradedPart k n)) : PowerSeries (HorizontalAlgebra k n)) =
      halfExp k (a : HorizontalAlgebra k n) :=
  coe_exp_half a

/-- The exponentials of two commuting combinations of chords commute. -/
theorem commute_expHalf_expHalf {a b : gradedPart k n 1}
    (h : Commute (a : HorizontalAlgebra k n) b) : Commute (expHalf a) (expHalf b) := by
  refine Units.ext (Subtype.ext (commute_of_coeff fun i j => ?_).eq)
  rw [coe_expHalf, coe_expHalf, coeff_halfExp, coeff_halfExp]
  exact ((h.pow_pow i j).smul_left _).smul_right _

/-- A value of an associator commutes with the exponential of a combination of chords that commutes
with both arguments. -/
theorem commute_value_expHalf {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {a b c : gradedPart k n 1} (h1 : Commute (a : HorizontalAlgebra k n) c)
    (h2 : Commute (b : HorizontalAlgebra k n) c) : Commute (value hΦ a b) (expHalf c) := by
  refine Units.ext (Subtype.ext (commute_of_coeff fun i j => ?_).eq)
  rw [coe_expHalf, coeff_halfExp]
  change Commute (coeff i (Associator.eval Φ (a : HorizontalAlgebra k n) b)) _
  rw [Associator.coeff_eval]
  refine Commute.smul_right (Commute.pow_right ?_ j) _
  have h := Associator.commute_lift_pair h1 h1 h2 h2
    (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) i Φ) (FreeAlgebra.ι k 0)
  rwa [FreeAlgebra.lift_ι_apply] at h

/-- The pentagon relation for the values of an associator at the sums of the chords between four
pairwise disjoint sets of strands. -/
theorem value_pentagon {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {A B C D : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    value hΦ (chordSum k A B) (chordSum k B (C ∪ D)) *
        value hΦ (chordSum k (A ∪ B) C) (chordSum k C D) =
      value hΦ (chordSum k B C) (chordSum k C D) *
        value hΦ (chordSum k A (B ∪ C)) (chordSum k (B ∪ C) D) *
        value hΦ (chordSum k A B) (chordSum k B C) := by
  have hd : ∀ i j : Fin 4, i ≠ j → Disjoint (![A, B, C, D] i) (![A, B, C, D] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (apply Disjoint.symm; assumption)
  have h := hΦ.eval_pentagon
    (fun i j => (chordSum k (![A, B, C, D] i) (![A, B, C, D] j) : HorizontalAlgebra k n))
    (fun i j => by rw [chordSum_comm])
    (fun i j l hij hil hjl => by
      have h1 := commute_chordSum_of_subset (k := k)
        (Finset.subset_union_left (s₁ := ![A, B, C, D] i) (s₂ := ![A, B, C, D] j))
        Finset.subset_union_right
        (Finset.disjoint_union_left.mpr ⟨hd i l hil, hd j l hjl⟩)
      rw [chordSum_union_left (hd i j hij)] at h1
      exact h1.eq)
    (fun i j l m _ _ hil him hjl hjm =>
      (commute_chordSum_of_disjoint (hd i l hil) (hd i m him) (hd j l hjl) (hd j m hjm)).eq)
  refine Units.ext (Subtype.ext ?_)
  rw [chordSum_union_right B hCD, chordSum_union_left hAB, chordSum_union_right A hBC,
    chordSum_union_left hBC]
  exact h.symm

/-- The hexagon relation for the values of an associator at the sums of the chords between three
pairwise disjoint sets of strands. -/
theorem value_hexagon (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ)
    {B C D : Finset (Fin n)} (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    value hΦ (chordSum k B C) (chordSum k C D) * expHalf (chordSum k (B ∪ C) D) *
        value hΦ (chordSum k B D) (chordSum k B C) =
      expHalf (chordSum k C D) * value hΦ (chordSum k B D) (chordSum k C D) *
        expHalf (chordSum k B D) := by
  have h1 := commute_chordSum_of_subset (k := k) (Finset.subset_union_left (s₁ := B) (s₂ := D))
    Finset.subset_union_right (Finset.disjoint_union_left.mpr ⟨hBC, hCD.symm⟩)
  have h2 := commute_chordSum_of_subset (k := k) (Finset.subset_union_left (s₁ := B) (s₂ := C))
    Finset.subset_union_right (Finset.disjoint_union_left.mpr ⟨hBD, hCD⟩)
  have h3 := commute_chordSum_of_subset (k := k) (Finset.subset_union_left (s₁ := C) (s₂ := D))
    Finset.subset_union_right (Finset.disjoint_union_left.mpr ⟨hBC.symm, hBD.symm⟩)
  rw [chordSum_union_left hBD, chordSum_comm D C, Submodule.coe_add] at h1
  rw [chordSum_union_left hBC, Submodule.coe_add] at h2
  rw [chordSum_union_left hCD, chordSum_comm C B, chordSum_comm D B, Submodule.coe_add] at h3
  have h := hΦ.eval_hexagon (chordSum k B D : HorizontalAlgebra k n) (chordSum k B C)
    (chordSum k C D)
    (by
      rw [add_assoc]
      exact (Commute.refl _).add_left h1.symm)
    (by
      rw [add_right_comm]
      exact h2.symm.add_left (Commute.refl _))
    (by
      rw [add_comm (chordSum k B D : HorizontalAlgebra k n)]
      exact h3.symm.add_left (Commute.refl _))
  refine Units.ext (Subtype.ext ?_)
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, MulMemClass.coe_mul,
    MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_expHalf, coe_expHalf,
    coe_expHalf, chordSum_union_left hBC]
  exact h

/-- Permuting the strands permutes the arguments of a value of an associator. -/
theorem map_permute_value {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (π : Equiv.Perm (Fin n)) {a b a' b' : gradedPart k n 1}
    (ha : permute k π (a : HorizontalAlgebra k n) = a')
    (hb : permute k π (b : HorizontalAlgebra k n) = b') :
    GradedCompletion.map (permute k π) (fun _ _ => permute_mem_gradedPart k π) (value hΦ a b).val =
      (value hΦ a' b').val := by
  refine Subtype.ext ?_
  have h := Associator.map_eval (permute k π) Φ (a : HorizontalAlgebra k n) b
  rw [ha, hb] at h
  refine Eq.trans ?_ h
  ext d
  exact (coeff_map_permute π _ d).trans (coeff_map _ d _).symm

/-- Permuting the strands of the exponential of a combination of chords. -/
theorem map_permute_expHalf (π : Equiv.Perm (Fin n)) {a a' : gradedPart k n 1}
    (ha : permute k π (a : HorizontalAlgebra k n) = a') :
    GradedCompletion.map (permute k π) (fun _ _ => permute_mem_gradedPart k π) (expHalf a).val =
      (expHalf a').val := by
  refine Subtype.ext ?_
  have h := map_halfExp k (permute k π) (a : HorizontalAlgebra k n)
  rw [ha] at h
  rw [coe_expHalf]
  refine Eq.trans ?_ h
  rw [← coe_expHalf]
  ext d
  exact (coeff_map_permute π _ d).trans (coeff_map _ d _).symm

/-- The R-matrix of two blocks of strands is the exponential of half the sum of the chords between
them. -/
theorem blockBraiding_eq {f : Fin n → Option (Fin 2)} {A B : Finset (Fin n)}
    (hA : ∀ a, f a = some 0 ↔ a ∈ A) (hB : ∀ b, f b = some 1 ↔ b ∈ B) :
    StrandBlocks.blockBraiding k f = expHalf (chordSum k A B) := by
  refine Units.ext ((GradedCompletion.map_exp _ _ _).trans (congrArg GradedCompletion.exp ?_))
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, StrandBlocks.halfChord, map_smul, map_smul, map_smul,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
  split_ifs
  · rw [strandMap_chord_eq _ hA hB]
  · rw [map_zero]

/-- The associator of three blocks of strands is the value of the associator at the sums of the
chords between the first two blocks and between the last two. -/
theorem blockAssociator_eq {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {f : Fin n → Option (Fin 3)} {A B C : Finset (Fin n)} (hA : ∀ a, f a = some 0 ↔ a ∈ A)
    (hB : ∀ b, f b = some 1 ↔ b ∈ B) (hC : ∀ c, f c = some 2 ↔ c ∈ C) :
    StrandBlocks.blockAssociator Φ f = (value hΦ (chordSum k A B) (chordSum k B C)).val := by
  refine GradedCompletion.ext fun d => ?_
  rw [StrandBlocks.blockAssociator, HorizontalStrandMap.strandMapSeries,
    GradedCompletion.component_map, GradedCompletion.component_map]
  refine Eq.trans ?_ (Associator.coeff_eval Φ _ _ d).symm
  refine DFunLike.congr_fun (f := (HorizontalStrandMap.strandMap k f).comp (FreeAlgebra.lift k _))
    (FreeAlgebra.hom_ext (funext fun x => ?_)) _
  fin_cases x
  · simpa using strandMap_chord_eq _ hA hB
  · simpa using strandMap_chord_eq _ hB hC

/-- The blocks of a map of strands in the opposite order. -/
theorem map_rev_eq_some_iff {m : ℕ} (x : Option (Fin m)) (i : Fin m) :
    x.map Fin.rev = some i ↔ x = some i.rev :=
  ⟨fun e => by simpa [Option.map_map, Function.comp_def] using congrArg (Option.map Fin.rev) e,
    fun e => by simp [e]⟩

/-- The associator of three blocks of strands in the opposite order is the inverse value of the
associator. -/
theorem blockAssociator_rev {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {f : Fin n → Option (Fin 3)} {A B C : Finset (Fin n)} (hA : ∀ a, f a = some 0 ↔ a ∈ A)
    (hB : ∀ b, f b = some 1 ↔ b ∈ B) (hC : ∀ c, f c = some 2 ↔ c ∈ C) :
    StrandBlocks.blockAssociator Φ (fun a => (f a).map Fin.rev) =
      (value hΦ (chordSum k A B) (chordSum k B C))⁻¹.val := by
  rw [blockAssociator_eq hΦ (fun a => (map_rev_eq_some_iff (f a) 0).trans (hC a))
    (fun a => (map_rev_eq_some_iff (f a) 1).trans (hB a))
    (fun a => (map_rev_eq_some_iff (f a) 2).trans (hA a)), chordSum_comm C, chordSum_comm B A]
  rfl

/-- The associator of three blocks of strands, for a Drinfeld associator, as an invertible series.
Its inverse is the associator of the three blocks in the opposite order. -/
noncomputable def associatorUnit {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    (f : Fin n → Option (Fin 3)) : (GradedCompletion (gradedPart k n))ˣ where
  val := StrandBlocks.blockAssociator Φ f
  inv := StrandBlocks.blockAssociator Φ fun a => (f a).map Fin.rev
  val_inv := by
    have h (i : Fin 3) (a : Fin n) : f a = some i ↔ a ∈ ({a | f a = some i} : Finset (Fin n)) := by
      simp
    rw [blockAssociator_eq hΦ (h 0) (h 1) (h 2), blockAssociator_rev hΦ (h 0) (h 1) (h 2),
      Units.mul_inv]
  inv_val := by
    have h (i : Fin 3) (a : Fin n) : f a = some i ↔ a ∈ ({a | f a = some i} : Finset (Fin n)) := by
      simp
    rw [blockAssociator_eq hΦ (h 0) (h 1) (h 2), blockAssociator_rev hΦ (h 0) (h 1) (h 2),
      Units.inv_mul]

/-- The associator of three blocks of strands as a value of the associator. -/
theorem associatorUnit_eq {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ)
    {f : Fin n → Option (Fin 3)} {A B C : Finset (Fin n)} (hA : ∀ a, f a = some 0 ↔ a ∈ A)
    (hB : ∀ b, f b = some 1 ↔ b ∈ B) (hC : ∀ c, f c = some 2 ↔ c ∈ C) :
    associatorUnit hΦ f = value hΦ (chordSum k A B) (chordSum k B C) :=
  Units.ext (blockAssociator_eq hΦ hA hB hC)

/-- The blocks of the map of strands `cab n i`: the strands before `i`, the strand `i` and the
strand `i + 1`. -/
theorem cab_eq_some_iff {i : ℕ} (h0 : i < n) (h1 : i + 1 < n) (a : Fin n) :
    (StrandChord.BraidRep.cab n i a = some 0 ↔ a ∈ Finset.Iio ⟨i, h0⟩) ∧
      (StrandChord.BraidRep.cab n i a = some 1 ↔ a ∈ ({⟨i, h0⟩} : Finset (Fin n))) ∧
      (StrandChord.BraidRep.cab n i a = some 2 ↔ a ∈ ({⟨i + 1, h1⟩} : Finset (Fin n))) := by
  simp only [StrandChord.BraidRep.cab, Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def,
    Fin.ext_iff]
  split_ifs <;> simp <;> omega

/-- The blocks of the map of strands `pair n i`: the strands `i` and `i + 1`. -/
theorem pair_eq_some_iff {i : ℕ} (h0 : i < n) (h1 : i + 1 < n) (a : Fin n) :
    (StrandChord.BraidRep.pair n i a = some 0 ↔ a ∈ ({⟨i, h0⟩} : Finset (Fin n))) ∧
      (StrandChord.BraidRep.pair n i a = some 1 ↔ a ∈ ({⟨i + 1, h1⟩} : Finset (Fin n))) := by
  simp only [StrandChord.BraidRep.pair, Finset.mem_singleton, Fin.ext_iff]
  split_ifs <;> simp <;> omega

/-- The associator of the strands before `i`, the strand `i` and the strand `i + 1` as a value of
the associator. -/
theorem associatorUnit_cab {μ : k} (hΦ : Associator.IsDrinfeldAssociator μ Φ) {i : ℕ} (h0 : i < n)
    (h1 : i + 1 < n) : associatorUnit hΦ (StrandChord.BraidRep.cab n i) =
      value hΦ (chordSum k (Finset.Iio ⟨i, h0⟩) {⟨i, h0⟩}) (chordSum k {⟨i, h0⟩} {⟨i + 1, h1⟩}) :=
  associatorUnit_eq hΦ (fun a => (cab_eq_some_iff h0 h1 a).1)
    (fun a => (cab_eq_some_iff h0 h1 a).2.1) fun a => (cab_eq_some_iff h0 h1 a).2.2

/-- The R-matrix of the strands `i` and `i + 1` is the exponential of half the chord between
them. -/
theorem blockBraiding_pair {i : ℕ} (h0 : i < n) (h1 : i + 1 < n) :
    StrandBlocks.blockBraiding k (StrandChord.BraidRep.pair n i) =
      expHalf (chordSum k {⟨i, h0⟩} {⟨i + 1, h1⟩}) :=
  blockBraiding_eq (fun a => (pair_eq_some_iff h0 h1 a).1) fun a => (pair_eq_some_iff h0 h1 a).2

end Series

end Published2.AssociatorBraid
