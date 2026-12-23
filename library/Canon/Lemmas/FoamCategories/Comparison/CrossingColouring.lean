/-
Colourings of the webs of a crossing by the roots of the bottom corners.
-/
import Canon.Lemmas.FoamCategories.Comparison.ColouringKernel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Colourings of the webs of a crossing

The pigments `0, …, a - 1` colour the bottom left corner of a crossing and the others the bottom
right one.  A colouring of `Γ_t` is then given by the set `r` of the lower rung and the set `C` of
the top left corner, and evaluation at all of them detects the ideal of the rows.  The value of a
polynomial at a colouring is a polynomial in the pigments, homogeneous of half its weight; two
colourings that differ by exchanging two pigments have the same value once these are identified,
and a polynomial that vanishes under many identifications has large degree.

## Main definitions

* `FoamCat.leftPigments`: the pigments of the bottom left corner.
* `FoamCat.crossingColour`: the colouring with given lower rung and top left corner.
* `FoamCat.IsCrossingColouring`: the condition on these two sets.
* `FoamCat.colourEval`: evaluation as a polynomial in the pigments.

## Main results

* `FoamCat.mem_span_rowRight_of_colourEval`: the kernel at all colourings.
* `FoamCat.mem_span_rows_sources`: the kernel at the colourings of fixed pigments.
* `FoamCat.rename_colourEval_exchange`: exchanged pigments.
* `FoamCat.prod_dvd_of_rename_eq_zero`: vanishing under identifications of pigments.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

open SymModel

variable {a b : ℕ}

/-- The pigments of the bottom left corner. -/
def leftPigments (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.filter fun i => (i : ℕ) < a

/-- There are as many as the colour of that corner. -/
theorem card_leftPigments (a b : ℕ) : (leftPigments a b).card = a := by
  rw [leftPigments, Fin.card_filter_val_lt]
  omega

/-- There are as many others as the colour of the bottom right corner. -/
theorem card_compl_leftPigments (a b : ℕ) : (leftPigments a b)ᶜ.card = b := by
  rw [Finset.card_compl, card_leftPigments, Fintype.card_fin]
  omega

/-- The colouring with the lower rung `r` and the top left corner `C`. -/
def crossingColour (r C : Finset (Fin (a + b))) : Fin 4 ⊕ Fin 4 → Finset (Fin (a + b)) :=
  Sum.elim ![leftPigments a b, (leftPigments a b)ᶜ, C, Cᶜ]
    ![r, leftPigments a b ∪ r, (leftPigments a b)ᶜ \ r, (leftPigments a b ∪ r) \ C]

/-- The sets of a colouring of `Γ_t`: the lower rung takes `t` of the pigments of the bottom
right, the top left corner `b` of those of the left middle. -/
structure IsCrossingColouring (t : CrossingState a b) (r C : Finset (Fin (a + b))) : Prop where
  /-- The rung has none of the pigments of the bottom left. -/
  disjoint : Disjoint (leftPigments a b) r
  /-- The size of the rung. -/
  card_lower : r.card = t.1
  /-- The top left corner lies in the left middle. -/
  subset : C ⊆ leftPigments a b ∪ r
  /-- The size of the top left corner. -/
  card_top : C.card = b

variable {t : CrossingState a b} {r C : Finset (Fin (a + b))}

/-- The sets have the sizes of the colours. -/
theorem IsCrossingColouring.card_colour (h : IsCrossingColouring t r C) :
    ∀ s, (crossingColour r C s).card = (crossingWeb a b t).colour s := by
  have hL : (leftPigments a b ∪ r).card = a + t.1 := by
    rw [Finset.card_union_of_disjoint h.disjoint, card_leftPigments, h.card_lower]
  have hr : r ⊆ (leftPigments a b)ᶜ := fun i hi =>
    Finset.mem_compl.2 fun hA => Finset.disjoint_left.1 h.disjoint hA hi
  rintro (s | s) <;> fin_cases s <;>
    simp [crossingColour, MarkedWeb.colour, crossingWeb, cornerColour, card_leftPigments,
      Finset.card_compl, h.card_lower, h.card_top, hL,
      Finset.card_sdiff_of_subset hr, Finset.card_sdiff_of_subset h.subset]

/-- The sources of a web of a crossing are the bottom corners. -/
theorem isSource_crossingWeb_iff (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (crossingWeb a b t).IsSource s ↔ s = Sum.inl 0 ∨ s = Sum.inl 1 := by
  change (∀ v : Fin 4, s ∉ (![[Sum.inr 1], [Sum.inr 0, Sum.inr 2], [Sum.inl 2, Sum.inr 3],
    [Sum.inl 3]] v : List (Fin 4 ⊕ Fin 4))) ↔
    (s = (Sum.inl 0 : Fin 4 ⊕ Fin 4) ∨ s = (Sum.inl 1 : Fin 4 ⊕ Fin 4))
  rcases s with s | s <;> fin_cases s <;> simp [Fin.forall_fin_succ]

/-- The ranks of the segments: higher ones are coloured first. -/
def crossingRank : Fin 4 ⊕ Fin 4 → ℕ :=
  Sum.elim ![4, 4, 1, 0] ![3, 2, 3, 1]

/-- The ranks of the vertices. -/
def vertexRank : Fin 4 → ℕ :=
  ![2, 3, 1, 0]

/-- The segments leaving a vertex have its rank. -/
theorem crossingRank_outs (t : CrossingState a b) :
    ∀ v : Fin 4, ∀ s ∈ (crossingWeb a b t).outs v, crossingRank s = vertexRank v := by
  change ∀ v : Fin 4, ∀ s ∈ (![[Sum.inr 1], [Sum.inr 0, Sum.inr 2], [Sum.inl 2, Sum.inr 3],
    [Sum.inl 3]] v : List (Fin 4 ⊕ Fin 4)), crossingRank s = vertexRank v
  decide

/-- The segments entering a vertex have higher rank. -/
theorem crossingRank_ins (t : CrossingState a b) :
    ∀ v : Fin 4, ∀ s ∈ (crossingWeb a b t).ins v, vertexRank v < crossingRank s := by
  change ∀ v : Fin 4, ∀ s ∈ (![[Sum.inl 0, Sum.inr 0], [Sum.inl 1], [Sum.inr 1],
    [Sum.inr 3, Sum.inr 2]] v : List (Fin 4 ⊕ Fin 4)), vertexRank v < crossingRank s
  decide

/-- The colouring satisfies the vertices. -/
theorem IsCrossingColouring.isColouredAt (h : IsCrossingColouring t r C) :
    ∀ v, (crossingWeb a b t).IsColouredAt (crossingColour r C) v := by
  have hsub := h.subset
  have hdis := h.disjoint
  rw [Finset.disjoint_left] at hdis
  refine fun v => ⟨fun s _ => h.card_colour s, ?_, ?_⟩
  · change Fin 4 at v
    fin_cases v <;> simp [crossingWeb, crossingColour, Finset.disjoint_sdiff]
  · change Fin 4 at v
    fin_cases v <;> ext i <;>
      simp [crossingWeb, crossingColour, mem_listUnion] <;>
      have := @hdis i <;> have := @hsub i <;> simp only [Finset.mem_union] at * <;> tauto

/-- The segments entering a vertex get disjoint sets. -/
theorem pairwise_disjoint_crossing_ins (t : CrossingState a b)
    (c : Fin 4 ⊕ Fin 4 → Finset (Fin (a + b))) (v : Fin 4)
    (hb : ∀ s, (crossingWeb a b t).IsSource s → c s = crossingColour ∅ ∅ s)
    (hc : ∀ v' : Fin 4, vertexRank v < vertexRank v' → (crossingWeb a b t).IsColouredAt c v') :
    (((crossingWeb a b t).ins v).map c).Pairwise Disjoint := by
  have hA : c (Sum.inl 0) = leftPigments a b :=
    hb _ ((isSource_crossingWeb_iff t _).2 (Or.inl rfl))
  have hB : c (Sum.inl 1) = (leftPigments a b)ᶜ :=
    hb _ ((isSource_crossingWeb_iff t _).2 (Or.inr rfl))
  fin_cases v <;> simp [crossingWeb]
  · have h₁ := (hc 1 (by simp [vertexRank])).2.2
    simp [crossingWeb, listUnion, hB] at h₁
    rw [Finset.disjoint_left]
    intro i hi hi'
    have := (Finset.ext_iff.1 h₁ i).1 (Finset.mem_union_left _ hi')
    rw [hA] at hi
    simp [hi] at this
  · have h₀ := (hc 0 (by simp [vertexRank])).2.2
    have h₁ := (hc 1 (by simp [vertexRank])).2
    have h₂ := (hc 2 (by simp [vertexRank])).2.2
    simp [crossingWeb, listUnion, hA, hB] at h₀ h₁ h₂
    rw [Finset.disjoint_left]
    intro i hi hi'
    have e₂ := (Finset.ext_iff.1 h₂ i).1 (Finset.mem_union_right _ hi)
    have e₀ := Finset.ext_iff.1 h₀ i
    have e₁ := Finset.ext_iff.1 h₁.2 i
    simp only [Finset.mem_union, Finset.mem_compl] at e₀ e₁
    have e₃ := Finset.disjoint_left.1 h₁.1
    rcases e₀.1 e₂ with e | e
    · exact (e₁.1 (Or.inr hi')) e
    · exact e₃ e hi'

/-- A colouring that keeps the bottom corners and satisfies the vertices is that of its lower
rung and its top left corner. -/
theorem exists_eq_crossingColour (t : CrossingState a b)
    (c : Fin 4 ⊕ Fin 4 → Finset (Fin (a + b)))
    (hb : ∀ s, (crossingWeb a b t).IsSource s → c s = crossingColour ∅ ∅ s)
    (hc : ∀ v, (crossingWeb a b t).IsColouredAt c v) :
    IsCrossingColouring t (c (Sum.inr 0)) (c (Sum.inl 2)) ∧
      c = crossingColour (c (Sum.inr 0)) (c (Sum.inl 2)) := by
  have hA : c (Sum.inl 0) = leftPigments a b :=
    hb _ ((isSource_crossingWeb_iff t _).2 (Or.inl rfl))
  have hB : c (Sum.inl 1) = (leftPigments a b)ᶜ :=
    hb _ ((isSource_crossingWeb_iff t _).2 (Or.inr rfl))
  have d₀ := pairwise_disjoint_crossing_ins t c 0 hb fun v _ => hc v
  obtain ⟨s₀, -, u₀⟩ := hc (0 : Fin 4)
  obtain ⟨s₁, d₁, u₁⟩ := hc (1 : Fin 4)
  obtain ⟨s₂, d₂, u₂⟩ := hc (2 : Fin 4)
  obtain ⟨-, -, u₃⟩ := hc (3 : Fin 4)
  simp [crossingWeb, listUnion, hA, hB] at d₀ u₀ d₁ u₁ d₂ u₂ u₃
  have hW : c (Sum.inr 2) = (leftPigments a b)ᶜ \ c (Sum.inr 0) := by
    rw [← u₁, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint d₁.symm]
  have hu : c (Sum.inr 3) = (leftPigments a b ∪ c (Sum.inr 0)) \ c (Sum.inl 2) := by
    rw [← u₀, ← u₂, Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint d₂.symm]
  have hsub : c (Sum.inl 2) ⊆ leftPigments a b ∪ c (Sum.inr 0) := fun i hi => by
    rw [← u₀, ← u₂]
    exact Finset.mem_union_left _ hi
  refine ⟨⟨d₀, s₁ _ (List.mem_cons_self ..), hsub, s₂ _ (List.mem_cons_self ..)⟩, ?_⟩
  funext s
  rcases s with s | s <;> fin_cases s <;> simp [crossingColour, hA, hB, hW, hu, u₀]
  rw [u₃, hu, hW]
  ext i
  have e₁ := Finset.ext_iff.1 u₁ i
  have e₂ := @hsub i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at *
  tauto

/-- **The kernel at the colourings, with fixed pigments at the bottom.**  Over a field with fixed
distinct pigments a polynomial that vanishes at all colourings is a combination of rows and of
the differences of bottom variables and their values. -/
theorem mem_span_rows_sources {K : Type} [Field K] [CharZero K] {x : Fin (a + b) → K}
    (hx : Function.Injective x) (t : CrossingState a b)
    {f : MvPolynomial (crossingWeb a b t).Var K}
    (h : ∀ r C, IsCrossingColouring t r C →
      aeval ((crossingWeb a b t).colourPoint x (crossingColour r C)) f = 0) :
    f ∈ Ideal.span
      ({g | ∃ v : (crossingWeb a b t).Var, (crossingWeb a b t).IsSource v.1 ∧
          g = X v - MvPolynomial.C ((crossingWeb a b t).colourPoint x (crossingColour ∅ ∅) v)} ∪
        Set.range ((crossingWeb a b t).rowRight K)) := by
  classical
  set G₀ : Set (MvPolynomial (crossingWeb a b t).Var K) :=
    {g | ∃ v : (crossingWeb a b t).Var, (crossingWeb a b t).IsSource v.1 ∧
      g = X v - MvPolynomial.C ((crossingWeb a b t).colourPoint x (crossingColour ∅ ∅) v)}
  have hG₀ : ∀ g ∈ G₀,
      g ∈ supported K {u : (crossingWeb a b t).Var | (crossingWeb a b t).IsSource u.1} := by
    rintro _ ⟨v, hv, rfl⟩
    exact sub_mem (Algebra.subset_adjoin ⟨v, hv, rfl⟩) (Subalgebra.algebraMap_mem _ _)
  have hbase : ∀ g ∈ supported K {u : (crossingWeb a b t).Var | (crossingWeb a b t).IsSource u.1},
      aeval ((crossingWeb a b t).colourPoint x (crossingColour ∅ ∅)) g = 0 → g ∈ Ideal.span G₀ := by
    intro g hg h0
    have key : g - MvPolynomial.C
        (aeval ((crossingWeb a b t).colourPoint x (crossingColour ∅ ∅)) g) ∈ Ideal.span G₀ := by
      clear h0
      induction hg using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨v, hv, rfl⟩ := hy
        exact Ideal.subset_span ⟨v, hv, by rw [aeval_X]⟩
      | algebraMap c => simp [MvPolynomial.algebraMap_eq]
      | add y z _ _ hy hz => simpa [map_add, add_sub_add_comm] using add_mem hy hz
      | mul y z _ _ hy hz =>
        have := add_mem (Ideal.mul_mem_right z _ hy)
          (Ideal.mul_mem_left _ (MvPolynomial.C
            (aeval ((crossingWeb a b t).colourPoint x (crossingColour ∅ ∅)) y)) hz)
        convert this using 1
        simp only [map_mul]
        ring
    rw [h0, map_zero, sub_zero] at key
    exact key
  have hcard : ∀ s, (crossingWeb a b t).IsSource s →
      (crossingColour ∅ ∅ s).card = (crossingWeb a b t).colour s := fun s hs => by
    rcases (isSource_crossingWeb_iff t s).1 hs with rfl | rfl
    · exact card_leftPigments a b
    · exact card_compl_leftPigments a b
  have hall : f ∈ supported K
      {u : (crossingWeb a b t).Var | u.1 ∈ (crossingWeb a b t).knownSegments Finset.univ} :=
    mem_supported.2 fun u _ => by
      by_cases hs : (crossingWeb a b t).IsSource u.1
      · exact Or.inl hs
      · obtain ⟨v, hv⟩ := (crossingWeb a b t).exists_mem_outs hs
        exact Or.inr ⟨v, Finset.mem_univ v, hv⟩
  have key := (crossingWeb a b t).mem_span_rowsOn hx hG₀ hbase (crossingRank_outs t)
    (crossingRank_ins t) hcard
    (fun c v hb hc => pairwise_disjoint_crossing_ins t c v hb hc) Finset.univ
    (fun _ v' _ _ => Finset.mem_univ v') f hall fun c hb hc => by
      obtain ⟨hr, e⟩ := exists_eq_crossingColour t c hb fun v => hc v (Finset.mem_univ v)
      rw [e]
      exact h _ _ hr
  have hsub : G₀ ∪ (crossingWeb a b t).rowsOn K Finset.univ ⊆
      G₀ ∪ Set.range ((crossingWeb a b t).rowRight K) :=
    Set.union_subset_union_right _ fun g ⟨i, _, e⟩ => ⟨i, e⟩
  exact Ideal.span_mono hsub key

/-- Evaluation at a colouring, as a polynomial in the pigments. -/
def colourEval (k : Type) [CommRing k] (t : CrossingState a b) (r C : Finset (Fin (a + b))) :
    MvPolynomial (crossingWeb a b t).Var k →ₐ[k] MvPolynomial (Fin (a + b)) k :=
  aeval fun v => elemOn X (crossingColour r C v.1) ((v.2 : ℕ) + 1)

/-- The value at a colouring in a field. -/
theorem aeval_colourPoint_eq {k : Type} [CommRing k] {K : Type} [Field K] [Algebra k K]
    (x : Fin (a + b) → K) (t : CrossingState a b) (r C : Finset (Fin (a + b)))
    (p : MvPolynomial (crossingWeb a b t).Var k) :
    aeval ((crossingWeb a b t).colourPoint x (crossingColour r C)) p =
      aeval x (colourEval k t r C p) := by
  rw [colourEval, ← AlgHom.comp_apply, comp_aeval]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [aeval_X, aeval_X]
  change elemOn x _ _ = aeval x (elemOn _ _ _)
  exact (congrArg (fun g : Fin (a + b) → K => elemOn g _ _)
    (funext fun i => (aeval_X (R := k) x i).symm)).trans
    (map_elemOn (aeval (R := k) x).toRingHom X _ _).symm

/-- **The ideal of the rows is the kernel at the colourings.** -/
theorem mem_span_rowRight_of_colourEval {k : Type} [Field k] [CharZero k] (t : CrossingState a b)
    {f : MvPolynomial (crossingWeb a b t).Var k}
    (h : ∀ r C, IsCrossingColouring t r C → colourEval k t r C f = 0) :
    f ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)) := by
  obtain ⟨K, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x : Fin (a + b) → K),
      AlgebraicIndependent k x :=
    ⟨FractionRing (MvPolynomial (Fin (a + b)) k), inferInstance, inferInstance, _,
      (algebraicIndependent_X (Fin (a + b)) k).map'
        (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin (a + b)) k)
          (FractionRing (MvPolynomial (Fin (a + b)) k))) (IsFractionRing.injective _ _)⟩
  refine ((crossingWeb a b t).mem_span_rowRight_iff (x := x) (c₀ := crossingColour ∅ ∅) hx
    (crossingRank_outs t) (crossingRank_ins t) (fun s hs => ?_) (fun s hs u hu hne => ?_)
    fun c v hb hc => pairwise_disjoint_crossing_ins t c v hb hc).2 fun c hb hc => ?_
  · rcases (isSource_crossingWeb_iff t s).1 hs with rfl | rfl
    · exact card_leftPigments a b
    · exact card_compl_leftPigments a b
  · rcases (isSource_crossingWeb_iff t s).1 hs with rfl | rfl <;>
      rcases (isSource_crossingWeb_iff t u).1 hu with rfl | rfl <;>
      first
        | exact absurd rfl hne
        | exact disjoint_compl_right
        | exact disjoint_compl_left
  · obtain ⟨hr, e⟩ := exists_eq_crossingColour t c hb hc
    rw [e, aeval_colourPoint_eq, h _ _ hr, map_zero]

/-- The value of a homogeneous polynomial is homogeneous of half the weight. -/
theorem isWeightedHomogeneous_colourEval {k : Type} [CommRing k] (t : CrossingState a b)
    (r C : Finset (Fin (a + b))) {p : MvPolynomial (crossingWeb a b t).Var k} {e : ℤ}
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (colourEval k t r C p) e := by
  refine isWeightedHomogeneous_aeval (fun v => ?_) hp
  have key : ∀ (S : Finset (Fin (a + b))) (j : ℕ), IsWeightedHomogeneous (fun _ => (2 : ℤ))
      (elemOn (X : Fin (a + b) → MvPolynomial (Fin (a + b)) k) S j) (2 * j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rintro (_ | j)
      · simpa using isWeightedHomogeneous_one k _
      · rw [elemOn_eq_zero _ _ (by simp)]
        exact isWeightedHomogeneous_zero k _ _
    | insert i S hi ih =>
      rintro (_ | j)
      · simpa using isWeightedHomogeneous_one k _
      · rw [elemOn_insert _ hi]
        refine (ih (j + 1)).add ?_
        convert (isWeightedHomogeneous_X k (fun _ => (2 : ℤ)) i).mul (ih j) using 1
        push_cast
        ring
  simpa [MarkedWeb.varDegree] using key (crossingColour r C v.1) ((v.2 : ℕ) + 1)

/-- **Exchanged pigments.**  If two colourings differ at each segment by exchanging `z` and `w`
or not at all, their values agree when `z` is set to `w`. -/
theorem rename_colourEval_exchange {k : Type} [CommRing k] {t : CrossingState a b}
    {r C r₁ C₁ : Finset (Fin (a + b))} {z w : Fin (a + b)}
    (h : ∀ s, crossingColour r₁ C₁ s = crossingColour r C s ∨
      (w ∈ crossingColour r C s ∧ z ∉ crossingColour r C s ∧
        crossingColour r₁ C₁ s = insert z ((crossingColour r C s).erase w)) ∨
      (z ∈ crossingColour r C s ∧ w ∉ crossingColour r C s ∧
        crossingColour r₁ C₁ s = insert w ((crossingColour r C s).erase z)))
    (p : MvPolynomial (crossingWeb a b t).Var k) :
    rename (Function.update id z w) (colourEval k t r₁ C₁ p) =
      rename (Function.update id z w) (colourEval k t r C p) := by
  rw [colourEval, colourEval, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  refine congrArg (fun g => aeval g p) (funext fun v => ?_)
  have hstep : ∀ (S : Finset (Fin (a + b))) (z₁ w₁ : Fin (a + b)) (j : ℕ), w₁ ∈ S → z₁ ∉ S →
      Function.update id z w z₁ = Function.update id z w w₁ →
      rename (Function.update id z w) (elemOn X (insert z₁ (S.erase w₁)) j :
          MvPolynomial (Fin (a + b)) k) =
        rename (Function.update id z w) (elemOn X S j) := by
    intro S z₁ w₁ j hw hz e
    rcases j with _ | j
    · simp
    · have hz' : z₁ ∉ S.erase w₁ := fun h' => hz (Finset.mem_of_mem_erase h')
      have hS : elemOn (X : Fin (a + b) → MvPolynomial (Fin (a + b)) k) S (j + 1) =
          elemOn X (S.erase w₁) (j + 1) + X w₁ * elemOn X (S.erase w₁) j := by
        rw [← elemOn_insert _ (Finset.notMem_erase w₁ S), Finset.insert_erase hw]
      rw [hS, elemOn_insert _ hz', map_add, map_add, map_mul, map_mul, rename_X, rename_X, e]
  rcases h v.1 with e | ⟨hw, hz, e⟩ | ⟨hz, hw, e⟩
  · rw [e]
  · rw [e]
    exact hstep _ z w _ hw hz (by
      rw [Function.update_self, Function.update_of_ne (fun h' : w = z => hz (h' ▸ hw))]; rfl)
  · rw [e]
    exact hstep _ w z _ hz hw (by
      rw [Function.update_self, Function.update_of_ne (fun h' : w = z => hw (h' ▸ hz))]; rfl)

/-- Permuted pigments. -/
theorem rename_colourEval_perm {k : Type} [CommRing k] (t : CrossingState a b)
    {σ : Equiv.Perm (Fin (a + b))} (hσ : (leftPigments a b).image σ = leftPigments a b)
    (r C : Finset (Fin (a + b))) (p : MvPolynomial (crossingWeb a b t).Var k) :
    rename σ (colourEval k t r C p) = colourEval k t (r.image σ) (C.image σ) p := by
  have hc : ∀ s, (crossingColour r C s).image σ = crossingColour (r.image σ) (C.image σ) s := by
    have hcompl : ∀ S : Finset (Fin (a + b)), Sᶜ.image σ = (S.image σ)ᶜ := fun S =>
      by simp [Finset.compl_eq_univ_sdiff, Finset.image_sdiff _ _ σ.injective]
    rintro (s | s) <;> fin_cases s <;>
      simp [crossingColour, hσ, hcompl, Finset.image_union, Finset.image_sdiff _ _ σ.injective]
  rw [colourEval, colourEval, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun g => aeval g p) (funext fun v => ?_)
  refine (map_elemOn (rename (R := k) σ).toRingHom X _ _).trans ?_
  refine Eq.trans ?_ (congrArg (fun S => elemOn X S _) (hc v.1))
  refine Eq.trans ?_ (elemOn_image X σ _ σ.injective.injOn _)
  exact congrArg (fun g => elemOn g _ _) (funext fun i => rename_X _ i)

/-- A difference of two pigments is not zero and is not constant. -/
theorem one_le_totalDegree_X_sub_X {k : Type*} [CommRing k] [Nontrivial k] {ι : Type*} {i j : ι}
    (h : i ≠ j) : 1 ≤ (X i - X j : MvPolynomial ι k).totalDegree := by
  classical
  have : Finsupp.single i 1 ∈ (X i - X j : MvPolynomial ι k).support := by
    rw [mem_support_iff, coeff_sub, coeff_X, coeff_X]
    simp [Finsupp.single_left_inj, h.symm]
  simpa using le_totalDegree this

/-- The difference of two pigments divides what their identification kills. -/
theorem X_sub_X_dvd_of_rename_eq_zero {k : Type*} [CommRing k] {ι : Type*} [DecidableEq ι]
    {z w : ι} {P : MvPolynomial ι k} (h : rename (Function.update id z w) P = 0) :
    X z - X w ∣ P := by
  have key : ∀ Q : MvPolynomial ι k, X z - X w ∣ Q - rename (Function.update id z w) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi : X z - X w ∣ (X i : MvPolynomial ι k) - X (Function.update id z w i) := by
        rcases eq_or_ne i z with rfl | hi
        · simp
        · simp [Function.update_of_ne hi]
      have := dvd_add (hp.mul_right (X i))
        (hi.mul_left (rename (Function.update id z w) p))
      rw [map_mul, rename_X]
      convert this using 1
      ring
  simpa [h] using key P

/-- **Vanishing under identifications.**  A polynomial killed by the identifications of the pairs
of two disjoint kinds of pigments is divisible by the product of their differences. -/
theorem prod_dvd_of_rename_eq_zero {k : Type*} [CommRing k] [IsDomain k] {ι : Type*}
    [DecidableEq ι] {Z U : Finset ι} (hZU : Disjoint Z U) (S : Finset (ι × ι))
    (hS : S ⊆ Z ×ˢ U) {P : MvPolynomial ι k}
    (h : ∀ p ∈ S, rename (Function.update id p.1 p.2) P = 0) :
    ∏ p ∈ S, (X p.1 - X p.2) ∣ P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | insert p S hp ih =>
    have hpS := Finset.mem_product.1 (hS (Finset.mem_insert_self p S))
    obtain ⟨Q, rfl⟩ := X_sub_X_dvd_of_rename_eq_zero (h p (Finset.mem_insert_self p S))
    rw [Finset.prod_insert hp]
    refine mul_dvd_mul_left _ (ih (fun q hq => hS (Finset.mem_insert_of_mem hq)) fun q hq => ?_)
    have hqS := Finset.mem_product.1 (hS (Finset.mem_insert_of_mem hq))
    have h0 := h q (Finset.mem_insert_of_mem hq)
    rw [map_mul, map_sub, rename_X, rename_X] at h0
    refine (mul_eq_zero.1 h0).resolve_left fun e => ?_
    have e' : Function.update id q.1 q.2 p.1 = Function.update id q.1 q.2 p.2 :=
      X_injective (sub_eq_zero.1 e)
    have hne : p.2 ≠ q.1 := fun e'' =>
      Finset.disjoint_left.1 hZU (e'' ▸ hqS.1) hpS.2
    rw [Function.update_of_ne hne] at e'
    rcases eq_or_ne p.1 q.1 with e₁ | e₁
    · rw [e₁, Function.update_self, id_eq] at e'
      exact hp ((Prod.ext e₁ e'.symm : p = q) ▸ hq)
    · rw [Function.update_of_ne e₁, id_eq, id_eq] at e'
      exact Finset.disjoint_left.1 hZU hpS.1 (e' ▸ hpS.2)

/-- A product of differences of pigments has at least as large a degree as it has factors. -/
theorem card_le_totalDegree_of_dvd {k : Type*} [CommRing k] [IsDomain k] {ι : Type*}
    [DecidableEq ι] {S : Finset (ι × ι)} (hS : ∀ p ∈ S, p.1 ≠ p.2) {P : MvPolynomial ι k}
    (hP : P ≠ 0) (h : ∏ p ∈ S, (X p.1 - X p.2) ∣ P) : S.card ≤ P.totalDegree := by
  obtain ⟨Q, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)]
  refine le_add_right ?_
  have hne : ∀ p ∈ S, (X p.1 - X p.2 : MvPolynomial ι k) ≠ 0 := fun p hp e =>
    hS p hp (X_injective (sub_eq_zero.1 e))
  clear hP Q
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, totalDegree_mul_of_isDomain (hne p (Finset.mem_insert_self p S))
      (Finset.prod_ne_zero_iff.2 fun q hq => hne q (Finset.mem_insert_of_mem hq)),
      Finset.card_insert_of_notMem hp]
    have h₁ := one_le_totalDegree_X_sub_X (k := k) (hS p (Finset.mem_insert_self p S))
    have h₂ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      fun q hq => hne q (Finset.mem_insert_of_mem hq)
    omega

/-- The degree of a homogeneous polynomial in pigments. -/
theorem two_mul_totalDegree_le {k : Type*} [CommRing k] {ι : Type*} {P : MvPolynomial ι k} {e : ℤ}
    (hP : IsWeightedHomogeneous (fun _ => (2 : ℤ)) P e) (h0 : P ≠ 0) :
    2 * (P.totalDegree : ℤ) = e := by
  obtain ⟨μ, hμ, htot⟩ : ∃ μ ∈ P.support, P.totalDegree = μ.degree :=
    Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.2 h0) _
  have := hP (mem_support_iff.1 hμ)
  rw [htot, ← this, Finsupp.weight_apply, Finsupp.degree_apply]
  simp [Finsupp.sum, Finset.mul_sum, mul_comm]

end FoamCat

end
