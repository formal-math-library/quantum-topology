import Canon.Lemmas.JacobiDiagram.ClosedCount

/-!
# The grading of the space of Jacobi diagrams by the degree

The degree of a Jacobi diagram is kept by isomorphisms and by the antisymmetry, IHX and STU
relations: the part of degree `n` of a relator is the relator or zero. Hence taking the part of
degree `n` of a formal combination of diagrams descends to an endomorphism of
`JacobiSpace R X Y`, the projection onto `JacobiSpace.gradedPart R X Y n`. These projections are
orthogonal idempotents; the graded parts are independent and span the space, which is their
internal direct sum; an element is determined by its components, which are zero for almost all
degrees and give an injective linear map into the degree completion.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- A transposition of two half-edges at trivalent vertices keeps the kind of every half-edge,
for any decision procedure of equality (the relations of Jacobi diagrams use the classical
one). -/
theorem isInner_swap_inner (inst : DecidableEq (HalfEdge X Y)) (v w : ℕ) (k l : Fin 3)
    (e : HalfEdge X Y) :
    (@Equiv.swap _ inst (.inner v k) (.inner w l) e).isInner = e.isInner := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    rfl
  · rw [h2]
    rfl
  · rfl

/-- The two diagrams of the antisymmetry relation have the same degree. -/
theorem IsAS.degree_eq {D D' : JacobiDiagram X Y} (h : IsAS D D') : D'.degree = D.degree := by
  obtain ⟨v, -, hσ⟩ := h
  have hc := hσ.card_eq (isInner_swap_inner _ v v 1 2)
  rw [degree_eq_innerCard_outerCard, degree_eq_innerCard_outerCard, hc.1, hc.2]

/-- The three diagrams of the IHX relation have the same degree. -/
theorem IsIHX.degree_eq {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₂.degree = D₁.degree ∧ D₃.degree = D₁.degree := by
  obtain ⟨u, w, -, -, h₁₂, h₂₃⟩ := h
  have hτ : ∀ (inst : DecidableEq (HalfEdge X Y)) (e : HalfEdge X Y),
      ((@Equiv.swap _ inst (.inner u 1) (.inner u 2) * @Equiv.swap _ inst (.inner u 2)
        (.inner w 1)) e).isInner = e.isInner := fun inst e => by
    rw [Equiv.Perm.mul_apply, isInner_swap_inner, isInner_swap_inner]
  have h₂ := h₁₂.card_eq (hτ _)
  have h₃ := h₂₃.card_eq (hτ _)
  simp only [degree_eq_innerCard_outerCard, h₃.1, h₃.2, h₂.1, h₂.2, and_self]

variable (R : Type*) [CommRing R]

/-- The part of degree `n` of a formal combination of Jacobi diagrams: the diagrams of degree
`n` keep their coefficients and the other diagrams are dropped. -/
def degreePart (n : ℕ) : (JacobiDiagram X Y →₀ R) →ₗ[R] JacobiDiagram X Y →₀ R :=
  Finsupp.linearCombination R fun D => if D.degree = n then Finsupp.single D 1 else 0

/-- The part of degree `n` of a diagram is the diagram if its degree is `n`, and zero if not. -/
theorem degreePart_single (n : ℕ) (D : JacobiDiagram X Y) :
    degreePart R n (Finsupp.single D 1) = if D.degree = n then Finsupp.single D 1 else 0 := by
  rw [degreePart, Finsupp.linearCombination_single, one_smul]

variable {R}

/-- The part of degree `n` of a relator of the space of Jacobi diagrams, with or without the
antisymmetry and IHX relations, is the relator or zero. -/
theorem Relator.degreePart_eq_self_or_eq_zero {b : Bool} {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R b r) (n : ℕ) : degreePart R n r = r ∨ degreePart R n r = 0 := by
  cases hr with
  | @iso D D' h =>
    simp only [map_sub, degreePart_single, h.degree_eq]
    by_cases hn : D.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, sub_self])
  | @as D D' _ h =>
    simp only [map_add, degreePart_single, h.degree_eq]
    by_cases hn : D.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, add_zero])
  | @ihx D₁ D₂ D₃ _ h =>
    simp only [map_add, degreePart_single, h.degree_eq.1, h.degree_eq.2]
    by_cases hn : D₁.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, if_neg hn, add_zero, add_zero])
  | @stu S T U h =>
    simp only [map_add, map_sub, degreePart_single, h.degree_eq.1, h.degree_eq.2]
    by_cases hn : S.degree = n
    · exact Or.inl (by rw [if_pos hn, if_pos hn, if_pos hn])
    · exact Or.inr (by rw [if_neg hn, if_neg hn, if_neg hn, sub_self, zero_add])

variable (R)

/-- Taking the part of degree `n` keeps the span of the relators of the space of Jacobi
diagrams. -/
theorem span_relator_le_comap_degreePart (n : ℕ) :
    Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r} ≤
      (Submodule.span R {r : JacobiDiagram X Y →₀ R | Relator R true r}).comap
        (degreePart R n) := by
  refine Submodule.span_le.2 fun r hr => ?_
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases Relator.degreePart_eq_self_or_eq_zero hr n with h | h
  · rw [h]
    exact Submodule.subset_span hr
  · rw [h]
    exact Submodule.zero_mem _

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

/-- The projection of the space of Jacobi diagrams onto its part of degree `n`: the class of a
diagram of degree `n` is kept and the class of a diagram of another degree goes to zero. -/
def degreeProjection (n : ℕ) : JacobiSpace R X Y →ₗ[R] JacobiSpace R X Y :=
  Submodule.mapQ _ _ (JacobiDiagram.degreePart R n)
    (JacobiDiagram.span_relator_le_comap_degreePart R n)

variable {R X Y}

/-- The projection onto the part of degree `n` keeps the class of a diagram of degree `n` and
kills the class of a diagram of another degree. -/
theorem degreeProjection_mk (n : ℕ) (D : JacobiDiagram X Y) :
    degreeProjection R X Y n (Submodule.Quotient.mk (.single D 1)) =
      if D.degree = n then Submodule.Quotient.mk (.single D 1) else 0 := by
  rw [degreeProjection, Submodule.mapQ_apply, JacobiDiagram.degreePart_single]
  split_ifs
  · rfl
  · rfl

/-- The class of a diagram lies in the graded part of its degree. -/
theorem mk_mem_gradedPart (D : JacobiDiagram X Y) :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) ∈ gradedPart R X Y D.degree :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- On the part of degree `m` the projection onto the part of degree `n` is the identity if
`m = n` and zero if not. -/
theorem degreeProjection_of_mem {m : ℕ} {x : JacobiSpace R X Y} (hx : x ∈ gradedPart R X Y m)
    (n : ℕ) : degreeProjection R X Y n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degreeProjection_mk, show D.degree = m from hD]
  | zero => rw [map_zero, ite_self]
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
    split_ifs
    · rfl
    · rw [add_zero]
  | smul a x _ hx =>
    rw [map_smul, hx]
    split_ifs
    · rfl
    · rw [smul_zero]

/-- The projection onto the part of degree `n` fixes the part of degree `n`. -/
theorem degreeProjection_of_mem_self {n : ℕ} {x : JacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y n) : degreeProjection R X Y n x = x := by
  rw [degreeProjection_of_mem hx, if_pos rfl]

/-- The projection onto the part of degree `n` kills the part of any other degree. -/
theorem degreeProjection_of_mem_of_ne {m n : ℕ} (h : m ≠ n) {x : JacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y m) : degreeProjection R X Y n x = 0 := by
  rw [degreeProjection_of_mem hx, if_neg h]

/-- The projection onto the part of degree `n` takes its values in the part of degree `n`. -/
theorem degreeProjection_mem (n : ℕ) (x : JacobiSpace R X Y) :
    degreeProjection R X Y n x ∈ gradedPart R X Y n := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => exact (map_zero (degreeProjection R X Y n)).symm ▸ Submodule.zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add]
      exact Submodule.add_mem _ hf hg
    | single D a =>
      have h : (Finsupp.single D a : JacobiDiagram X Y →₀ R) = a • Finsupp.single D 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, Submodule.Quotient.mk_smul, map_smul, degreeProjection_mk]
      refine Submodule.smul_mem _ a ?_
      split_ifs with hD
      · exact hD ▸ mk_mem_gradedPart D
      · exact Submodule.zero_mem _

variable (R X Y)

/-- The image of the projection onto the part of degree `n` is the part of degree `n`. -/
theorem range_degreeProjection (n : ℕ) :
    LinearMap.range (degreeProjection R X Y n) = gradedPart R X Y n := by
  refine le_antisymm ?_ fun x hx => ⟨x, degreeProjection_of_mem_self hx⟩
  rintro _ ⟨x, rfl⟩
  exact degreeProjection_mem n x

variable {R X Y}

/-- The projections onto the graded parts are orthogonal idempotents. -/
theorem degreeProjection_degreeProjection (m n : ℕ) (x : JacobiSpace R X Y) :
    degreeProjection R X Y n (degreeProjection R X Y m x) =
      if m = n then degreeProjection R X Y m x else 0 :=
  degreeProjection_of_mem (degreeProjection_mem m x) n

/-- The class of a diagram lies in the part of degree `n` exactly when the diagram has degree
`n` or its class is zero. -/
theorem mk_mem_gradedPart_iff (n : ℕ) (D : JacobiDiagram X Y) :
    (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) ∈ gradedPart R X Y n ↔
      D.degree = n ∨ (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) = 0 := by
  constructor
  · intro h
    by_cases hD : D.degree = n
    · exact Or.inl hD
    · have h1 := degreeProjection_of_mem_self h
      rw [degreeProjection_mk, if_neg hD] at h1
      exact Or.inr h1.symm
  · rintro (h | h)
    · exact h ▸ mk_mem_gradedPart D
    · rw [h]
      exact Submodule.zero_mem _

variable (R X Y)

/-- The parts of two different degrees meet in zero only. -/
theorem gradedPart_inf_gradedPart {m n : ℕ} (h : m ≠ n) :
    gradedPart R X Y m ⊓ gradedPart R X Y n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [← degreeProjection_of_mem_self hx.2, degreeProjection_of_mem_of_ne h hx.1]

/-- The graded parts of the space of Jacobi diagrams are independent: each meets the span of
the others in zero only. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart R X Y) := by
  intro n
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hle : (⨆ (m : ℕ) (_ : m ≠ n), gradedPart R X Y m) ≤
      LinearMap.ker (degreeProjection R X Y n) :=
    iSup₂_le fun m hm y hy => LinearMap.mem_ker.2 (degreeProjection_of_mem_of_ne hm hy)
  rw [← degreeProjection_of_mem_self hx]
  exact LinearMap.mem_ker.1 (hle hx')

/-- The graded parts span the space of Jacobi diagrams. -/
theorem iSup_gradedPart : ⨆ n, gradedPart R X Y n = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hf hg
    | single D a =>
      have h : (Finsupp.single D a : JacobiDiagram X Y →₀ R) = a • Finsupp.single D 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ a
        (Submodule.mem_iSup_of_mem D.degree (mk_mem_gradedPart D))

/-- The space of Jacobi diagrams is the internal direct sum of its graded parts. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (gradedPart R X Y) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_gradedPart R X Y)
    (iSup_gradedPart R X Y)

variable {R X Y}

/-- The component of degree `n` of a finite sum of homogeneous elements of different degrees
is the summand of degree `n`. -/
theorem degreeProjection_sum (s : Finset ℕ) (y : ℕ → JacobiSpace R X Y)
    (hy : ∀ m ∈ s, y m ∈ gradedPart R X Y m) (n : ℕ) :
    degreeProjection R X Y n (∑ m ∈ s, y m) = if n ∈ s then y n else 0 := by
  rw [map_sum, Finset.sum_congr rfl fun m hm => degreeProjection_of_mem (hy m hm) n,
    Finset.sum_ite_eq']

/-- An element of the space of Jacobi diagrams has only finitely many components that are not
zero. -/
theorem finite_setOf_degreeProjection_ne_zero (x : JacobiSpace R X Y) :
    {n : ℕ | degreeProjection R X Y n x ≠ 0}.Finite := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    refine (f.support.image JacobiDiagram.degree).finite_toSet.subset fun n hn => ?_
    by_contra hmem
    refine hn ?_
    have h0 : JacobiDiagram.degreePart R n f = 0 := by
      rw [JacobiDiagram.degreePart, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun D hD => ?_
      rw [if_neg fun h => hmem (Finset.mem_coe.2 (Finset.mem_image.2 ⟨D, hD, h⟩)), smul_zero]
    rw [degreeProjection, Submodule.mapQ_apply, h0, Submodule.Quotient.mk_zero]

/-- An element of the space of Jacobi diagrams is the sum of its components. -/
theorem finsum_degreeProjection (x : JacobiSpace R X Y) :
    ∑ᶠ n, degreeProjection R X Y n x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => simp only [Submodule.Quotient.mk_zero, map_zero, finsum_zero]
    | add f g hf hg =>
      simp only [Submodule.Quotient.mk_add, map_add]
      rw [finsum_add_distrib (finite_setOf_degreeProjection_ne_zero _)
        (finite_setOf_degreeProjection_ne_zero _), hf, hg]
    | single D a =>
      have h : (Finsupp.single D a : JacobiDiagram X Y →₀ R) = a • Finsupp.single D 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, Submodule.Quotient.mk_smul]
      simp only [map_smul, degreeProjection_mk]
      rw [finsum_eq_single _ D.degree fun n hn => by rw [if_neg hn.symm, smul_zero], if_pos rfl]

/-- Two elements of the space of Jacobi diagrams with the same components are equal. -/
theorem eq_of_degreeProjection_eq {x y : JacobiSpace R X Y}
    (h : ∀ n, degreeProjection R X Y n x = degreeProjection R X Y n y) : x = y := by
  rw [← finsum_degreeProjection x, ← finsum_degreeProjection y]
  exact finsum_congr h

variable (R X Y)

/-- The components of an element of the space of Jacobi diagrams, as an element of the degree
completion. -/
def toCompletion : JacobiSpace R X Y →ₗ[R] Completion R X Y :=
  LinearMap.pi fun n => (degreeProjection R X Y n).codRestrict (gradedPart R X Y n)
    (degreeProjection_mem n)

variable {R X Y}

/-- The component of degree `n` of the image in the completion is the projection onto the part
of degree `n`. -/
theorem toCompletion_apply (x : JacobiSpace R X Y) (n : ℕ) :
    (toCompletion R X Y x n : JacobiSpace R X Y) = degreeProjection R X Y n x :=
  rfl

variable (R X Y)

/-- The space of Jacobi diagrams embeds into its degree completion. -/
theorem toCompletion_injective : Function.Injective (toCompletion R X Y) := fun x y h =>
  eq_of_degreeProjection_eq fun n => by
    rw [← toCompletion_apply, ← toCompletion_apply, h]

end JacobiSpace
