import Canon.Lemmas.JacobiDiagram.Degree
import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed

/-!
# The grading of the space of Jacobi diagrams with trivial dashed circles

A trivial dashed circle has no vertex, so the degree of a Jacobi diagram with `c` trivial dashed
circles is the degree of the diagram. The relators of `CircledJacobiSpace R X Y` are the relators
of the space of Jacobi diagrams beside a fixed number of circles, so the part of degree `n` of a
relator is the relator or zero. Hence taking the part of degree `n` descends to an endomorphism
of `CircledJacobiSpace R X Y`, the projection onto `CircledJacobiSpace.gradedPart R X Y n`.
These projections are orthogonal idempotents; the graded parts are independent and span the
space, which is their internal direct sum.
-/

noncomputable section

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*} (R : Type*) [CommRing R]

/-- The part of degree `n` of a formal combination of Jacobi diagrams with trivial dashed
circles: the diagrams of degree `n` keep their coefficients, whatever their number of circles,
and the other diagrams are dropped. -/
def circledDegreePart (n : ℕ) :
    (JacobiDiagram X Y × ℕ →₀ R) →ₗ[R] JacobiDiagram X Y × ℕ →₀ R :=
  Finsupp.linearCombination R fun p => if p.1.degree = n then Finsupp.single p 1 else 0

/-- The part of degree `n` of a diagram with `c` circles is itself if the diagram has degree
`n`, and zero if not. -/
theorem circledDegreePart_single (n : ℕ) (D : JacobiDiagram X Y) (c : ℕ) :
    circledDegreePart R n (Finsupp.single (D, c) 1) =
      if D.degree = n then Finsupp.single (D, c) 1 else 0 := by
  rw [circledDegreePart, Finsupp.linearCombination_single, one_smul]

/-- Taking the part of degree `n` commutes with adding `c` trivial dashed circles to every
diagram of a formal combination. -/
theorem circledDegreePart_mapDomain (n c : ℕ) (r : JacobiDiagram X Y →₀ R) :
    circledDegreePart R n (r.mapDomain (·, c)) = (degreePart R n r).mapDomain (·, c) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, map_add, Finsupp.mapDomain_add]
  | single D a =>
    rw [Finsupp.mapDomain_single, circledDegreePart, degreePart,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    split_ifs
    · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    · rw [smul_zero, smul_zero, Finsupp.mapDomain_zero]

/-- Taking the part of degree `n` keeps the span of the relators of the space of Jacobi diagrams
with trivial dashed circles. -/
theorem span_circledRelator_le_comap_circledDegreePart (n : ℕ) :
    Submodule.span R {x : JacobiDiagram X Y × ℕ →₀ R |
        ∃ r c, Relator R true r ∧ x = r.mapDomain (·, c)} ≤
      (Submodule.span R {x : JacobiDiagram X Y × ℕ →₀ R |
        ∃ r c, Relator R true r ∧ x = r.mapDomain (·, c)}).comap (circledDegreePart R n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, c, hr, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, circledDegreePart_mapDomain]
  rcases Relator.degreePart_eq_self_or_eq_zero hr n with h | h
  · rw [h]
    exact Submodule.subset_span ⟨r, c, hr, rfl⟩
  · rw [h, Finsupp.mapDomain_zero]
    exact Submodule.zero_mem _

end JacobiDiagram

namespace CircledJacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

/-- The projection of the space of Jacobi diagrams with trivial dashed circles onto its part of
degree `n`: the class of a diagram of degree `n` with any number of circles is kept and the
class of a diagram of another degree goes to zero. -/
def degreeProjection (n : ℕ) : CircledJacobiSpace R X Y →ₗ[R] CircledJacobiSpace R X Y :=
  Submodule.mapQ _ _ (JacobiDiagram.circledDegreePart R n)
    (JacobiDiagram.span_circledRelator_le_comap_circledDegreePart R n)

variable {R X Y}

/-- The projection onto the part of degree `n` keeps a diagram of degree `n` with `c` circles
and kills a diagram of another degree. -/
theorem degreeProjection_diagram (n : ℕ) (D : JacobiDiagram X Y) (c : ℕ) :
    degreeProjection R X Y n (diagram R D c) = if D.degree = n then diagram R D c else 0 := by
  rw [diagram, degreeProjection, Submodule.mapQ_apply, JacobiDiagram.circledDegreePart_single]
  split_ifs
  · rfl
  · rfl

/-- A diagram with `c` trivial dashed circles lies in the graded part of the degree of the
diagram. -/
theorem diagram_mem_gradedPart (D : JacobiDiagram X Y) (c : ℕ) :
    diagram R D c ∈ gradedPart R X Y D.degree :=
  Submodule.subset_span ⟨D, c, rfl, rfl⟩

/-- On the part of degree `m` the projection onto the part of degree `n` is the identity if
`m = n` and zero if not. -/
theorem degreeProjection_of_mem {m : ℕ} {x : CircledJacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y m) (n : ℕ) :
    degreeProjection R X Y n x = if m = n then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, c, hD, rfl⟩ := hx
    rw [degreeProjection_diagram, hD]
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
theorem degreeProjection_of_mem_self {n : ℕ} {x : CircledJacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y n) : degreeProjection R X Y n x = x := by
  rw [degreeProjection_of_mem hx, if_pos rfl]

/-- The projection onto the part of degree `n` kills the part of any other degree. -/
theorem degreeProjection_of_mem_of_ne {m n : ℕ} (h : m ≠ n) {x : CircledJacobiSpace R X Y}
    (hx : x ∈ gradedPart R X Y m) : degreeProjection R X Y n x = 0 := by
  rw [degreeProjection_of_mem hx, if_neg h]

/-- Every element of the space is a combination of diagrams with circles: a property that holds
for them, for zero and for sums and scalar multiples of elements that have it holds for every
element. -/
theorem induction_on {p : CircledJacobiSpace R X Y → Prop} (x : CircledJacobiSpace R X Y)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (a : R) x, p x → p (a • x))
    (diagram : ∀ D c, p (diagram R D c)) : p x := by
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => exact zero
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add]
      exact add _ _ hf hg
    | single p a =>
      have h : (Finsupp.single p a : JacobiDiagram X Y × ℕ →₀ R) = a • Finsupp.single p 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, Submodule.Quotient.mk_smul]
      exact smul a _ (diagram p.1 p.2)

/-- The projection onto the part of degree `n` takes its values in the part of degree `n`. -/
theorem degreeProjection_mem (n : ℕ) (x : CircledJacobiSpace R X Y) :
    degreeProjection R X Y n x ∈ gradedPart R X Y n := by
  induction x using induction_on with
  | zero => exact (map_zero (degreeProjection R X Y n)).symm ▸ Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ a hx
  | diagram D c =>
    rw [degreeProjection_diagram]
    split_ifs with hD
    · exact hD ▸ diagram_mem_gradedPart D c
    · exact Submodule.zero_mem _

/-- A diagram with `c` trivial dashed circles lies in the part of degree `n` exactly when the
diagram has degree `n` or its class is zero: the circles do not count. -/
theorem diagram_mem_gradedPart_iff (n : ℕ) (D : JacobiDiagram X Y) (c : ℕ) :
    diagram R D c ∈ gradedPart R X Y n ↔ D.degree = n ∨ diagram R D c = 0 := by
  constructor
  · intro h
    by_cases hD : D.degree = n
    · exact Or.inl hD
    · have h1 := degreeProjection_of_mem_self h
      rw [degreeProjection_diagram, if_neg hD] at h1
      exact Or.inr h1.symm
  · rintro (h | h)
    · exact h ▸ diagram_mem_gradedPart D c
    · rw [h]
      exact Submodule.zero_mem _

variable (R X Y)

/-- The parts of two different degrees meet in zero only. -/
theorem gradedPart_inf_gradedPart {m n : ℕ} (h : m ≠ n) :
    gradedPart R X Y m ⊓ gradedPart R X Y n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [← degreeProjection_of_mem_self hx.2, degreeProjection_of_mem_of_ne h hx.1]

/-- The graded parts of the space of Jacobi diagrams with trivial dashed circles are
independent: each meets the span of the others in zero only. -/
theorem iSupIndep_gradedPart : iSupIndep (gradedPart R X Y) := by
  intro n
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hle : (⨆ (m : ℕ) (_ : m ≠ n), gradedPart R X Y m) ≤
      LinearMap.ker (degreeProjection R X Y n) :=
    iSup₂_le fun m hm y hy => LinearMap.mem_ker.2 (degreeProjection_of_mem_of_ne hm hy)
  rw [← degreeProjection_of_mem_self hx]
  exact LinearMap.mem_ker.1 (hle hx')

/-- The graded parts span the space of Jacobi diagrams with trivial dashed circles. -/
theorem iSup_gradedPart : ⨆ n, gradedPart R X Y n = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  induction x using induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | smul a x hx => exact Submodule.smul_mem _ a hx
  | diagram D c => exact Submodule.mem_iSup_of_mem D.degree (diagram_mem_gradedPart D c)

/-- The space of Jacobi diagrams with trivial dashed circles is the internal direct sum of its
graded parts. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (gradedPart R X Y) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_gradedPart R X Y)
    (iSup_gradedPart R X Y)

variable {R X Y}

/-- A sum of elements of the graded parts of different degrees is zero only if every summand
is zero. -/
theorem eq_zero_of_sum_eq_zero {s : Finset ℕ} {y : ℕ → CircledJacobiSpace R X Y}
    (hy : ∀ m ∈ s, y m ∈ gradedPart R X Y m) (h : ∑ m ∈ s, y m = 0) {n : ℕ} (hn : n ∈ s) :
    y n = 0 := by
  have h1 := congrArg (degreeProjection R X Y n) h
  rwa [map_sum, Finset.sum_congr rfl fun m hm => degreeProjection_of_mem (hy m hm) n,
    Finset.sum_ite_eq', if_pos hn, map_zero] at h1

variable (R X Y)

/-- Forgetting the trivial dashed circles: the linear map to the space of Jacobi diagrams that
sends a diagram with `c` circles to the diagram. -/
def forgetCircles : CircledJacobiSpace R X Y →ₗ[R] JacobiSpace R X Y :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R Prod.fst) (Submodule.span_le.2 (by
    rintro _ ⟨r, c, hr, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Finsupp.lmapDomain_apply,
      ← Finsupp.mapDomain_comp, show (Prod.fst ∘ fun D : JacobiDiagram X Y => (D, c)) = id from rfl,
      Finsupp.mapDomain_id]
    exact Submodule.subset_span hr))

variable {R X Y}

/-- Forgetting the circles of a diagram with `c` circles leaves the class of the diagram. -/
theorem forgetCircles_diagram (D : JacobiDiagram X Y) (c : ℕ) :
    forgetCircles R X Y (diagram R D c) = Submodule.Quotient.mk (.single D 1) := by
  rw [diagram, forgetCircles, Submodule.mapQ_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- A diagram whose class in the space of Jacobi diagrams is not zero is not zero beside any
number of trivial dashed circles. -/
theorem diagram_ne_zero {D : JacobiDiagram X Y}
    (h : (Submodule.Quotient.mk (.single D 1) : JacobiSpace R X Y) ≠ 0) (c : ℕ) :
    diagram R D c ≠ 0 := fun h0 =>
  h (by rw [← forgetCircles_diagram D c, h0, map_zero])

end CircledJacobiSpace
