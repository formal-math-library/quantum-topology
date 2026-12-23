import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.DirectSum.Internal

/-!
# Graded modules cut out by homogeneous idempotent matrices

Let `A` be a `ℤ`-graded ring with grading `𝒜`.  For a finite index type `ι`, integers
`d i` (`i : ι`) and a matrix `p : Matrix ι ι A` the left `A`-module
`IdemModule.carrier p = {v : ι → A | v ᵥ* p = v}` of row vectors fixed by `p` is, when `p` is
idempotent, the direct summand `(⨁ A{d i}) p` of a free module.  When moreover
`p i j ∈ 𝒜 (d i - d j)` it is a graded submodule for the grading in which `v` has degree `m`
when `v i ∈ 𝒜 (m - d i)` for all `i` (the generator of the `i`-th summand sits in degree `d i`).

This file shows that these modules are finitely generated, projective and graded, and that
every finitely generated graded projective module is of this form.
-/

open DirectSum Matrix

namespace IdemModule

section Internal

variable {κ M : Type*} [DecidableEq κ] [AddCommGroup M]

/-- A family of additive subgroups `ℳ` of `M` is an internal direct sum decomposition as soon as
there are additive projections `π i` onto the `ℳ i` that vanish on the other pieces and that
recover every element as a finite sum. -/
theorem isInternal_of_proj (ℳ : κ → AddSubgroup M) (π : κ → M →+ M)
    (hmem : ∀ i x, π i x ∈ ℳ i) (hsame : ∀ i, ∀ x ∈ ℳ i, π i x = x)
    (hne : ∀ i j, i ≠ j → ∀ x ∈ ℳ i, π j x = 0)
    (hfin : ∀ x, ∃ s : Finset κ, ∑ i ∈ s, π i x = x) : DirectSum.IsInternal ℳ := by
  have key : ∀ (y : ⨁ i, ℳ i) (j : κ), π j (DirectSum.coeAddMonoidHom ℳ y) = (y j : M) := by
    intro y j
    induction y using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases h : i = j
      · subst h
        rw [hsame i x x.2, DirectSum.of_eq_same]
      · rw [hne i j h x x.2, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
        rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, DirectSum.add_apply]
      rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    ext j
    rw [← key y j, hy, map_zero]
    rfl
  · intro x
    obtain ⟨s, hs⟩ := hfin x
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => ℳ i) i ⟨π i x, hmem i x⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact hs

end Internal

section Defs

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' ι'' : Type*}

/-- The matrix `u` is homogeneous of degree zero from the shifts `d` to the shifts `d'`: its
entry `u i j` lies in `𝒜 (d i - d' j)`.  Right multiplication by such a matrix sends row vectors
of degree `m` for `d` to row vectors of degree `m` for `d'`. -/
def IsHomog (d : ι → ℤ) (d' : ι' → ℤ) (u : Matrix ι ι' A) : Prop :=
  ∀ i j, u i j ∈ 𝒜 (d i - d' j)

variable [Fintype ι] [Fintype ι']

/-- The left `A`-module of row vectors `v` with `v ᵥ* p = v`.  For an idempotent matrix `p` this
is the image of right multiplication by `p` on the free module `ι → A`. -/
def carrier (p : Matrix ι ι A) : Submodule A (ι → A) where
  carrier := {v | v ᵥ* p = v}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.add_vecMul, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [Matrix.smul_vecMul, hv]

theorem mem_carrier {p : Matrix ι ι A} {v : ι → A} : v ∈ carrier p ↔ v ᵥ* p = v := Iff.rfl

/-- The degree `m` part of `carrier p` for the shifts `d`: the vectors `v` with
`v i ∈ 𝒜 (m - d i)` for all `i`, so that the `i`-th basis vector has degree `d i`. -/
def piece (d : ι → ℤ) (p : Matrix ι ι A) (m : ℤ) : AddSubgroup (carrier p) where
  carrier := {v | ∀ i, (v : ι → A) i ∈ 𝒜 (m - d i)}
  add_mem' := fun ha hb i => add_mem (ha i) (hb i)
  zero_mem' := fun _ => zero_mem _
  neg_mem' := fun ha i => neg_mem (ha i)

theorem mem_piece {d : ι → ℤ} {p : Matrix ι ι A} {m : ℤ} {v : carrier p} :
    v ∈ piece 𝒜 d p m ↔ ∀ i, (v : ι → A) i ∈ 𝒜 (m - d i) := Iff.rfl

end Defs

section Graded

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
  [GradedRing 𝒜]
variable {ι ι' : Type*}

/-- The degree `m` component of a row vector for the shifts `d`: the `i`-th entry is replaced by
its component of degree `m - d i`. -/
def comp (d : ι → ℤ) (m : ℤ) : (ι → A) →+ (ι → A) where
  toFun v i := GradedRing.proj 𝒜 (m - d i) (v i)
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

theorem comp_apply (d : ι → ℤ) (m : ℤ) (v : ι → A) (i : ι) :
    comp 𝒜 d m v i = (decompose 𝒜 (v i) (m - d i) : A) := rfl

theorem comp_mem (d : ι → ℤ) (m : ℤ) (v : ι → A) (i : ι) : comp 𝒜 d m v i ∈ 𝒜 (m - d i) :=
  SetLike.coe_mem _

theorem comp_of_mem {d : ι → ℤ} {m : ℤ} {v : ι → A} (hv : ∀ i, v i ∈ 𝒜 (m - d i)) :
    comp 𝒜 d m v = v := by
  ext i
  rw [comp_apply, decompose_of_mem_same 𝒜 (hv i)]

theorem comp_of_mem_ne {d : ι → ℤ} {m m' : ℤ} {v : ι → A} (hv : ∀ i, v i ∈ 𝒜 (m - d i))
    (h : m ≠ m') : comp 𝒜 d m' v = 0 := by
  ext i
  rw [comp_apply, decompose_of_mem_ne 𝒜 (hv i) (by omega)]
  rfl

variable [Fintype ι] [Fintype ι']

omit [Fintype ι'] in
/-- Taking components commutes with right multiplication by a homogeneous matrix. -/
theorem comp_vecMul {d : ι → ℤ} {d' : ι' → ℤ} {u : Matrix ι ι' A} (hu : IsHomog 𝒜 d d' u) (m : ℤ)
    (v : ι → A) : comp 𝒜 d' m (v ᵥ* u) = comp 𝒜 d m v ᵥ* u := by
  ext j
  change GradedRing.proj 𝒜 (m - d' j) (∑ i, v i * u i j) =
    ∑ i, GradedRing.proj 𝒜 (m - d i) (v i) * u i j
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : m - d' j = (m - d i) + (d i - d' j) := by ring
  rw [h, GradedRing.proj_apply, GradedRing.proj_apply,
    coe_decompose_mul_add_of_right_mem 𝒜 (hu i j)]

omit [Fintype ι] in
/-- Taking components commutes with multiplication by a homogeneous scalar, up to the shift of
degree. -/
theorem comp_smul (d : ι → ℤ) {l : ℤ} {a : A} (ha : a ∈ 𝒜 l) (m : ℤ) (v : ι → A) :
    comp 𝒜 d (l + m) (a • v) = a • comp 𝒜 d m v := by
  ext i
  simp only [comp_apply, Pi.smul_apply, smul_eq_mul]
  have h : l + m - d i = l + (m - d i) := by ring
  rw [h, coe_decompose_mul_add_of_left_mem 𝒜 ha]

/-- Every row vector is the sum of its components over a suitable finite set of degrees. -/
theorem exists_sum_comp (d : ι → ℤ) (v : ι → A) :
    ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ m ∈ t, comp 𝒜 d m v = v := by
  classical
  refine ⟨Finset.univ.biUnion fun i => ((decompose 𝒜 (v i)).support).image (· + d i), ?_⟩
  intro t ht
  ext i
  rw [Finset.sum_apply]
  simp only [comp_apply]
  have hsub : ((decompose 𝒜 (v i)).support).image (· + d i) ⊆ t :=
    (Finset.subset_biUnion_of_mem (fun i => ((decompose 𝒜 (v i)).support).image (· + d i))
      (Finset.mem_univ i)).trans ht
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (DirectSum.sum_support_decompose 𝒜 (v i))
    rw [add_sub_cancel_right]
  · intro m _ hm
    by_contra hne
    apply hm
    rw [Finset.mem_image]
    refine ⟨m - d i, ?_, by ring⟩
    rw [DFinsupp.mem_support_toFun]
    intro h0
    apply hne
    rw [h0]
    rfl

variable {𝒜}

/-- The component maps preserve the module cut out by a homogeneous matrix. -/
def proj {d : ι → ℤ} {p : Matrix ι ι A} (hp : IsHomog 𝒜 d d p) (m : ℤ) :
    carrier p →+ carrier p where
  toFun v := ⟨comp 𝒜 d m v, by
    rw [mem_carrier, ← comp_vecMul 𝒜 hp, mem_carrier.1 v.2]⟩
  map_zero' := by ext : 1; simp
  map_add' v w := by ext : 1; simp

theorem coe_proj {d : ι → ℤ} {p : Matrix ι ι A} (hp : IsHomog 𝒜 d d p) (m : ℤ) (v : carrier p) :
    (proj hp m v : ι → A) = comp 𝒜 d m v := rfl

/-- The pieces `piece 𝒜 d p m` form an internal direct sum decomposition of `carrier p` when `p`
is homogeneous for the shifts `d`. -/
theorem isInternal {d : ι → ℤ} {p : Matrix ι ι A} (hp : IsHomog 𝒜 d d p) :
    DirectSum.IsInternal (piece 𝒜 d p) := by
  refine isInternal_of_proj (piece 𝒜 d p) (proj hp) ?_ ?_ ?_ ?_
  · intro m v i
    exact comp_mem 𝒜 d m v i
  · intro m v hv
    ext : 1
    exact comp_of_mem 𝒜 hv
  · intro m m' hne v hv
    ext : 1
    exact comp_of_mem_ne 𝒜 hv hne
  · intro v
    obtain ⟨s, hs⟩ := exists_sum_comp 𝒜 d (v : ι → A)
    refine ⟨s, ?_⟩
    ext : 1
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hs s (Finset.Subset.refl s)

/-- The decomposition of `carrier p` into its pieces. -/
@[instance_reducible]
noncomputable def decomposition {d : ι → ℤ} {p : Matrix ι ι A} (hp : IsHomog 𝒜 d d p) :
    DirectSum.Decomposition (piece 𝒜 d p) :=
  (isInternal hp).chooseDecomposition

/-- Multiplication by a scalar of degree `l` raises the degree of a vector by `l`. -/
theorem gradedSMul (d : ι → ℤ) (p : Matrix ι ι A) : SetLike.GradedSMul 𝒜 (piece 𝒜 d p) where
  smul_mem := by
    intro l m a v ha hv i
    have h : l + m - d i = l + (m - d i) := by ring
    change a * (v : ι → A) i ∈ 𝒜 (l + m - d i)
    rw [h]
    exact SetLike.mul_mem_graded ha (hv i)

end Graded

section FiniteProjective

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι]

/-- Right multiplication by an idempotent matrix `p`, as a map from the free module onto
`carrier p`. -/
def toCarrier {p : Matrix ι ι A} (hp : p * p = p) : (ι → A) →ₗ[A] carrier p where
  toFun v := ⟨v ᵥ* p, by rw [mem_carrier, Matrix.vecMul_vecMul, hp]⟩
  map_add' v w := by ext : 1; exact Matrix.add_vecMul _ _ _
  map_smul' c v := by ext : 1; exact Matrix.smul_vecMul _ _ _

theorem coe_toCarrier {p : Matrix ι ι A} (hp : p * p = p) (v : ι → A) :
    (toCarrier hp v : ι → A) = v ᵥ* p := rfl

theorem toCarrier_coe {p : Matrix ι ι A} (hp : p * p = p) (v : carrier p) :
    toCarrier hp (v : ι → A) = v := by
  ext : 1
  exact mem_carrier.1 v.2

theorem toCarrier_surjective {p : Matrix ι ι A} (hp : p * p = p) :
    Function.Surjective (toCarrier hp) := fun v => ⟨v, toCarrier_coe hp v⟩

/-- The module cut out by an idempotent matrix is finitely generated. -/
theorem finite {p : Matrix ι ι A} (hp : p * p = p) : Module.Finite A (carrier p) :=
  Module.Finite.of_surjective (toCarrier hp) (toCarrier_surjective hp)

/-- The module cut out by an idempotent matrix is projective. -/
theorem projective {p : Matrix ι ι A} (hp : p * p = p) : Module.Projective A (carrier p) :=
  Module.Projective.of_split (carrier p).subtype (toCarrier hp)
    (LinearMap.ext fun v => toCarrier_coe hp v)

end FiniteProjective

section Presentation

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
  [GradedRing 𝒜]
variable {M : Type*} [AddCommGroup M] [Module A M] {τ : Type*} [SetLike τ M]
  [AddSubgroupClass τ M] (ℳ : ℤ → τ) [Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]

/-- The components of a scalar multiple of a homogeneous element `x` of degree `d`: the
component of degree `j` of `a • x` is the component of degree `j - d` of `a`, times `x`. -/
theorem decompose_smul_of_mem {d : ℤ} {x : M} (hx : x ∈ ℳ d) (a : A) (j : ℤ) :
    (decompose ℳ (a • x) j : M) = (decompose 𝒜 a (j - d) : A) • x := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous l a =>
    have hax : (a : A) • x ∈ ℳ (l + d) := SetLike.GradedSMul.smul_mem a.2 hx
    by_cases h : j = l + d
    · subst h
      rw [decompose_of_mem_same ℳ hax, add_sub_cancel_right, decompose_of_mem_same 𝒜 a.2]
    · rw [decompose_of_mem_ne ℳ hax (Ne.symm h), decompose_of_mem_ne 𝒜 a.2 (by omega),
        zero_smul]
  | add a b ha hb =>
    rw [add_smul, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      AddMemClass.coe_add, AddMemClass.coe_add, ha, hb, add_smul]

/-- A finitely generated graded module is generated by finitely many homogeneous elements. -/
theorem exists_homogeneous_generators [Module.Finite A M] :
    ∃ (n : ℕ) (g : Fin n → M) (d : Fin n → ℤ),
      (∀ i, g i ∈ ℳ (d i)) ∧ Submodule.span A (Set.range g) = ⊤ := by
  classical
  have hH : ∀ x : M, x ∈ Submodule.span A {y : M | ∃ j, y ∈ ℳ j} := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn ℳ with
    | zero => exact zero_mem _
    | @homogeneous j y => exact Submodule.subset_span ⟨j, y.2⟩
    | add a b ha hb => exact add_mem ha hb
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  have hT : ∀ s : M, ∃ T : Finset M, (T : Set M) ⊆ {y : M | ∃ j, y ∈ ℳ j} ∧
      s ∈ Submodule.span A (T : Set M) := fun s => Submodule.mem_span_finite_of_mem_span (hH s)
  choose T hTsub hTmem using hT
  let U : Finset M := S.biUnion T
  have hU : ∀ y ∈ U, ∃ j, y ∈ ℳ j := by
    intro y hy
    obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hy
    exact hTsub s hys
  have hspan : Submodule.span A (U : Set M) = ⊤ := by
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro s hs
    refine Submodule.span_mono ?_ (hTmem s)
    intro y hy
    exact Finset.mem_biUnion.2 ⟨s, hs, hy⟩
  let e : Fin U.card ≃ U := U.equivFin.symm
  have hdeg : ∀ i : Fin U.card, ∃ j, ((e i : U) : M) ∈ ℳ j := fun i => hU _ (e i).2
  choose d hd using hdeg
  refine ⟨U.card, fun i => ((e i : U) : M), d, hd, ?_⟩
  rw [← hspan]
  congr 1
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, by simp⟩

/-- A linear combination of homogeneous elements `g i` of degrees `d i` sends the component of
degree `j` of the coefficient vector to the component of degree `j` of the result. -/
theorem linearCombination_comp {n : ℕ} {g : Fin n → M} {d : Fin n → ℤ} (hg : ∀ i, g i ∈ ℳ (d i))
    (j : ℤ) (v : Fin n → A) :
    Fintype.linearCombination A g (comp 𝒜 d j v) =
      (decompose ℳ (Fintype.linearCombination A g v) j : M) := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, decompose_sum,
    DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decompose_smul_of_mem 𝒜 ℳ (hg i), comp_apply]

/-- **Presentation by idempotent matrices.**  A finitely generated projective graded module `M`
over a `ℤ`-graded ring is isomorphic, by an isomorphism that respects the degrees, to the module
cut out by a homogeneous idempotent matrix. -/
theorem exists_linearEquiv_carrier [Module.Finite A M] [Module.Projective A M] :
    ∃ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) A), p * p = p ∧ IsHomog 𝒜 d d p ∧
      ∃ e : M ≃ₗ[A] carrier p, ∀ (m : ℤ) (x : M), x ∈ ℳ m ↔ e x ∈ piece 𝒜 d p m := by
  classical
  obtain ⟨n, g, d, hg, hspan⟩ := exists_homogeneous_generators (A := A) ℳ
  have hπ : Function.Surjective (Fintype.linearCombination A g) :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination A g).1 hspan
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Fintype.linearCombination A g)
    LinearMap.id hπ
  have hs' : ∀ x, Fintype.linearCombination A g (s x) = x := fun x => by
    simpa using LinearMap.congr_fun hs x
  -- the degree-preserving part of the section `s`
  let s₀ : M →+ (Fin n → A) :=
    (DirectSum.toAddMonoid fun j =>
      (comp 𝒜 d j).comp (s.toAddMonoidHom.comp (AddSubgroupClass.subtype (ℳ j)))).comp
      (decomposeAddEquiv ℳ).toAddMonoidHom
  have hs₀ : ∀ (j : ℤ) (x : M), x ∈ ℳ j → s₀ x = comp 𝒜 d j (s x) := by
    intro j x hx
    change (DirectSum.toAddMonoid _) (decompose ℳ x) = _
    rw [decompose_of_mem ℳ hx, DirectSum.toAddMonoid_of]
    rfl
  have hs₀_smul : ∀ (a : A) (x : M), s₀ (a • x) = a • s₀ x := by
    intro a x
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous l a =>
      induction x using DirectSum.Decomposition.inductionOn ℳ with
      | zero => simp
      | @homogeneous j x =>
        have hax : (a : A) • (x : M) ∈ ℳ (l + j) := SetLike.GradedSMul.smul_mem a.2 x.2
        rw [hs₀ (l + j) _ hax, hs₀ j _ x.2, map_smul, comp_smul 𝒜 d a.2]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  have hπs₀ : ∀ x : M, Fintype.linearCombination A g (s₀ x) = x := by
    intro x
    induction x using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | @homogeneous j x =>
      rw [hs₀ j _ x.2, linearCombination_comp 𝒜 ℳ hg, hs', decompose_of_mem_same ℳ x.2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  -- the matrix of `s₀ ∘ π`
  let p : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => s₀ (g i) j
  have hvp : ∀ v : Fin n → A, v ᵥ* p = s₀ (Fintype.linearCombination A g v) := by
    intro v
    rw [Fintype.linearCombination_apply, map_sum]
    ext j
    rw [Finset.sum_apply]
    simp only [Matrix.vecMul, dotProduct, p, Matrix.of_apply, hs₀_smul, Pi.smul_apply,
      smul_eq_mul]
  have hpp : p * p = p := by
    ext i j
    have h1 : (p * p) i j = ((fun k => p i k) ᵥ* p) j := rfl
    rw [h1, hvp]
    have h2 : (fun k => p i k) = s₀ (g i) := rfl
    rw [h2, hπs₀]
    rfl
  have hhom : IsHomog 𝒜 d d p := by
    intro i j
    change s₀ (g i) j ∈ 𝒜 (d i - d j)
    rw [hs₀ (d i) _ (hg i)]
    exact comp_mem 𝒜 d (d i) _ j
  have hmem : ∀ x : M, s₀ x ∈ carrier p := by
    intro x
    rw [mem_carrier, hvp, hπs₀]
  refine ⟨n, d, p, hpp, hhom, ?_⟩
  let e : M ≃ₗ[A] carrier p :=
    { toFun := fun x => ⟨s₀ x, hmem x⟩
      map_add' := fun x y => by ext : 1; exact map_add s₀ x y
      map_smul' := fun a x => by ext : 1; exact hs₀_smul a x
      invFun := fun v => Fintype.linearCombination A g (v : Fin n → A)
      left_inv := fun x => hπs₀ x
      right_inv := fun v => by
        ext : 1
        change s₀ (Fintype.linearCombination A g (v : Fin n → A)) = v
        rw [← hvp]
        exact mem_carrier.1 v.2 }
  refine ⟨e, fun m x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · intro i
    change s₀ x i ∈ 𝒜 (m - d i)
    rw [hs₀ m x hx]
    exact comp_mem 𝒜 d m _ i
  · have hx' : x = Fintype.linearCombination A g (s₀ x) := (hπs₀ x).symm
    rw [hx', Fintype.linearCombination_apply]
    refine sum_mem fun i _ => ?_
    have h := SetLike.GradedSMul.smul_mem (hx i) (hg i)
    have h2 : (m - d i) +ᵥ d i = m := by simp
    rw [h2] at h
    exact h

end Presentation

section Maps

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι'']

omit [Fintype ι] [Fintype ι''] in
/-- A product of homogeneous matrices is homogeneous. -/
theorem IsHomog.mul [SetLike.GradedMonoid 𝒜] {d : ι → ℤ} {d' : ι' → ℤ} {d'' : ι'' → ℤ}
    {u : Matrix ι ι' A} {v : Matrix ι' ι'' A}
    (hu : IsHomog 𝒜 d d' u) (hv : IsHomog 𝒜 d' d'' v) : IsHomog 𝒜 d d'' (u * v) := by
  intro i k
  rw [Matrix.mul_apply]
  refine sum_mem fun j _ => ?_
  have h : d i - d'' k = (d i - d' j) + (d' j - d'' k) := by ring
  rw [h]
  exact SetLike.mul_mem_graded (hu i j) (hv j k)

/-- Right multiplication by a matrix `u` with `u * p' = u`, as a linear map between the modules
cut out by `p` and `p'`. -/
def mapOfMatrix (p : Matrix ι ι A) {p' : Matrix ι' ι' A} (u : Matrix ι ι' A) (hu : u * p' = u) :
    carrier p →ₗ[A] carrier p' where
  toFun v := ⟨(v : ι → A) ᵥ* u, by rw [mem_carrier, Matrix.vecMul_vecMul, hu]⟩
  map_add' v w := by ext : 1; exact Matrix.add_vecMul _ _ _
  map_smul' c v := by ext : 1; exact Matrix.smul_vecMul _ _ _

theorem coe_mapOfMatrix (p : Matrix ι ι A) {p' : Matrix ι' ι' A} (u : Matrix ι ι' A)
    (hu : u * p' = u) (v : carrier p) : (mapOfMatrix p u hu v : ι' → A) = (v : ι → A) ᵥ* u := rfl

/-- Right multiplication by a homogeneous matrix preserves degrees. -/
theorem mapOfMatrix_mem_piece [SetLike.GradedMonoid 𝒜] {d : ι → ℤ} {d' : ι' → ℤ}
    (p : Matrix ι ι A) {p' : Matrix ι' ι' A} {u : Matrix ι ι' A} (hu : u * p' = u)
    (hhu : IsHomog 𝒜 d d' u) {m : ℤ} {v : carrier p} (hv : v ∈ piece 𝒜 d p m) :
    mapOfMatrix p u hu v ∈ piece 𝒜 d' p' m := by
  intro j
  rw [coe_mapOfMatrix]
  refine sum_mem fun i _ => ?_
  have h : m - d' j = (m - d i) + (d i - d' j) := by ring
  rw [h]
  exact SetLike.mul_mem_graded (hv i) (hhu i j)

/-- Two idempotent matrices `p`, `p'` with `u * v = p` and `v * u = p'` cut out isomorphic
modules: the isomorphism is right multiplication by `p * u * p'`, with inverse right
multiplication by `p' * v * p`. -/
def equivOfMatrices {p : Matrix ι ι A} {p' : Matrix ι' ι' A} (hp : p * p = p) (hp' : p' * p' = p')
    (u : Matrix ι ι' A) (v : Matrix ι' ι A) (huv : u * v = p) (hvu : v * u = p') :
    carrier p ≃ₗ[A] carrier p' :=
  LinearEquiv.ofLinearMap
    (mapOfMatrix p (p * u * p') (by rw [Matrix.mul_assoc, hp']))
    (mapOfMatrix p' (p' * v * p) (by rw [Matrix.mul_assoc, hp]))
    (by
      ext w : 2
      simp only [LinearMap.comp_apply, coe_mapOfMatrix, Matrix.vecMul_vecMul, LinearMap.id_apply]
      have h : p' * v * p * (p * u * p') = p' := by
        calc p' * v * p * (p * u * p') = p' * v * (p * p) * u * p' := by
              simp only [Matrix.mul_assoc]
          _ = p' * (v * (u * v) * u) * p' := by rw [hp, huv]; simp only [Matrix.mul_assoc]
          _ = p' * (v * u * (v * u)) * p' := by simp only [Matrix.mul_assoc]
          _ = p' := by rw [hvu, hp', hp', hp']
      rw [h]
      exact mem_carrier.1 w.2)
    (by
      ext w : 2
      simp only [LinearMap.comp_apply, coe_mapOfMatrix, Matrix.vecMul_vecMul, LinearMap.id_apply]
      have h : p * u * p' * (p' * v * p) = p := by
        calc p * u * p' * (p' * v * p) = p * u * (p' * p') * v * p := by
              simp only [Matrix.mul_assoc]
          _ = p * (u * (v * u) * v) * p := by rw [hp', hvu]; simp only [Matrix.mul_assoc]
          _ = p * (u * v * (u * v)) * p := by simp only [Matrix.mul_assoc]
          _ = p := by rw [huv, hp, hp, hp]
      rw [h]
      exact mem_carrier.1 w.2)

/-- The isomorphism `equivOfMatrices` respects the degrees when `u` and `v` are homogeneous. -/
theorem equivOfMatrices_mem_piece_iff [SetLike.GradedMonoid 𝒜] {d : ι → ℤ} {d' : ι' → ℤ}
    {p : Matrix ι ι A} {p' : Matrix ι' ι' A} (hp : p * p = p) (hp' : p' * p' = p')
    {u : Matrix ι ι' A} {v : Matrix ι' ι A} (huv : u * v = p) (hvu : v * u = p')
    (hu : IsHomog 𝒜 d d' u) (hv : IsHomog 𝒜 d' d v) (m : ℤ) (w : carrier p) :
    w ∈ piece 𝒜 d p m ↔ equivOfMatrices hp hp' u v huv hvu w ∈ piece 𝒜 d' p' m := by
  have hhp : IsHomog 𝒜 d d p := huv ▸ hu.mul 𝒜 hv
  have hhp' : IsHomog 𝒜 d' d' p' := hvu ▸ hv.mul 𝒜 hu
  have e1 : p * u * p' * p' = p * u * p' := by rw [Matrix.mul_assoc, hp']
  have e2 : p' * v * p * p = p' * v * p := by rw [Matrix.mul_assoc, hp]
  constructor
  · intro hw
    exact mapOfMatrix_mem_piece 𝒜 p e1 ((hhp.mul 𝒜 hu).mul 𝒜 hhp') hw
  · intro hw
    have h := mapOfMatrix_mem_piece 𝒜 p' e2 ((hhp'.mul 𝒜 hv).mul 𝒜 hhp) hw
    have h2 : mapOfMatrix p' (p' * v * p) e2 (equivOfMatrices hp hp' u v huv hvu w) = w :=
      (equivOfMatrices hp hp' u v huv hvu).symm_apply_apply w
    rw [h2] at h
    exact h

end Maps

section Rows

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' ι'' : Type*} [Fintype ι] [Fintype ι'] [Fintype ι''] [DecidableEq ι]
  [DecidableEq ι'] [DecidableEq ι'']

/-- The `i`-th row of an idempotent matrix `p`, as an element of `carrier p`. -/
def row {p : Matrix ι ι A} (hp : p * p = p) (i : ι) : carrier p :=
  toCarrier hp (Pi.single i 1)

theorem coe_row {p : Matrix ι ι A} (hp : p * p = p) (i j : ι) :
    (row hp i : ι → A) j = p i j := by
  rw [row, coe_toCarrier, Matrix.single_one_vecMul]
  rfl

omit [DecidableEq ι'] [DecidableEq ι''] [Fintype ι'] [Fintype ι''] in
/-- The `i`-th row of a homogeneous idempotent matrix has degree `d i`. -/
theorem row_mem_piece {d : ι → ℤ} {p : Matrix ι ι A} (hp : p * p = p) (hhp : IsHomog 𝒜 d d p)
    (i : ι) : row hp i ∈ piece 𝒜 d p (d i) := by
  intro j
  rw [coe_row]
  exact hhp i j

omit [DecidableEq ι'] [DecidableEq ι''] [Fintype ι'] [Fintype ι''] in
/-- Every element of `carrier p` is the combination of the rows of `p` with its own entries as
coefficients. -/
theorem sum_smul_row {p : Matrix ι ι A} (hp : p * p = p) (w : carrier p) :
    ∑ i, (w : ι → A) i • row hp i = w := by
  ext j
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp only [SetLike.val_smul, Pi.smul_apply, coe_row, smul_eq_mul]
  exact congrFun (mem_carrier.1 w.2) j

/-- The matrix of a linear map between modules cut out by idempotent matrices: its `i`-th row
is the image of the `i`-th row of `p`. -/
def matrixOfMap {p : Matrix ι ι A} (hp : p * p = p) {p' : Matrix ι' ι' A}
    (f : carrier p →ₗ[A] carrier p') : Matrix ι ι' A :=
  Matrix.of fun i j => (f (row hp i) : ι' → A) j

omit [DecidableEq ι'] [DecidableEq ι''] [Fintype ι''] in
/-- A linear map between modules cut out by idempotent matrices is right multiplication by its
matrix. -/
theorem vecMul_matrixOfMap {p : Matrix ι ι A} (hp : p * p = p) {p' : Matrix ι' ι' A}
    (f : carrier p →ₗ[A] carrier p') (w : carrier p) :
    (w : ι → A) ᵥ* matrixOfMap hp f = (f w : ι' → A) := by
  conv_rhs => rw [← sum_smul_row hp w, map_sum]
  ext j
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp only [map_smul, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rfl

omit [DecidableEq ι''] in
/-- The matrix of a composite is the product of the matrices. -/
theorem matrixOfMap_comp {p : Matrix ι ι A} (hp : p * p = p) {p' : Matrix ι' ι' A}
    (hp' : p' * p' = p') {p'' : Matrix ι'' ι'' A} (f : carrier p →ₗ[A] carrier p')
    (g : carrier p' →ₗ[A] carrier p'') :
    matrixOfMap hp f * matrixOfMap hp' g = matrixOfMap hp (g ∘ₗ f) := by
  ext i k
  have h := congrFun (vecMul_matrixOfMap hp' g (f (row hp i))) k
  exact h

omit [DecidableEq ι'] [DecidableEq ι''] [Fintype ι'] [Fintype ι''] in
/-- The matrix of the identity of `carrier p` is `p`. -/
theorem matrixOfMap_id {p : Matrix ι ι A} (hp : p * p = p) :
    matrixOfMap hp (LinearMap.id : carrier p →ₗ[A] carrier p) = p := by
  ext i j
  exact coe_row hp i j

omit [DecidableEq ι'] [DecidableEq ι''] [Fintype ι''] in
/-- The matrix of a degree-preserving map is homogeneous. -/
theorem matrixOfMap_isHomog {d : ι → ℤ} {d' : ι' → ℤ} {p : Matrix ι ι A} (hp : p * p = p)
    (hhp : IsHomog 𝒜 d d p) {p' : Matrix ι' ι' A} (f : carrier p →ₗ[A] carrier p')
    (hf : ∀ (m : ℤ) (w : carrier p), w ∈ piece 𝒜 d p m → f w ∈ piece 𝒜 d' p' m) :
    IsHomog 𝒜 d d' (matrixOfMap hp f) := by
  intro i j
  exact hf (d i) (row hp i) (row_mem_piece 𝒜 hp hhp i) j

omit [DecidableEq ι''] [Fintype ι''] in
/-- **Isomorphism criterion.**  If the modules cut out by two homogeneous idempotent matrices
`p`, `p'` are isomorphic by an isomorphism that respects the degrees, then `p = u * v` and
`p' = v * u` for homogeneous matrices `u`, `v`. -/
theorem exists_matrices_of_equiv {d : ι → ℤ} {d' : ι' → ℤ} {p : Matrix ι ι A} (hp : p * p = p)
    (hhp : IsHomog 𝒜 d d p) {p' : Matrix ι' ι' A} (hp' : p' * p' = p')
    (hhp' : IsHomog 𝒜 d' d' p') (e : carrier p ≃ₗ[A] carrier p')
    (he : ∀ (m : ℤ) (w : carrier p), w ∈ piece 𝒜 d p m ↔ e w ∈ piece 𝒜 d' p' m) :
    ∃ (u : Matrix ι ι' A) (v : Matrix ι' ι A), IsHomog 𝒜 d d' u ∧ IsHomog 𝒜 d' d v ∧
      u * v = p ∧ v * u = p' := by
  refine ⟨matrixOfMap hp e.toLinearMap, matrixOfMap hp' e.symm.toLinearMap,
    matrixOfMap_isHomog 𝒜 hp hhp _ fun m w hw => (he m w).1 hw,
    matrixOfMap_isHomog 𝒜 hp' hhp' _ fun m w hw => ?_, ?_, ?_⟩
  · have h := (he m (e.symm w)).2
    rw [e.apply_symm_apply] at h
    exact h hw
  · have h : (e.symm.toLinearMap ∘ₗ e.toLinearMap) = LinearMap.id := by
      ext w : 2
      simp
    rw [matrixOfMap_comp hp hp', h, matrixOfMap_id hp]
  · have h : (e.toLinearMap ∘ₗ e.symm.toLinearMap) = LinearMap.id := by
      ext w : 2
      simp
    rw [matrixOfMap_comp hp' hp, h, matrixOfMap_id hp']

end Rows

section Blocks

variable {A : Type*} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ)
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The block diagonal sum of two idempotent matrices is idempotent. -/
theorem fromBlocks_mul_self {p : Matrix ι ι A} {p' : Matrix ι' ι' A} (hp : p * p = p)
    (hp' : p' * p' = p') :
    Matrix.fromBlocks p 0 0 p' * Matrix.fromBlocks p 0 0 p' = Matrix.fromBlocks p 0 0 p' := by
  rw [Matrix.fromBlocks_multiply]
  simp [hp, hp']

omit [Fintype ι] [Fintype ι'] in
/-- The block diagonal sum of two homogeneous matrices is homogeneous for the joined shifts. -/
theorem isHomog_fromBlocks {d : ι → ℤ} {d' : ι' → ℤ} {p : Matrix ι ι A} {p' : Matrix ι' ι' A}
    (hhp : IsHomog 𝒜 d d p) (hhp' : IsHomog 𝒜 d' d' p') :
    IsHomog 𝒜 (Sum.elim d d') (Sum.elim d d') (Matrix.fromBlocks p 0 0 p') := by
  rintro (i | i) (j | j)
  · exact hhp i j
  · exact zero_mem _
  · exact zero_mem _
  · exact hhp' i j

/-- The module cut out by a block diagonal sum is the product of the modules cut out by the
blocks. -/
def prodEquiv (p : Matrix ι ι A) (p' : Matrix ι' ι' A) :
    carrier (Matrix.fromBlocks p 0 0 p') ≃ₗ[A] carrier p × carrier p' where
  toFun w := (⟨(w : ι ⊕ ι' → A) ∘ Sum.inl, by
      have h := congrArg (fun f => f ∘ Sum.inl) (mem_carrier.1 w.2)
      rw [Matrix.vecMul_fromBlocks] at h
      simpa [mem_carrier] using h⟩,
    ⟨(w : ι ⊕ ι' → A) ∘ Sum.inr, by
      have h := congrArg (fun f => f ∘ Sum.inr) (mem_carrier.1 w.2)
      rw [Matrix.vecMul_fromBlocks] at h
      simpa [mem_carrier] using h⟩)
  map_add' w w' := rfl
  map_smul' c w := rfl
  invFun x := ⟨Sum.elim (x.1 : ι → A) (x.2 : ι' → A), by
    rw [mem_carrier, Matrix.vecMul_fromBlocks]
    simp [mem_carrier.1 x.1.2, mem_carrier.1 x.2.2]⟩
  left_inv w := by
    ext i : 2
    cases i <;> rfl
  right_inv x := rfl

omit [Ring A] [AddSubgroupClass σ A] [Fintype ι] [Fintype ι'] in
/-- A condition on the entries of a vector indexed by a disjoint union, split into its two
halves. -/
theorem mem_sum_elim_iff (d : ι → ℤ) (d' : ι' → ℤ) (m : ℤ) (f : ι ⊕ ι' → A) :
    (∀ i, f i ∈ 𝒜 (m - Sum.elim d d' i)) ↔
      (∀ i, f (Sum.inl i) ∈ 𝒜 (m - d i)) ∧ ∀ i, f (Sum.inr i) ∈ 𝒜 (m - d' i) :=
  ⟨fun h => ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩, fun h i => by
    cases i with
    | inl i => exact h.1 i
    | inr i => exact h.2 i⟩

/-- The isomorphism `prodEquiv` respects the degrees: a vector has degree `m` exactly when both
of its halves do. -/
theorem prodEquiv_mem_piece_iff {d : ι → ℤ} {d' : ι' → ℤ} (p : Matrix ι ι A)
    (p' : Matrix ι' ι' A) (m : ℤ) (w : carrier (Matrix.fromBlocks p 0 0 p')) :
    w ∈ piece 𝒜 (Sum.elim d d') (Matrix.fromBlocks p 0 0 p') m ↔
      (prodEquiv p p' w).1 ∈ piece 𝒜 d p m ∧ (prodEquiv p p' w).2 ∈ piece 𝒜 d' p' m :=
  mem_sum_elim_iff 𝒜 d d' m (w : ι ⊕ ι' → A)

end Blocks

end IdemModule
