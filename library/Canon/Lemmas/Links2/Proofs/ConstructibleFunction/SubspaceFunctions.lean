/-
Constructible functions on sets of subspaces: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.AffineVariety.Noetherian
import Canon.Lemmas.Links2.ConstructibleFunction
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellSums

/-!
# Constructible functions on sets of subspaces

The proofs on plane curves integrate functions over sets of subspaces of `ℂ^ι` and ask for finitely
many disjoint constructible pieces on which the function is constant. A subspace has as real
coordinates the entries of the orthogonal projector onto it, and a set is constructible when its
indicator is an integral combination of indicators of real algebraic sets. This is the official
notion of a constructible function, for the Zariski topology of the space of these coordinates.

## Main definitions

* `Published2.Links.ConstructibleFunction.projectorTopology`: the Zariski topology on the set of
  subspaces.

## Main results

* `Published2.Links.ConstructibleFunction.isConstructible_iff`: the constructible sets agree.
* `Published2.Links.ConstructibleFunction.mem_constructibleFunctions_iff`: the constructible
  functions with integral values agree.
* `Published2.Links.ConstructibleFunction.isSimpleOn_iff`: the constructible functions on sets of
  subspaces agree.
-/

open Set TopologicalSpace

noncomputable section

namespace Published2.Links.ConstructibleFunction

section General

variable {X A B C : Type*} [TopologicalSpace X]

/-- An operation on the values of two constructible functions gives a constructible function. -/
private theorem isConstructibleFunction_map₂ {f : X → A} {g : X → B}
    (hf : IsConstructibleFunction f) (hg : IsConstructibleFunction g) (h : A → B → C) :
    IsConstructibleFunction fun x => h (f x) (g x) := by
  refine ⟨(hf.1.image2 h hg.1).subset (range_subset_iff.2 fun x => mem_image2_of_mem ⟨x, rfl⟩
    ⟨x, rfl⟩), fun c => ?_⟩
  have h1 : (fun x => h (f x) (g x)) ⁻¹' {c} =
      ⋃ p ∈ {p ∈ range f ×ˢ range g | h p.1 p.2 = c}, f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨(f x, g x), ⟨⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, h⟩, rfl, rfl⟩,
      fun ⟨p, hp, h1, h2⟩ => h1 ▸ h2 ▸ hp.2⟩
  rw [h1]
  exact .biUnion ((hf.1.prod hg.1).subset (sep_subset _ _)) fun p _ => (hf.2 _).inter (hg.2 _)

open scoped Classical in
/-- A function with one value on a constructible set and one value off it is constructible. -/
private theorem isConstructibleFunction_ite {s : Set X} (hs : Topology.IsConstructible s)
    (a b : A) : IsConstructibleFunction fun x => if x ∈ s then a else b := by
  refine ⟨(toFinite {a, b}).subset (range_subset_iff.2 fun x => ?_), fun c => ?_⟩
  · split_ifs <;> simp
  · have h1 : (fun x => if x ∈ s then a else b) ⁻¹' {c} =
        s ∩ {_x | a = c} ∪ sᶜ ∩ {_x | b = c} := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    have h2 (p : Prop) : Topology.IsConstructible {_x : X | p} := by
      by_cases hp : p <;> simp [hp]
    rw [h1]
    exact (hs.inter (h2 _)).union (hs.compl.inter (h2 _))

end General

section Affine

variable {σ : Type} [Finite σ]

/-- The algebraic sets of the proofs, the zeros of one polynomial, are the official algebraic sets
of the real affine space. -/
theorem isAlgebraic_iff {V : Set (σ → ℝ)} :
    SkeinStructure.Constructible.IsAlgebraic V ↔ AffineVariety.IsAlgebraicSet V := by
  refine ⟨fun ⟨p, hp⟩ => ⟨{p}, by simpa using hp⟩, ?_⟩
  rintro ⟨S, rfl⟩
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Ideal.span S))
  convert SkeinStructure.Constructible.IsAlgebraic.iInter_finset T
    (A := fun p => {x | MvPolynomial.eval x p = 0}) fun p _ => ⟨p, rfl⟩ using 1
  ext x
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun h p hp => h p (hTS hp), fun h p hp => ?_⟩
  have h1 : Ideal.span (T : Set (MvPolynomial σ ℝ)) ≤ RingHom.ker (MvPolynomial.eval x) :=
    Ideal.span_le.2 h
  exact h1 (hT.le (Submodule.subset_span hp))

/-- The functions that the proofs call constructible are constructible for the Zariski topology. -/
private theorem isConstructibleFunction_of_mem {φ : (σ → ℝ) → ℤ}
    (h : φ ∈ SkeinStructure.Constructible.constructibleFunctions σ) :
    @IsConstructibleFunction _ _ (AffineVariety.zariskiTopology ℝ σ) φ := by
  classical
  let := AffineVariety.zariskiTopology ℝ σ
  obtain ⟨l, rfl⟩ := h
  induction l using Finsupp.induction_linear with
  | zero =>
    convert isConstructibleFunction_ite .empty (0 : ℤ) 0 using 1
    ext x
    simp
  | add f g hf hg =>
    rw [map_add]
    exact isConstructibleFunction_map₂ hf hg (· + ·)
  | single A n =>
    obtain ⟨p, hp⟩ := A.2
    convert isConstructibleFunction_ite (hp ▸ AffineVariety.isConstructible_setOf_eval_eq_zero p)
      n 0 using 1
    ext x
    simp [SkeinStructure.Constructible.combination, indicator_apply]

/-- **The constructible sets agree.** A set of a real affine space is constructible in the sense of
the proofs, that is, its indicator is an integral combination of indicators of algebraic sets,
exactly when it is constructible for the Zariski topology. -/
theorem isConstructible_iff {S : Set (σ → ℝ)} :
    SkeinStructure.Constructible.IsConstructible S ↔
      @Topology.IsConstructible _ (AffineVariety.zariskiTopology ℝ σ) S := by
  classical
  let := AffineVariety.zariskiTopology ℝ σ
  constructor
  · intro h
    convert (isConstructibleFunction_of_mem h).2 1 using 1
    ext x
    simp [indicator_apply]
  · intro h
    induction h using Topology.IsConstructible.empty_union_induction with
    | open_retrocompact U hU _ =>
      have h1 := isAlgebraic_iff.2 ((AffineVariety.isClosed_iff_isAlgebraicSet Uᶜ).1
        hU.isClosed_compl)
      simpa using h1.isConstructible.compl
    | union s hs t ht h1 h2 => exact h1.union h2
    | compl s hs h1 => exact h1.compl

/-- **Constructible functions with integral values agree.** The integral combinations of indicators
of algebraic sets of a real affine space are the functions with integral values that are
constructible for the Zariski topology. -/
theorem mem_constructibleFunctions_iff {φ : (σ → ℝ) → ℤ} :
    φ ∈ SkeinStructure.Constructible.constructibleFunctions σ ↔
      @IsConstructibleFunction _ _ (AffineVariety.zariskiTopology ℝ σ) φ := by
  classical
  refine ⟨isConstructibleFunction_of_mem, fun h => ?_⟩
  have h1 : φ = ∑ a ∈ h.1.toFinset, a • (φ ⁻¹' {a}).indicator 1 := by
    ext x
    simp [indicator_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (isConstructible_iff.2 (h.2 a))

end Affine

section Subspaces

open SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The *Zariski topology* on the subspaces of `ℂ^ι`: it is induced from the Zariski topology of the
real affine space in which the coordinates of a subspace are the real and imaginary parts of the
entries of the orthogonal projector onto it. -/
@[instance_reducible]
def projectorTopology : TopologicalSpace (Submodule ℂ (ι → ℂ)) :=
  .induced subspaceCoord (AffineVariety.zariskiTopology ℝ (ι × ι × Bool))

attribute [local instance] projectorTopology

private theorem noetherianSpace : NoetherianSpace (Submodule ℂ (ι → ℂ)) := by
  let := AffineVariety.zariskiTopology ℝ (ι × ι × Bool)
  have : NoetherianSpace (ι × ι × Bool → ℝ) := AffineVariety.noetherianSpace_zariskiTopology
  exact (Topology.IsInducing.mk rfl : Topology.IsInducing subspaceCoord).noetherianSpace

/-- The constructible sets of subspaces agree. -/
theorem isConstructible_image_subspaceCoord_iff {S : Set (Submodule ℂ (ι → ℂ))} :
    SkeinStructure.Constructible.IsConstructible (subspaceCoord '' S) ↔
      Topology.IsConstructible S := by
  let := AffineVariety.zariskiTopology ℝ (ι × ι × Bool)
  have : NoetherianSpace (ι × ι × Bool → ℝ) := AffineVariety.noetherianSpace_zariskiTopology
  have h1 : Topology.IsClosedEmbedding (subspaceCoord : Submodule ℂ (ι → ℂ) → _) :=
    ⟨⟨⟨rfl⟩, subspaceCoord_injective⟩, (AffineVariety.isClosed_iff_isAlgebraicSet _).2
      (isAlgebraic_iff.1 isAlgebraic_range_subspaceCoord)⟩
  rw [isConstructible_iff]
  refine ⟨fun h => ?_, fun h => h.image_of_isClosedEmbedding h1 fun _ _ _ =>
    NoetherianSpace.isCompact _⟩
  rw [← preimage_image_eq S subspaceCoord_injective]
  exact h.preimage_of_isClosedEmbedding h1 (NoetherianSpace.isCompact _)

/-- **Constructible functions on sets of subspaces agree.** A function is simple on a set `S` of
subspaces in the sense of the proofs, that is, `S` is a finite disjoint union of constructible
pieces on which the function is constant, exactly when `S` is constructible and the function is
constructible on `S`. -/
theorem isSimpleOn_iff {A : Type*} {S : Set (Submodule ℂ (ι → ℂ))}
    {φ : Submodule ℂ (ι → ℂ) → A} :
    IsSimpleOn S φ ↔ Topology.IsConstructible S ∧ IsConstructibleFunction (S.domRestrict φ) := by
  have := noetherianSpace (ι := ι)
  constructor
  · intro h
    have hS := isConstructible_image_subspaceCoord_iff.1 h.isConstructible
    refine ⟨hS, (isConstructibleFunction_domRestrict_iff hS φ).2 ?_⟩
    obtain ⟨m, P, v, hP, -, rfl, hv⟩ := h
    refine ⟨(finite_range v).subset ?_, fun a => ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hW
      exact ⟨k, (hv k W hk).symm⟩
    · have h1 : (⋃ k, P k) ∩ φ ⁻¹' {a} = ⋃ k : {k // v k = a}, P k := by
        ext W
        simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff, Subtype.exists]
        exact ⟨fun ⟨⟨k, hk⟩, h⟩ => ⟨k, (hv k W hk).symm.trans h, hk⟩,
          fun ⟨k, h, hk⟩ => ⟨⟨k, hk⟩, (hv k W hk).trans h⟩⟩
      rw [h1]
      exact .iUnion fun k => isConstructible_image_subspaceCoord_iff.1 (hP k)
  · rintro ⟨hS, h⟩
    obtain ⟨h1, h2⟩ := (isConstructibleFunction_domRestrict_iff hS φ).1 h
    have := h1.to_subtype
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (φ '' S)
    refine ⟨m, fun k => S ∩ φ ⁻¹' {(e.symm k : A)}, fun k => e.symm k,
      fun k => isConstructible_image_subspaceCoord_iff.2 (h2 _), fun k k' hk => ?_, ?_,
      fun k W hW => hW.2⟩
    · exact disjoint_left.2 fun W hW hW' =>
        hk (e.symm.injective (Subtype.ext (hW.2.symm.trans hW'.2)))
    · rw [← inter_iUnion, inter_eq_left.2 fun W hW => mem_iUnion.2 ⟨e ⟨φ W, W, hW, rfl⟩, ?_⟩]
      simp

end Subspaces

end Published2.Links.ConstructibleFunction
