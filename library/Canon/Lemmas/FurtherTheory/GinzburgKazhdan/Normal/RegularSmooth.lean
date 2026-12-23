import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.RegularFunctions

/-!
# Smoothness of the variety of a power of a group and a slice

The points of the affine variety with the regular functions on `G^α × S` are those of `G^α × S`,
and translations act transitively on them.  So the variety is smooth, and normal.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.legInclusion`: functions on a factor.

## Main results

* `FurtherTheory.GinzburgKazhdan.finiteType_regularFunctions`: the algebra is of finite type.
* `FurtherTheory.GinzburgKazhdan.exists_forall_eq_apply`: the points of the variety.
* `FurtherTheory.GinzburgKazhdan.isIntegrallyClosed_regularFunctions`: the variety is normal.
-/

noncomputable section

open HopfAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} (S : Set (Module.Dual ℂ G.LieAlg)) {α : Type}

/-- A function on the factor `a`. -/
def legInclusion (a : α) : G.functions →ₐ[ℂ] regularFunctions S α :=
  AlgHom.codRestrict (AlgHom.pi fun g ↦ AlgHom.pi fun _ ↦ (g a).ofConv) _
    fun f ↦ leg_mem_regularFunctions a f

/-- The values of a function on a factor. -/
@[simp]
theorem coe_legInclusion_apply (a : α) (f : G.functions) (g : α → PointGroup G) (s : S) :
    (legInclusion S a f).1 g s = (g a).ofConv f :=
  rfl

/-- An element of the Lie algebra as a function. -/
def linearFunction : G.LieAlg →ₗ[ℂ] regularFunctions S α where
  toFun ξ := ⟨fun _ s ↦ s.1 ξ, linear_mem_regularFunctions ξ⟩
  map_add' ξ η := Subtype.ext (funext fun _ ↦ funext fun s ↦ map_add s.1 ξ η)
  map_smul' c ξ := Subtype.ext (funext fun _ ↦ funext fun s ↦ map_smul s.1 c ξ)

/-- The values of an element of the Lie algebra. -/
@[simp]
theorem coe_linearFunction_apply (ξ : G.LieAlg) (g : α → PointGroup G) (s : S) :
    (linearFunction (α := α) S ξ).1 g s = s.1 ξ :=
  rfl

variable {S}

/-- The functions on the factors and the elements of the Lie algebra generate the regular
functions. -/
theorem adjoin_legInclusion_union_linearFunction :
    Algebra.adjoin ℂ ((⋃ a, Set.range (legInclusion S a)) ∪ Set.range (linearFunction S)) =
      (⊤ : Subalgebra ℂ (regularFunctions S α)) := by
  refine Subalgebra.map_injective (f := (regularFunctions S α).val) Subtype.val_injective ?_
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  refine congrArg (Algebra.adjoin ℂ) ?_
  ext F
  simp only [Set.mem_image, Set.mem_union, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, f, rfl⟩ | ⟨ξ, rfl⟩, rfl⟩
    · exact Or.inl ⟨(a, f), rfl⟩
    · exact Or.inr ⟨ξ, rfl⟩
  · rintro (⟨⟨a, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
    · exact ⟨_, Or.inl ⟨a, f, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨ξ, rfl⟩, rfl⟩

/-- The regular functions are of finite type. -/
theorem finiteType_regularFunctions [Finite α] :
    Algebra.FiniteType ℂ (regularFunctions S α) := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℂ) (A := G.functions)
  let b := Module.finBasis ℂ G.LieAlg
  refine ⟨Subalgebra.fg_def.2 ⟨(⋃ a, legInclusion S a '' t) ∪ Set.range (linearFunction S ∘ b),
    (Set.finite_iUnion fun a ↦ t.finite_toSet.image _).union (Set.finite_range _), ?_⟩⟩
  rw [eq_top_iff, ← adjoin_legInclusion_union_linearFunction, Algebra.adjoin_le_iff,
    Set.union_subset_iff, Set.iUnion_subset_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · have h : (⊤ : Subalgebra ℂ G.functions).map (legInclusion S a) ≤ Algebra.adjoin ℂ
        ((⋃ a, legInclusion S a '' t) ∪ Set.range (linearFunction S ∘ b)) := by
      rw [← ht, AlgHom.map_adjoin]
      exact Algebra.adjoin_mono ((Set.subset_iUnion (fun a ↦ legInclusion S a '' t) a).trans
        Set.subset_union_left)
    rintro _ ⟨f, rfl⟩
    exact h ⟨f, trivial, rfl⟩
  · rintro _ ⟨ξ, rfl⟩
    rw [← b.sum_repr ξ, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact Or.inr ⟨i, rfl⟩

variable {r : ℕ} (C : SliceCoordinates S r)

/-- An element of the Lie algebra in terms of the coordinates of the slice. -/
theorem linearFunction_eq (ξ : G.LieAlg) :
    linearFunction (α := α) S ξ = algebraMap ℂ _ (C.origin ξ) +
      ∑ i, (linearFunction S (C.element i) - algebraMap ℂ _ (C.origin (C.element i))) *
        algebraMap ℂ _ (C.direction i ξ) := by
  refine Subtype.ext (funext fun g ↦ funext fun t ↦ ?_)
  simpa [SliceCoordinates.equiv, Finset.sum_apply] using C.apply_eq t ξ

include C in
/-- The points of the variety of regular functions are those of `G^α × S`. -/
theorem exists_forall_eq_apply (φ : regularFunctions S α →ₐ[ℂ] ℂ) :
    ∃ g s, ∀ F : regularFunctions S α, φ F = F.1 g s := by
  let g : α → PointGroup G := fun a ↦ toConv (φ.comp (legInclusion S a))
  let s : Module.Dual ℂ G.LieAlg := φ.toLinearMap ∘ₗ linearFunction S
  have hs : s ∈ S := by
    refine (C.mem_iff s).2 ⟨fun i ↦ s (C.element i) - C.origin (C.element i), ?_⟩
    ext ξ
    simpa [s] using congrArg φ (linearFunction_eq C ξ)
  refine ⟨g, ⟨s, hs⟩, fun F ↦ ?_⟩
  let ψ : regularFunctions S α →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ _ ⟨s, hs⟩).comp ((Pi.evalAlgHom ℂ _ g).comp (regularFunctions S α).val)
  suffices φ = ψ from congrArg (· F) this
  refine AlgHom.ext_of_adjoin_eq_top adjoin_legInclusion_union_linearFunction ?_
  rintro _ (h | ⟨ξ, rfl⟩)
  · obtain ⟨a, f, rfl⟩ := Set.mem_iUnion.1 h
    rfl
  · rfl

/-- The translation of functions by an element of `G^α` and a vector of coordinates. -/
def translateHom (h : α → PointGroup G) (v : Fin r → ℂ) :
    regularFunctions S α →ₐ[ℂ] regularFunctions S α :=
  AlgHom.codRestrict ((AlgHom.pi fun g ↦ AlgHom.pi fun s ↦
    (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (C.equiv.symm (C.equiv s + v))).comp
      (Pi.evalAlgHom ℂ _ (h * g))).comp (regularFunctions S α).val) _ fun F ↦ by
    let Ψ : ((α → PointGroup G) → S → ℂ) →ₐ[ℂ] (α → PointGroup G) → S → ℂ :=
      AlgHom.pi fun g ↦ AlgHom.pi fun s ↦
        (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (C.equiv.symm (C.equiv s + v))).comp
          (Pi.evalAlgHom ℂ _ (h * g))
    suffices regularFunctions S α ≤ (regularFunctions S α).comap Ψ from this F.2
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨a, f⟩, rfl⟩ | ⟨ξ, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      convert leg_mem_regularFunctions a (leftShift (h a).ofConv f) using 1
      ext g s
      rw [apply_leftShift]
      rfl
    · rw [SetLike.mem_coe, Subalgebra.mem_comap]
      convert add_mem (linear_mem_regularFunctions (S := S) (α := α) ξ)
        (algebraMap_mem (regularFunctions S α) (∑ i, v i * C.direction i ξ)) using 1
      ext g s
      simp [Ψ, C.apply_eq _ ξ, add_mul, Finset.sum_add_distrib, add_assoc]

/-- The values of a translated function. -/
@[simp]
theorem coe_translateHom_apply (h : α → PointGroup G) (v : Fin r → ℂ) (F : regularFunctions S α)
    (g : α → PointGroup G) (s : S) :
    (translateHom C h v F).1 g s = F.1 (h * g) (C.equiv.symm (C.equiv s + v)) :=
  rfl

include C in
/-- The variety of a power of a group and a slice is smooth. -/
theorem smooth_regularFunctions [Finite α] [ConnectedSpace (PrimeSpectrum G.functions)] :
    Algebra.Smooth ℂ (regularFunctions S α) := by
  have := isDomain_regularFunctions (α := α) C
  have := finiteType_regularFunctions (S := S) (α := α)
  refine smooth_of_forall_exists_comp_eq ℂ _ fun φ ψ ↦ ?_
  obtain ⟨g, s, hφ⟩ := exists_forall_eq_apply C φ
  obtain ⟨g', s', hψ⟩ := exists_forall_eq_apply C ψ
  let h := g' * g⁻¹
  let v := C.equiv s' - C.equiv s
  refine ⟨AlgEquiv.ofAlgHom (translateHom C h v) (translateHom C h⁻¹ (-v)) ?_ ?_, ?_⟩
  · ext F g s
    simp
  · ext F g s
    simp
  · ext F
    simp [hφ, hψ, h, v]

include C in
/-- The variety of a power of a group and a slice is normal. -/
theorem isIntegrallyClosed_regularFunctions [Finite α]
    [ConnectedSpace (PrimeSpectrum G.functions)] :
    IsIntegrallyClosed (regularFunctions S α) :=
  have := isDomain_regularFunctions (α := α) C
  have := smooth_regularFunctions (α := α) C
  isIntegrallyClosed_of_smooth ℂ _

end FurtherTheory.GinzburgKazhdan
