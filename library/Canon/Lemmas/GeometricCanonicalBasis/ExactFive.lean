import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-!
# The middle of an exact sequence

In an exact sequence `A ⟶ B ⟶ C ⟶ D ⟶ E` the object `C` is an extension of the kernel of `D ⟶ E` by
the cokernel of `A ⟶ B`. We apply this to the cohomology of a distinguished triangle.
-/

open CategoryTheory Limits Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section Abelian

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

/-- The middle object of an exact sequence is an extension of a kernel by a cokernel. -/
theorem shortExact_of_exact {A B C D E : 𝒜} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : D ⟶ E}
    {hab : a ≫ b = 0} {hbc : b ≫ c = 0} {hcd : c ≫ d = 0} (h₁ : (ShortComplex.mk a b hab).Exact)
    (h₂ : (ShortComplex.mk b c hbc).Exact) (h₃ : (ShortComplex.mk c d hcd).Exact) :
    (ShortComplex.mk (cokernel.desc a b hab) (kernel.lift d c hcd) (by
      simp [← cancel_epi (cokernel.π a), ← cancel_mono (kernel.ι d), hbc])).ShortExact where
  mono_f := h₁.mono_cokernelDesc
  epi_g := h₃.epi_kernelLift
  exact := by
    let S : ShortComplex 𝒜 := .mk (cokernel.desc a b hab) c (by
      simp [← cancel_epi (cokernel.π a), hbc])
    have h : S.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      { τ₁ := cokernel.π a, τ₂ := 𝟙 C, τ₃ := 𝟙 D }).1 h₂
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (S₂ := S)
      { τ₁ := 𝟙 (cokernel a), τ₂ := 𝟙 C, τ₃ := kernel.ι d }).2 h

end Abelian

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]

/-- The cohomology of the middle vertex of a distinguished triangle is an extension of a kernel by a
cokernel of maps between the cohomology of the other two vertices. -/
theorem exists_shortExact_homology {T : Triangle (DerivedCategory.Plus 𝒜)}
    (hT : T ∈ distTriang (DerivedCategory.Plus 𝒜)) (n : ℤ) :
    ∃ (a : (DerivedCategory.Plus.homologyFunctor 𝒜 (n - 1)).obj T.obj₃ ⟶
        (DerivedCategory.Plus.homologyFunctor 𝒜 n).obj T.obj₁)
      (d : (DerivedCategory.Plus.homologyFunctor 𝒜 n).obj T.obj₃ ⟶
        (DerivedCategory.Plus.homologyFunctor 𝒜 (n + 1)).obj T.obj₁)
      (f : cokernel a ⟶ (DerivedCategory.Plus.homologyFunctor 𝒜 n).obj T.obj₂)
      (g : (DerivedCategory.Plus.homologyFunctor 𝒜 n).obj T.obj₂ ⟶ kernel d) (h : f ≫ g = 0),
      (ShortComplex.mk f g h).ShortExact :=
  ⟨_, _, _, _, _, shortExact_of_exact
    ((DerivedCategory.Plus.homologyFunctor 𝒜 0).homologySequence_exact₁ T hT (n - 1) n (by lia))
    ((DerivedCategory.Plus.homologyFunctor 𝒜 0).homologySequence_exact₂ T hT n)
    ((DerivedCategory.Plus.homologyFunctor 𝒜 0).homologySequence_exact₃ T hT n (n + 1) rfl)⟩

open DerivedCategory ZeroObject

open Plus.TStructure in
/-- The middle term of a distinguished triangle is bounded above if the other two terms are. -/
theorem exists_isLE_of_distTriang {T : Triangle (Plus 𝒜)} (hT : T ∈ distTriang (Plus 𝒜))
    (h₁ : ∃ n : ℤ, T.obj₁.IsLE n) (h₃ : ∃ n : ℤ, T.obj₃.IsLE n) : ∃ n : ℤ, T.obj₂.IsLE n := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₃
  exact ⟨max a b, t.isLE₂ T hT _ (t.isLE_of_le _ a _ (le_max_left a b))
    (t.isLE_of_le _ b _ (le_max_right a b))⟩

variable (P : ObjectProperty 𝒜) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  [P.IsClosedUnderExtensions]

/-- Let `P` be a class of objects that contains zero and is closed under extensions. Finite sums of
bounded complexes with cohomology in `P` are bounded with cohomology in `P`. -/
theorem isClosedUnderFiniteProducts_of_homology : ObjectProperty.IsClosedUnderFiniteProducts
    fun K : Plus 𝒜 ↦ (∃ n : ℤ, K.IsLE n) ∧ ∀ i, P ((Plus.homologyFunctor 𝒜 i).obj K) := by
  let Q : ObjectProperty (Plus 𝒜) := fun K ↦
    (∃ n : ℤ, K.IsLE n) ∧ ∀ i, P ((Plus.homologyFunctor 𝒜 i).obj K)
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e ⟨⟨n, hn⟩, h⟩ ↦
    ⟨⟨n, Plus.TStructure.t.isLE_of_iso e n⟩, fun i ↦
      P.prop_of_iso ((Plus.homologyFunctor 𝒜 i).mapIso e) (h i)⟩⟩
  have : Q.ContainsZero := ⟨0, isZero_zero _,
    ⟨0, Plus.TStructure.t.isLE_of_isZero (isZero_zero _) 0⟩,
      fun i ↦ P.prop_of_isZero (Functor.map_isZero _ (isZero_zero _))⟩
  have : Q.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    let A := p.diag.obj (.mk .left)
    let B := p.diag.obj (.mk .right)
    have hA : Q A := p.prop_diag_obj _
    have hB : Q B := p.prop_diag_obj _
    have (i : ℤ) := preservesBinaryBiproduct_of_preservesBiproduct (Plus.homologyFunctor 𝒜 i) A B
    exact Q.prop_of_iso ((BinaryBiproduct.isLimit A B).conePointUniqueUpToIso
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
        ⟨exists_isLE_of_distTriang (binaryBiproductTriangle_distinguished A B) hA.1 hB.1,
          fun i ↦ P.prop_of_iso ((Plus.homologyFunctor 𝒜 i).mapBiprod A B).symm
            (P.prop_biprod (hA.2 i) (hB.2 i))⟩⟩
  exact .mk' (P := Q)

/-- Let `P` be a class of objects that contains zero and is closed under kernels, cokernels and
extensions. The bounded complexes with cohomology in `P` form a triangulated subcategory. -/
theorem isTriangulated_of_homology [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] :
    ObjectProperty.IsTriangulated fun K : Plus 𝒜 ↦
      (∃ n : ℤ, K.IsLE n) ∧ ∀ i, P ((Plus.homologyFunctor 𝒜 i).obj K) where
  exists_zero := ⟨0, isZero_zero _, ⟨0, Plus.TStructure.t.isLE_of_isZero (isZero_zero _) 0⟩,
    fun i ↦ P.prop_of_isZero (Functor.map_isZero _ (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun K ⟨⟨m, hm⟩, h⟩ ↦
    ⟨⟨m - n, Plus.TStructure.t.isLE_shift K m n (m - n) (by lia)⟩, fun i ↦ P.prop_of_iso
      (((Plus.homologyFunctor 𝒜 0).shiftIso n i (n + i) rfl).app K).symm (h _)⟩⟩
  ext₂' T hT h₁ h₃ := by
    refine ObjectProperty.le_isoClosure _ _ ⟨exists_isLE_of_distTriang hT h₁.1 h₃.1, fun n ↦ ?_⟩
    obtain ⟨a, d, f, g, h, hS⟩ := exists_shortExact_homology hT n
    exact P.prop_X₂_of_shortExact hS (P.prop_cokernel a (h₃.2 _) (h₁.2 _))
      (P.prop_kernel d (h₃.2 _) (h₁.2 _))

end ComparisonTheorems.GeometricCanonicalBasis
