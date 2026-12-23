import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.UniformRing

/-!
# Complete locally convex Clifford algebras

For a quadratic form `Q` on a topological vector space `H` over `ℂ` there is a universal continuous
linear map `j` from `H` to a complete locally convex algebra with `j v * j v = Q v`.

## Main definitions

* `FurtherTheory.CompleteClifford Q`: the algebra, a completion of the Clifford algebra.

## Main results

* `FurtherTheory.CompleteClifford.exists_lift`: the universal property.
-/

open Topology UniformSpace

noncomputable section

universe u

namespace FurtherTheory

/-- A topological vector space with a dense locally convex subspace is locally convex. -/
theorem locallyConvexSpace_of_isDenseInducing {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (f : E →ₗ[ℝ] F)
    (hf : IsDenseInducing f) : LocallyConvexSpace ℝ F := by
  refine (locallyConvexSpace_iff_exists_convex_subset_zero ℝ F).2 fun U hU => ?_
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  have hK' : f ⁻¹' K ∈ 𝓝 0 := hf.continuous.continuousAt (by rwa [map_zero])
  obtain ⟨s, hs, hsK⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.1 hK'
  refine ⟨closure (f '' s), ?_, (hs.2.linear_image f).closure,
    (hKc.closure_subset_iff.2 (Set.image_subset_iff.2 hsK)).trans hKU⟩
  simpa using hf.closure_image_mem_nhds hs.1

variable {H : Type u} [AddCommGroup H] [Module ℂ H] (Q : QuadraticForm ℂ H)

/-- The Clifford algebra as an algebra over the complex numbers. -/
def CliffordRing : Type u :=
  CliffordAlgebra Q
deriving Ring, Algebra ℂ

namespace CliffordRing

/-- The vectors in the Clifford algebra. -/
def ι : H →ₗ[ℂ] CliffordRing Q :=
  CliffordAlgebra.ι Q

variable [TopologicalSpace H]

/-- The topologies on the Clifford algebra for which it is a locally convex algebra and the vectors
are mapped continuously to it. -/
structure IsAlgebraTopology (t : TopologicalSpace (CliffordRing Q)) : Prop where
  isTopologicalAddGroup : IsTopologicalAddGroup (CliffordRing Q)
  continuousMul : ContinuousMul (CliffordRing Q)
  continuousSMul : ContinuousSMul ℂ (CliffordRing Q)
  locallyConvexSpace : LocallyConvexSpace ℝ (CliffordRing Q)
  continuous_ι : Continuous (ι Q)

theorem isAlgebraTopology_sInf :
    IsAlgebraTopology Q (sInf {t | IsAlgebraTopology Q t}) where
  isTopologicalAddGroup := topologicalAddGroup_sInf fun _ h => h.1
  continuousMul := continuousMul_sInf fun _ h => h.2
  continuousSMul := continuousSMul_sInf fun _ h => h.3
  locallyConvexSpace := .sInf fun _ h => h.4
  continuous_ι := continuous_sInf_rng.2 fun _ h => h.5

instance : UniformSpace (CliffordRing Q) :=
  @IsTopologicalAddGroup.rightUniformSpace _ _ (sInf {t | IsAlgebraTopology Q t})
    (isAlgebraTopology_sInf Q).1

theorem isAlgebraTopology : IsAlgebraTopology Q inferInstance :=
  isAlgebraTopology_sInf Q

instance : IsUniformAddGroup (CliffordRing Q) :=
  have := (isAlgebraTopology Q).1
  isUniformAddGroup_of_addCommGroup

instance : IsTopologicalRing (CliffordRing Q) :=
  have := (isAlgebraTopology Q).2
  { }

instance : ContinuousSMul ℂ (CliffordRing Q) :=
  (isAlgebraTopology Q).3

instance : UniformContinuousConstSMul ℂ (CliffordRing Q) :=
  uniformContinuousConstSMul_of_continuousConstSMul ..

instance : LocallyConvexSpace ℝ (CliffordRing Q) :=
  (isAlgebraTopology Q).4

end CliffordRing

variable [TopologicalSpace H]

/-- The completion of the Clifford algebra in the finest topology for which it is a locally convex
algebra and the vectors are mapped continuously to it. -/
def CompleteClifford : Type u :=
  Completion (CliffordRing Q)
deriving Ring, Algebra ℂ, UniformSpace, IsUniformAddGroup, IsTopologicalRing, CompleteSpace, T0Space

namespace CompleteClifford

instance : ContinuousSMul ℂ (CompleteClifford Q) :=
  continuousSMul_of_algebraMap _ _ ((Completion.continuous_coe (CliffordRing Q)).comp
    (continuous_algebraMap ℂ (CliffordRing Q)))

/-- The vectors in the algebra. -/
def ι : H →ₗ[ℂ] CompleteClifford Q where
  toFun v := (CliffordRing.ι Q v : Completion (CliffordRing Q))
  map_add' v w := by rw [map_add]; exact Completion.coe_add _ _
  map_smul' c v := by rw [map_smul]; exact Completion.coe_smul _ _

theorem continuous_ι : Continuous (ι Q) :=
  (Completion.continuous_coe _).comp (CliffordRing.isAlgebraTopology Q).5

/-- The Clifford algebra is dense in its completion. -/
def ofRing : CliffordRing Q →ₐ[ℂ] CompleteClifford Q :=
  { (Completion.coeRingHom : CliffordRing Q →+* Completion (CliffordRing Q)) with
    commutes' _ := rfl }

theorem isDenseInducing_ofRing : IsDenseInducing (ofRing Q) :=
  Completion.isDenseInducing_coe

instance : LocallyConvexSpace ℝ (CompleteClifford Q) :=
  locallyConvexSpace_of_isDenseInducing ((ofRing Q).toLinearMap.restrictScalars ℝ)
    (isDenseInducing_ofRing Q)

variable {A : Type u} [Ring A] [Algebra ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [ContinuousSMul ℂ A] [LocallyConvexSpace ℝ A] [CompleteSpace A] [T0Space A]

/-- A continuous linear map to a complete locally convex algebra, for which the squares of vectors
are given by the quadratic form, extends to the completed Clifford algebra. -/
theorem exists_lift {g : H →ₗ[ℂ] A} (hg : Continuous g)
    (hQ : ∀ v, g v * g v = algebraMap ℂ A (Q v)) :
    ∃ L : CompleteClifford Q →ₐ[ℂ] A, Continuous L ∧ ∀ v, L (ι Q v) = g v := by
  let G : CliffordRing Q →ₐ[ℂ] A := CliffordAlgebra.lift Q ⟨g, hQ⟩
  have hG : Continuous G := by
    refine continuous_iff_le_induced.2 (sInf_le ⟨topologicalAddGroup_induced G,
      continuousMul_induced G, continuousSMul_induced G.toLinearMap,
      .induced (G.toLinearMap.restrictScalars ℝ), continuous_induced_rng.2 (hg.congr fun v => ?_)⟩)
    exact (CliffordAlgebra.lift_ι_apply g hQ v).symm
  refine ⟨{ Completion.extensionHom G.toRingHom hG with commutes' := fun c => ?_ },
    Completion.continuous_extension, fun v => ?_⟩
  · exact (Completion.extensionHom_coe _ hG _).trans (G.commutes c)
  · exact (Completion.extensionHom_coe _ hG _).trans (CliffordAlgebra.lift_ι_apply g hQ v)

variable {Q} in
/-- Closed conditions on the elements of the algebra are verified on products of vectors. -/
theorem induction {p : CompleteClifford Q → Prop} (hp : IsClosed {x | p x})
    (algebraMap : ∀ c, p (algebraMap ℂ _ c)) (ι : ∀ v, p (ι Q v))
    (mul : ∀ x y, p x → p y → p (x * y)) (add : ∀ x y, p x → p y → p (x + y)) (x) : p x :=
  Completion.induction_on x hp fun y => by
    have h : p (ofRing Q y) := by
      refine CliffordAlgebra.induction (Q := Q) (C := fun y => p (ofRing Q y)) algebraMap ι
        (fun x y hx hy => ?_) (fun x y hx hy => ?_) y
      · exact (map_mul (ofRing Q) x y).symm ▸ mul _ _ hx hy
      · exact (map_add (ofRing Q) x y).symm ▸ add _ _ hx hy
    exact h

theorem ι_mul_ι (v : H) : ι Q v * ι Q v = algebraMap ℂ _ (Q v) :=
  (map_mul (ofRing Q) _ _).symm.trans
    ((congrArg (ofRing Q) (CliffordAlgebra.ι_sq_scalar Q v)).trans ((ofRing Q).commutes _))

/-- The grading involution of the algebra. -/
theorem exists_involute : ∃ P : CompleteClifford Q →ₐ[ℂ] CompleteClifford Q, Continuous P ∧
    (∀ v, P (ι Q v) = -ι Q v) ∧ ∀ x, P (P x) = x := by
  obtain ⟨P, hP, hPι⟩ := exists_lift Q (g := -ι Q) (continuous_ι Q).neg fun v =>
    (neg_mul_neg _ _).trans (ι_mul_ι Q v)
  refine ⟨P, hP, hPι, induction (isClosed_eq (hP.comp hP) continuous_id) (fun c => by simp)
    (fun v => ?_) (fun x y hx hy => ?_) fun x y hx hy => ?_⟩
  · rw [hPι, LinearMap.neg_apply, map_neg, hPι, LinearMap.neg_apply, neg_neg]
  · rw [map_mul, map_mul, hx, hy]
  · rw [map_add, map_add, hx, hy]

/-- The universal property, for algebras that are given by a bilinear multiplication. -/
theorem exists_lift_of_bilinear {A : Type u} [AddCommGroup A] [Module ℂ A] [UniformSpace A]
    [IsUniformAddGroup A] [ContinuousSMul ℂ A] [LocallyConvexSpace ℝ A] [CompleteSpace A]
    [T0Space A] {m : A →ₗ[ℂ] A →ₗ[ℂ] A} (hm : Continuous fun p : A × A => m p.1 p.2) {e : A}
    (assoc : ∀ x y z, m (m x y) z = m x (m y z)) (one : ∀ x, m e x = x ∧ m x e = x)
    {g : H →ₗ[ℂ] A} (hg : Continuous g) (hQ : ∀ v, m (g v) (g v) = Q v • e) :
    ∃ L : CompleteClifford Q →ₗ[ℂ] A, Continuous L ∧ L 1 = e ∧
      (∀ x y, L (x * y) = m (L x) (L y)) ∧ ∀ v, L (ι Q v) = g v := by
  let : Ring A :=
    { ‹AddCommGroup A› with
      mul := fun x y => m x y
      one := e
      mul_assoc := assoc
      one_mul := fun x => (one x).1
      mul_one := fun x => (one x).2
      zero_mul := m.map_zero₂
      mul_zero := fun x => map_zero (m x)
      left_distrib := fun x => map_add (m x)
      right_distrib := m.map_add₂ }
  let : Algebra ℂ A := Algebra.ofModule m.map_smul₂ fun c x y => map_smul (m x) c y
  have : IsTopologicalRing A := { continuous_mul := hm }
  obtain ⟨L, hL, hLι⟩ := exists_lift Q hg fun v =>
    (hQ v).trans (Algebra.algebraMap_eq_smul_one (Q v)).symm
  exact ⟨L.toLinearMap, hL, map_one L, map_mul L, hLι⟩

end CompleteClifford

end FurtherTheory

end
