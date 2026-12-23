/-
Deformations of the representations of a surface group in coordinates.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientForm
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold
import Canon.Lemmas.Links2.Proofs.RepresentationSpace.IdentityComponent
import Canon.Published2.RepresentationSpace.Deformation

/-!
# Deformations of representations

The proofs write the infinitesimal deformations of representations in a Lie group in a chart at the
identity.  The module of coefficients and the variation of a parametrised family are the official
ones.

The dimension of the space of conjugacy classes of the representations of a surface group is written
in the proofs with the centre of the Lie algebra, and in the official version with the Lie algebra
of the centre of the group.  For a connected group these are the same.  So, for every Lie group, the
dimension in the proofs is the official one of the identity component.  For a group with several
components the official one can be smaller, by twice the number of dimensions of the centre of the
Lie algebra that the group moves, and it is the official one that the space of conjugacy classes
has.  An example is `O(2)`, in `Canon.Lemmas.Links2.Proofs.RepresentationSpace.CircleIsometries`.
The proofs use their dimension for connected groups alone.

## Main results

* `Published2.Links.RepresentationSpace.adRep_eq`: the module of coefficients.
* `Published2.Links.RepresentationSpace.variation_eq_paramVariation`: the variation of a family.
* `Published2.Links.RepresentationSpace.orbitSpaceDim_eq`: the dimension, for every Lie group and
  every genus.
* `Published2.Links.RepresentationSpace.orbitSpaceDim_sub`,
  `Published2.Links.RepresentationSpace.orbitSpaceDim_eq_iff`: the difference from the official
  dimension of the whole group, and when there is none.
* `Published2.Links.RepresentationSpace.exists_isSmoothQuotient`: the quotient manifold has the
  official dimension, for every Lie group.
-/

open TopologicalSpace Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RepresentationSpace

open Published2.RepresentationSpace

universe u

/-- **The coefficients agree.**  The module of coefficients of the proofs is the official adjoint
module, as an object of the category of representations. -/
theorem adRep_eq {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
    {π : Type} [Group π] (φ : π →* G) :
    Goldman.adRep 𝕜 E φ = Rep.of (adjointModule 𝓘(𝕜, E) φ) :=
  rfl

/-- **The variations agree.**  The variation of a smooth parametrised family of representations in
the chart at the identity is the official one. -/
theorem variation_eq_paramVariation {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(𝕜, E) ∞ G] {π : Type*} [Group π] {n : ℕ}
    {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)}
    (hψ : ∀ γ, ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞ fun y => ψ y γ) (x : V)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    variation 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) ψ x v =
      Goldman.paramVariation (E := E) ψ x v := by
  funext γ
  have hs : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
      (fun z => Goldman.extendParam ψ z γ) x := by
    refine contMDiffAt_subtype_iff.1 ?_
    simp only [Goldman.extendParam_coe]
    exact hψ γ x
  have hF : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) ∞
      (fun z => Goldman.extendParam ψ z γ * (Goldman.extendParam ψ x γ)⁻¹) x :=
    hs.mul contMDiffAt_const
  have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) (I'' := 𝓘(𝕜, E)) x
    (hF.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [Goldman.mfderiv_opens_val] at hc
  refine Eq.trans ?_ (hc.trans (DFunLike.congr_fun
    (LieGroup.ChartCalculus.mfderiv_mul_inv_eq_rightLogDeriv 𝓘(𝕜, E) hs) v))
  refine congrArg (fun f => @id E (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, E) f x v)) ?_
  funext y
  simp

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (G : Type u) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]

/-- The vectors fixed by the official adjoint representation are as many as those fixed by the
adjoint action in the chart at the identity. -/
theorem finrank_invariants : finrank 𝕜 (LieGroup.adRepresentation 𝓘(𝕜, E) G).invariants =
    finrank 𝕜 (Goldman.chartAdRep (G := G) 𝓘(𝕜, E)).invariants := by
  rw [show LieGroup.adRepresentation 𝓘(𝕜, E) G = Goldman.chartAdRep (G := G) 𝓘(𝕜, E) from
    MonoidHom.ext fun k => LinearMap.ext (Goldman.adRepresentation_apply k)]
  rfl

/-- For a connected Lie group and every genus the dimension of the space of conjugacy classes in the
proofs is the official one, or zero if that is negative. -/
theorem orbitSpaceDim_eq_of_preconnected [PreconnectedSpace G] (g : ℕ) :
    Goldman.orbitSpaceDim 𝕜 E G g = (surfaceQuotientDim 𝓘(𝕜, E) G g).toNat := by
  have h : finrank 𝕜 (GroupLieAlgebra 𝓘(𝕜, E) G) = finrank 𝕜 E := rfl
  rw [Goldman.orbitSpaceDim, surfaceQuotientDim, finrank_invariants,
    Goldman.invariants_chartAdRep_eq_center, h, ← Int.toNat_sub]
  push_cast
  ring_nf

/-- **The dimensions agree.**  For every Lie group, connected or not, and every genus the dimension
of the space of conjugacy classes in the proofs is the official one of the identity component of the
group, or zero if that is negative. -/
theorem orbitSpaceDim_eq (g : ℕ) : Goldman.orbitSpaceDim 𝕜 E G g =
    (surfaceQuotientDim 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) g).toNat := by
  rw [← orbitSpaceDim_eq_of_preconnected, Goldman.orbitSpaceDim, Goldman.orbitSpaceDim,
    IdentityComponent.centerSubmodule_eq]

/-- In positive genus the official dimension is not negative, so that nothing is cut off. -/
theorem orbitSpaceDim_eq_of_pos {g : ℕ} (hg : 1 ≤ g) : (Goldman.orbitSpaceDim 𝕜 E G g : ℤ) =
    surfaceQuotientDim 𝓘(𝕜, E) (IdentityComponent 𝕜 E G) g := by
  rw [orbitSpaceDim_eq, Int.toNat_of_nonneg]
  exact add_nonneg (mul_nonneg (by omega) (Int.natCast_nonneg _)) (by positivity)

/-- **The difference** of the dimensions for the whole group.  In positive genus the dimension in
the proofs exceeds the official one by twice the number of dimensions that the centre of the Lie
algebra has more than its part fixed by the group. -/
theorem orbitSpaceDim_sub {g : ℕ} (hg : 1 ≤ g) :
    (Goldman.orbitSpaceDim 𝕜 E G g : ℤ) - surfaceQuotientDim 𝓘(𝕜, E) G g =
      2 * (finrank 𝕜 (Goldman.centerSubmodule 𝓘(𝕜, E) G) -
        finrank 𝕜 (LieGroup.adRepresentation 𝓘(𝕜, E) G).invariants) := by
  have h : finrank 𝕜 (GroupLieAlgebra 𝓘(𝕜, E) G) = finrank 𝕜 E := rfl
  have h' : 2 * finrank 𝕜 E ≤ 2 * g * finrank 𝕜 E := Nat.mul_le_mul_right _ (by omega)
  rw [Goldman.orbitSpaceDim, surfaceQuotientDim, h, Nat.cast_sub (h'.trans (Nat.le_add_right _ _))]
  push_cast
  ring

/-- **When the dimensions of the whole group agree.**  In positive genus the dimension in the proofs
is the official one exactly when the group fixes every vector in the centre of its Lie algebra. -/
theorem orbitSpaceDim_eq_iff [FiniteDimensional 𝕜 E] {g : ℕ} (hg : 1 ≤ g) :
    (Goldman.orbitSpaceDim 𝕜 E G g : ℤ) = surfaceQuotientDim 𝓘(𝕜, E) G g ↔
      ∀ X : GroupLieAlgebra 𝓘(𝕜, E) G, (∀ Y : GroupLieAlgebra 𝓘(𝕜, E) G, ⁅X, Y⁆ = 0) →
        ∀ k : G, LieGroup.adRepresentation 𝓘(𝕜, E) G k X = X := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have hle := Goldman.invariants_chartAdRep_le_center (G := G) 𝓘(𝕜, E)
  rw [← sub_eq_zero, orbitSpaceDim_sub G hg, finrank_invariants]
  refine ⟨fun h X hX k => ?_, fun h => ?_⟩
  · have hc := (Goldman.mem_centerSubmodule_iff_bracket X).2 hX
    rw [← Submodule.eq_of_le_of_finrank_eq hle (by omega)] at hc
    exact (Goldman.adRepresentation_apply k X).trans (hc k)
  · rw [le_antisymm hle fun X hX k => (Goldman.adRepresentation_apply k X).symm.trans
      (h X ((Goldman.mem_centerSubmodule_iff_bracket X).1 hX) k), sub_self, mul_zero]

/-- **The official dimension is that of the quotient manifold**, for every Lie group, connected or
not, with an invariant form on its Lie algebra: an open set of representations with minimal
infinitesimal centraliser on which the group modulo its centre acts freely and properly has a smooth
quotient of this dimension. -/
theorem exists_isSmoothQuotient [FiniteDimensional 𝕜 E] {π : Type} [Group π] {g : ℕ}
    (e : π ≃* SurfaceGroup g) (B : E →L[𝕜] E →L[𝕜] 𝕜)
    (hB : ∀ (k : G) (a b : E), B (LieGroup.adRepresentation 𝓘(𝕜, E) G k a)
      (LieGroup.adRepresentation 𝓘(𝕜, E) G k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) {U : Set (π →* G)}
    (hU : IsOpen[Goldman.homTopology π G] U) (hact : Goldman.ActsFreelyProperlyModCenter U)
    (hmin : U ⊆ Goldman.minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace 𝕜 (Fin (surfaceQuotientDim 𝓘(𝕜, E) G g).toNat)) M)
      (_ : IsManifold
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (surfaceQuotientDim 𝓘(𝕜, E) G g).toNat)) ∞ M) (p : U → M),
      Goldman.IsSmoothQuotient 𝓘(𝕜, E)
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (surfaceQuotientDim 𝓘(𝕜, E) G g).toNat)) U p := by
  rw [Goldman.minimalInfinitesimalCentralizer_eq] at hmin
  refine Goldman.exists_isSmoothQuotient_of_dim U hU
    (fun k φ hφ => hact.choose (QuotientGroup.mk k) φ hφ) hact e B (fun k a b => ?_) hsym hnd
    (Goldman.invariants_chartAdRep_le_center 𝓘(𝕜, E)) hmin ?_
  · rw [← hB k a b]
    exact congrArg₂ (fun x y => B x y) (Goldman.adRepresentation_apply k a).symm
      (Goldman.adRepresentation_apply k b).symm
  · have h : finrank 𝕜 (GroupLieAlgebra 𝓘(𝕜, E) G) = finrank 𝕜 E := rfl
    rw [surfaceQuotientDim, finrank_invariants, h, ← Int.toNat_sub]
    push_cast
    ring_nf

end Published2.Links.RepresentationSpace
