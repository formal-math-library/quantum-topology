/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperatorsRestrict
import Canon.Lemmas.KTheory.Banach.OddVanishing
import Canon.Lemmas.KTheory.Sections.ChangeGroup
import Canon.Lemmas.KTheory.Sections.Fibre

/-!
# The groups of a point

Over a base with one point the sections of a twisting for a compact group are the compact
operators with a projective action, whose extension is that of a frame.  So their suspensions in
odd degree have zero equivariant `K_0`, and those in even degree have as groups the twisted part
of the representation ring of the extension.  A homomorphism of groups gives one of the
extensions, and the change of group is then the restriction of representations.

## Main results

* `KTheory.CompactOperatorBundle.isCompactOperatorModel`: the sections are the compact operators.
* `KTheory.CompactOperatorBundle.point_k0_eq_zero_of_odd`: odd degrees vanish.
* `KTheory.CompactOperatorBundle.pointEquiv`: even degrees are the twisted classes.
* `KTheory.CompactOperatorBundle.pointEquiv_suspendedRestrict`: the isomorphism is natural in the
  group.
-/

open scoped ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (p : P)

open Classical in
/-- The scalar by which an element over the unit acts; zero away from the kernel of the map to
the group. -/
def frameScalar (e : τ.FrameExtension p) : ℂ :=
  if h : τ.frameHom p e = 1 then (τ.exists_frameRep_eq_smul_one p h).choose else 0

/-- The kernel of the map to the group acts by its scalars. -/
theorem frameRep_eq_frameScalar_smul_one {e : τ.FrameExtension p} (he : τ.frameHom p e = 1) :
    τ.frameRep p e = τ.frameScalar p e • (1 : H →L[ℂ] H) := by
  rw [frameScalar, dif_pos he]
  exact (τ.exists_frameRep_eq_smul_one p he).choose_spec

variable [Subsingleton X] [IsTopologicalGroup G] [CompactSpace G]

/-- Over one point the extension of a frame is compact. -/
instance compactSpace_frameExtension_of_subsingleton : CompactSpace (τ.FrameExtension p) :=
  τ.compactSpace_frameExtension p fun _ => Subsingleton.elim _ _

/-- **Over one point the sections are the compact operators with the projective action of the
extension of a frame.** -/
theorem isCompactOperatorModel :
    IsCompactOperatorModel τ.sectionsAction (τ.frameHom p) (τ.frameScalar p) (τ.frameRep p)
      (τ.frameEval p) where
  continuous_proj := τ.continuous_frameHom p
  surjective_proj := τ.surjective_frameHom p fun _ => Subsingleton.elim _ _
  continuous_rep := τ.continuous_frameRep_apply p
  isometry_rep := τ.norm_frameRep_apply p
  twisted_rep _ hk := τ.frameRep_eq_frameScalar_smul_one p hk
  norm_map := τ.norm_frameEval p
  isCompactOperator := τ.isCompactOperator_frameEval p
  exists_eq _ hT := τ.exists_frameEval_eq p hT
  conj e f := by rw [τ.frameEval_sectionsAction, τ.frameRep_inv]

include p in
/-- **Over one point the groups in odd degree vanish.** -/
theorem point_k0_eq_zero_of_odd {j : ℕ} (hj : Odd j)
    (x : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) : x = 0 := by
  obtain ⟨k, rfl⟩ := hj
  exact (τ.isCompactOperatorModel p).k0_zeroAtInfty_euclidean_odd_eq_zero k x

variable [T2Space G]

/-- **Over one point the groups in even degree are the twisted classes** in the representation
ring of the extension of a frame. -/
def pointEquiv {j m : ℕ} (hj : j = 2 * m) :
    (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 ≃+
      twistedClasses (τ.frameHom p) (τ.frameScalar p) :=
  hj ▸ (τ.sectionsAction.k0EquivEuclideanEven m).symm.trans
    (τ.isCompactOperatorModel p).k0Equiv

/-- The isomorphism is periodicity followed by the isomorphism of the compact operators. -/
theorem pointEquiv_k0EquivEuclideanEven (m : ℕ) (z : τ.sectionsAction.k0) :
    τ.pointEquiv p rfl (τ.sectionsAction.k0EquivEuclideanEven m z) =
      (τ.isCompactOperatorModel p).k0Equiv z :=
  congrArg (τ.isCompactOperatorModel p).k0Equiv
    ((τ.sectionsAction.k0EquivEuclideanEven m).symm_apply_apply z)

variable {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X] [ContinuousSMul K X]
  [MulAction K P] (φ : K →* G) (hφ : Continuous φ) (hX : ∀ (k : K) (x : X), k • x = φ k • x)
  (hP : ∀ (k : K) (p : P), k • p = φ k • p)

omit [Subsingleton X] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The homomorphism of the extensions of a frame over a homomorphism of the groups. -/
def frameExtensionMap : (τ.comapGroup φ hφ hX hP).FrameExtension p →* τ.FrameExtension p :=
  MonoidHom.codRestrict
    (((φ.comp ((τ.comapGroup φ hφ hX hP).frameHom p)).prod
      ((τ.comapGroup φ hφ hX hP).frameUnitary p)))
    (τ.frameSubgroup p) fun e => by
      show φ ((τ.comapGroup φ hφ hX hP).frameHom p e) • p = _
      rw [← hP]
      exact (τ.comapGroup φ hφ hX hP).frameHom_smul p e

omit [Subsingleton X] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The map of the extensions lies over the homomorphism of the groups. -/
theorem frameHom_frameExtensionMap (e : (τ.comapGroup φ hφ hX hP).FrameExtension p) :
    τ.frameHom p (τ.frameExtensionMap p φ hφ hX hP e) =
      φ ((τ.comapGroup φ hφ hX hP).frameHom p e) := rfl

omit [Subsingleton X] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The map of the extensions keeps the operators. -/
theorem frameRep_frameExtensionMap (e : (τ.comapGroup φ hφ hX hP).FrameExtension p) :
    τ.frameRep p (τ.frameExtensionMap p φ hφ hX hP e) =
      (τ.comapGroup φ hφ hX hP).frameRep p e := rfl

omit [Subsingleton X] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- The map of the extensions is continuous. -/
theorem continuous_frameExtensionMap : Continuous (τ.frameExtensionMap p φ hφ hX hP) :=
  continuous_induced_rng.2 ((hφ.comp ((τ.comapGroup φ hφ hX hP).continuous_frameHom p)).prodMk
    (continuous_pi fun x => (τ.comapGroup φ hφ hX hP).continuous_frameRep_apply p x))

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

/-- **The isomorphism is natural in the group**: the change of group is the restriction of
representations along the map of the extensions. -/
theorem pointEquiv_suspendedRestrict {j m : ℕ} (hj : j = 2 * m)
    (x : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    ((τ.comapGroup φ hφ hX hP).pointEquiv p hj
        (AlgAction.suspendedRestrict (τ.isEquivariant_restrictGroup φ hφ hX hP)
          (τ.continuous_restrictGroup φ hφ hX hP) (EuclideanSpace ℝ (Fin j)) x) :
        equivariantK0 (1 : (τ.comapGroup φ hφ hX hP).FrameExtension p →* (ℂ →ₐ[ℂ] ℂ))) =
      restrictMap (σ := (1 : τ.FrameExtension p →* (ℂ →ₐ[ℂ] ℂ)))
        (σ' := (1 : (τ.comapGroup φ hφ hX hP).FrameExtension p →* (ℂ →ₐ[ℂ] ℂ)))
        (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) (τ.continuous_frameExtensionMap p φ hφ hX hP)
        (τ.pointEquiv p hj x) := by
  subst hj
  obtain ⟨y, rfl⟩ := (τ.sectionsAction.k0EquivEuclideanEven m).surjective x
  have h₁ := AlgAction.suspendedRestrict_k0EquivEuclideanEven hφ
    (τ.isEquivariant_restrictGroup φ hφ hX hP) (τ.continuous_restrictGroup φ hφ hX hP) m y
  refine (congrArg Subtype.val ((congrArg ((τ.comapGroup φ hφ hX hP).pointEquiv p rfl) h₁).trans
    ((τ.comapGroup φ hφ hX hP).pointEquiv_k0EquivEuclideanEven p m _))).trans ?_
  rw [τ.pointEquiv_k0EquivEuclideanEven p m y]
  exact (τ.isCompactOperatorModel p).k0Equiv_k0Map_k0Restrict
    ((τ.comapGroup φ hφ hX hP).isCompactOperatorModel p) hφ
    (τ.continuous_frameExtensionMap p φ hφ hX hP) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (τ.isEquivariant_restrictGroup φ hφ hX hP) y

end KTheory.CompactOperatorBundle
