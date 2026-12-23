/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.TwistingClasses
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero

/-!
# The class of the constant section one

When the constant function one is a section, as for a compact base and a Hilbert space of finite
dimension, its class is a unit for exterior products, it is kept by extension by zero along a
surjective open embedding, and for a representation of dimension zero it is the Thom class.

## Main results

* `KTheory.CompactOperatorBundle.oneClass`: the class.
* `KTheory.CompactOperatorBundle.Pairing.isProduct_oneClass`: the product of two such classes.
* `KTheory.CompactOperatorBundle.pushOpen_oneClass`: its extension by zero.
* `KTheory.SpinorModule.thomClass_eq_oneClass`: the Thom class in dimension zero.
-/

noncomputable section

open Matrix Topology

namespace KTheory

/-- Idempotents of rank one with equal entries and representations one have equal classes. -/
theorem equivariantK0.of_eq_of_rank_one {G R : Type*} [Group G] [TopologicalSpace G] [Semiring R]
    [Algebra ℂ R] {α : G →* (R →ₐ[ℂ] R)} {P Q : EquivariantIdempotent α} (hP : P.rank = 1)
    (hQ : Q.rank = 1) (hm : ∀ i j k l, P.matrix i j = Q.matrix k l) (hPr : P.rep = 1)
    (hQr : Q.rep = 1) : equivariantK0.of P = equivariantK0.of Q :=
  equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (finCongr (hP.trans hQ.symm)) (Matrix.ext fun k l => (hm _ _ k l).symm)
    fun g => by rw [hPr, hQr]; simp [MonoidHom.one_apply])

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (h : τ.IsSection 1)

/-- The idempotent of the constant section one. -/
def oneIdempotent : EquivariantIdempotent τ.action :=
  τ.idempotentOfSection ⟨1, h⟩ (Subtype.ext (funext fun _ => mul_one _)) fun _ => rfl

/-- Its class. -/
def oneClass : equivariantK0 τ.action :=
  equivariantK0.of (τ.oneIdempotent h)

/-- It has rank zero, as one is a section. -/
theorem augmentation_oneClass : τ.augmentation (τ.oneClass h) = 0 :=
  FurtherNotions.TwistedPairing.augmentation_idempotentOfSection τ _ _ _

variable {X₁ X₂ H₁ H₂ P₁ P₂ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {f : EquivariantMap G (X₁ × X₂) X}

variable {τ} in
/-- The product of the classes of the sections one is the class of the section one. -/
theorem Pairing.isProduct_oneClass (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    (h₁ : τ₁.IsSection 1) (h₂ : τ₂.IsSection 1) :
    μ.IsProduct (τ₁.oneClass h₁) (τ₂.oneClass h₂) (τ.oneClass h) := by
  refine ⟨hf, τ₁.augmentation_oneClass h₁, τ₂.augmentation_oneClass h₂,
    τ.augmentation_oneClass h, ?_⟩
  change equivariantK0.of ((τ.oneIdempotent h).map μ.targetMap μ.targetMap_action) =
    equivariantK0.of (μ.commutingMaps.prod (τ₁.oneIdempotent h₁) (τ₂.oneIdempotent h₂))
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i j k l => Subtype.ext ?_) rfl
    (MonoidHom.ext fun g => ?_)
  · change (μ.targetMap ((⟨1, h⟩ : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra)).1 =
      (μ.commutingMaps.left ((⟨1, h₁⟩ : τ₁.sectionAlgebra) : Unitization ℂ τ₁.sectionAlgebra) *
        μ.commutingMaps.right ((⟨1, h₂⟩ : τ₂.sectionAlgebra) : Unitization ℂ τ₂.sectionAlgebra)).1
    simp [Pairing.targetMap, Pairing.commutingMaps, Unitization.lift_apply, Pairing.ofTarget,
      Pairing.ofLeft, Pairing.ofRight, Prod.ext_iff]
    rfl
  · ext i j
    simp [CommutingMaps.prod, CommutingMaps.prodRep, oneIdempotent, idempotentOfSection]
    rfl

variable {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- Along a surjective open embedding the class of the section one extends to itself. -/
theorem pushOpen_oneClass (ha : (τ.pullback a).IsSection 1) (hb : (τ.pullback b).IsSection 1)
    (hs : Function.Surjective j.1) :
    τ.pushOpen a b j hab hj ((τ.pullback a).oneClass ha) = (τ.pullback b).oneClass hb := by
  change equivariantK0.of (((τ.pullback a).oneIdempotent ha).map (τ.extendUnit a b j hab hj)
    (τ.extendUnit_action a b j hab hj)) = equivariantK0.of ((τ.pullback b).oneIdempotent hb)
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i k l m => ?_) rfl rfl
  change τ.extendUnit a b j hab hj ((⟨1, ha⟩ : (τ.pullback a).sectionAlgebra) :
      Unitization ℂ (τ.pullback a).sectionAlgebra) =
    ((⟨1, hb⟩ : (τ.pullback b).sectionAlgebra) : Unitization ℂ (τ.pullback b).sectionAlgebra)
  simp [extendUnit, Unitization.lift_apply]
  refine Subtype.ext (funext fun r => ?_)
  obtain ⟨y, hy⟩ := hs r.1.1
  have hr : r = τ.frameMap a b j hab
      ⟨(y, r.1.2), ((hab y).symm.trans (congrArg b.1 hy)).trans r.2⟩ :=
    Subtype.ext (Prod.ext hy.symm rfl)
  rw [hr]
  exact (τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply _ _ _

end CompactOperatorBundle

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q)

/-- In dimension zero, with even spinors and the trivial representation, the Thom class is the
class of the section one. -/
theorem thomClass_eq_oneClass (hm : S.m = 0) (he : ∀ i, S.even i = true) (hr : S.rep = 1)
    (h : (trivialTwisting G V ℂ).IsSection 1) :
    S.thomClass = (trivialTwisting G V ℂ).oneClass h := by
  have hodd : S.oddProj = 0 := by
    ext i j
    simp [oddProj, he, Matrix.diagonal_apply]
  have h0 : equivariantK0.of S.oddIdempotent = 0 :=
    equivariantK0.of_eq_zero_of_matrix_eq_zero _ (by
      change S.oddProj.map _ = 0
      rw [hodd]
      exact Matrix.map_zero _ (map_zero _))
  rw [thomClass, h0, sub_zero]
  refine equivariantK0.of_eq_of_rank_one (show 2 ^ S.m = 1 by rw [hm, pow_zero]) rfl
    (fun i j k l => ?_) hr rfl
  have hsub : Subsingleton (Fin (2 ^ S.m)) := by rw [hm]; exact Fin.subsingleton_one
  have hij : i = j := @Subsingleton.elim _ hsub i j
  have hc : ∀ v, S.clifford v = 0 := fun v => by
    ext i' j'
    exact S.clifford_odd v i' j' (by rw [he, he])
  have hq : ∀ v, q v = 0 := fun v => by
    have h' := S.clifford_mul_self v
    rw [hc, mul_zero] at h'
    rcases smul_eq_zero.1 h'.symm with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 one_ne_zero
  simp [graphIdempotent, graphMatrix, CompactOperatorBundle.oneIdempotent,
    CompactOperatorBundle.idempotentOfSection, hodd, scalarSection, graphProj, hc, hq, hij,
    evenProj, he]
  refine Unitization.ext rfl (Subtype.ext (funext fun r => ?_))
  exact (congrArg (fun c : ℂ => c • (1 : ℂ →L[ℂ] ℂ)) (Matrix.one_apply_eq j)).trans (one_smul ℂ _)

end SpinorModule

end KTheory

end
