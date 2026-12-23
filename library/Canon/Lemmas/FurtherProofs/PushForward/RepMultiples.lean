/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolSum
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding

/-!
# Multiples by representations

Twisted classes are multiplied by classes of representations of the group.  This commutes with
exterior products and push-forwards, and the class of the trivial representation at a point times
that of a representation is the class of this representation.

## Main results

* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.repAct`: multiples at a point.
* `KTheory.ConjugationTwisting.IsPushforwardOfSplitClass.repAct`: multiples of push-forwards from
  the identity element.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

namespace CompactOperatorBundle

section

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G Y H Q} [Unique Y]

/-- The class of an idempotent matrix is that of the representation on its image, for a matrix on
any finite index type. -/
theorem isSplitRepresentationClass_idemClass {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : G →* Matrix κ κ ℂ} (hρ : Continuous ρ) {M : Matrix κ κ (Unitization ℂ σ.sectionAlgebra)}
    (hM : IsIdempotentElem M) (hMq : Intertwines σ.action ρ ρ M) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (h0 : ∀ i j, (M i j).fst = 0) (T : (Fin k → ℂ) →ₗ[ℂ] (κ → H)) (hT : Function.Injective T)
    (hr : Set.range T = Set.range fun (x : κ → H) i => ∑ j, (M i j).snd.1 p (x j))
    (hV : ∀ g w i, T ((V g).mulVec w) i = ∑ j, ρ g i j • (π g : H →L[ℂ] H) (T w j)) :
    σ.IsSplitRepresentationClass V (idemClass σ.action ρ hρ M hM hMq) := by
  let ε := (Fintype.equivFin κ).symm
  refine ⟨p, π, numbered σ.action ρ hρ M hM hMq, LinearMap.funLeft ℂ H ε ∘ₗ T, hπc, hπ,
    fun i j => h0 _ _, rfl, (LinearMap.funLeft_injective_of_surjective ℂ H ε ε.surjective).comp hT,
    ?_, fun g w i => ?_⟩
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx⟩ : T w ∈ Set.range fun (x : κ → H) i => ∑ j, (M i j).snd.1 p (x j) :=
        hr ▸ ⟨w, rfl⟩
      refine ⟨x ∘ ε, funext fun i => ?_⟩
      exact (Equiv.sum_comp ε fun j => (M (ε i) j).snd.1 p (x j)).trans (congrFun hx (ε i))
    · rintro ⟨x, rfl⟩
      obtain ⟨w, hw⟩ : (fun i => ∑ j, (M i j).snd.1 p (x (ε.symm j))) ∈ Set.range T :=
        hr ▸ ⟨x ∘ ε.symm, rfl⟩
      refine ⟨w, funext fun i => (congrFun hw (ε i)).trans ?_⟩
      rw [← Equiv.sum_comp ε]
      exact Finset.sum_congr rfl fun j _ => by rw [ε.symm_apply_apply]; rfl
  · exact (hV g w (ε i)).trans (Equiv.sum_comp ε fun j => ρ g (ε i) j • (π g : H →L[ℂ] H)
      (T w j)).symm

/-- **The class of the trivial representation at a point** times that of a representation is the
class of this representation. -/
theorem IsSplitRepresentationClass.repAct {c : equivariantK0 σ.action}
    (h : σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) :
    σ.IsSplitRepresentationClass V (KTheory.repAct (repClass V hV) c) := by
  obtain ⟨p, π, e, T, hπc, hπ, h0, rfl, hT, hr, hT'⟩ := h
  have he : Intertwines σ.action e.rep e.rep e.matrix := e.equivariant
  rw [show equivariantK0.of e = idemClass σ.action e.rep e.continuous_rep e.matrix
    e.isIdempotentElem he from (idemClass_matrix e).symm, KTheory.repAct, repClass,
    k0Product_idemClass]
  let T' : (Fin k → ℂ) →ₗ[ℂ] (Fin k × Fin e.rank → H) :=
    { toFun := fun w i => w i.1 • T 1 i.2
      map_add' := fun w w' => funext fun i => add_smul _ _ _
      map_smul' := fun z w => funext fun i => mul_smul _ _ _ }
  have hM : ∀ i j : Fin k × Fin e.rank, tensorMatrix (Algebra.ofId ℂ _) (AlgHom.id ℂ _)
      (1 : Matrix (Fin k) (Fin k) ℂ) e.matrix i j =
        if i.1 = j.1 then e.matrix i.2 j.2 else 0 := fun i j => by
    rw [tensorMatrix_apply, Matrix.one_apply]
    split <;> simp
  refine isSplitRepresentationClass_idemClass _ _ _ hπc hπ (fun i j => ?_) T' (fun w w' hw => ?_) ?_
    fun g w i => ?_
  · rw [hM]
    split
    exacts [h0 _ _, rfl]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (hT.ne (one_ne_zero (α := Fin 1 → ℂ)))
    rw [map_zero] at hi
    exact funext fun a => smul_left_injective ℂ hi (congrFun hw (a, i))
  · have hr' : ∀ x : Fin e.rank → H, ∃ z : ℂ, (fun i => ∑ j, (e.matrix i j).snd.1 p (x j)) =
        z • T 1 := fun x => by
      obtain ⟨w, hw⟩ : (fun i => ∑ j, (e.matrix i j).snd.1 p (x j)) ∈ Set.range T := hr ▸ ⟨x, rfl⟩
      refine ⟨w 0, hw.symm.trans ?_⟩
      rw [← map_smul]
      exact congrArg T (funext fun i => by rw [Subsingleton.elim i 0]; simp)
    obtain ⟨x₁, hx₁⟩ : T 1 ∈ Set.range fun (x : Fin e.rank → H) i =>
      ∑ j, (e.matrix i j).snd.1 p (x j) := hr ▸ ⟨1, rfl⟩
    have hN : ∀ (x : Fin k × Fin e.rank → H) i, ∑ j, (tensorMatrix (Algebra.ofId ℂ _)
        (AlgHom.id ℂ _) (1 : Matrix (Fin k) (Fin k) ℂ) e.matrix i j).snd.1 p (x j) =
          ∑ j, (e.matrix i.2 j).snd.1 p (x (i.1, j)) := fun x i => by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1 (fun a _ ha => ?_) (by simp)]
      · exact Finset.sum_congr rfl fun j _ => by rw [hM, if_pos rfl]
      · exact Finset.sum_eq_zero fun j _ => by
          rw [hM, if_neg (Ne.symm ha)]
          rfl
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      refine ⟨fun i => w i.1 • x₁ i.2, funext fun i => (hN _ i).trans ?_⟩
      simp only [map_smul, ← Finset.smul_sum]
      exact congrArg (w i.1 • ·) (congrFun hx₁ i.2)
    · rintro ⟨x, rfl⟩
      choose z hz using fun a => hr' fun b => x (a, b)
      exact ⟨z, funext fun i => ((hN x i).trans (congrFun (hz i.1) i.2)).symm⟩
  · have h1 : ∀ b, ∑ j, e.rep g b j • (π g : H →L[ℂ] H) (T 1 j) = T 1 b := fun b => by
      rw [← hT', MonoidHom.one_apply, Matrix.one_mulVec]
    change (∑ a, V g i.1 a * w a) • T 1 i.2 = _
    rw [Fintype.sum_prod_type, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [T', LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_smul, tensorRep_apply,
      Matrix.kroneckerMap_apply]
    rw [mul_right_comm]

end

section

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X} {μ : Pairing τ₁ τ₂ τ f}

/-- Exterior products are linear over the representation ring. -/
theorem Pairing.IsProduct.repAct {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    μ.IsProduct (KTheory.repAct r x) y (KTheory.repAct r z) := by
  have hp := μ.commutingMaps.isCommutingPair
  have hc := k0Product_assoc (isCommutingPair_numbers τ₁.action) hp hp (isCommutingPair_numbers _)
    (fun _ => AlgHom.commutes _ _) (fun _ => rfl) (fun _ => rfl) r x y
  refine ⟨h.isHomeomorph, ?_, h.augmentation_right, ?_,
    (map_repAct μ.targetMap μ.targetMap_action r z).trans ((congrArg (KTheory.repAct r)
      (h.map_eq_cross.trans (μ.commutingMaps.cross_eq_k0Product x y))).trans (hc.symm.trans
        (μ.commutingMaps.cross_eq_k0Product _ y).symm))⟩
  · exact (map_repAct _ _ r x).trans ((congrArg _ h.augmentation_left).trans (map_zero _))
  · exact (map_repAct _ _ r z).trans ((congrArg _ h.augmentation_product).trans (map_zero _))

/-- Multiples of twisted classes are twisted classes. -/
theorem repAct_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] {z : equivariantK0 τ.action}
    (hz : z ∈ τ.twistedK) (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    KTheory.repAct r z ∈ τ.twistedK :=
  (map_repAct _ _ r z).trans ((congrArg (KTheory.repAct r) hz).trans (map_zero _))

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} {S : SpinorModule G V q}

/-- Push-forwards along tubes are linear over the representation ring. -/
theorem IsTubularPushforward.repAct [T2Space X₂] {b : EquivariantMap G X₂ X}
    {j : EquivariantMap G (X₁ × V) X₂} {hj : IsOpenEmbedding j.1} {κ} {c : equivariantK0 τ₁.action}
    {x : equivariantK0 (τ.pullback b).action} (h : τ.IsTubularPushforward b j hj κ S c x)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    τ.IsTubularPushforward b j hj κ S (KTheory.repAct r c) (KTheory.repAct r x) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨KTheory.repAct r z, hz.repAct r, map_repAct _ _ r z⟩

end

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- **The push-forward of the trivial representation from the identity** times the class of a
representation is the push-forward of this representation. -/
theorem IsPushforwardOfSplitClass.repAct {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {d : ℕ} {H P : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
    {S : SpinOrientation G d} {x : τ.TwistedKDegree d}
    (hx : IsPushforwardOfSplitClass τ S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) x) {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) :
    IsPushforwardOfSplitClass τ S V
      ⟨KTheory.repAct (repClass V hV) x.val, repAct_mem_twistedK x.2 _⟩ :=
  ⟨hx.1, hx.2.elim fun j h => h.elim fun hj h => h.elim fun _ h =>
    ⟨j, hj, _, h.1, h.2.1.repAct hV, h.2.2.imp fun _ h => h.repAct (repClass V hV)⟩⟩

end ConjugationTwisting

end KTheory
