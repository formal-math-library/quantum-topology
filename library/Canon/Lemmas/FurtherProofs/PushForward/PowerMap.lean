/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherNotions.TwistedPairing.ExteriorProduct
import Canon.Lemmas.FurtherProofs.PushPull.Powers

/-!
# Exterior powers of twisted classes

Exterior products of classes of rank zero are biadditive.  So the exterior product of `k` classes of
one circle is a multilinear map, and factors over the tensor power.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_productHom`: exterior products are biadditive.
* `FurtherProofs.PushForward.exists_powerMap`: exterior powers are multilinear.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- **The exterior product** of classes of rank zero is biadditive. -/
theorem exists_productHom (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) :
    ∃ B : τ₁.twistedK →+ τ₂.twistedK →+ τ.twistedK,
      ∀ x y z, μ.IsProduct x.1 y.1 z ↔ z = (B x y).1 := by
  obtain ⟨B, hB, -⟩ := FurtherNotions.TwistedPairing.existsUnique_exteriorProduct μ hf
  exact ⟨B, fun x y z => ⟨fun h => h.unique (hB x y), fun h => h ▸ hB x y⟩⟩

end KTheory.CompactOperatorBundle.Pairing

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {d : ℕ}

/-- The exterior product with one more class is biadditive. -/
theorem exists_snocHom (T : PowerSystem τ d) (k : ℕ) :
    ∃ B : T.CirclesK k →+ τ.TwistedKDegree d →+ T.CirclesK (k + 1), ∀ w y z,
      (T.pairing k).IsProduct ((T.twisting k).alongK0 _ w.val)
        ((τ.suspension d).alongK0 _ y.val) z.val ↔ z = B w y := by
  obtain ⟨B, hB⟩ := (T.pairing k).exists_productHom (PushPull.isHomeomorph_snocMap d k)
  refine ⟨AddMonoidHom.mk' (fun w => AddMonoidHom.mk' (fun y =>
    B ⟨_, CompactOperatorBundle.alongK0_mem_twistedK _ _ w.2⟩
      ⟨_, CompactOperatorBundle.alongK0_mem_twistedK _ _ y.2⟩) fun y y' => ?_) fun w w' => ?_,
    fun w y z => (hB ⟨_, CompactOperatorBundle.alongK0_mem_twistedK _ _ w.2⟩
      ⟨_, CompactOperatorBundle.alongK0_mem_twistedK _ _ y.2⟩ z.val).trans
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩⟩
  · refine Eq.trans (congrArg _ (Subtype.ext ?_)) (map_add (B _) _ _)
    exact map_add _ _ _
  · refine AddMonoidHom.ext fun y => Eq.trans (congrArg (fun a => B a _) (Subtype.ext ?_))
      (DFunLike.congr_fun (map_add B _ _) _)
    exact map_add _ _ _

/-- **Exterior products are multilinear.** -/
theorem exists_powerMultilinearMap (T : PowerSystem τ d) (k : ℕ) :
    ∃ M : MultilinearMap ℤ (fun _ : Fin k => τ.TwistedKDegree d) (T.CirclesK k),
      ∀ x z, T.IsPowerClass k x z ↔ z = M x := by
  induction k with
  | zero =>
    have : Unique (CirclePower G d 0) := Pi.uniqueOfIsEmpty _
    obtain ⟨c, hc, hu⟩ := (T.twisting 0).existsUnique_isSplitRepresentationClass
      (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
    exact ⟨MultilinearMap.constOfIsEmpty ℤ _
      ⟨c, CompactOperatorBundle.IsSplitRepresentationClass.augmentation_eq_zero hc⟩,
      fun x z => ⟨fun h => Subtype.ext (hu _ h), fun h => h ▸ hc⟩⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨B, hB⟩ := exists_snocHom T k
    let B' : T.CirclesK k →ₗ[ℤ] τ.TwistedKDegree d →ₗ[ℤ] T.CirclesK (k + 1) :=
      LinearMap.mk₂ ℤ (fun w y => B w y) (fun w w' y => by simp) (fun n w y => by simp)
        (fun w y y' => by simp) fun n w y => by simp
    refine ⟨(B'.compMultilinearMap M).uncurryRight, fun x z => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨w, hw, h⟩
      rw [(hM _ _).1 hw] at h
      exact (hB _ _ _).1 h
    · exact ⟨M (Fin.init x), (hM _ _).2 rfl, (hB _ _ _).2 h⟩

/-- **Exterior products are multilinear**: they factor over the tensor powers. -/
theorem exists_powerMap (T : PowerSystem τ d) :
    ∃ Ψ : ∀ k, (⨂[ℤ]^k (τ.TwistedKDegree d)) →ₗ[ℤ] T.CirclesK k,
      ∀ k x z, T.IsPowerClass k x z ↔ z = Ψ k (PiTensorProduct.tprod ℤ x) := by
  choose M hM using exists_powerMultilinearMap T
  exact ⟨fun k => PiTensorProduct.lift (M k), fun k x z => by
    rw [PiTensorProduct.lift.tprod]; exact hM k x z⟩

end FurtherProofs.PushForward
