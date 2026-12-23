/-
Lemmas only: the first homology of the manifold of the knot of a link has no torsion.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.CancellingShift
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TopDegree

/-!
# The first homology of the manifold of the knot of a link

A link with `m + 1` components in the three-sphere becomes a knot in the connected sum of `m` copies
of `S² × S¹`.  On a diagram of waves only the last circles have an intersection number, so the first
homology of this manifold is free.  It is the quotient by the columns of the matrix of intersection
numbers of every diagram.

## Main results

* `FurtherNotions.KnotFloer.free_quotient_of_isKnotification`: the quotient is free.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.AbsoluteGrading
  FloerTheory.GradingAgreement FurtherTheory.FloerNaturality ComparisonTheorems.HatHomology Manifold3
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The quotient by the columns of a matrix whose only entry is a unit is free. -/
theorem free_quotient_of_one_entry {ι κ : Type*} [Finite ι] {Q : Matrix ι κ ℤ} {i : ι} {j : κ}
    (h : Q i j * Q i j = 1) (h0 : ∀ k l, k ≠ i ∨ l ≠ j → Q k l = 0) :
    Module.Free ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (range Q.col)) := by
  let f : (ι → ℤ) →ₗ[ℤ] ({k // k ≠ i} → ℤ) := LinearMap.funLeft ℤ ℤ Subtype.val
  have hf : Surjective f :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have hker : LinearMap.ker f = Submodule.span ℤ (range Q.col) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · have hv' : v = (v i * Q i j) • Q.col j := by
        funext k
        rcases eq_or_ne k i with rfl | hk
        · simp [mul_assoc, h]
        · have h1 : v k = 0 := congrFun hv ⟨k, hk⟩
          simp [h1, h0 k j (Or.inl hk)]
      exact hv' ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨l, rfl⟩
      exact funext fun k => h0 _ _ (Or.inl k.2)
  exact hker ▸ Module.Free.of_equiv (f.quotKerEquivOfSurjective hf).symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- **The first homology is free.**  On every diagram of the manifold of the knot of a link the
quotient by the columns of the matrix of intersection numbers is free. -/
theorem free_quotient_of_isKnotification
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (D : AnalyticDiagram o) :
    Module.Free ℤ ((Fin (D.genus + 1 - 1) → ℤ) ⧸ Submodule.span ℤ
      (range (Matrix.of fun k l => algebraicIntersection (D.lower k) (D.upper l)).col)) := by
  obtain ⟨C, a, b, G, hs, g, ⟨q, hq⟩, hG, -, hlow, hup⟩ := exists_waves_of_isKnotification hK
  have hD := D.isDiagram.isPointed
  have := hD.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨-, ha, hb, hab⟩ := isAttachingFamily_diagram D
  obtain ⟨F⟩ := nonempty_abelianization_equiv_quotient_span hD.isHeegaardDiagram
    D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.range_eq ha hb hab
    (fun _ => rfl) (fun _ => rfl) y
  -- the diagram of the waves
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage g.stage hs
  have hX0 : 0 < X.genus + 1 - 1 := by
    have := hX.genus_pos
    omega
  obtain ⟨φ, hφ, hφX, hl, hu⟩ : ∃ φ : X.Surface → C.diagram.Surface, Bijective φ ∧
      (∀ x, C.map (φ x) = X.inclusion x) ∧
      range (fun i => range (φ ∘ X.lower i)) = range (range ∘ a) ∧
      range (fun i => range (φ ∘ X.upper i)) = range (range ∘ b) := by
    obtain ⟨φ, ⟨-, hl, hu, -⟩, hφ⟩ := hX.exists_pointedDiffeomorphism hs hX0
    exact ⟨φ, φ.bijective, hφ, hl, hu⟩
  have hdis : ∀ {γ : Fin (X.genus + 1 - 1) → Circle → X.Surface},
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      Injective fun i => range (φ ∘ γ i) := fun hγ =>
    Transport.injective_range_of_disjoint fun i j hij => by
      simpa only [range_comp] using disjoint_image_of_injective hφ.1 (hγ hij)
  obtain ⟨σ, hσ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint g.lower.disjoint)
    (hdis (pointed X hX0).lower_disjoint) hl.symm
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint g.upper.disjoint)
    (hdis (pointed X hX0).upper_disjoint) hu.symm
  obtain ⟨w₀⟩ : Nonempty (Fin C.diagram.k) := ⟨⟨0, by have := C.k_eq_one; omega⟩⟩
  have hfam : ∀ {c : Fin (m + 1) → Circle → C.diagram.Surface}, IsSystem (range C.diagram.w) c →
      ∀ σ : Fin (X.genus + 1 - 1) ≃ Fin (m + 1), IsAttachingFamily (fun k => c (σ k))
        (C.diagram.w w₀) := fun {c} hc σ => by
    have hU : circleSet (fun k => c (σ k)) = ⋃ k, range (c k) :=
      σ.surjective.iUnion_comp fun k => range (c k)
    refine ⟨fun k => hc.isSmoothEmbedding _, fun k l h => hc.disjoint (σ.injective.ne h),
      hU ▸ hc.isPreconnected_compl, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ h)
    exact disjoint_left.1 (hc.disjoint_avoid k) hk (mem_range_self _)
  have htr := FloerTheory.TorsionNonvanishing.isTransversePair_of_crosses g.crosses
  have hmap : ∀ {γ : Circle → X.Surface} {δ : Circle → C.diagram.Surface},
      range (φ ∘ γ) = range δ → range (C.map ∘ δ) = range (X.inclusion ∘ γ) := fun {γ δ} h => by
    rw [range_comp, ← h, ← range_comp]
    exact congrArg range (funext fun t => hφX (γ t))
  obtain ⟨F'⟩ := nonempty_abelianization_equiv_quotient_span (a := fun k => a (σ k))
    (b := fun k => b (τ k)) X.isDiagram.isPointed.isHeegaardDiagram C.placed.isEmbedding
    (by
      rw [← X.isDiagram.complexStructure.range_eq, ← hφ.2.range_comp C.map]
      exact congrArg range (funext hφX))
    (hfam g.lower σ) (hfam g.upper τ) (fun k l => htr (σ k) (τ l)) (fun k => hmap (hσ k))
    (fun k => hmap (hτ k)) y
  -- only the last circles have an intersection number
  have hfree := free_quotient_of_one_entry
    (Q := Matrix.of fun k l => algebraicIntersection (a (σ k)) (b (τ l)))
    (i := σ.symm (Fin.last m)) (j := τ.symm (Fin.last m)) (by
      simp only [Matrix.of_apply, Equiv.apply_symm_apply]
      exact algebraicIntersection_mul_self_of_meet_once
        (g.lower.isSmoothEmbedding _).isEmbedding.injective
        (g.upper.isSmoothEmbedding _).isEmbedding.injective hq (htr _ _)) fun k l hkl => by
    rw [Matrix.of_apply]
    rcases ne_or_eq (σ k) (τ l) with h | h
    · exact algebraicIntersection_eq_zero_of_disjoint (disjoint_of_waves hG hlow hup h)
    · obtain ⟨i, hi⟩ | hl := (σ k).eq_castSucc_or_eq_last
      · rw [← h, hi]
        exact IsTranslateBand.algebraicIntersection_eq_zero (E := g.diagram) (G := G i)
          ⟨hG.isBand i, fun _ hp => notMem_othersOfPair_of_waves g hG hlow hup hp, hlow i, by
            simp only [wave_quarter_eq_lensHeight]
            exact hup i⟩
      · rcases hkl with hk | hl'
        · exact absurd (σ.eq_symm_apply.2 hl) hk
        · exact absurd (τ.eq_symm_apply.2 (h.symm.trans hl)) hl'
  exact Module.Free.of_equiv (F'.symm.trans F).toIntLinearEquiv

end FurtherNotions.KnotFloer

end
