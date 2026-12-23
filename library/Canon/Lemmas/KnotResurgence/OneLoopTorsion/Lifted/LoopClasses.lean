/-
The class of a closed edge path in a cusp torus in the chains of the spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineChains
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusSections
import Canon.Lemmas.Torsion.AdjointChoices
import Canon.Lemmas.Torsion.BlockLoops
import Canon.Lemmas.Triangulation.UniversalChains.EdgePaths

/-!
# The class of a curve on a cusp

A closed edge path of a triangulation in a cusp torus whose class is conjugate to that of a chain
on the spine, and whose class fixes a single line, has a parallel vector that is a multiple of the
vector of the cusp.  A chain map to the spine carries its twisted chain to that multiple of the
chain on the spine, up to a boundary.

* `TuraevViro.GluedTetrahedra.Decoration.exists_loopClass`: the statement.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.Spinor Torsion
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M} (D : T.Decoration)
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  {R : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) ℂ}
  (hA : ∀ t b, D.adTrans t b = R (T.sideLoop γ t b)) (hloc : T.HasLocalCharts γ)
  (h : T.IsOrientedIdeal) (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x)

include hA hloc in
/-- **The class of a closed edge path on a cusp.** -/
theorem exists_loopClass (hexact : IsAugmentedExact (TriangulationB.augmentation x₀)
      (spineMatrix γ h)) (f₀ : Matrix (T.SpineCell 0) (K.Simplex 0) (LoopRing x₀))
    (f₁ : Matrix (T.SpineCell 1) (K.Simplex 1) (LoopRing x₀))
    (hf : spineMatrix γ h 0 * f₁ = f₀ * K.universalBoundary γK 0)
    (hf0 : ∀ q, ∑ p, TriangulationB.augmentation x₀ (f₀ p q) = 1) {c : T.Cusp}
    (hpre : IsPreconnected (T.cuspTorus c))
    (hK : ∀ y ∈ T.cuspTorus c, ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus c ∧ y ∈ K.carrier s)
    (u : Fin K.numVertices → Fin 3 → ℂ)
    (hu0 : ∀ x, K.vertex x ∈ T.cuspTorus c → u x ≠ 0)
    (hu : ∀ x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ T.cuspTorus c →
      R (K.edgeLoop γK x y) *ᵥ u x = u y)
    {m : ℕ} (v : Fin (m + 1) → Fin K.numVertices) (hv : ∀ k, {v k, v (k + 1)} ∈ K.faces)
    (hvA : ∀ k, K.carrier {v k, v (k + 1)} ⊆ T.cuspTorus c) {t : T.Tet} {a : Fin 4}
    (x' : T.SpineCell 1 → LoopRing x₀) {g' b : FundamentalGroup M x₀}
    (hx' : spineMatrix γ h 0 *ᵥ x' = fun p =>
      if p = t then MonoidAlgebra.single g' 1 - 1 else 0)
    (hconj : g' * b = b * K.edgeWalk γK v (m + 1))
    (hb : R b *ᵥ D.cuspVec γ R (γK (K.vertex (v 0))) = sqVec (D.v t a))
    (hfix : ∀ P, R g' *ᵥ P = P → ∃ s : ℂ, P = s • sqVec (D.v t a)) :
    ∃ s : ℂ, s ≠ 0 ∧
      (∀ x, K.vertex x ∈ T.cuspTorus c → u x = s • D.cuspVec γ R (γK (K.vertex x))) ∧
      ∃ w, Matrix.comp _ _ _ _ ℂ ((spineMatrix γ h 1).map (representationBlocks R)) *ᵥ w =
        Matrix.comp _ _ _ _ ℂ (f₁.map (representationBlocks R)) *ᵥ K.edgeLoopChain v u -
          s • blockVec (representationBlocks R) x' (sqVec (D.v t a)) := by
  have huv := fun j => hu _ _ (hv j) (hvA j)
  have hv0 : K.vertex (v 0) ∈ T.cuspTorus c :=
    hvA 0 (K.vertex_mem_carrier (Finset.mem_insert_self _ _))
  have hPfix := TriangulationB.mulVec_edgeWalk_closed K γK v R u huv
  obtain ⟨s, hs⟩ := D.exists_eq_smul_cuspVec γ (γK (K.vertex (v 0))) hconj hb hfix hPfix
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hu0 _ hv0 (hs.trans (zero_smul _ _))
  refine ⟨s, hs0, fun x hx => ?_, ?_⟩
  · refine K.forall_vertex_of_edges hpre hK
      (fun x => u x = s • D.cuspVec γ R (γK (K.vertex x))) (fun x y hxy hsub hP => ?_) hv0 hs hx
    rw [← hu x y hxy hsub, hP, mulVec_smul,
      D.apply_edgeLoop_mulVec_cuspVec γ hA hloc K γK hxy (hsub.trans (subset_iUnion _ c))]
  · let g : LoopRing x₀ := MonoidAlgebra.single (K.edgeWalk γK v (m + 1)) 1
    let p₀ : K.Simplex 0 := ⟨{v 0}, K.mem_faces_of_subset (hv 0)
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _),
      Finset.card_singleton _⟩
    have hp₀ : ∀ p : K.Simplex 0, p.vertex 0 = v 0 ↔ p = p₀ := by
      intro p
      have hmem : ∀ q : K.Simplex 0, q.1 = {q.vertex 0} := fun q =>
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))
          (by rw [q.2.2, Finset.card_singleton])).symm
      refine ⟨fun e => Subtype.ext (by rw [hmem p, e]), ?_⟩
      rintro rfl
      exact Finset.mem_singleton.1
        (show p₀.vertex 0 ∈ ({v 0} : Finset _) from Finset.orderEmbOfFin_mem _ _ _)
    have hx : spineMatrix γ h 0 *ᵥ (f₁ *ᵥ K.edgeWalkChain γK v) =
        fun p => f₀ p p₀ * (g - 1) := by
      rw [mulVec_mulVec, hf, ← mulVec_mulVec, K.universalBoundary_mulVec_edgeWalkChain γK v hv]
      funext p
      simp only [mulVec, dotProduct, hp₀, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, g]
    have hx'' : spineMatrix γ h 0 *ᵥ x' = fun p => (if p = t then (1 : LoopRing x₀) else 0) *
        (MonoidAlgebra.single g' 1 - 1) := by
      rw [hx']
      funext p
      split_ifs <;> simp
    obtain ⟨y, hy⟩ := exists_mulVec_eq_blockVec_sub (representationBlocks R)
      (TriangulationB.augmentation x₀) hexact hx hx'' (hf0 p₀) (by simp [apply_ite])
      (a := MonoidAlgebra.single b 1)
      (by simp only [g, MonoidAlgebra.single_mul_single, hconj, mul_one])
      (by simp [TriangulationB.augmentation])
      (P := u (v 0))
      (by rw [representationBlocks_single, one_smul, hPfix])
    refine ⟨-y, ?_⟩
    rw [mulVec_neg, hy, K.edgeLoopChain_eq_blockVec γK v R u huv, comp_map_mulVec_blockVec,
      representationBlocks_single, one_smul, hs, mulVec_smul, hb, blockVec_smul]
    abel

end TuraevViro.GluedTetrahedra.Decoration

end
