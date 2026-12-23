/-
The derivative of the series of configuration space integrals along an isotopy.
-/
import Canon.Lemmas.Jacobi.Invariance.AnomalyProduct
import Canon.Lemmas.Jacobi.Invariance.BlockTerm
import Canon.Lemmas.Jacobi.Invariance.FaceSum
import Canon.Lemmas.Jacobi.Invariance.IHXCancel

/-!
# The sum over the diagrams of the values of their faces

In the sum over the diagrams the faces at two trivalent vertices cancel by IHX and those at a
pair with a leg by STU.  The faces at components on blocks of legs give the product of the
anomaly with the series, times the area swept by the tangent.

## Main results

* `Jacobi.Invariance.sum_vertexPairs_eq_zero`
* `Jacobi.Invariance.sum_components_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)

/-- Every face has the weight of the cyclic order. -/
theorem exists_hasWeight_cyclicWeight (F : Face t s) :
    ∃ qA, F.HasWeight (Γ.curve u₀) (cyclicWeight s) qA ∧
      ∀ c c' : Config t s, c.1 = c'.1 → qA c = qA c' :=
  ⟨F.cyclicFaceWeight, F.hasWeight_cyclicFaceWeight _, fun _ _ h => F.cyclicFaceWeight_congr h⟩

/-- **The faces at two trivalent vertices cancel by IHX.** -/
theorem sum_vertices_eq_zero (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) {v w : Fin t} (hvw : v ≠ w) :
    ∑ D ∈ loopFree t s, φ (D.closedClass ℝ) *
      faceValue V D (cyclicWeight s) {Sum.inl v, Sum.inl w} = 0 := by
  obtain ⟨F, ρ, hF, hρ⟩ := exists_gauged_face Γ u₀
    (A := ({Sum.inl v, Sum.inl w} : Finset (Fin t ⊕ Fin s))) (by rw [Finset.card_pair (by simp [hvw])])
  set P : Diagram (Fin t) (Fin s) → Prop := fun D =>
    ∃! i, Diagram.vertexOf (D.pair (Sum.inl (v, i))) = Sum.inl w
  rw [← Finset.sum_filter_of_ne (p := P) fun D hD hne => by_contra fun hP => hne (by
    rw [faceValue_eq_zero_of_vertices V (mem_loopFree.1 hD) (isSectorWeight_cyclicWeight Γ u₀ t s)
      exists_hasWeight_cyclicWeight hvw hP, mul_zero])]
  set f : Diagram (Fin t) (Fin s) → Config t s → ℝ := fun D c => φ (D.closedClass ℝ) *
    (F.cyclicFaceWeight c * F.density V D (isEdgeDirection_edgeTails D) ρ c)
  have hterm : ∀ D ∈ (loopFree t s).filter P,
      IntegrableOn (f D) (F.window (Γ.curve u₀) ρ) ∧
        φ (D.closedClass ℝ) * faceValue V D (cyclicWeight s) {Sum.inl v, Sum.inl w} =
          ∫ c in F.window (Γ.curve u₀) ρ, f D c := fun D hD => by
    have hfree := mem_loopFree.1 (Finset.mem_filter.1 hD).1
    refine ⟨(F.integrableOn_window V hfree (isEdgeDirection_edgeTails D) hρ
      (isSectorWeight_cyclicWeight Γ u₀ t s) (F.hasWeight_cyclicFaceWeight _)).const_mul _, ?_⟩
    rw [integral_const_mul, ← hF, faceValue_eq V hfree (isSectorWeight_cyclicWeight Γ u₀ t s) F hρ
      (F.hasWeight_cyclicFaceWeight _) (isEdgeDirection_edgeTails D)]
  rw [Finset.sum_congr rfl fun D hD => (hterm D hD).2,
    ← integral_finsetSum _ fun D hD => (hterm D hD).1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun c _ => ?_
  have h := F.sum_ihx_density_eq_zero V hvw hF (fun D => D.edgeTails)
    (fun D => isEdgeDirection_edgeTails D) φ ρ c
  rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := (loopFree t s).filter P)
    (by ext D; simp [P])] at h
  calc ∑ D ∈ (loopFree t s).filter P, f D c
      = F.cyclicFaceWeight c * ∑ D ∈ (loopFree t s).filter P, φ (D.closedClass ℝ) *
          algebraMap ℝ ℝ (F.density V D (isEdgeDirection_edgeTails D) ρ c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        simp only [f, Algebra.algebraMap_self, RingHom.id_apply]
        ring
    _ = 0 := by rw [h, mul_zero]

/-- The faces at all pairs of trivalent vertices cancel. -/
theorem sum_vertexPairs_eq_zero (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) :
    ∑ D ∈ loopFree t s, φ (D.closedClass ℝ) *
      ∑ A ∈ vertexPairs t s, faceValue V D (cyclicWeight s) A = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun A hA => ?_
  obtain ⟨v, w, hvw, rfl⟩ := (Finset.mem_filter.1 hA).2
  exact sum_vertices_eq_zero V φ hvw

/-- The weighted values of the components on blocks of one diagram. -/
def componentTerm (D : Diagram (Fin t) (Fin s)) : ℝ :=
  ∑ m ∈ Finset.range (s - 1), ∑ A : Finset (Fin t), ∑ j : Fin s,
    if IsComponent D (blockSet A j (m + 2)) then blockTerm V D A j m else 0

/-- **The faces at components give the anomaly times the series.** -/
theorem sum_components_eq (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    (∑ s ∈ Finset.range (2 * n + 1), (Diagram.circleNamingCount (2 * n - s) s : ℝ)⁻¹ *
        ∑ D ∈ loopFree (2 * n - s) s, φ (D.closedClass ℝ) * componentTerm V D) =
      (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) * φ (∑ i ∈ Finset.range (n + 1),
        bottTaubesAnomalyTerm ℝ i * knotConfigurationTerm ℝ (Γ.curve u₀) (n - i)) := by
  have h := congrArg φ (sum_anomalous_blocks (Γ.curve u₀)
    (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u₀ θ) (fun D A j m => blockTerm V D A j m)
    (fun D => gapIntegral (Γ.curve u₀) (tangentForm Γ u₀) D)
    (fun hs e j D₁ D₂ _ h₁ h₂ => blockTerm_insertBlock j V hs e h₁ h₂)
    (fun D hD hs => sum_gapIntegral_tangentForm Γ u₀ hD hs)
    (fun D _ => gapIntegral_of_no_legs _ _ D) n)
  rw [map_smul, smul_eq_mul] at h
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun D _ => ?_
  simp only [componentTerm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun A _ =>
    Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul, mul_comm]
  · rw [map_zero, mul_zero]

end Jacobi.Invariance
