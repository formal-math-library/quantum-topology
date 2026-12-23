/-
Families of metrics on the parts of a four-orbifold between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Piece

/-!
# Families of metrics on pieces between walls

A smooth family of metrics on a four-orbifold, which are the given one off a closed set between
walls, is also one on the part between the walls.

## Main result

* `FurtherProofs.Orbifold.IsPiece.exists_isSmoothFamily`
-/

open scoped ContDiff Matrix
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {r : ℝ}
  {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
  {W : F₁.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}

/-- **Families of metrics on a piece** between walls. -/
theorem IsPiece.exists_isSmoothFamily (h : IsPiece w W) (hG : MetricFrame.IsSmoothFamily G)
    {C : Set M} (hC : IsClosed C) (hCw : ∀ x ∈ C, ∀ k, ε k * (w k).place x < r + 1)
    (hG1 : ∀ l, ∀ x ∉ C, (G l).toFun x = 1) :
    ∃ G' : Λ → T₁.Stretch, MetricFrame.IsSmoothFamily G' ∧
      ∀ l (x : O), (G' l).toFun x = (G l).toFun x := by
  obtain ⟨G₁, j, -, -, hj, hj', hj''⟩ := h.exists_isIdentification
  have hG₁ (l : Λ) (x : M) : (G₁.relative (G l * G₁)).toFun x = (G l).toFun x :=
    Matrix.mul_nonsing_inv_cancel_right _ _ (G₁.det_pos x).ne'.isUnit
  have key (k : T₁.cover.Index) (a b : Fin 4) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × Cover I O => (T₁.cover.turn k z.2 * (G z.1).toFun (proj z.2 : O) *
        (T₁.cover.turn k z.2)ᵀ) a b) (univ ×ˢ T₁.cover.source k) :=
    fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    by_cases hx : ((proj z.2 : O) : M) ∈ C
    · have hx' : proj z.2 ∈ j.source := hj.superset (hCw _ hx)
      refine (hj''.toIsIdentification.symm.contMDiffAt_turned (l := z.1)
        ((hG.mul (MetricFrame.isSmoothFamily_const G₁)).relative G₁) hx' hz.2 a
          b).congr_of_eventuallyEq ?_
      filter_upwards [((j.open_source.preimage continuous_proj).eventually_mem hx').prod_inr_nhds
        z.1] with y hy
      rw [hG₁, j.symm_symm, hj' _ hy]
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) a b)).congr_of_eventuallyEq ?_
      filter_upwards [((hC.isOpen_compl.preimage (continuous_subtype_val.comp
        continuous_proj)).eventually_mem hx).prod_inr_nhds z.1] with y hy
      rw [hG1 y.1 (proj y.2 : O) hy, mul_one, InstantonKnot.MetricFrame.turn_mul_transpose]
  exact ⟨fun l => ⟨fun x => (G l).toFun x, fun x => (G l).det_pos _, fun k a b =>
    (key k a b).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy =>
      ⟨mem_univ l, hy⟩⟩, key, fun l x => rfl⟩

end FurtherProofs.Orbifold
