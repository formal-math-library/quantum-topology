/-
Covariant Sobolev classes of a smooth connection on a closed manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Covariant Sobolev classes on a closed manifold

On a closed manifold with a frame the Sobolev class `L²_{k,A}` of the covariant derivative of a
smooth connection `A` consists of the tensor fields with components of class `L²_k`, so it does not
depend on `A`.

* `FurtherTheory.EmptyLink.memCovariantL2Sobolev_iff`: the comparison.
-/

open Set MeasureTheory Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {A : ι → M → ℍ[ℝ]}

/-- The classes `L²_k` decrease with the order. -/
theorem memFrameL2Sobolev_mono {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {k l : ℕ} (hlk : l ≤ k) {f : M → V} (h : MemFrameL2Sobolev he k f) :
    MemFrameL2Sobolev he l f := by
  induction hlk with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

variable [T2Space M] [CompactSpace M]

/-- The bracket with a smooth function preserves the classes `L²_k`. -/
theorem memFrameL2Sobolev_lie_left {k : ℕ} {a f : M → ℍ[ℝ]} (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a)
    (hf : MemFrameL2Sobolev he k f) : MemFrameL2Sobolev he k fun x => ⁅a x, f x⁆ := by
  have h := hf.clm_field (A := fun x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) (a x))
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip).contMDiff.comp ha)
  exact h.congr_ae (ae_of_all _ fun x => by simp [Ring.lie_def])

/-- The Christoffel terms of the covariant derivative preserve the classes `L²_k`. -/
theorem memFrameL2Sobolev_christoffel [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ) {k j : ℕ}
    {T : (Fin j → ι) → M → ℍ[ℝ]} (hT : ∀ J, MemFrameL2Sobolev he k (T J)) (a : ι)
    (J : Fin j → ι) : MemFrameL2Sobolev he k fun x =>
      ∑ r, ∑ l, frameLeviCivitaCoeff he a (J r) l x • T (Function.update J r l) x := by
  have := FiniteDimensional.complete ℝ E
  have hΓ : ∀ b c, ContMDiff I 𝓘(ℝ) ∞ (frameLeviCivitaCoeff he a b c) := fun b c =>
    ((((contMDiff_structureFunction he a b c).sub (contMDiff_structureFunction he b c a)).add
      (contMDiff_structureFunction he c a b)).div_const 2)
  refine MemFrameL2Sobolev.sum Finset.univ fun r _ =>
    MemFrameL2Sobolev.sum Finset.univ fun l _ => ?_
  exact (hT (Function.update J r l)).clm_field
    (A := fun x => frameLeviCivitaCoeff he a (J r) l x • ContinuousLinearMap.id ℝ ℍ[ℝ])
    ((hΓ _ _).smul contMDiff_const)

/-- **On a closed manifold the covariant Sobolev classes of a smooth connection are those of the
components.** -/
theorem memCovariantL2Sobolev_iff [DecidableEq ι] (hA : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) :
    ∀ (k : ℕ) {j : ℕ} {T : (Fin j → ι) → M → ℍ[ℝ]},
      MemCovariantL2Sobolev he A k T ↔ ∀ J, MemFrameL2Sobolev he k (T J) := by
  intro k
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    intro j T
    constructor
    · rintro ⟨h0, S, hS, hk⟩
      suffices hT : ∀ l ≤ k + 1, ∀ J, MemFrameL2Sobolev he l (T J) from hT _ le_rfl
      intro l
      induction l with
      | zero => exact fun _ => h0
      | succ l ihl =>
        intro hl J
        have hTl := ihl (by omega)
        refine ⟨h0 J, _, fun a => ⟨hS a J, ?_⟩⟩
        refine ((memFrameL2Sobolev_mono (by omega : l ≤ k) (ih.1 hk (Fin.cons a J))).add
          ((memFrameL2Sobolev_lie_left (hA a) (hTl J)).const_smul (-1))).add
          (memFrameL2Sobolev_christoffel he hTl a J) |>.congr_ae (ae_of_all _ fun x => ?_)
        simp [sub_eq_add_neg]
    · intro h
      choose g hg using fun J => (h J).2
      refine ⟨fun J => (h J).1, fun J x => g (Fin.tail J) (J 0) x + ⁅A (J 0) x, T (Fin.tail J) x⁆ -
        ∑ r, ∑ l, frameLeviCivitaCoeff he (J 0) (Fin.tail J r) l x •
          T (Function.update (Fin.tail J) r l) x, fun a J => ?_, ih.2 fun J => ?_⟩
      · refine (hg J a).1.congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
        simp only [Fin.cons_zero, Fin.tail_cons]
        abel
      · refine ((hg (Fin.tail J) (J 0)).2.add
          (memFrameL2Sobolev_lie_left (hA (J 0)) (h (Fin.tail J)).of_succ)).add
          ((memFrameL2Sobolev_christoffel he (fun J => (h J).of_succ) (J 0)
            (Fin.tail J)).const_smul (-1)) |>.congr_ae (ae_of_all _ fun x => ?_)
        simp [sub_eq_add_neg]

end FurtherTheory.EmptyLink
