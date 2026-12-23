/-
The extended Hessian of a perturbed Chern-Simons function on a closed three-manifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.BoundedTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extended
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.TermDerivative

/-!
# The perturbed Hessian

A perturbation of the Chern-Simons function adds the derivative of its gradient to the extended
Hessian.  This term is symmetric and bounded in all orders.  So the perturbed Hessian is symmetric
and solvable, and if it has no kernel, it is bijective on the smooth pairs and has a gap at zero.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceTerm.hessianTerm`: the term of the perturbation.
* `FurtherProofs.InstantonKnot.SliceTerm.hessian`: the perturbed Hessian.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.isBoundedTerm_hessianTerm`: the term has order zero.
* `FurtherProofs.InstantonKnot.SliceTerm.isSymmetric_hessian`,
  `FurtherProofs.InstantonKnot.SliceTerm.solvableOperator_hessian`: symmetry and solvability.
* `SpectralFlow.SolvableOperator.exists_gap`: operators without kernel.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

omit [T2Space N] [CompactSpace N] in
/-- The one-form of a smooth pair. -/
theorem isConnection_snd (u : SmoothSection F.imaginaryPairs) :
    F.IsConnection fun x => (u x).1.snd :=
  ⟨(QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).2, fun x i => (u x).2.2 i⟩

variable [MeasurableSpace N] [BorelSpace N] (S : SliceTerm F)
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

/-- The term of a perturbation in the extended Hessian. -/
def hessianTerm (hA : F.IsConnection A) : End ℝ (SmoothSection F.imaginaryPairs) where
  toFun u := .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2 (0, S.deriv A (fun y => (u y).1.snd) x),
      zero_mem _, (isConnection_deriv hA (isConnection_snd u)).2 x⟩)
    (QuaternionBundle.isSmooth_imaginaryPairs.2
      ⟨MetricBundle.isSmooth_zero, (isConnection_deriv hA (isConnection_snd u)).1⟩)
  map_add' u v := DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (add_zero _).symm (congrFun (S.deriv_add hA (isConnection_snd u) (isConnection_snd v)) x)))
  map_smul' c u := DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (smul_zero c).symm (congrFun (S.deriv_smul c hA (isConnection_snd u)) x)))

variable {S} (hA : F.IsConnection A) (hB : F.IsConnection B)

/-- The first part of the term. -/
@[simp]
theorem hessianTerm_fst (u : SmoothSection F.imaginaryPairs) (x : N) :
    (S.hessianTerm hA u x).1.fst = 0 := rfl

/-- The second part of the term. -/
@[simp]
theorem hessianTerm_snd (u : SmoothSection F.imaginaryPairs) (x : N) :
    (S.hessianTerm hA u x).1.snd = S.deriv A (fun y => (u y).1.snd) x := rfl

/-- **The term is symmetric.** -/
theorem isSymmetric_hessianTerm : (S.hessianTerm hA).IsSymmetric := fun u v => by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    ((S.integral_inner_deriv hA (isConnection_snd u) (isConnection_snd v)).trans
      (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans
      (zero_add _))
  · exact ((WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_right _)).trans
      (zero_add _))).symm

/-- The term is bounded in all orders. -/
private theorem exists_eLpNorm_orderSize_le (m : ℕ) : ∃ C : ℝ≥0, ∀ u,
    eLpNorm (F.imaginaryPairs.orderSize m (S.hessianTerm hA u)) 2 T.volume ≤
      C * eLpNorm (F.imaginaryPairs.orderSize m u) 2 T.volume := by
  have h := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  obtain ⟨C, hC⟩ := S.exists_eLpNorm_orderSize_deriv_le hA m
  refine ⟨C, fun u => le_trans (eLpNorm_mono_enorm fun x => ?_) ((hC _ (isConnection_snd u)).trans
    (mul_le_mul_right (eLpNorm_mono_enorm fun x => ?_) _))⟩
  · exact (MetricBundle.orderSize_restrict m x h (S.hessianTerm hA u).isSmooth).trans_le
      (MetricBundle.orderSize_inr_le m x (isConnection_deriv (S := S) hA (isConnection_snd u)).1)
  · exact (MetricBundle.orderSize_snd_le m x ((MetricBundle.isSmooth_restrict h).1
      u.isSmooth)).trans_eq (MetricBundle.orderSize_restrict m x h u.isSmooth).symm

/-- **The term has order zero.** -/
theorem isBoundedTerm_hessianTerm : IsBoundedTerm (QuaternionBundle.solvableOperator_hessian hB.1)
    (S.hessianTerm hA) := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian hB.1
  have h1 (m : ℕ) : h.solvableOperator.IsScaleBounded m m (S.hessianTerm hA) :=
    let ⟨_, hC⟩ := exists_eLpNorm_orderSize_le hA m
    MetricBundle.isScaleBounded_of_orderSize h hC
  exact ⟨h1 0, 0, fun n _ => h1 n⟩

variable (S) in
/-- **The extended Hessian of the perturbed function.** -/
def hessian : End ℝ (SmoothSection F.imaginaryPairs) :=
  F.hessian hA.1 + S.hessianTerm hA

/-- The perturbed Hessian is symmetric. -/
theorem isSymmetric_hessian : (S.hessian hA).IsSymmetric :=
  (QuaternionBundle.isSymmetric_hessian hA.1).add (isSymmetric_hessianTerm hA)

/-- **The perturbed Hessian is solvable.** -/
theorem solvableOperator_hessian : SpectralFlow.SolvableOperator (S.hessian hA) := by
  obtain ⟨a, b, h⟩ := QuaternionBundle.exists_isDirac_hessian hA.1
  exact (isBoundedTerm_hessianTerm hA hA).solvableOperator_add
    (fun _ hx => h.exists_embed_eq_of_mem_range 0 hx) (isSymmetric_hessianTerm hA)

end SliceTerm

end FurtherProofs.InstantonKnot

namespace SpectralFlow

/-- **A solvable operator without kernel** is surjective and bounded below. -/
theorem SolvableOperator.exists_gap {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) (h : ∀ u, T u = 0 → u = 0) :
    Function.Surjective T ∧ ∃ δ > 0, ∀ u, δ * ‖u‖ ≤ ‖T u‖ := by
  refine ⟨fun f => ?_, ?_⟩
  · obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [h z (hz.trans (zero_smul ℝ z)), inner_zero_right]
    exact ⟨u, by simpa using hu⟩
  · obtain ⟨δ, hδ, hb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub (x := 0)
      ((Submodule.eq_bot_iff _).2 fun u hu => h u
        ((mem_eigenspace_toPMap_iff.1 hu).trans (zero_smul ℝ u)))
    exact ⟨δ, hδ, fun u => by simpa using hb u⟩

end SpectralFlow
