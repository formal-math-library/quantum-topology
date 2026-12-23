/-
Jets of smooth twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Average

/-!
# Jets of smooth twisted functions

The twisted functions of class `L²_1` which are smooth form a dense subspace, and the function is
determined by its jet.

## Main definitions

* `FurtherProofs.PropertyP.IsSmoothJet J w`: the twisted jet `J` is that of the smooth function
  `w`.
* `FurtherProofs.PropertyP.smoothTwisted r V₀ he`: the smooth functions with a jet.
* `FurtherProofs.PropertyP.smoothJet`: their jets.

## Main results

* `FurtherProofs.PropertyP.IsSmoothJet.eq`: the function is determined.
* `FurtherProofs.PropertyP.denseRange_smoothJet`: density.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {he : IsLocalFrameOn I E ∞ e univ}

/-- The twisted jet `J` is that of the smooth twisted function `w`. -/
structure IsSmoothJet (J : TwistedJets r V₀ he) (w : M → V) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, V) ∞ w
  isCarried : IsCarried r V₀ w
  ae_eq : ∀ᵐ x ∂frameVolume e, J.1.1 x = (w x, fun i => frameDeriv e i w x)

namespace IsSmoothJet

variable {J J' : TwistedJets r V₀ he} {w w' : M → V}

theorem add (h : IsSmoothJet J w) (h' : IsSmoothJet J' w') : IsSmoothJet (J + J') (w + w') where
  contMDiff := h.contMDiff.add h'.contMDiff
  isCarried := ⟨fun x => V₀.add_mem (h.isCarried.mem x) (h'.isCarried.mem x), fun g x => by
    rw [Pi.add_apply, Pi.add_apply, h.isCarried.smul, h'.isCarried.smul, map_add]⟩
  ae_eq := by
    filter_upwards [h.ae_eq, h'.ae_eq, Lp.coeFn_add J.1.1 J'.1.1] with x h1 h2 h3
    refine h3.trans ?_
    rw [Pi.add_apply, h1, h2]
    refine Prod.ext rfl (funext fun i => ?_)
    exact (frameDeriv_fun_add e i (h.contMDiff.mdifferentiableAt (by simp))
      (h'.contMDiff.mdifferentiableAt (by simp))).symm

theorem smul (h : IsSmoothJet J w) (c : ℝ) : IsSmoothJet (c • J) (c • w) where
  contMDiff := (c • ContinuousLinearMap.id ℝ V).contDiff.comp_contMDiff h.contMDiff
  isCarried := ⟨fun x => V₀.smul_mem c (h.isCarried.mem x), fun g x => by
    rw [Pi.smul_apply, Pi.smul_apply, h.isCarried.smul, map_smul]⟩
  ae_eq := by
    filter_upwards [h.ae_eq, Lp.coeFn_smul c J.1.1] with x h1 h2
    refine h2.trans ?_
    rw [Pi.smul_apply, h1]
    refine Prod.ext rfl (funext fun i => ?_)
    exact (frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ V)
      (h.contMDiff.mdifferentiableAt (by simp))).symm

theorem sub (h : IsSmoothJet J w) (h' : IsSmoothJet J' w') : IsSmoothJet (J - J') (w - w') := by
  have h1 := h.add (h'.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1

variable (r V₀ he) in
theorem zero : IsSmoothJet (0 : TwistedJets r V₀ he) 0 where
  contMDiff := contMDiff_const
  isCarried := ⟨fun _ => V₀.zero_mem, fun g _ => (map_zero (r g)).symm⟩
  ae_eq := by
    filter_upwards [Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)] with x hx
    refine hx.trans (Prod.ext rfl (funext fun i => ?_))
    exact (frameDeriv_fun_const e i (0 : V) x).symm

/-- **The function is determined by its jet.** -/
theorem eq (h : IsSmoothJet J w) (h' : IsSmoothJet J w') : w = w' := by
  have := isOpenPosMeasure_frameVolume he
  refine (h.contMDiff.continuous.ae_eq_iff_eq (frameVolume e) h'.contMDiff.continuous).1 ?_
  filter_upwards [h.ae_eq, h'.ae_eq] with x h1 h2
  exact congrArg Prod.fst (h1.symm.trans h2)

theorem jet_eq (h : IsSmoothJet J w) (h' : IsSmoothJet J' w) : J = J' := by
  refine Subtype.ext (Subtype.ext (Lp.ext ?_))
  filter_upwards [h.ae_eq, h'.ae_eq] with x h1 h2
  exact h1.trans h2.symm

end IsSmoothJet

variable (r V₀ he) in
/-- The smooth twisted functions of class `L²_1`. -/
def smoothTwisted : Submodule ℝ (M → V) where
  carrier := {w | ∃ J : TwistedJets r V₀ he, IsSmoothJet J w}
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  zero_mem' := ⟨0, .zero r V₀ he⟩
  smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩

variable (r V₀ he) in
/-- The jets of smooth twisted functions. -/
def smoothJet : ↥(smoothTwisted r V₀ he) →ₗ[ℝ] TwistedJets r V₀ he where
  toFun w := w.2.choose
  map_add' w v := (w + v).2.choose_spec.jet_eq (w.2.choose_spec.add v.2.choose_spec)
  map_smul' c w := (c • w).2.choose_spec.jet_eq (w.2.choose_spec.smul c)

theorem isSmoothJet_smoothJet (w : ↥(smoothTwisted r V₀ he)) :
    IsSmoothJet (smoothJet r V₀ he w) w.1 := w.2.choose_spec

/-- **Smooth twisted functions are dense** in those of class `L²_1`. -/
theorem denseRange_smoothJet [FiniteDimensional ℝ V] [T2Space M] [SigmaCompactSpace M] [Fintype G]
    {q : G → ℍ[ℝ]} {p : V →L[ℝ] V} (ht : IsTwist e q) (h : IsTwistedProjection r p V₀) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) : DenseRange (smoothJet r V₀ he) := fun J =>
  induction_on_twisted ht h hτ (Q := fun J => J ∈ closure (range (smoothJet r V₀ he)))
    isClosed_closure (fun J w hw _ hwr hJ => subset_closure
      ⟨⟨w, J, hw, hwr, hJ⟩, (isSmoothJet_smoothJet _).jet_eq ⟨hw, hwr, hJ⟩⟩) J

end FurtherProofs.PropertyP
