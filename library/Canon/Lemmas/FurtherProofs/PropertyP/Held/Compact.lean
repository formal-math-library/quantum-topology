/-
The linearised equation with a term on an end at forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Linearization

/-!
# The linearised equation at different forms

A perturbation may be a term of the slices on a product end, so that its derivative is not compact.
The derivatives at two forms of class `L²_1` still differ by a compact operator.

## Main results

* `FurtherProofs.PropertyP.perturbationDeriv_sub_mem_approximable`: the perturbation.
* `FurtherProofs.PropertyP.sliceDeriv_sub_mem_approximable`: the linearised equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {τ : M → ℝ}
  {P : Perturbation (I := I) e q} (ht : IsTwist e q) (hA : IsConnection I q A)
  (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The derivatives of a perturbation** at two forms of class `L²_1` differ by a compact operator,
if the perturbation is a term of the slices far out. -/
theorem perturbationDeriv_sub_mem_approximable {r₀ : ℝ} (hP : P.IsLocalOver fun x => max r₀ (τ x))
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd 0 ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  have hc : Continuous (perturbationDeriv P hA hC ht hd) :=
    (LipschitzWith.of_dist_le_mul (K := perturbationBound P C) fun J J' => by
      simpa only [dist_eq_norm] using norm_perturbationDeriv_sub_le hA hC ht hd J J').continuous
  refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
    (Q := fun J => perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd 0 ∈
      approximable _ _) (isClosed_closure.preimage (hc.sub continuous_const))
      (fun J w hw hwc hwr hJ => ?_) J
  have hw' : IsSmoothJet J w := ⟨hw, hwr, hJ⟩
  obtain ⟨R, hR⟩ := hwc.isCompact.exists_bound_of_continuousOn hτ.contMDiff.continuous.continuousOn
  set r := max R r₀
  have hr0 : r₀ ≤ r := le_max_right _ _
  have hwR : ∀ x, r < τ x → w x = 0 := fun x hx => by_contra fun h =>
    ((le_abs_self _).trans ((hR x (subset_tsupport _ h)).trans (le_max_left R r₀))).not_gt hx
  set T := perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd 0
  have hθ := hτ.isBoundedCutoff_step r
  set S := twistedJetSmul ht ht.isIsometricAction_twistForm he hθ fun g x => by rw [hτG]
  -- the difference only sees the part below `r`
  have hTS : ∀ K, T K = T (S K) := fun K => by
    refine congrFun (hd.equalizer T.continuous (T.continuous.comp S.continuous)
      (funext fun v => ?_)) K
    have hv := isSmoothJet_smoothJet v
    have hv' := hv.twistedJetSmul ht ht.isIsometricAction_twistForm hθ fun g x => by rw [hτG]
    set K := smoothJet (twistForm q) imaginaryForms he v
    have hA0 : IsConnection I q (A + components (0 : M → FormSpace)) :=
      hA.add (IsSmoothJet.zero _ _ he).isConnection
    have hAw := hA.add hw'.isConnection
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [Lp.coeFn_sub (perturbationDeriv P hA hC ht hd J K).1
        (perturbationDeriv P hA hC ht hd 0 K).1,
      Lp.coeFn_sub (perturbationDeriv P hA hC ht hd J (S K)).1
        (perturbationDeriv P hA hC ht hd 0 (S K)).1,
      coeFn_perturbationDeriv (P := P) hA hC ht hd hw' hv,
      coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) hv,
      coeFn_perturbationDeriv (P := P) hA hC ht hd hw' hv',
      coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) hv'] with x h1 h2 h3 h4 h5 h6
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6]
    have key : ∀ y, max r₀ (τ y) = max r₀ (τ x) → (τ x ≤ r → τ y ≤ r) ∧ (r < τ x → r < τ y) :=
      fun y hy => ⟨fun h => (le_max_right r₀ _).trans (hy.trans_le (max_le hr0 h)), fun h => by
        rw [max_eq_right (hr0.trans h.le)] at hy
        exact not_le.1 fun h' => (max_le hr0 h').not_gt (hy ▸ h)⟩
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    show P.deriv (A + components w) (components v.1) i x -
        P.deriv (A + components (0 : M → FormSpace)) (components v.1) i x =
      P.deriv (A + components w) (components fun y => stepCutoff r (τ y) • v.1 y) i x -
        P.deriv (A + components (0 : M → FormSpace))
          (components fun y => stepCutoff r (τ y) • v.1 y) i x
    rcases le_or_gt (τ x) r with hx | hx
    · have h7 : ∀ {B}, IsConnection I q B → P.deriv B (components v.1) i x =
          P.deriv B (components fun y => stepCutoff r (τ y) • v.1 y) i x := fun hB =>
        hP.deriv_eq hB hB hv.isConnection hv'.isConnection (fun _ _ _ => rfl) (fun y hy i => by
          rw [components, components, stepCutoff_eq_one ((key y hy).1 hx), one_smul]) i
      rw [h7 hAw, h7 hA0]
    · have h7 : ∀ {a}, IsConnection I q a → P.deriv (A + components w) a i x =
          P.deriv (A + components (0 : M → FormSpace)) a i x := fun ha =>
        hP.deriv_eq hAw hA0 ha ha (fun y hy i => by
          rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, components, components,
            hwR y ((key y hy).2 hx)]
          rfl) (fun _ _ _ => rfl) i
      rw [h7 hv.isConnection, h7 hv'.isConnection, sub_self, sub_self]
  have hS : IsCompactOperator (SeibergWitten.jetValue he FormSpace ∘L jetSmul he hθ ∘L
      (twistedJets (twistForm q) imaginaryForms he).subtypeL) :=
    (isCompactOperator_jetValue_jetSmul (V := FormSpace) (he := he) hθ
      (hτ.hasCompactSupport_comp fun t => stepCutoff_eq_zero)).comp_clm _
  refine mem_approximable_of_isCompactOperator (isCompactOperator_of_norm_le hS
    (C := 8 * P.majorant.bound) fun K => (congrArg norm (hTS K)).trans_le ?_)
  have h1 := norm_perturbationDeriv_apply_le (P := P) hA hC ht hd J (S K)
  have h2 := norm_perturbationDeriv_apply_le (P := P) hA hC ht hd 0 (S K)
  have h3 : ‖T (S K)‖ ≤ 8 * P.majorant.bound * ‖SeibergWitten.jetValue he FormSpace (S K).1‖ :=
    (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact h3

/-- **The linearised equations** at two forms of class `L²_1` differ by a compact operator, if the
perturbation is a term of the slices far out. -/
theorem sliceDeriv_sub_mem_approximable (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    {r₀ : ℝ} (hP : P.IsLocalOver fun x => max r₀ (τ x)) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (J J' : TwistedJets (twistForm q) imaginaryForms he) :
    sliceDeriv P ht hA hm hC hd J - sliceDeriv P ht hA hm hC hd J' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  have h := bracketMap_mem_approximable hτ ht hC (J - J')
  have h' := sub_mem (perturbationDeriv_sub_mem_approximable ht hA hC hd hP hτ hτG J)
    (perturbationDeriv_sub_mem_approximable ht hA hC hd hP hτ hτG J')
  have h1 : sliceDeriv P ht hA hm hC hd J - sliceDeriv P ht hA hm hC hd J' =
      (1 / 2 : ℝ) • (bracketMap hC ht (J - J') + (bracketMap hC ht).flip (J - J')) +
        (perturbationDeriv P hA hC ht hd J - perturbationDeriv P hA hC ht hd 0 -
          (perturbationDeriv P hA hC ht hd J' - perturbationDeriv P hA hC ht hd 0)) := by
    simp only [sliceDeriv, map_sub]
    module
  exact h1 ▸ add_mem (Submodule.smul_mem _ _ (add_mem h.1 h.2)) h'

end FurtherProofs.PropertyP
