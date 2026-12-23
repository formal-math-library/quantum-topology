/-
Solutions of a family of equations at which the equation and conditions on points are transverse.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ValueFamily

/-!
# Transverse insertions

The equation and the conditions of insertions depend on parameters.  They are transverse at a
solution, if the linearised equation is onto and the linearised conditions are onto on its kernel.

## Main definitions

* `FurtherProofs.PropertyP.SolutionSpace.Meets`: the conditions hold at a solution.
* `FurtherProofs.PropertyP.SolutionSpace.IsTransverse`: transverse insertions, where the
  parameters vary in given directions.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_isKernelValue`: the elements of the kernel of the
  linearised equation with time are smooth where the perturbations vanish.
* `FurtherProofs.PropertyP.SolutionSpace.surjective_conditionOperator_iff_isTransverse`:
  transverse insertions in local coordinates.
* `FurtherProofs.PropertyP.Insertions.IsFamily.isTransverse_comp_iff`: other parameters.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ T : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (y : SolutionSpace he P A₀)

namespace SolutionSpace

/-- **The elements of the kernel of the linearised equation** with time are smooth where the
perturbations vanish. -/
theorem exists_isKernelValue {O : Set M} (hO : IsOpen O)
    (hPO : ∀ᶠ t in 𝓝 y.time, Disjoint O (P t).support)
    {v : Λ × TwistedJets (twistForm q) imaginaryForms he}
    (hv : y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0) :
    ∃ w, IsKernelValue he y.form O v.2 w := by
  have hA := y.isSolution.isConnection
  have hm := y.memLp_deformationPotential hN hA₀
  refine FurtherProofs.PropertyP.exists_isKernelValue hA ht.out hm hO ?_
  have h1 := (pathDeriv_apply hP ht.out hA hC₁ hd hm y.time v).symm.trans hv
  -- the derivative in the time vanishes on the set
  have h2 : ∀ x ∈ O, ∀ i, ∑ m, fderiv ℝ (c m) y.time v.1 • (Q m).toFun y.form i x = 0 :=
    fun x hx i => by
      have h3 : HasFDerivAt (fun t => ∑ m, (c m t - c m y.time) • (Q m).toFun y.form i x)
          (∑ m, (fderiv ℝ (c m) y.time).smulRight ((Q m).toFun y.form i x)) y.time :=
        HasFDerivAt.fun_sum fun m _ => ((((hP.contDiff m).differentiable one_ne_zero
          y.time).hasFDerivAt.sub_const _).smul_const _)
      have h4 : (fun t => ∑ m, (c m t - c m y.time) • (Q m).toFun y.form i x) =ᶠ[𝓝 y.time]
          fun _ => 0 := by
        filter_upwards [hPO] with t ht'
        have h5 := congrFun (congrFun (hP.toFun_eq y.time t hA) i) x
        rw [(P t).eq_zero i (disjoint_left.1 ht' hx)] at h5
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          (P y.time).eq_zero i (disjoint_left.1 hPO.self_of_nhds hx), zero_add] at h5
        exact h5.symm
      have h5 := DFunLike.congr_fun (h3.unique ((hasFDerivAt_const 0 y.time).congr_of_eventuallyEq
        h4)) v.1
      simpa using h5
  set D := deformationOperator ht.out hA hm v.2
  set B := perturbationDeriv (P y.time) hA hC₁ ht.out hd 0 v.2
  set S := ∑ m, fderiv ℝ (c m) y.time v.1 • perturbationForm hA (hP.support_ne_top m)
  filter_upwards [Lp.coeFn_add (D + B).1 S.1, Lp.coeFn_add D.1 B.1, Lp.coeFn_zero FormSpace 2
      (frameVolume e), ae_perturbationDeriv_eq_zero hA hC₁ ht.out hd hO hPO.self_of_nhds 0 v.2,
    coeFn_sum_smul (fun m => fderiv ℝ (c m) y.time v.1) fun m =>
      perturbationForm hA (hP.support_ne_top m),
    ae_all_iff.2 fun m => (memLp_perturbation hA (hP.support_ne_top m)).coeFn_toLp]
    with x h3 h4 h5 h6 h7 h8 hx
  have h9 : S.1 x = 0 := by
    have h10 : ∀ m, (perturbationForm hA (hP.support_ne_top m)).1 x =
        selfDualForm ((Q m).toFun y.form) x := h8
    rw [h7]
    simp only [h10, ← selfDualForm_sum_smul]
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    simpa [selfDualForm, Finset.sum_apply] using h2 x hx i
  have h10 := congrArg (fun f : Lp FormSpace 2 (frameVolume e) => f x) (congrArg Subtype.val h1)
  have h11 : D.1 x + B.1 x + S.1 x = 0 :=
    (congrArg (· + S.1 x) h4.symm).trans (h3.symm.trans (h10.trans h5))
  rwa [h6 hx, h9, add_zero, add_zero] at h11

end SolutionSpace

section Insertions

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

variable {C : Insertions e G ι κ' Φ} {n : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ}

namespace SolutionSpace

include hP hN hA₀ hC₁ hd in
omit [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The elements of the kernel have continuous values in the regions. -/
theorem exists_hasValueOn (hC : ∀ i, IsOpen (C.region i))
    (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support)
    {v : Λ × TwistedJets (twistForm q) imaginaryForms he}
    (hv : y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0) :
    ∃ w, ∀ i, HasValueOn v.2 (C.region i) w := by
  obtain ⟨w, hw⟩ := y.exists_isKernelValue hP hN hA₀ hC₁ hd (isOpen_iUnion hC)
    ((eventually_all.2 hCP).mono fun t ht => disjoint_iUnion_left.2 ht) hv
  refine ⟨w, fun i => ⟨hw.contMDiffOn.continuousOn.mono (subset_iUnion C.region i),
    (ae_restrict_iff' (hC i).measurableSet).2 ?_⟩⟩
  filter_upwards [hw.ae_eq] with x hx hxi
  rw [hx (mem_iUnion_of_mem i hxi)]

variable (C W φ) in
/-- The solution `y` meets the conditions at the points `x` in their domains. -/
def Meets (x : ι → M) : Prop :=
  (∀ i, x i ∈ C.domain i) ∧ (C.vary (W y.time) (φ y.time)).value q y.form x = 0

variable (C W φ) in
/-- **Transverse insertions.**  At the solution `y` and the points `x`, the linearised equation and
the linearised conditions are onto, if the parameters vary in the directions `a t`. -/
structure IsTransverse (a : T →L[ℝ] Λ) (x : ι → M) : Prop where
  surjective_linearisation :
    Surjective (y.linearisation hP hN hA₀ ht.out hC₁ hd ∘L a.prodMap (.id ℝ _))
  exists_eq (v : ι → ℍ[ℝ] × Φ) : ∃ t J w ξ, y.linearisation hP hN hA₀ ht.out hC₁ hd (a t, J) = 0 ∧
    (∀ i, HasValueOn J (C.region i) w) ∧
      C.familyDeriv q W φ y.time (a t) y.form (components w) x ξ = v

variable {y}

/-- Transverse insertions in terms of the derivative in local coordinates. -/
theorem surjective_conditionOperator_iff_isTransverse {a : T →L[ℝ] Λ} {x : ι → M}
    (hC : ∀ i, IsOpen (C.region i))
    (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support)
    {D : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hD : ∀ v w ξ, y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 →
      (∀ i, HasValueOn v.2 (C.region i) w) →
        D (v, ξ) = C.familyDeriv q W φ y.time v.1 y.form (components w) x ξ) :
    Surjective (conditionOperator (y.linearisation hP hN hA₀ ht.out hC₁ hd) D a) ↔
      y.IsTransverse hP hN hA₀ hC₁ hd C W φ a x := by
  rw [surjective_conditionOperator_iff]
  refine ⟨fun h => ⟨h.1, fun v => ?_⟩, fun h => ⟨h.1, fun v => ?_⟩⟩
  · obtain ⟨t, J, ξ, h1, h2⟩ := h.2 v
    obtain ⟨w, hw⟩ := y.exists_hasValueOn hP hN hA₀ hC₁ hd hC hCP h1
    exact ⟨t, J, w, ξ, h1, hw, (hD _ w ξ h1 hw).symm.trans h2⟩
  · obtain ⟨t, J, w, ξ, h1, hw, h2⟩ := h.2 v
    exact ⟨t, J, ξ, h1, (hD _ w ξ h1 hw).trans h2⟩

end SolutionSpace

section Comp

variable {f : T → Λ}

omit [Fintype ι] in
/-- **Transverse insertions with other parameters.** -/
theorem Insertions.IsFamily.isTransverse_comp_iff (hC : C.IsFamily n F W φ) (hn : n ≠ 0)
    (hf : ContDiff ℝ 1 f) {z : SolutionSpace he (P ∘ f) A₀} {T' : Type*} [NormedAddCommGroup T']
    [NormedSpace ℝ T'] {a : T' →L[ℝ] T} {x : ι → M} :
    z.IsTransverse (hP.comp hf) hN hA₀ hC₁ hd C (W ∘ f) (φ ∘ f) a x ↔
      (z.reindex f).IsTransverse hP hN hA₀ hC₁ hd C W φ (fderiv ℝ f z.time ∘L a) x := by
  have h1 := z.linearisation_comp hN hA₀ ht.out hC₁ hd hP hf
  have h2 := hC.familyDeriv_comp (q := q) hn (hf.differentiable one_ne_zero z.time)
  constructor
  · rintro ⟨h3, h4⟩
    rw [h1] at h3
    refine ⟨h3, fun v => ?_⟩
    obtain ⟨t, J, w, ξ, h5, h6, h7⟩ := h4 v
    rw [h1] at h5
    exact ⟨t, J, w, ξ, h5, h6, (h2 ..).symm.trans h7⟩
  · rintro ⟨h3, h4⟩
    refine ⟨?_, fun v => ?_⟩
    · rw [h1]
      exact h3
    · obtain ⟨t, J, w, ξ, h5, h6, h7⟩ := h4 v
      refine ⟨t, J, w, ξ, ?_, h6, (h2 ..).trans h7⟩
      rw [h1]
      exact h5

end Comp

end Insertions

end FurtherProofs.PropertyP
