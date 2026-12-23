/-
The linearised equation and conditions on the space of solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BorderedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Chart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FamilyGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FamilyLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionChart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.LocalConditions
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderLimit

/-!
# The linearised equation and conditions on the space of solutions with insertions

The derivative of the conditions of insertions is determined on the kernel of the linearised
equation.  There it is continuous in the solution and the points, and gauge transformations carry it
along.

## Main definitions

* `FurtherProofs.PropertyP.SolutionSpace.IsConditionDeriv`: extensions of this derivative.
* `FurtherProofs.PropertyP.InsertionSpace.derivPoints`: the derivative in the points.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.IsConditionDeriv.tendsto`: the derivative is continuous.
* `FurtherProofs.PropertyP.InsertionSpace.exists_isZeroChart_isConditionDeriv`: charts in which
  the linearised equations and conditions are continuous.
* `FurtherProofs.PropertyP.InsertionSpace.exists_isComplexIso`: gauge transformations.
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
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (z : SolutionSpace he P A₀)

namespace SolutionSpace

section Limit

variable {α : Type*} {𝓕 : Filter α} {u v : α → Λ × TwistedJets (twistForm q) imaginaryForms he}
  {v₀ : Λ × TwistedJets (twistForm q) imaginaryForms he} {y : α → SolutionSpace he P A₀}
  (hu : Tendsto u 𝓕 (𝓝 0)) (hy : ∀ᶠ a in 𝓕, z.equation hP hN hA₀ ht.out hC₁ hd (u a) = 0 ∧
    z.IsTranslate (u a) (y a)) (hv : Tendsto v 𝓕 (𝓝 v₀))

include hu hy hv

/-- **Solutions and elements of the kernels** which converge do so uniformly on compact sets where
the perturbations vanish. -/
theorem isVanishingFamily_sub {O : Set M} (hO : IsOpen O)
    (hPO : ∀ᶠ t in 𝓝 z.time, Disjoint O (P t).support) {w : α → M → FormSpace} {w₀ : M → FormSpace}
    (hw : ∀ᶠ a in 𝓕, IsKernelValue he (y a).form O (v a).2 (w a))
    (hw₀ : IsKernelValue he z.form O v₀.2 w₀) :
    IsVanishingFamily 𝓕 O (fun a => (y a).form - z.form) ∧
      IsVanishingFamily 𝓕 O fun a => components (w a) - components w₀ := by
  have key : ∀ {u : Λ × TwistedJets (twistForm q) imaginaryForms he} {y : SolutionSpace he P A₀}
      {K : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace},
      z.equation hP hN hA₀ ht.out hC₁ hd u = 0 → z.IsTranslate u y →
      Disjoint O (P y.time).support → IsKernelValue he y.form O K w →
        IsSlicePair he z.form O u.2 K (toForm (y.form - z.form)) w := fun {u y K w} h0 h hP' hw =>
    ⟨h.isSmoothJet, fun x hx => by
      rw [← sliceEquation_of_notMem _ (disjoint_left.1 hP' hx), h.time_eq]
      exact congrFun (z.sliceEquation_eq_zero hP hN hA₀ ht.out hC₁ hd h.isSmoothJet h0) x, by
      have h1 : z.form + components (toForm (y.form - z.form)) = y.form := add_sub_cancel _ _
      rwa [h1]⟩
  have htime : Tendsto (fun a => (y a).time) 𝓕 (𝓝 z.time) := by
    have h1 := hu.fst_nhds.const_add z.time
    rw [Prod.fst_zero, add_zero] at h1
    exact h1.congr' (hy.mono fun a h => h.2.time_eq.symm)
  have h1 := key (z.equation_zero hP hN hA₀ hC₁ hd) z.isTranslate_zero hPO.self_of_nhds hw₀
  have h2 : ∀ᶠ a in 𝓕, IsSlicePair he z.form O (u a).2 (v a).2 (toForm ((y a).form - z.form))
      (w a) := by
    filter_upwards [hy, htime.eventually hPO, hw] with a h3 h4 h5 using key h3.1 h3.2 h4 h5
  have h3 := fun K (hK : IsCompact K) hKO ε (hε : 0 < ε) => IsSlicePair.eventually_norm_sub_le
    z.isSolution.isConnection hC₁ hO hu.snd_nhds hv.snd_nhds h2 h1 hK hKO hε
  refine ⟨fun K hK hKO ε hε => ?_, fun K hK hKO ε hε => ?_⟩
  · filter_upwards [h3 K hK hKO ε hε] with a h4 i x hx
    have h5 := (h4 x hx).1.1
    rw [sub_self] at h5
    exact (PiLp.norm_apply_le _ i).trans ((congrArg norm (sub_zero _)).symm.trans_le h5)
  · filter_upwards [h3 K hK hKO ε hε] with a h4 i x hx
    exact (PiLp.norm_apply_le (w a x - w₀ x) i).trans (h4 x hx).2.1

end Limit

section Conditions

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {n : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ}

variable (C W φ) in
/-- On the kernel of the linearised equation with time, the operator `l` is the derivative of the
conditions in the time and the connection. -/
def IsConditionDeriv (x : ι → M)
    (l : Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ) : Prop :=
  ∀ v w, z.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 → (∀ i, HasValueOn v.2 (C.region i) w) →
    l v = C.familyDeriv q W φ z.time v.1 z.form (components w) x 0

variable {α : Type*} {𝓕 : Filter α} {u v : α → Λ × TwistedJets (twistForm q) imaginaryForms he}
  {v₀ : Λ × TwistedJets (twistForm q) imaginaryForms he} {y : α → SolutionSpace he P A₀}

/-- **The conditions on the kernels** are continuous in the solution and the points. -/
theorem IsConditionDeriv.tendsto {x₀ : ι → M}
    {l₀ : Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hl₀ : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x₀ l₀) (hC : C.IsFamily n F W φ) (hn : n ≠ 0)
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support) (hx₀ : ∀ i, x₀ i ∈ C.region i)
    (hu : Tendsto u 𝓕 (𝓝 0)) (hy : ∀ᶠ a in 𝓕, z.equation hP hN hA₀ ht.out hC₁ hd (u a) = 0 ∧
      z.IsTranslate (u a) (y a)) {x : α → ι → M} (hx : Tendsto x 𝓕 (𝓝 x₀))
    {l : α → Λ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hl : ∀ᶠ a in 𝓕, (y a).IsConditionDeriv hP hN hA₀ hC₁ hd C W φ (x a) (l a))
    (hv : Tendsto v 𝓕 (𝓝 v₀))
    (hv0 : ∀ᶠ a in 𝓕, (y a).linearisation hP hN hA₀ ht.out hC₁ hd (v a) = 0) :
    Tendsto (fun a => l a (v a)) 𝓕 (𝓝 (l₀ v₀)) := by
  rcases 𝓕.eq_or_neBot with rfl | hF
  · exact tendsto_bot
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hPO : ∀ t, Disjoint (⋃ i, C.region i) (P t).support := fun t =>
    disjoint_iUnion_left.2 fun i => hCP i t
  have hlim := z.tendsto_linearisation hP hN hA₀ hC₁ hd hu (hy.mono fun a h => h.2)
  have hv₀ : z.linearisation hP hN hA₀ ht.out hC₁ hd v₀ = 0 :=
    tendsto_nhds_unique ((isBoundedBilinearMap_apply.continuous.tendsto (_, v₀)).comp
      (hlim.prodMk_nhds hv)) (tendsto_const_nhds.congr' (hv0.mono fun a h => h.symm))
  have hker : ∀ (y : SolutionSpace he P A₀) v, y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 →
      ∃ w, IsKernelValue he y.form (⋃ i, C.region i) v.2 w := fun y v h =>
    y.exists_isKernelValue hP hN hA₀ hC₁ hd hO (.of_forall hPO) h
  have hval : ∀ {A : Fin 4 → M → ℍ[ℝ]} {v : TwistedJets (twistForm q) imaginaryForms he} {w},
      IsKernelValue he A (⋃ i, C.region i) v w → ∀ i, HasValueOn v (C.region i) w := fun hw i =>
    hw.hasValueOn (hC.isOpen_region i) (subset_iUnion C.region i)
  have him : ∀ {A : Fin 4 → M → ℍ[ℝ]} {v : TwistedJets (twistForm q) imaginaryForms he} {w},
      IsKernelValue he A (⋃ i, C.region i) v w → ∀ i j, ContinuousOn (components w j) (C.region i) ∧
        ∀ z ∈ C.region i, (components w j z).re = 0 := fun hw i j =>
    ⟨(PiLp.continuous_apply 2 _ j).comp_continuousOn (hval hw i).1,
      fun z hz => hw.re_eq_zero hO (mem_iUnion_of_mem i hz) j⟩
  obtain ⟨w₀, hw₀⟩ := hker z v₀ hv₀
  choose! w hw using fun a => hker (y a) (v a)
  have hw' : ∀ᶠ a in 𝓕, IsKernelValue he (y a).form (⋃ i, C.region i) (v a).2 (w a) := hv0.mono hw
  obtain ⟨h1, h2⟩ := z.isVanishingFamily_sub hP hN hA₀ hC₁ hd hu hy hv hO (.of_forall hPO) hw' hw₀
  have htime : Tendsto (fun a => (y a).time) 𝓕 (𝓝 z.time) := by
    have h3 := hu.fst_nhds.const_add z.time
    rw [Prod.fst_zero, add_zero] at h3
    exact h3.congr' (hy.mono fun a h => h.2.time_eq.symm)
  have hsub : ∀ {w : α → Fin 4 → M → ℍ[ℝ]}, IsVanishingFamily 𝓕 (⋃ i, C.region i) w →
      ∀ i, IsVanishingFamily 𝓕 (C.region i) w := fun h i K hK hKi =>
    h K hK (hKi.trans (subset_iUnion C.region i))
  have hconn : ∀ (y : SolutionSpace he P A₀) j, Continuous (y.form j) ∧ ∀ x, (y.form j x).re = 0 :=
    fun y j => ⟨(y.isSolution.isConnection j).1.continuous, (y.isSolution.isConnection j).2.1⟩
  rw [hl₀ v₀ w₀ hv₀ (hval hw₀)]
  refine (hC.tendsto_familyDeriv (q := q) htime hv.fst_nhds hn hx₀
    (.of_forall fun a => hconn (y a)) (hconn z) (hsub h1) (hw'.mono fun a h => him h) (him hw₀)
    (hsub h2) hx).congr' ?_
  filter_upwards [hl, hv0, hw'] with a h3 h4 h5 using (h3 _ _ h4 (hval h5)).symm

/-- **The conditions on the kernel** extend to operators. -/
theorem exists_isConditionDeriv [CompleteSpace Λ] (hC : C.IsFamily 1 F W φ)
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hsurj : Function.Surjective (z.linearisation hP hN hA₀ ht.out hC₁ hd))
    [FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC₁ hd).ker]
    (hs : ∀ᶠ x in 𝓝 0, z.equation hP hN hA₀ ht.out hC₁ hd x = 0 → ∃ y, z.IsTranslate x y)
    {x : ι → M} (hx : ∀ i, x i ∈ C.region i) :
    ∃ l, z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x l := by
  obtain ⟨V, D, -, -, -, hD⟩ := z.exists_valueMap hP hN hA₀ hC₁ hd one_ne_zero
    (by exact_mod_cast (contDiff_pathMap hP ht.out _ hC₁ hd _ _).contDiffAt) hsurj hs hC
      (fun i => .of_forall (hCP i)) hx
  exact ⟨D ∘L .inl ℝ _ (ι → ℍ[ℝ]), fun v w hv hw => hD v w 0 hv hw⟩

end Conditions

end SolutionSpace

namespace InsertionSpace

variable {P : ℝ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ} (hP : IsPerturbationPath P Q c)
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M} {W : ℝ → ι → κ' → M → ℝ}
  {φ : ℝ → ι → M → Φ} {hC : C.IsFamily 1 F W φ}

/-- The derivative of the conditions in the points. -/
def derivPoints (z : InsertionSpace he P A₀ hC) : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ :=
  (C.vary (W z.solution.time) (φ z.solution.time)).derivPoints q z.solution.form z.point

/-- **Charts of the space of solutions with insertions** in which the linearised equations and
conditions are continuous. -/
theorem exists_isZeroChart_isConditionDeriv (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hdom : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i) {z : InsertionSpace he P A₀ hC}
    {U₀ : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he)}
    {χ₀ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀}
    (h : Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he) SolutionSpace.difference
      z.solution U₀ (z.solution.equation hP hN hA₀ ht.out hC₁ hd) χ₀)
    (hχ₀ : ∀ x ∈ U₀, z.solution.equation hP hN hA₀ ht.out hC₁ hd x = 0 →
      z.solution.IsTranslate x (χ₀ x))
    (hsurj : Function.Surjective (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd))
    [FiniteDimensional ℝ (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd).ker]
    {l : InsertionSpace he P A₀ hC → ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      ι → ℍ[ℝ] × Φ}
    (hl : ∀ y : InsertionSpace he P A₀ hC,
      y.solution.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ y.point (l y)) :
    ∃ (U : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])))
      (Ψ : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ))
      (χ : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
        InsertionSpace he P A₀ hC)
      (l₀ : ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ)
      (l' : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
        ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      Invariance.IsZeroChart (nearGauge e q A₀) (fun y w => edist y.solution w.solution)
        (insertionValue ι he q) difference z U Ψ χ ∧
      fderiv ℝ Ψ 0 = pathBorder (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd) l₀
        z.derivPoints ∧
      (∀ v, z.solution.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 → l₀ v = l z v) ∧
      (∀ᶠ x in 𝓝[{x | Ψ x = 0}] 0, ∀ v,
        (χ x).solution.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 → l' x v = l (χ x) v) ∧
      Tendsto (fun x => pathBorder ((χ x).solution.linearisation hP hN hA₀ ht.out hC₁ hd) (l' x)
        (χ x).derivPoints) (𝓝[{x | Ψ x = 0}] 0)
          (𝓝 (pathBorder (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd) l₀ z.derivPoints)) := by
  have hzr : ∀ i, z.point i ∈ C.region i := fun i => (hdom i).2 (z.mem_domain i)
  have hs : ∀ᶠ x in 𝓝 0, z.solution.equation hP hN hA₀ ht.out hC₁ hd x = 0 →
      ∃ y, z.solution.IsTranslate x y := by
    filter_upwards [h.isOpen.mem_nhds h.zero_mem] with x hx h0 using ⟨_, hχ₀ x hx h0⟩
  obtain ⟨V, D, hV, hVD, hVy, hD⟩ := z.solution.exists_valueMap hP hN hA₀ hC₁ hd one_ne_zero
    (by exact_mod_cast (contDiff_pathMap hP ht.out _ hC₁ hd _ _).contDiffAt) hsurj hs hC
      (fun i => .of_forall (hCP i)) hzr
  obtain ⟨U, χ, hU, hχ⟩ := exists_isZeroChart hP hN hA₀ hC₁ hd (fun i => (hdom i).1) h hχ₀
    (by exact_mod_cast hV) hVy
  set L := z.solution.linearisation hP hN hA₀ ht.out hC₁ hd
  set Ψ : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ) := fun u =>
      (z.solution.equation hP hN hA₀ ht.out hC₁ hd (u.1, u.2.1), V ((u.1, u.2.1), u.2.2)) with hΨ
  set l₀ := D ∘L .inl ℝ _ (ι → ℍ[ℝ])
  have hl₀ : z.solution.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ z.point l₀ := fun v w hv hw =>
    hD v w 0 hv hw
  have hDp : ∀ ξ, D (0, ξ) = z.derivPoints ξ := fun ξ => by
    obtain ⟨w, hw⟩ := z.solution.exists_hasValueOn hP hN hA₀ hC₁ hd (v := 0) hC.isOpen_region
      (fun i => .of_forall (hCP i)) (map_zero _)
    have h1 := hD 0 w ξ (map_zero _) hw
    have h2 := hD 0 w 0 (map_zero _) hw
    rw [Prod.mk_zero_zero, map_zero, map_zero, add_zero] at h2
    rw [h1, ← h2, zero_add]
    rfl
  set a : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]) →
    (ℝ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) := fun u => ((u.1, u.2.1), u.2.2)
  have ha : Tendsto a (𝓝[{x | Ψ x = 0}] 0) (𝓝 0) := by
    have h1 : Continuous a := by fun_prop
    exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy : ∀ᶠ x in 𝓝[{x | Ψ x = 0}] 0, z.solution.equation hP hN hA₀ ht.out hC₁ hd (a x).1 = 0 ∧
      z.solution.IsTranslate (a x).1 (χ x).solution ∧
        (χ x).point = fun i => frameShift e (z.point i) ((a x).2 i) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hU.isOpen.mem_nhds hU.zero_mem)] with x h0 hx
    exact ⟨congrArg Prod.fst h0, hχ x hx (congrArg Prod.fst h0) (congrArg Prod.snd h0)⟩
  have hpt : Tendsto (fun x => (χ x).point) (𝓝[{x | Ψ x = 0}] 0) (𝓝 z.point) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 : ContinuousAt (frameShift e (z.point i)) 0 :=
      eventually_contMDiffAt_frameShift.self_of_nhds.continuousAt
    have h2 := h1.tendsto.comp (tendsto_pi_nhds.1 ha.snd_nhds i)
    rw [frameShift_zero] at h2
    exact h2.congr' (hy.mono fun x hx => (congrFun hx.2.2 i).symm)
  have hlin := z.solution.tendsto_linearisation hP hN hA₀ hC₁ hd ha.fst_nhds
    (hy.mono fun x hx => hx.2.1)
  obtain ⟨l', hl', hlim⟩ := exists_tendsto_extension (l := fun x => l (χ x)) (l₀ := l₀) hlin hsurj
    fun v v₀ hv hv0 => hl₀.tendsto hP hN hA₀ hC₁ hd _ hC one_ne_zero hCP hzr ha.fst_nhds
      (hy.mono fun x hx => ⟨hx.1, hx.2.1⟩) hpt (.of_forall fun x => hl (χ x)) hv hv0
  refine ⟨U, Ψ, χ, l₀, l', hU, ?_, fun v hv => ?_, hl', ?_⟩
  · have h1 : HasFDerivAt (fun p : (ℝ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) =>
        (z.solution.equation hP hN hA₀ ht.out hC₁ hd p.1, V p)) ((L ∘L .fst ℝ _ _).prod D)
          (a 0) := (HasFDerivAt.comp (a 0) (f := Prod.fst)
      (z.solution.hasFDerivAt_equation hP hN hA₀ hC₁ hd) hasFDerivAt_fst).prodMk hVD
    have h2 : HasFDerivAt a ((ContinuousLinearEquiv.prodAssoc ℝ ℝ
        (TwistedJets (twistForm q) imaginaryForms he) (ι → ℍ[ℝ])).symm : _ →L[ℝ] _) 0 :=
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ (TwistedJets (twistForm q) imaginaryForms he)
        (ι → ℍ[ℝ])).symm.hasFDerivAt
    refine (h1.comp 0 h2).fderiv.trans (ContinuousLinearMap.ext fun u => Prod.ext rfl ?_)
    have h3 := map_add D ((u.1, u.2.1), 0) (0, u.2.2)
    rw [hDp, Prod.mk_add_mk, add_zero, zero_add] at h3
    exact h3
  · obtain ⟨w, hw⟩ := z.solution.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region
      (fun i => .of_forall (hCP i)) hv
    rw [hl₀ v w hv hw, hl z v w hv hw]
  · refine tendsto_pathBorder hlin hlim ?_
    have h1 := Insertions.tendsto_derivPoints_of_contDiffAt (q := q) (x := z.point) he
      (by exact_mod_cast hV) (C := fun x => C.vary (W (χ x).solution.time) (φ (χ x).solution.time))
      (A := fun x => (χ x).solution.form) ha ?_
      (fun x i => ((hC.isWeightFamily i).contMDiff_transportSum
        (χ x).solution.isSolution.isConnection _).mdifferentiable one_ne_zero)
      fun x i => ((hC.contMDiff_place i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        one_ne_zero
    · have h2 : fderiv ℝ V 0 ∘L .inr ℝ _ (ι → ℍ[ℝ]) = z.derivPoints := by
        rw [hVD.fderiv]
        exact ContinuousLinearMap.ext hDp
      rw [h2] at h1
      exact h1.congr' (hy.mono fun x hx => congrArg (Insertions.derivPoints _ q _) hx.2.2.symm)
    · filter_upwards [hy, ha.eventually hVy.eventually_nhds] with x hx h2
      have h3 : Continuous fun ξ : ι → ℍ[ℝ] => ((a x).1, ξ) := by fun_prop
      filter_upwards [h3.continuousAt.eventually h2] with ξ h4 using h4 hx.1 _ hx.2.1

/-- **Gauge transformations carry the linearised equation and conditions along.** -/
theorem exists_isComplexIso (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    {l : InsertionSpace he P A₀ hC → ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      ι → ℍ[ℝ] × Φ}
    (hl : ∀ y : InsertionSpace he P A₀ hC,
      y.solution.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ y.point (l y)) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (g : nearGauge e q A₀) (y : InsertionSpace he P A₀ hC) :
    ∃ (A : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _)
      (B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ] _)
      (R : WithLp 2 (Lp FormSpace 2 (frameVolume e) × PiLp 2 fun _ : ι => ℍ[ℝ]) →ₗᵢ[ℝ] _),
      ∃ T ∈ (fun p => conditionTurn Φ p.1 p.2) ''
        {p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) | (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, ‖p.2 i‖ = 1},
      IsComplexIso (leftJets ht.out hs) (leftJets ht.out hs) A ∧
      IsComplexIso (leftLp q hs) (leftLp q hs) B ∧
      (∀ w, (g • y).solution.linearisation hP hN hA₀ ht.out hC₁ hd (w.1, A w.2) =
        B (y.solution.linearisation hP hN hA₀ ht.out hC₁ hd w)) ∧
      (∀ w, y.solution.linearisation hP hN hA₀ ht.out hC₁ hd w = 0 →
        l (g • y) (w.1, A w.2) = T (l y w)) ∧
      (g • y).derivPoints = T ∘L y.derivPoints ∧
      (∀ w, insertionValue ι he q (A w.1, w.2) = R (insertionValue ι he q w)) ∧
      ∀ y', (g • y).difference (g • y') = ((y.difference y').1, R (y.difference y').2) := by
  obtain ⟨A, B, R, hA, hB, hAB, hR, hD, hRf⟩ :=
    SolutionSpace.exists_isComplexIso hP hC₁ hd hN hA₀ hs g y.solution
  have hu := (g⁻¹).2.1
  set u : M → ℍ[ℝ] := ((g⁻¹ : nearGauge e q A₀).1 : M → ℍ[ℝ])
  have hug : ∀ x, u x = ((g.1 : M → ℍ[ℝ]) x)⁻¹ := coe_inv_apply g.1
  have hA' := y.solution.isSolution.isConnection
  have h0 : ∀ i k x, x ∉ (C.path i k).source → ∀ t, W t i k x = 0 := fun i k x hx t =>
    (hC.isWeightFamily i).eq_zero t k fun h => hx ((hC.isWeightFamily i).subset_source k h)
  refine ⟨A, B, R.withLpProdMap 2 .id, _, ⟨(fun i => (u (y.point i))⁻¹, fun i => u (C.base i)),
    ⟨fun i => by simp [hu.2.1 (y.point i)], fun i => hu.2.1 _⟩, rfl⟩, hA, hB, hAB, fun w hw => ?_,
    ?_, fun w => ?_, fun y' => ?_⟩
  · obtain ⟨k, hk⟩ := y.solution.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region
      (fun i => .of_forall (hCP i)) hw
    have h1 : ∀ i, HasValueOn (A w.2) (C.region i) fun x => twistForm (g.1 : M → ℍ[ℝ]) x (k x) :=
      fun i => by
        refine ⟨(contMDiff_twistForm g.2.1).continuous.continuousOn.clm_apply (hk i).1, ?_⟩
        filter_upwards [(hk i).2, ae_restrict_of_ae (coeFn_formValue (A w.2)),
          ae_restrict_of_ae (coeFn_formValue w.2), ae_restrict_of_ae (hRf (formValue q he w.2))]
          with x h1 h2 h3 h4
        rw [← h1, ← h2, hR, h4, h3]
    rw [hl (g • y) (w.1, A w.2) _ ((hAB w).trans (by rw [hw, map_zero])) h1, hl y w k hw hk]
    have h2 := hC.familyDeriv_gaugeTransform (q := q) one_ne_zero ht.out he hA' hu y.solution.time
      w.1 y.value_eq_zero (components k) 0
    refine Eq.trans ?_ h2
    congr 1
    funext i x
    simp [components, twistForm_apply, hug]
  · exact Insertions.derivPoints_gaugeTransform (C := C.vary _ _) ht.out he hA' hu
      (fun i k x hx => h0 i k x hx _) (fun i => ((hC.isWeightFamily i).contMDiff_transportSum
        hA' _).mdifferentiable one_ne_zero _) y.value_eq_zero
  · rw [insertionValue_apply, insertionValue_apply, hR]
    rfl
  · rw [difference, solution_smul, solution_smul, hD]
    rfl

end InsertionSpace

end FurtherProofs.PropertyP
