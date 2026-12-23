/-
Averaging over the group of a twist: smooth twisted functions are dense in the twisted functions
of class `L²_1`.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# Averages over the group

Let a finite group act on a framed manifold and on a space `V`, and let `p` be a projection to a
subspace `V₀` which commutes with the action.  The average of a function over the group is twisted
with values in `V₀`, and a twisted function with values in `V₀` is its own average.  Averaging is
bounded on `L²_1`, so the jets of smooth twisted functions with compact support are dense in the
twisted jets.

## Main definitions

* `FurtherProofs.PropertyP.IsTwistedProjection r p V₀`: the action and the projection.
* `FurtherProofs.PropertyP.average r p w`: the average of a function.

## Main results

* `FurtherProofs.PropertyP.exists_averageJets`: averaging on `L²_1`.
* `FurtherProofs.PropertyP.induction_on_twisted`: density of smooth twisted functions.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {M G V : Type*} [Group G] [MulAction G M] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The group acts linearly by `r`, and `p` is a projection to `V₀` which commutes with it. -/
structure IsTwistedProjection (r : G → V →L[ℝ] V) (p : V →L[ℝ] V) (V₀ : Submodule ℝ V) :
    Prop where
  one (v : V) : r 1 v = v
  mul (g h : G) (v : V) : r (g * h) v = r g (r h v)
  mem (v : V) : p v ∈ V₀
  eq_self (v : V) : v ∈ V₀ → p v = v
  smul_mem (g : G) (v : V) : v ∈ V₀ → r g v ∈ V₀

/-- The average of a function over the group, projected by `p`. -/
def average [Fintype G] (r : G → V →L[ℝ] V) (p : V →L[ℝ] V) (w : M → V) (x : M) : V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, r g⁻¹ (p (w (g • x)))

variable [Fintype G] {r : G → V →L[ℝ] V} {p : V →L[ℝ] V} {V₀ : Submodule ℝ V}

/-- **Averages are twisted.** -/
theorem IsTwistedProjection.isCarried_average (h : IsTwistedProjection r p V₀) (w : M → V) :
    IsCarried r V₀ (average r p w) where
  mem x := V₀.smul_mem _ (V₀.sum_mem fun g _ => h.smul_mem _ _ (h.mem _))
  smul g x := by
    rw [average, average, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    rw [← h.mul, smul_smul, Equiv.coe_mulRight, mul_inv_rev, mul_inv_cancel_left]

/-- **A twisted function is its own average.** -/
theorem IsTwistedProjection.average_eq (h : IsTwistedProjection r p V₀) {w : M → V}
    (hw : IsCarried r V₀ w) : average r p w = w := funext fun x => by
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : ∀ g : G, r g⁻¹ (p (w (g • x))) = w x := fun g => by
    rw [h.eq_self _ (hw.mem _), hw.smul, ← h.mul, inv_mul_cancel, h.one]
  simp only [average, h1, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The projection on jets. -/
def jetProjection (ι : Type*) (p : V →L[ℝ] V) : V × (ι → V) →L[ℝ] V × (ι → V) :=
  p.prodMap (ContinuousLinearMap.pi fun i => p.comp (ContinuousLinearMap.proj i))

omit [Fintype G] in
theorem IsTwistedProjection.jet (h : IsTwistedProjection r p V₀) (ι : Type*) [Fintype ι] :
    IsTwistedProjection (jetAction (ι := ι) r) (jetProjection ι p) (jetSubspace ι V₀) where
  one _ := Prod.ext (h.one _) (funext fun _ => h.one _)
  mul g k _ := Prod.ext (h.mul g k _) (funext fun _ => h.mul g k _)
  mem _ := mem_jetSubspace.2 ⟨h.mem _, fun _ => h.mem _⟩
  eq_self _ hv := Prod.ext (h.eq_self _ (mem_jetSubspace.1 hv).1)
    (funext fun i => h.eq_self _ ((mem_jetSubspace.1 hv).2 i))
  smul_mem g _ hv := mem_jetSubspace.2 ⟨h.smul_mem g _ (mem_jetSubspace.1 hv).1,
    fun i => h.smul_mem g _ ((mem_jetSubspace.1 hv).2 i)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}

/-- Averages of smooth functions are smooth. -/
theorem IsTwist.contMDiff_average (ht : IsTwist e q) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) :
    ContMDiff I 𝓘(ℝ, V) ∞ (average r p w) := by
  have h : ∀ g : G, ContMDiff I 𝓘(ℝ, V) ∞ fun x => r g⁻¹ (p (w (g • x))) := fun g =>
    ((r g⁻¹).comp p).contDiff.comp_contMDiff (hw.comp (ht.contMDiff_smul g))
  exact ((Fintype.card G : ℝ)⁻¹ • ContinuousLinearMap.id ℝ V).contDiff.comp_contMDiff
    (contMDiff_finsetSum fun g _ => h g)

/-- Averages of functions with compact support have compact support. -/
theorem IsTwist.hasCompactSupport_average [T2Space M] (ht : IsTwist e q) {w : M → V}
    (hw : HasCompactSupport w) : HasCompactSupport (average r p w) := by
  have h : ∀ g : G, HasCompactSupport fun x : M => r g⁻¹ (p (w (g • x))) := fun g =>
    (hw.comp_homeomorph (ht.homeomorph g)).comp_left (g := fun v => r g⁻¹ (p v)) (by simp)
  have hs : ∀ s : Finset G, HasCompactSupport fun x : M => ∑ g ∈ s, r g⁻¹ (p (w (g • x))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact HasCompactSupport.intro isCompact_empty fun _ _ => Finset.sum_empty
    | insert g s hg ih =>
      simp only [Finset.sum_insert hg]
      exact (h g).add ih
  exact (hs Finset.univ).comp_left (g := fun v => (Fintype.card G : ℝ)⁻¹ • v) (smul_zero _)

/-- The derivatives of an average are the averages of the derivatives. -/
theorem IsTwist.frameDeriv_average (ht : IsTwist e q) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (i : ι) (x : M) : frameDeriv e i (average r p w) x = average r p (frameDeriv e i w) x := by
  have hd : ∀ g : G, MDifferentiableAt I 𝓘(ℝ, V) (fun y : M => w (g • y)) x := fun g =>
    (hw.comp (ht.contMDiff_smul g)).mdifferentiableAt (by simp)
  have h1 : ∀ g : G, frameDeriv e i (fun y : M => r g⁻¹ (p (w (g • y)))) x =
      r g⁻¹ (p (frameDeriv e i w (g • x))) := fun g => by
    have h2 := frameDeriv_clm_apply e i ((r g⁻¹).comp p) (hd g)
    refine h2.trans ?_
    have h3 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := w)
      (hw.mdifferentiableAt (by simp))
    exact congrArg (fun v => r g⁻¹ (p v)) h3
  have hs : ∀ s : Finset G, MDifferentiableAt I 𝓘(ℝ, V)
        (fun y : M => ∑ g ∈ s, r g⁻¹ (p (w (g • y)))) x ∧
      frameDeriv e i (fun y : M => ∑ g ∈ s, r g⁻¹ (p (w (g • y)))) x =
        ∑ g ∈ s, r g⁻¹ (p (frameDeriv e i w (g • x))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨mdifferentiableAt_const, frameDeriv_fun_const e i (0 : V) x⟩
    | insert g s hg ih =>
      simp only [Finset.sum_insert hg]
      have hg' : MDifferentiableAt I 𝓘(ℝ, V) (fun y : M => r g⁻¹ (p (w (g • y)))) x :=
        (((r g⁻¹).comp p).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp) |>.comp x (hd g)
      exact ⟨hg'.add ih.1, by rw [frameDeriv_fun_add e i hg' ih.1, ih.2, h1]⟩
  have h4 := frameDeriv_fun_smul e i (mdifferentiableAt_const (c := (Fintype.card G : ℝ)⁻¹))
    (hs Finset.univ).1
  refine h4.trans ?_
  rw [frameDeriv_fun_const, zero_smul, add_zero, (hs Finset.univ).2]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] [FiniteDimensional ℝ V]

/-- **Averaging is bounded on functions of class `L²_1`**, with twisted values. -/
theorem exists_averageJets (ht : IsTwist e q) (h : IsTwistedProjection r p V₀)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ P : ↥(frameSobolevJets V he) →L[ℝ] ↥(twistedJets r V₀ he),
      (∀ J, (P J).1.1 =ᵐ[frameVolume e] average (jetAction r) (jetProjection ι p) J.1) ∧
        ∀ J : ↥(twistedJets r V₀ he), P J.1 = J := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.proper_real V
  -- translation by one element of the group
  have hC : ∀ g : G, ∃ C : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he),
      ∀ J, (C J).1 =ᵐ[frameVolume e] fun x => jetAction r g⁻¹ (jetProjection ι p (J.1 (g • x))) :=
    fun g => by
      obtain ⟨C, -, hC⟩ := (ht.isFrameIdentification g).exists_cutJets (he := he) (he' := he)
        (V := V) (χ := fun _ => 1) contMDiff_const (subset_univ _) le_rfl (by simp) fun i x => by
          rw [frameDeriv_fun_const, abs_zero]
      obtain ⟨L, hL⟩ := SobolevEmbedding.exists_jetComp he ((r g⁻¹).comp p)
      refine ⟨L.comp C, fun J => ?_⟩
      filter_upwards [hL (C J), hC J] with x h1 h2
      refine h1.trans ?_
      rw [h2]
      simp only [frameDeriv_fun_const, zero_smul, add_zero, one_smul]
      rfl
  choose C hC using hC
  set P : ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V he) :=
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, C g
  have hP : ∀ J, (P J).1 =ᵐ[frameVolume e] average (jetAction r) (jetProjection ι p) J.1 :=
    fun J => by
      have h1 : (P J).1 = (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (C g J).1 := by
        simp [P]
      rw [h1]
      filter_upwards [Lp.coeFn_smul (Fintype.card G : ℝ)⁻¹ (∑ g : G, (C g J).1),
        Lp.coeFn_finsetSum Finset.univ fun g => (C g J).1, ae_all_iff.2 fun g => hC g J]
        with x h2 h3 h4
      rw [h2, Pi.smul_apply, h3, Finset.sum_apply]
      simp only [h4]
      rfl
  have hmem : ∀ J, P J ∈ twistedJets r V₀ he := fun J =>
    ⟨_, hP J, (h.jet ι).isCarried_average _⟩
  refine ⟨P.codRestrict _ hmem, hP, ?_⟩
  rintro ⟨J, J', hJ, hJ'⟩
  refine Subtype.ext (Subtype.ext (Lp.ext ?_))
  have h5 : ∀ᵐ x ∂frameVolume e, ∀ g : G, J.1 (g • x) = J' (g • x) := ae_all_iff.2 fun g => by
    filter_upwards [(ht.isFrameIdentification g).ae_eq_comp hJ] with x hx using hx (mem_univ x)
  filter_upwards [hP J, hJ, h5] with x h1 h2 h3
  refine h1.trans ((?_ : _ = average (jetAction r) (jetProjection ι p) J' x).trans ?_)
  · simp only [average, h3]
  · rw [(h.jet ι).average_eq hJ']
    exact h2.symm

/-- **Density of smooth twisted functions with compact support.**  A closed property of their jets
holds for all twisted jets of class `L²_1`. -/
theorem induction_on_twisted (ht : IsTwist e q) (h : IsTwistedProjection r p V₀)
    {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {Q : ↥(twistedJets r V₀ he) → Prop} (hQ : IsClosed {J | Q J})
    (hs : ∀ (J : ↥(twistedJets r V₀ he)) (w : M → V), ContMDiff I 𝓘(ℝ, V) ∞ w →
      HasCompactSupport w → IsCarried r V₀ w →
      (∀ᵐ x ∂frameVolume e, J.1.1 x = (w x, fun i => frameDeriv e i w x)) → Q J)
    (J : ↥(twistedJets r V₀ he)) : Q J := by
  obtain ⟨P, hP, hP'⟩ := exists_averageJets ht h he
  rw [← hP' J]
  refine hτ.induction_on_smooth (P := fun J => Q (P J)) (hQ.preimage P.continuous)
    (fun J w hw hwc hJ => hs _ (average r p w) (ht.contMDiff_average hw)
      (ht.hasCompactSupport_average hwc) (h.isCarried_average w) ?_) J.1
  have h5 : ∀ᵐ x ∂frameVolume e, ∀ g : G,
      J.1 (g • x) = (w (g • x), fun i => frameDeriv e i w (g • x)) := ae_all_iff.2 fun g => by
    filter_upwards [(ht.isFrameIdentification g).ae_eq_comp
      (F := J.1) (G := fun x => (w x, fun i => frameDeriv e i w x)) hJ] with x hx
      using hx (mem_univ x)
  filter_upwards [hP J, h5] with x h1 h2
  refine h1.trans ?_
  simp only [ht.frameDeriv_average hw, average, h2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [Prod.fst_sum, jetProjection]
  · simp [Prod.snd_sum, jetProjection, Finset.sum_apply]

end FurtherProofs.PropertyP
