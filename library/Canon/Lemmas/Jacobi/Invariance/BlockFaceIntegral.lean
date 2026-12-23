/-
The integral over a face at a component on a block of legs.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceAnomalous
import Canon.Lemmas.Jacobi.Invariance.FaceSplit
import Canon.Lemmas.Jacobi.Invariance.Gap

/-!
# The integral over a face at a component

When a component whose legs follow one another runs together into a gap between the other legs,
the integral over the face is the number of the component on the line times the integral of the
rest over the configurations and the point of collision in that gap of the area swept by the
tangent.

## Main definitions

* `Jacobi.Invariance.blockGauge`: the gauge of the face.
* `Jacobi.Invariance.blockSector`: the screens in order and the collision in the last gap.

## Main results

* `Jacobi.Invariance.setIntegral_blockFace`
* `Jacobi.Invariance.sum_gapIntegral_tangentForm`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Invariance

open Diagram
open Convergence (Config)

variable {t s t₁ t₂ m s₂ : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The area swept by the tangent is continuous along the curve. -/
theorem continuous_tangentForm (Γ : CurveFamily) (u : ℝ) : Continuous (tangentForm Γ u) := by
  have hγ := Γ.contDiff_curve u
  have h1 : Continuous fun θ => deriv (Γ.curve u) θ := hγ.continuous_deriv (by simp)
  have h2 : Continuous fun θ => deriv (deriv (Γ.curve u)) θ :=
    ((contDiff_infty_iff_deriv.1 hγ).2).continuous_deriv (by simp)
  have h3 : Continuous fun θ => deriv (fun u => deriv (Γ.curve u) θ) u := by
    have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (Γ.curve q.1) q.2 := by
      have : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (Γ.curve q.1) q.2 :=
        ContDiff.fderiv (f := fun (q : ℝ × ℝ) θ => Γ.curve q.1 θ) (n := ∞) (m := ∞)
          (Γ.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)
      simpa [fderiv_eq_smul_deriv] using this.clm_apply (contDiff_const (c := (1 : ℝ)))
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (fun v => deriv (Γ.curve v) q.2) q.1 :=
      ContDiff.fderiv (f := fun (q : ℝ × ℝ) v => deriv (Γ.curve v) q.2) (n := ∞) (m := ∞)
        (hd.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)
    simpa [fderiv_eq_smul_deriv, Function.comp_def] using
      ((h.clm_apply (contDiff_const (c := (1 : ℝ)))).comp
        (contDiff_const (c := u).prodMk contDiff_id)).continuous
  show Continuous fun θ => Manifold.solidAngleForm (deriv (Γ.curve u) θ)
    ![deriv (deriv (Γ.curve u)) θ, deriv (fun u => deriv (Γ.curve u) θ) u]
  simp only [Convergence.solidAngleForm_eq]
  have hc : ∀ {f : ℝ → Convergence.Space} (i : Fin 3), Continuous f → Continuous fun θ => f θ i :=
    fun i hf => (EuclideanSpace.proj i).continuous.comp hf
  refine Continuous.div ?_ (continuous_const.mul (h1.norm.pow 3)) fun θ => ?_
  · unfold Convergence.tripleDet
    fun_prop (disch := assumption)
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (pow_ne_zero _ (norm_ne_zero_iff.2 (Γ.immersion u θ)))

theorem integrableOn_tangentForm (Γ : CurveFamily) (u : ℝ) :
    IntegrableOn (tangentForm Γ u) (Ico 0 (2 * Real.pi)) :=
  ((continuous_tangentForm Γ u).integrableOn_Icc).mono_set Ico_subset_Icc_self

/-- The configurations on a knot are measurable. -/
theorem measurableSet_knotConfigurationDomain (Γ : CurveFamily) (u : ℝ)
    (D : Diagram (Fin t) (Fin s)) : MeasurableSet (D.knotConfigurationDomain (Γ.curve u)) := by
  have h : D.knotConfigurationDomain (Γ.curve u) = knotTupleDomain (Γ.curve u) ∩
      ⋃ r ∈ {r : List (Fin s) | r.IsRotated (List.finRange s)},
        {c : Config t s | r.Pairwise fun a b => c.1 a < c.1 b} := by
    ext c
    simp only [knotConfigurationDomain, knotTupleDomain, mem_ofPred_eq, mem_inter_iff, mem_iUnion,
      exists_prop]
    tauto
  rw [h]
  refine (Variation.measurableSet_tupleDomain u).inter
    (MeasurableSet.biUnion (Set.Countable.mono (subset_univ _) countable_univ) fun r _ => ?_)
  simp only [List.pairwise_iff_getElem, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun hi =>
    MeasurableSet.iInter fun hj => MeasurableSet.iInter fun _ =>
      measurableSet_lt ((measurable_pi_apply _).comp measurable_fst)
        ((measurable_pi_apply _).comp measurable_fst)

/-- The gaps add up to the whole circle. -/
theorem sum_gapIntegral_tangentForm (Γ : CurveFamily) (u : ℝ) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hs : 0 < s) :
    ∑ g : Fin s, gapIntegral (Γ.curve u) (tangentForm Γ u) (rotateLegs g D) =
      (∫ θ in Ico 0 (2 * Real.pi), tangentForm Γ u θ) *
        D.knotConfigurationIntegral (Γ.curve u) :=
  sum_gapIntegral (continuous_tangentForm Γ u).measurable (integrableOn_tangentForm Γ u)
    (Convergence.integrableOn_density (Γ.contDiff_curve u) (Γ.periodic u) (Γ.immersion u)
      (Γ.embedded u) D hD (isEdgeDirection_edgeTails D))
    (measurableSet_knotConfigurationDomain Γ u D) hs

variable (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin (m + 2) ⊕ Fin s₂ ≃ Fin s)

/-- The logarithm of the offset of the last leg of a block. -/
def blockGauge (c : Config t s) : ℝ := anomalousGauge t₁ m (blockPart e b c)

/-- The screens with the legs of the block in order, colliding in the last gap of the others. -/
def blockSector : Set (Config t s) :=
  {c | blockPart e b c ∈ increasingScreens t₁ m ∧
    InGap (c.1 (b (Sum.inl 0))) (restPart e b c).1}

variable {e b} {F : Face t s}

/-- The points of a face at a block. -/
theorem mem_domain_blockFace (h : F.IsBlockFace e b (anomalousFace t₁ m))
    (γ : ℝ → Convergence.Space) (c : Config t s) :
    c ∈ F.domain γ ↔ blockPart e b c ∈ (anomalousFace t₁ m).domain γ ∧
      Function.Injective (knotPosition γ (restPart e b c)) ∧
      ∀ v, knotPosition γ (restPart e b c) v ≠ γ (c.1 (b (Sum.inl 0))) := by
  have hsur : ∀ v : Fin t ⊕ Fin s, (∃ a, v = Sum.map e b (Sum.map Sum.inl Sum.inl a)) ∨
      ∃ a, v = Sum.map e b (Sum.map Sum.inr Sum.inr a) := by
    rintro (v | l)
    · obtain ⟨v | v, rfl⟩ := e.surjective v
      · exact Or.inl ⟨Sum.inl v, rfl⟩
      · exact Or.inr ⟨Sum.inl v, rfl⟩
    · obtain ⟨l | l, rfl⟩ := b.surjective l
      · exact Or.inl ⟨Sum.inr l, rfl⟩
      · exact Or.inr ⟨Sum.inr l, rfl⟩
  have hbase : F.basePoint γ c = γ (c.1 (b (Sum.inl 0))) := by
    simp [Face.basePoint, knotPosition, h.anchor]
  have hin : ∀ a, F.collapsed γ c (Sum.map e b (Sum.map Sum.inl Sum.inl a)) =
      γ (c.1 (b (Sum.inl 0))) := fun a => by
    rw [Face.collapsed, if_pos (h.inl_mem a), hbase]
  have hinj : Function.Injective fun a : Fin t₂ ⊕ Fin s₂ =>
      Sum.map e b (Sum.map Sum.inr Sum.inr a) :=
    (Function.Injective.sumMap e.injective b.injective).comp
      (Function.Injective.sumMap Sum.inr_injective Sum.inr_injective)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun a _ a' _ he => ?_, fun v w _ => Or.inr (by simp [h.univ])⟩, fun a a' he => ?_,
      fun a he => ?_⟩
    · have := h1 (h.inl_mem a) (h.inl_mem a') (by rw [h.screen_eq, h.screen_eq]; exact he)
      exact (Function.Injective.sumMap Sum.inl_injective Sum.inl_injective)
        ((Function.Injective.sumMap e.injective b.injective) this)
    · rcases h2 _ _ ((h.collapsed_eq γ c a).trans (he.trans (h.collapsed_eq γ c a').symm)) with
        e' | e'
      · exact hinj e'
      · exact absurd e'.1 (h.inr_notMem a)
    · rcases h2 _ _ ((h.collapsed_eq γ c a).trans (he.trans (hin (Sum.inr 0)).symm)) with e' | e'
      · exact h.inr_notMem a (e' ▸ h.inl_mem _)
      · exact h.inr_notMem a e'.1
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    refine ⟨fun v hv w hw he => ?_, fun v w he => ?_⟩
    · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hsur v
      · obtain ⟨a', rfl⟩ | ⟨a', rfl⟩ := hsur w
        · rw [h.screen_eq, h.screen_eq] at he
          rw [h1 (by simp [h.univ]) (by simp [h.univ]) he]
        · exact absurd hw (h.inr_notMem a')
      · exact absurd hv (h.inr_notMem a)
    · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hsur v <;> obtain ⟨a', rfl⟩ | ⟨a', rfl⟩ := hsur w
      · exact Or.inr ⟨h.inl_mem a, h.inl_mem a'⟩
      · rw [hin, h.collapsed_eq] at he
        exact absurd he.symm (h3 a')
      · rw [hin, h.collapsed_eq] at he
        exact absurd he (h3 a)
      · rw [h.collapsed_eq, h.collapsed_eq] at he
        exact Or.inl (congrArg (fun a => Sum.map e b (Sum.map Sum.inr Sum.inr a)) (h2 he))

/-- The parameters of a window at a block. -/
theorem mem_window_blockFace (h : F.IsBlockFace e b (anomalousFace t₁ m))
    (γ : ℝ → Convergence.Space) (c : Config t s) :
    c ∈ F.window γ (blockGauge e b) ↔
      blockPart e b c ∈ (anomalousFace t₁ m).window γ (anomalousGauge t₁ m) ∧
      (∀ i, (restPart e b c).1 i ∈ Ico 0 (2 * Real.pi)) ∧
      Function.Injective (knotPosition γ (restPart e b c)) ∧
      ∀ v, knotPosition γ (restPart e b c) v ≠ γ (c.1 (b (Sum.inl 0))) := by
  have hl : (∀ l, Sum.inr l ∉ F.moving → c.1 l ∈ Ico 0 (2 * Real.pi)) ↔
      (∀ i, Sum.inr i ∉ (anomalousFace t₁ m).moving →
        (blockPart e b c).1 i ∈ Ico 0 (2 * Real.pi)) ∧
      ∀ i, (restPart e b c).1 i ∈ Ico 0 (2 * Real.pi) := by
    rw [← b.forall_congr_right, Sum.forall]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · rw [blockPart_fst]
      exact imp_congr (not_congr (h.moving_iff (Sum.inr i))) Iff.rfl
    · rw [restPart_fst]
      exact ⟨fun hi => hi fun hm => h.inr_notMem (Sum.inr i)
        ((Face.mem_moving F).1 hm).1, fun hi _ => hi⟩
  simp only [Face.window, mem_ofPred_eq, mem_domain_blockFace h, hl, blockGauge]
  tauto

variable (V : Variation Γ u₀) {D₁ : Diagram (Fin t₁) (Fin (m + 2))}
  {D₂ : Diagram (Fin t₂) (Fin s₂)}

/-- **The integral over a face at a component on a block of legs.** -/
theorem setIntegral_blockFace (h : F.IsBlockFace e b (anomalousFace t₁ m))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : (insertBlock e b D₁ D₂).IsEdgeDirection T)
    (hint : IntegrableOn (F.density V (insertBlock e b D₁ D₂) hT (blockGauge e b))
      (F.window (Γ.curve u₀) (blockGauge e b) ∩ blockSector e b))
    (hint₁ : IntegrableOn ((anomalousFace t₁ m).density V D₁ (isEdgeDirection_edgeTails D₁)
        (anomalousGauge t₁ m))
      ((anomalousFace t₁ m).window (Γ.curve u₀) (anomalousGauge t₁ m) ∩ increasingScreens t₁ m)) :
    ∫ c in F.window (Γ.curve u₀) (blockGauge e b) ∩ blockSector e b,
        F.density V (insertBlock e b D₁ D₂) hT (blockGauge e b) c =
      D₁.anomalyIntegral * gapIntegral (Γ.curve u₀) (tangentForm Γ u₀) D₂ := by
  classical
  set γ := Γ.curve u₀ with hγ
  set W₁ := (anomalousFace t₁ m).window γ (anomalousGauge t₁ m) ∩ increasingScreens t₁ m with hW₁
  set f₁ := (anomalousFace t₁ m).density V D₁ (isEdgeDirection_edgeTails D₁)
    (anomalousGauge t₁ m)
  set f₂ := D₂.knotConfigurationDensity D₂.edgeTails γ
  set C₂ := D₂.knotConfigurationDomain γ
  set P : Set (Config t₁ (m + 2) × Config t₂ s₂) :=
    {q | q.1 ∈ W₁ ∧ q.2 ∈ C₂ ∧ InGap (q.1.1 0) q.2.1}
  set N : Set (Config t₁ (m + 2) × Config t₂ s₂) := {q | ∃ v, q.2.2 v = γ (q.1.1 0)}
  have hW₁m : MeasurableSet W₁ := measurableSet_window_inter (Γ.contDiff_curve u₀)
  have hC₂m : MeasurableSet C₂ := measurableSet_knotConfigurationDomain Γ u₀ D₂
  have hPm : MeasurableSet P :=
    (hW₁m.preimage measurable_fst).inter ((hC₂m.preimage measurable_snd).inter
      (measurableSet_inGap.preimage
        (f := fun q : Config t₁ (m + 2) × Config t₂ s₂ => (q.2.1, q.1.1 0)) (by fun_prop)))
  have hNm : MeasurableSet N := by
    simp only [N, ofPred_exists]
    exact MeasurableSet.iUnion fun v => (isClosed_eq (by fun_prop)
      ((Γ.contDiff_curve u₀).continuous.comp (by fun_prop))).measurableSet
  have hN : (volume : Measure (Config t₁ (m + 2) × Config t₂ s₂)) N = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hNm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun c₁ => ?_)
    refine measure_mono_null
      (t := ⋃ v, univ ×ˢ ((fun z : Fin t₂ → Convergence.Space => z v) ⁻¹' {γ (c₁.1 0)}))
      (fun c₂ ⟨v, hv⟩ => mem_iUnion.2 ⟨v, mem_univ _, hv⟩) (measure_iUnion_null fun v => ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_eq_zero_of_right _ (Measure.pi_hyperplane
      (fun _ => (volume : Measure Convergence.Space)) v (γ (c₁.1 0)))
  have hcyc : ∀ c₂ : Config t₂ s₂, ∀ θ, InGap θ c₂.1 →
      (∀ i, c₂.1 i ∈ Ico 0 (2 * Real.pi)) → Function.Injective (knotPosition γ c₂) → c₂ ∈ C₂ :=
    fun c₂ θ hg hp hi => ⟨hp, hg.cyclicOrder hp, hi⟩
  have hset : F.window γ (blockGauge e b) ∩ blockSector e b =
      splitConfig e b ⁻¹' (P \ N) := by
    ext c
    simp only [mem_inter_iff, mem_preimage, splitConfig_apply, mem_sdiff, mem_window_blockFace h,
      blockSector, mem_ofPred_eq, P, N, hW₁, blockPart_fst]
    constructor
    · rintro ⟨⟨hw, hp, hi, hne⟩, hs, hg⟩
      exact ⟨⟨⟨hw, hs⟩, hcyc _ _ hg hp hi, hg⟩, fun ⟨v, hv⟩ => hne (Sum.inl v) hv⟩
    · rintro ⟨⟨⟨hw, hs⟩, hc, hg⟩, hn⟩
      refine ⟨⟨hw, hc.1, hc.2.2, ?_⟩, hs, hg⟩
      rintro (v | l) hv
      · exact hn ⟨v, hv⟩
      · obtain ⟨i, hi⟩ := Γ.embedded u₀ _ _ hv
        have hθ : c.1 (b (Sum.inl 0)) ∈ Ico 0 (2 * Real.pi) := by
          simpa using hw.2.1 0 (by simp [mem_moving_iff])
        have hl := hc.1 l
        have hi0 : i = 0 := by
          have h1 : (-1 : ℝ) < i := by nlinarith [hθ.1, hθ.2, hl.1, hl.2, Real.pi_pos]
          have h2 : (i : ℝ) < 1 := by nlinarith [hθ.1, hθ.2, hl.1, hl.2, Real.pi_pos]
          have h1' : -1 < i := by exact_mod_cast h1
          have h2' : i < 1 := by exact_mod_cast h2
          omega
        exact hg.1 l (by simpa [hi0, sub_eq_zero] using hi)
  have hdens : ∀ c ∈ F.window γ (blockGauge e b) ∩ blockSector e b,
      F.density V (insertBlock e b D₁ D₂) hT (blockGauge e b) c =
        f₁ (splitConfig e b c).1 * f₂ (splitConfig e b c).2 := fun c hc => by
    rw [splitConfig_apply]
    exact F.density_insertBlock V D₁ D₂ h hT _ (anomalousGauge t₁ m) c
      (((isGauge_anomalousGauge γ).smooth _ ((mem_domain_blockFace h γ c).1 hc.1.1).1)
        |>.differentiableAt (by simp))
  have hmeasS : MeasurableSet (F.window γ (blockGauge e b) ∩ blockSector e b) := by
    rw [hset]
    exact (hPm.diff hNm).preimage (splitConfig e b).measurable
  have hPN : (P \ N : Set _) =ᵐ[volume] P := sdiff_null_ae_eq_self hN
  have hintP : IntegrableOn (fun q => f₁ q.1 * f₂ q.2) P := by
    refine IntegrableOn.congr_set_ae ?_ hPN.symm
    rw [← (measurePreserving_splitConfig e b).integrableOn_comp_preimage
      (splitConfig e b).measurableEmbedding, ← hset]
    exact hint.congr_fun hdens hmeasS
  have hbd : ∀ c₂ : Config t₂ s₂, Measurable fun θ =>
      ({θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ c₂.1} : Set ℝ).indicator (fun _ => (1 : ℝ)) θ :=
    fun c₂ => measurable_const.indicator (measurableSet_gap c₂.1)
  rw [setIntegral_congr_fun hmeasS hdens, hset,
    (measurePreserving_splitConfig e b).setIntegral_preimage_emb
      (splitConfig e b).measurableEmbedding (fun q => f₁ q.1 * f₂ q.2),
    setIntegral_congr_set hPN, ← integral_indicator hPm]
  rw [← integrable_indicator_iff hPm, Measure.volume_eq_prod] at hintP
  rw [Measure.volume_eq_prod, integral_prod_symm _ hintP, gapIntegral, ← integral_const_mul,
    ← integral_indicator hC₂m]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c₂ => ?_)
  show ∫ c₁, P.indicator (fun q => f₁ q.1 * f₂ q.2) (c₁, c₂) = _
  by_cases hc₂ : c₂ ∈ C₂
  · rw [indicator_of_mem hc₂]
    set g := ({θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ c₂.1} : Set ℝ).indicator fun _ => (1 : ℝ)
    have he : (fun c₁ => P.indicator (fun q => f₁ q.1 * f₂ q.2) (c₁, c₂)) =
        W₁.indicator fun c₁ => g (c₁.1 0) * f₁ c₁ * f₂ c₂ := by
      funext c₁
      by_cases h₁ : c₁ ∈ W₁
      · have hθ : c₁.1 0 ∈ Ico 0 (2 * Real.pi) := h₁.1.2.1 0 (by simp [mem_moving_iff])
        by_cases hg : InGap (c₁.1 0) c₂.1
        · rw [indicator_of_mem h₁, indicator_of_mem (show (c₁, c₂) ∈ P from ⟨h₁, hc₂, hg⟩)]
          rw [show g (c₁.1 0) = 1 from indicator_of_mem
            (show c₁.1 0 ∈ {θ | θ ∈ Ico _ _ ∧ InGap θ c₂.1} from ⟨hθ, hg⟩) _, one_mul]
        · rw [indicator_of_mem h₁,
            indicator_of_notMem fun hP : (c₁, c₂) ∈ P => hg hP.2.2,
            show g (c₁.1 0) = 0 from indicator_of_notMem (fun hm => hg hm.2) _]
          simp
      · rw [indicator_of_notMem h₁, indicator_of_notMem fun hP : (c₁, c₂) ∈ P => h₁ hP.1]
    rw [he, integral_indicator hW₁m, integral_mul_const,
      setIntegral_anomalousFace V _ hint₁ g (hbd c₂) 1 fun θ => by
        rcases indicator_eq_zero_or_self {θ | θ ∈ Ico 0 (2 * Real.pi) ∧ InGap θ c₂.1}
          (fun _ => (1 : ℝ)) θ with hθ | hθ <;> simp only [g, hθ] <;> norm_num]
    have hgap : ∫ θ in Ico 0 (2 * Real.pi), g θ * tangentForm Γ u₀ θ =
        gapWeight (tangentForm Γ u₀) c₂.1 := by
      rw [gapWeight, ← integral_indicator measurableSet_Ico,
        ← integral_indicator (measurableSet_gap c₂.1)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      by_cases hθ : θ ∈ Ico 0 (2 * Real.pi)
      · by_cases hg : InGap θ c₂.1
        · rw [indicator_of_mem hθ, indicator_of_mem (show θ ∈ {θ | θ ∈ Ico _ _ ∧ InGap θ c₂.1}
            from ⟨hθ, hg⟩), show g θ = 1 from indicator_of_mem
              (show θ ∈ {θ | θ ∈ Ico _ _ ∧ InGap θ c₂.1} from ⟨hθ, hg⟩) _, one_mul]
        · rw [indicator_of_mem hθ, show g θ = 0 from indicator_of_notMem (fun hm => hg hm.2) _,
            zero_mul, indicator_of_notMem fun hm : θ ∈ {θ | θ ∈ Ico _ _ ∧ InGap θ c₂.1} => hg hm.2]
      · rw [indicator_of_notMem hθ,
          indicator_of_notMem fun hm : θ ∈ {θ | θ ∈ Ico _ _ ∧ InGap θ c₂.1} => hθ hm.1]
    rw [hgap]
    ring
  · rw [indicator_of_notMem hc₂]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun c₁ => ?_)
    exact indicator_of_notMem (fun hP => hc₂ hP.2.1) _

end Jacobi.Invariance
