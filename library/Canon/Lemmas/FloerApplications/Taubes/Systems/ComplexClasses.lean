/-
Signs of linear equations on a punctured surface with complex linear limits at the ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.LimitClasses
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.TermOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLimits

/-!
# Equations with complex linear limits

A linear equation on a punctured surface whose terms of order one and whose limits at the ends are
complex linear is nearly complex linear.  So its complex structure gives a sign of its operator.
These signs are the coherent ones, up to one sign for all equations.

## Main results

* `FarFloer.Taubes.SurfaceEnds.isAlmostComplex_of_mem_limitClass`: the operators.
* `FarFloer.Taubes.SurfaceEnds.AreSigns.exists_isMultiple`: **the signs.**
-/

universe u

open Complex EmbeddedContact Filter Function MeasureTheory Set
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (IsAlmostComplex)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] {n : ℕ} (T : MetricFrame J N n) [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

private theorem mulI_comp_self : mulI ∘L mulI = -.id ℝ ℂ :=
  ContinuousLinearMap.ext fun z => by simp [mulI, ← mul_assoc]

theorem jetsI_comp_self [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N] :
    jetsI T ∘L jetsI T = -.id ℝ (MetricBundle.trivial T ℂ).jets :=
  comp_self_of_jetValue mulI_comp_self (MetricBundle.jetValue_mapJets (isParallel_mulI T))

theorem squareI_comp_self : squareI T ∘L squareI T = -.id ℝ (Lp ℂ 2 T.volume) :=
  compLpL_comp_self mulI_comp_self

variable {T}

private theorem coeFn_squareI (f : Lp ℂ 2 T.volume) :
    squareI T f =ᵐ[T.volume] fun p => I * f p := by
  filter_upwards [mulI.coeFn_compLpL f] with p hp
  exact hp.trans (by simp [mulI])

private theorem coeFn_jetValue_jetsI (u : (MetricBundle.trivial T ℂ).jets) :
    (MetricBundle.trivial T ℂ).jetValue (jetsI T u) =ᵐ[T.volume]
      fun p => I * (MetricBundle.trivial T ℂ).jetValue u p := by
  filter_upwards [MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI T) u] with p hp
  exact hp.trans (by simp [mulI])

end Frame

private theorem constantLine_comp_jetsI {A : Loop} (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z) :
    constantLine A ∘L jetsI circleMetric.cylinder =
      squareI circleMetric.cylinder ∘L constantLine A := by
  rw [constantLine_eq]
  exact periodicMap_comp_jetsI fun p => hA p.2

set_option maxSynthPendingDepth 3 in
/-- Operators on the cylinder with complex linear limits are nearly complex linear. -/
theorem isAlmostComplex_of_mem_endLoops {ε : ℝ} (hε : ε * ε = 1) {A B : Loop}
    (hA : ∀ t z, A.1 t (I * z) = I * A.1 t z) (hB : ∀ t z, B.1 t (I * z) = I * B.1 t z)
    {T : CylinderSobolev →L[ℝ] CylinderSquare} (hT : T ∈ endLoops hε A B) :
    IsAlmostComplex (jetsI circleMetric.cylinder) (squareI circleMetric.cylinder) T :=
  MetricBundle.isAlmostComplex_of_mem_lineOperators (Ψ := circleMetric.cylinderEnd ε hε)
    (F := circleBundle) (F' := .trivial circleMetric.cylinder ℂ) (γ := ![.id ℝ ℂ, mulI])
    (L := .id ℝ ℂ) (L' := .id ℝ ℂ) isIdentification_cylinder
    (Y := fun _ => mulI) (Y' := fun _ => mulI)
    (MetricBundle.coeFn_jetValue_mapJets (isParallel_mulI circleMetric.cylinder))
    (fun f => mulI.coeFn_compLpL f) (jetsI_comp_self _) (squareI_comp_self _)
    (constantLine_comp_jetsI hA) (constantLine_comp_jetsI hB) hT

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ} {Y : v.Domain → ℂ} {hY : IsSurfaceField v σ l Y}

variable (hY) in
/-- The operators of complex linear equations with terms of order one only. -/
private def complexOperators : Set (SobolevField hY →L[ℝ] SquareField hY) :=
  {L ∈ principalOperators hY |
    L ∘L jetsI (surfaceMetric hY) = squareI (surfaceMetric hY) ∘L L}

private theorem convex_complexOperators : Convex ℝ (complexOperators hY) :=
  fun L hL L' hL' a b ha hb hab => ⟨convex_principalOperators hY hL.1 hL'.1 ha hb hab, by
    ext1 K
    have h1 := DFunLike.congr_fun hL.2 K
    have h2 := DFunLike.congr_fun hL'.2 K
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul] at h1 h2 ⊢
    rw [h1, h2]⟩

private theorem nonempty_complexOperators : (complexOperators hY).Nonempty := by
  have h1 : IsEndTerm σ l 0 fun _ => (0 : ℂ × ℂ × ℂ →L[ℝ] ℂ) := by
    refine ⟨⟨continuousOn_const, 0, fun z _ => norm_zero.le⟩, fun z _ P => ?_,
      fun p _ ε hε => .of_forall fun z q => ?_⟩
    · rw [zero_apply, norm_zero]
      positivity
    · have h2 : endTurn v p (σ p) (l p) z * (0 : ℂ × ℂ × ℂ →L[ℝ] ℂ) q +
          (0 : v.Domain → ℝ → ℂ →L[ℝ] ℂ) p (endCoordinate v p (σ p) z).im q.1 = 0 := by
        rw [zero_apply, mul_zero, zero_add]
        rfl
      rw [h2, norm_zero]
      positivity
  exact ⟨_, ⟨_, h1, rfl⟩, termOperator_comp_jetsI hY h1.isBoundedTerm fun _ _ _ =>
    (mul_zero I).symm⟩

namespace SurfaceEnds

variable {R₀ : ℝ} (W : SurfaceEnds hY R₀)

/-- The square integrable functions are read in a complex linear way. -/
theorem squares_squareI (f : SquareField hY) :
    W.squares (squareI (surfaceMetric hY) f) = squareI W.metric (W.squares f) := by
  refine Lp.ext ?_
  filter_upwards [W.squares_apply (squareI (surfaceMetric hY) f), W.squares_apply f,
    W.ae_metric.2 (coeFn_squareI f), coeFn_squareI (W.squares f)] with z h1 h2 h3 h4
  rw [h1, h3, h4, h2]
  ring

variable [CompactSpace v.Domain]

/-- The functions of class `L²_1` are read in a complex linear way. -/
theorem jets_jetsI (K : SobolevField hY) :
    W.jets (jetsI (surfaceMetric hY) K) = jetsI W.metric (W.jets K) := by
  refine (MetricBundle.trivial W.metric ℂ).injective_jetValue (Lp.ext ?_)
  filter_upwards [W.jetValue_jets (jetsI (surfaceMetric hY) K), W.jetValue_jets K,
    W.ae_metric.2 (coeFn_jetValue_jetsI K), coeFn_jetValue_jetsI (W.jets K)] with z h1 h2 h3 h4
  rw [h1, h3, h4, h2]

/-- Complex linear operators are complex linear in the frame. -/
theorem read_comp_jetsI {L : SobolevField hY →L[ℝ] SquareField hY}
    (hL : L ∘L jetsI (surfaceMetric hY) = squareI (surfaceMetric hY) ∘L L) :
    W.read L ∘L jetsI W.metric = squareI W.metric ∘L W.read L := by
  refine ContinuousLinearMap.ext fun J => ?_
  have h1 := W.jets_jetsI (W.jets.symm J)
  rw [W.jets.apply_symm_apply] at h1
  have h2 : (W.read L ∘L jetsI W.metric) J = W.squares (L (W.jets.symm (jetsI W.metric J))) := rfl
  rw [h2, ← h1, W.jets.symm_apply_apply]
  exact (congrArg W.squares (DFunLike.congr_fun hL _)).trans (W.squares_squareI _)

/-- Functions are cut and glued in a complex linear way. -/
private theorem isComplex_pieces (k : v.punctures) (r : Ioi (0 : ℝ)) :
    (W.pieces k r).IsComplex (jetsI W.metric) (squareI W.metric)
      ((jetsI W.metric).prodMap (jetsI circleMetric.cylinder))
      ((squareI W.metric).prodMap (squareI circleMetric.cylinder)) :=
  (W.isEndSystem.neck k r.2).isComplex_pieces mulI _ _
    (MetricBundle.jetValue_mapJets (isParallel_mulI W.metric))
    (MetricBundle.jetValue_mapJets (isParallel_mulI W.metric))
    (MetricBundle.jetValue_mapJets (isParallel_mulI circleMetric.cylinder))

/-- **Operators with complex linear limits** are nearly complex linear. -/
theorem isAlmostComplex_of_mem_limitClass {x : v.punctures → Loop}
    (hx : ∀ k t z, (x k).1 t (I * z) = I * (x k).1 t z)
    {L : SobolevField hY →L[ℝ] SquareField hY}
    (hL : L ∘L jetsI (surfaceMetric hY) = squareI (surfaceMetric hY) ∘L L)
    {T : (MetricBundle.trivial W.metric ℂ).jets →L[ℝ] Lp ℂ 2 W.metric.volume}
    (hT : T ∈ W.limitClass x L) : IsAlmostComplex (jetsI W.metric) (squareI W.metric) T := by
  refine isAlmostComplex_of_mem_endClass (J₀ := fun _ => jetsI circleMetric.cylinder)
    (J₀' := fun _ => squareI circleMetric.cylinder) W.areEndCuts.isExhausting
      (fun k => .of_forall (W.isComplex_pieces k)) (.of_forall fun a => ?_)
        (fun k => constantLine_comp_jetsI (hx k)) hT
  rw [W.read_comp_jetsI hL, sub_self, ContinuousLinearMap.zero_comp]
  exact zero_mem _

private theorem endSign_eq_one {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] (ε : κ → ℝ)
    (r : κ → R) {d : ∀ k, 𝓛 k → ZMod 2} (a : (∀ k, 𝓛 k) → ZMod 2) {x : ∀ k, 𝓛 k} {k : κ} {t : 𝓛 k}
    (hx : d k (x k) = 0) (ht : d k t = 0) : endSign ε r d a x k t = 1 := by
  simp [endSign, hx, ht]

variable {W}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {r : v.Domain → R}
  {τ : (v.punctures → Loop) → principalOperators hY →
    BorderFunction (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

open Classical in
/-- **The coherent signs are the complex ones**, up to one sign. -/
theorem AreSigns.exists_isMultiple (hτ : W.AreSigns σ₀ d r τ) (hσ₀ : AreLoopSigns σ₀ d)
    (h : IsEndTerm σ l A B) {x₀ : v.punctures → Loop} (hx₀ : ∀ k, A k.1 = (x₀ k).1) :
    ∃ c, c * c = 1 ∧ ∀ x (L : principalOperators hY),
      (∀ k t z, (x k).1 t (I * z) = I * (x k).1 t z) →
        L.1 ∘L jetsI (surfaceMetric hY) = squareI (surfaceMetric hY) ∘L L.1 →
          IsMultiple c (W.limitClass x L.1) (τ x L)
            (complexSigns (jetsI W.metric) (squareI W.metric)) := by
  have j1 := jetsI_comp_self W.metric
  have j2 := squareI_comp_self W.metric
  let 𝓒 : Type := {A : Loop // ∀ t z, A.1 t (I * z) = I * A.1 t z}
  obtain ⟨L₀, hL₀, hL₀'⟩ := nonempty_complexOperators (hY := hY)
  obtain ⟨a, -, hm⟩ := hτ.exists_multiplies
  have h1 := ((W.hasEnds_isMoving h hx₀).1 ⟨L₀, hL₀⟩).comp (𝓒 := fun _ => 𝓒) fun _ => Subtype.val
  have h2 (x : v.punctures → 𝓒) (k : v.punctures) (t : 𝓒) :
      (fun j => (update x k t j).1) = update (fun j => (x j).1) k t.1 :=
    funext fun j => apply_update (fun _ => Subtype.val) x k t j
  have h3 (k : v.punctures) (s t : 𝓒) := hσ₀.orients_endSigns (sign_mul_self (σ := σ) k) s.1 t.1
  have h4 (x : v.punctures → 𝓒) (k : v.punctures) (t : 𝓒) := hm (fun j => (x j).1) k t.1 ⟨L₀, hL₀⟩
  have h5 (x : v.punctures → 𝓒) (k : v.punctures) (t : 𝓒) :
      endSign (fun k => ((σ k.1 : ℤ) : ℝ)) (fun k => r k.1) (fun _ A => d A.1) a
        (fun j => (x j).1) k t.1 = 1 :=
    endSign_eq_one _ _ _ (hσ₀.eq_zero _ (x k).2) (hσ₀.eq_zero _ t.2)
  simp only [← h2, h5] at h4
  have h6 (x : v.punctures → 𝓒) (T) (hT : T ∈ W.limitClass (fun j => (x j).1) L₀) :=
    W.isAlmostComplex_of_mem_limitClass (fun k => (x k).2) hL₀' hT
  have h7 (x : v.punctures → 𝓒) := (h1.isOperatorClass x).orients_complexSigns j1 j2 (h6 x)
  have h8 (x : v.punctures → 𝓒) (k : v.punctures) (t : 𝓒) :
      Multiplies atTop (W.pieces k) 1 (W.limitClass (fun j => (update x k t j).1) L₀)
        (complexSigns (jetsI W.metric) (squareI W.metric)) (W.limitClass (fun j => (x j).1) L₀)
        (complexSigns (jetsI W.metric) (squareI W.metric))
        (endLoops (sign_mul_self (σ := σ) k) (x k).1 t.1)
        (endSigns ((σ k.1 : ℤ) : ℝ) (fun A B : Loop => σ₀ A.1 B.1) (x k).1 t.1) := by
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    have e := (W.areEndCuts.isExhausting k).exists_complexSigns_eq
      (𝒟 := fun _ => W.limitClass (fun j => (update x k t j).1) L₀)
      (𝒟₁ := W.limitClass (fun j => (x j).1) L₀)
      (𝒟₂ := endLoops (sign_mul_self (σ := σ) k) (x k).1 t.1)
      (.of_forall (W.isComplex_pieces k)) (fun _ => j1) (fun _ => j2) j1 j2 (jetsI_comp_self _)
      (squareI_comp_self _) (fun _ => h6 _) (h6 _)
      (fun T => isAlmostComplex_of_mem_endLoops _ (x k).2 t.2) S₁ S₂ hS₁ hS₂ i₁ i₂
    rwa [(hσ₀.isMultiple_endSigns (sign_mul_self (σ := σ) k) (x k).2 t.2 S₂ hS₂ i₂).trans
      (one_mul _)] at e
  obtain ⟨c, hc, h9⟩ := h1.exists_isMultiple h3 (fun _ _ _ => one_mul 1)
    (fun x => (hτ.orientsMoving fun j => (x j).1).orients ⟨L₀, hL₀⟩) h7 h4 h8
  refine ⟨c, hc, fun x L hx hL => ?_⟩
  have := isPreconnected_iff_preconnectedSpace.1
    (convex_complexOperators (hY := hY)).isPreconnected
  have h10 := (hτ.orientsMoving x).comap
    (f := fun L : complexOperators hY => ⟨L.1, L.2.1⟩) (continuous_subtype_val.subtype_mk _)
  exact h10.isMultiple (h10.toIsMoving.orientsMoving_complexSigns j1 j2
    fun L T => W.isAlmostComplex_of_mem_limitClass hx L.2.2) (z₀ := ⟨L₀, hL₀, hL₀'⟩)
      (h9 fun k => ⟨x k, hx k⟩) ⟨L.1, L.2, hL⟩

end SurfaceEnds

end FarFloer.Taubes
