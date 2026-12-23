/-
The signs of the trajectories of the singular instanton complex.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchedLines
import Canon.InstantonFloer.Natural
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.PathTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines
import Canon.Lemmas.FurtherProofs.SingularSigns.TransportedSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.VelocityFramings

/-!
# Signs of trajectories

The sign of a trajectory compares the framings of its two ends by transport.  The signs of operators
over the cylinder of an orbifold multiply if the cylinder is cut.  So the sign of the trajectory is
the product of the signs of the two framings and of the linearised equation, which the velocity
orients.

## Main result

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isTrajectorySign_iff`: **the sign of a
  trajectory**.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple OrientsMoving complexSigns diagonal
  diagonal_apply tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)
open OrbifoldSpace (Cover)

set_option maxSynthPendingDepth 3

section Terms

variable {Z : Type*}

/-- A path with limits is a continuous function of the times and of both infinite times. -/
private theorem exists_continuousMap [TopologicalSpace Z] {f : ℝ → Z} {x y : Z}
    (hf : Continuous f) (hx : Tendsto f atBot (𝓝 x)) (hy : Tendsto f atTop (𝓝 y)) :
    ∃ g : C(EReal, Z), (∀ t : ℝ, g t = f t) ∧ g ⊥ = x ∧ g ⊤ = y := by
  refine ⟨⟨EReal.rec (motive := fun _ => Z) x f y, continuous_iff_continuousAt.2 fun t => ?_⟩,
    fun _ => rfl, rfl, rfl⟩
  induction t with
  | bot =>
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [EReal.nhdsWithin_bot]
    exact tendsto_map'_iff.2 hx
  | coe t => exact EReal.isOpenEmbedding_coe.continuousAt_iff.1 hf.continuousAt
  | top =>
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [EReal.nhdsWithin_top]
    exact tendsto_map'_iff.2 hy

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The terms `c` of a path from `c₀` to `c₁` are switched to the terms `P (c t)` at another
time. -/
private structure IsSwitched (P : Z → Z) (c : ℝ →ᵇ Z) (c₀ c₁ : Z) (K : C(EReal × EReal, Z)) :
    Prop where
  diagonal_coe (p q t : ℝ) : diagonal K p q t =
    (1 - Real.smoothTransition (-(t + p))) • c (t + q) +
      Real.smoothTransition (-(t + p)) • P (c (t + q))
  diagonal_top (t : ℝ) : diagonal K ⊤ 0 t = c t
  diagonal_bot (t : ℝ) : diagonal K ⊥ 0 t = P (c t)
  zero_bot (t : ℝ) : diagonal K 0 ⊥ t = (1 - Real.smoothTransition (-t)) • c₀ +
    Real.smoothTransition (-t) • P c₀
  zero_top (t : ℝ) : diagonal K 0 ⊤ t = (1 - Real.smoothTransition (-t)) • c₁ +
    Real.smoothTransition (-t) • P c₁
  top_bot : K (⊤, ⊥) = c₀
  bot_bot : K (⊥, ⊥) = P c₀
  top_top : K (⊤, ⊤) = c₁
  bot_top : K (⊥, ⊤) = P c₁

/-- Terms are switched. -/
private theorem exists_isSwitched {P : Z → Z} (hP : Continuous P) {c : ℝ →ᵇ Z} {c₀ c₁ : Z}
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) :
    ∃ K, IsSwitched P c c₀ c₁ K ∧
      ((∀ t t', c t = c t') → ∀ p q q', K (p, q) = K (p, q')) := by
  obtain ⟨g, hg, hg₀, hg₁⟩ := exists_continuousMap c.continuous h₀ h₁
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := exists_continuousMap (x := 1) (y := 0)
    (Real.smoothTransition.continuous.comp continuous_neg)
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht =>
      (Real.smoothTransition.one_of_one_le (by linarith)).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (Real.smoothTransition.zero_of_nonpos (by linarith)).symm))
  refine ⟨⟨fun z => (1 - θ z.1) • g z.2 + θ z.1 • P (g z.2), by fun_prop⟩,
    ⟨fun p q t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_, ?_⟩,
    fun hc => ?_⟩
  on_goal 10 =>
    have h1 (q : EReal) : g q = c 0 := by
      induction q with
      | bot => exact hg₀.trans (tendsto_nhds_unique h₀ (tendsto_const_nhds.congr fun t => hc 0 t))
      | coe t => exact (hg t).trans (hc t 0)
      | top => exact hg₁.trans (tendsto_nhds_unique h₁ (tendsto_const_nhds.congr fun t => hc 0 t))
    intro p q q'
    simp [h1]
  all_goals simp [diagonal_apply, ← EReal.coe_add, hθ, hθ₀, hθ₁, hg, hg₀, hg₁]

private theorem one_sub_one_smul_add (x y : Z) : (1 - 1 : ℝ) • x + (1 : ℝ) • y = y := by simp

private theorem continuous_smul_sub (p q : Z →L[ℝ] Z) :
    Continuous fun b : Z →L[ℝ] Z => (1 / 2 : ℝ) • (b - p ∘L b ∘L p - q) := by fun_prop

end Terms

namespace SliceDatum.UnitForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} (v : N.UnitForm)

private theorem continuous_complexPart : Continuous v.complexPart :=
  continuous_smul_sub v.product (v.product ∘L v.commutator)

end SliceDatum.UnitForm

namespace WeightedSpaces

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} {α β : Form}
  {A : ℝ → Form} {X Y : {B // N.term.IsCritical B}} {K : C(EReal × EReal, N.ZeroTerm)} {ε₀ : ℝ}
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

private theorem endTerm_inl {k : N.ZeroTerm} (h : k = N.term.limitTerm X.2.1) (ε : ℝ) :
    SliceDatum.endTerm v ε (.inl X) = k - ε • .id ℝ _ := by
  subst h
  rfl

private theorem endTerm_inr {k : N.ZeroTerm} (h : k = v.complexPart (N.term.limitTerm X.2.1))
    (ε : ℝ) : SliceDatum.endTerm v ε (.inr X) = k - ε • .id ℝ _ := by
  subst h
  rfl

private theorem areSmallSigns (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) (hε₀ : 0 < ε₀) :
    N.AreSmallSigns (v.complexPart (N.term.limitTerm X.2.1))
      (v.complexPart (N.term.limitTerm Y.2.1)) fun ε => ς ε (.inr Y) (.inr X) := by
  refine ⟨?_, ε₀, hε₀, hς.orientsMoving (.inr Y) (.inr X)⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exact ⟨hς.isInvertible hε (.inr X), hς.isInvertible hε (.inr Y)⟩

variable (𝒮 v R A₀ r f w A X Y K) in
/-- The terms `K` are those of the operators along a path `A` of connections from `X` to `Y` which
are switched to complex linear operators at another time. -/
private structure AreTerms : Prop where
  isLine (p q : ℝ) : 𝒮.IsLine (transitionOperator V G f w (fun t => A (t + q))
    fun t => Real.smoothTransition (-(t + p))) (diagonal K p q)
  isLine_one : 𝒮.IsLine (transitionOperator V G f w A fun _ => 1) (diagonal K ⊥ 0)
  eq_limitTerm (t : ℝ) (ht : N.bundle.IsConnection (toForm V R r N.bundle (A t - A₀))) :
    diagonal K ⊤ 0 t = N.term.limitTerm ht
  eq_complexPart (t : ℝ) : diagonal K ⊥ 0 t = v.complexPart (diagonal K ⊤ 0 t)
  zero_bot : diagonal K 0 ⊥ = v.switch (N.term.limitTerm X.2.1)
  zero_top : diagonal K 0 ⊤ = v.switch (N.term.limitTerm Y.2.1)
  top_bot : K (⊤, ⊥) = N.term.limitTerm X.2.1
  bot_bot : K (⊥, ⊥) = v.complexPart (N.term.limitTerm X.2.1)
  top_top : K (⊤, ⊤) = N.term.limitTerm Y.2.1
  bot_top : K (⊥, ⊤) = v.complexPart (N.term.limitTerm Y.2.1)

namespace AreTerms

variable (hK : AreTerms R A₀ r f w v 𝒮 A X Y K)

include hK

private theorem line_comp_jetStructure :
    N.line (diagonal K ⊥ 0) ∘L v.jetStructure = v.lpStructure ∘L N.line (diagonal K ⊥ 0) :=
  v.line_comp_jetStructure hK.eq_complexPart

private theorem tendsto :
    Tendsto (diagonal K ⊥ 0) atBot (𝓝 (v.complexPart (N.term.limitTerm X.2.1))) ∧
      Tendsto (diagonal K ⊥ 0) atTop (𝓝 (v.complexPart (N.term.limitTerm Y.2.1))) := by
  have h1 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  exact ⟨hK.bot_bot ▸ tendsto_diagonal h1 (tendsto_coe_add_atBot EReal.zero_ne_top),
    hK.bot_top ▸ tendsto_diagonal h1 (tendsto_coe_add_atTop EReal.zero_ne_bot)⟩

variable (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)

include hς

/-- The signs of complex linear operators. -/
private theorem isMultiple {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    IsMultiple 1 {N.line (diagonal K ⊥ 0 - .const ℝ (ε • .id ℝ _))} (ς ε (.inr Y) (.inr X))
      (complexSigns v.jetStructure v.lpStructure) := by
  have h1 : N.line (diagonal K ⊥ 0 - .const ℝ (ε • .id ℝ _)) ∈
      SliceDatum.endLines v ε (.inr Y) (.inr X) := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
    · exact (hK.tendsto.2.comp tendsto_neg_atBot_atTop).sub_const _
    · exact (hK.tendsto.1.comp tendsto_neg_atTop_atBot).sub_const _
  exact fun p q S hS => (hς.isNormalLine hε).eq_given (mem_range_self Y) (mem_range_self X) S
    ((mem_singleton_iff.1 hS).symm ▸ h1)

/-- **The transported sign** of four framings. -/
private theorem isTransportSign_iff (hε₀ : 0 < ε₀) {b b' c c' : Border PairPath PairPath}
    {s s' t t' τ : ℤ} (hb : (cylinderData V G).IsTestBorder b)
    (hb' : (cylinderData V G).IsTestBorder b') (hc : (cylinderData V G).IsTestBorder c)
    (hc' : (cylinderData V G).IsTestBorder c')
    (hs : 𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b s)
    (hs' : 𝒮.HasSign (v.switch (N.term.limitTerm Y.2.1)) (fun ε => ς ε (.inl Y) (.inr Y)) b' s')
    (ht : 𝒮.HasSign (diagonal K ⊤ 0) (fun ε => ς ε (.inl Y) (.inl X)) c t)
    (ht' : 𝒮.HasSign (diagonal K ⊥ 0) (fun ε => ς ε (.inr Y) (.inr X)) c' t') (hcm : c.m = 0)
    (hcm' : Even c'.m ∧ Even c'.n) : (cylinderData V G).IsTransportSign
      (fun T r => transitionOperator V G f w (fun t => A (t - T + 2 * r * T))
        fun t => Real.smoothTransition (-(t + T - 2 * r * T)))
      (fun T => (c.transport (shift T) (shift (-T))).append (b.transport (shift (-T)) (shift T)))
      (fun T => (c'.transport (shift (-T)) (shift T)).append (b'.transport (shift T) (shift (-T))))
      τ ↔ τ = s * s' * (t * t') := by
  have e (T r : ℝ) : transitionOperator V G f w (fun t => A (t - T + 2 * r * T))
      (fun t => Real.smoothTransition (-(t + T - 2 * r * T))) =
        transitionOperator V G f w (fun t => A (t + T * (2 * r - 1)))
          fun t => Real.smoothTransition (-(t + T * (1 - 2 * r))) :=
    congrArg₂ (transitionOperator V G f w) (funext fun t => congrArg A (by ring))
      (funext fun t => congrArg Real.smoothTransition (by ring))
  simp only [e]
  rw [← hK.zero_bot] at hs
  rw [← hK.zero_top] at hs'
  have h1 := 𝒮.isTransportSign_iff (s := τ) hε₀ hς hK.isLine (endTerm_inl hK.top_bot)
    (endTerm_inr hK.bot_bot) (endTerm_inl hK.top_top) (endTerm_inr hK.bot_top) hc hc' hb hb' ht ht'
    hs hs' hcm hcm'.1 hcm'.2
  exact h1.trans (Eq.congr_right (by ring))

end AreTerms

namespace IsReadBy

variable [CompactSpace (Cover (𝓡 3) N.Slice)] (h𝒮 : 𝒮.IsReadBy R r)
  (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term) (hN : N.term.IsRegular)
  (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)

include h𝒮 h hf hw hv

/-- The terms of the operators along a path of connections. -/
private theorem areTerms (hA : ∀ t, A t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (A t - A₀)) {a : ℝ →ᵇ N.ZeroTerm}
    (ha : ∀ t, a t = N.term.limitTerm (hc.isConnection t))
    (hK : IsSwitched v.complexPart a (N.term.limitTerm X.2.1) (N.term.limitTerm Y.2.1) K) :
    AreTerms R A₀ r f w v 𝒮 A X Y K where
  isLine p q := h𝒮.isLine_transitionOperator h hf hw hv (fun t => hA (t + q)) (hc.comp_add q)
    (by fun_prop) fun t => (hK.diagonal_coe p q t).trans (congrArg (fun x =>
      (1 - Real.smoothTransition (-(t + p))) • x +
        Real.smoothTransition (-(t + p)) • v.complexPart x) (ha (t + q)))
  isLine_one := h𝒮.isLine_transitionOperator h hf hw hv hA hc continuous_const fun t =>
    (hK.diagonal_bot t).trans
      ((congrArg v.complexPart (ha t)).trans (one_sub_one_smul_add _ _).symm)
  eq_limitTerm t _ := (hK.diagonal_top t).trans (ha t)
  eq_complexPart t := (hK.diagonal_bot t).trans (congrArg v.complexPart (hK.diagonal_top t).symm)
  zero_bot := BoundedContinuousFunction.ext hK.zero_bot
  zero_top := BoundedContinuousFunction.ext hK.zero_top
  top_bot := hK.top_bot
  bot_bot := hK.bot_bot
  top_top := hK.top_top
  bot_top := hK.bot_top

/-- The terms of the operators along a path that does not depend on the time. -/
private theorem exists_areTerms_const (hα : α ∈ configurationSpace V G A₀)
    (hX : X.1 = toForm V R r N.bundle (α - A₀)) :
    ∃ K, AreTerms R A₀ r f w v 𝒮 (fun _ => α) X X K ∧ ∀ p q q', K (p, q) = K (p, q') := by
  obtain ⟨X, hX'⟩ := X
  obtain rfl : X = _ := hX
  obtain ⟨K, hK, hK'⟩ := exists_isSwitched v.continuous_complexPart
    (c := .const ℝ (N.term.limitTerm hX'.1)) tendsto_const_nhds tendsto_const_nhds
  exact ⟨K, h𝒮.areTerms h hf hw hv (fun _ => hα) hX'.1.path (fun _ => rfl) hK,
    hK' fun _ _ => rfl⟩

/-- **The sign of a path that does not depend on the time** is the product of the signs of the
framings of its two ends. -/
theorem isTransportSign_const_iff (hα : α ∈ configurationSpace V G A₀)
    (hX : X.1 = toForm V R r N.bundle (α - A₀)) (hε₀ : 0 < ε₀)
    (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {b b' c : Border PairPath PairPath} {s s' τ : ℤ}
    (hb : (cylinderData V G).IsTestBorder b) (hb' : (cylinderData V G).IsTestBorder b')
    (hs : 𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b s)
    (hs' : 𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b' s')
    (hc : (cylinderData V G).IsComplexFraming (transitionOperator V G f w (fun _ => α) fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c) :
    (cylinderData V G).IsTransportSign (fun T r => transitionOperator V G f w (fun _ => α)
        fun t => Real.smoothTransition (-(t + T - 2 * r * T)))
      (fun T => b.transport (shift (-T)) (shift T))
      (fun T => c.append (b'.transport (shift T) (shift (-T)))) τ ↔ τ = s * s' := by
  obtain ⟨K, hK, hK'⟩ := h𝒮.exists_areTerms_const h hf hw hv hα hX
  have e (T r : ℝ) : transitionOperator V G f w (fun _ => α)
      (fun t => Real.smoothTransition (-(t + T - 2 * r * T))) =
        transitionOperator V G f w (fun _ => α)
          fun t => Real.smoothTransition (-(t + T * (1 - 2 * r))) :=
    congrArg (transitionOperator V G f w _)
      (funext fun t => congrArg Real.smoothTransition (by ring))
  have hc' := hK.isLine_one.hasSign_of_isComplexFraming h𝒮 h hv hK.line_comp_jetStructure
    (areSmallSigns (X := X) (Y := X) hς hε₀) hK.tendsto.1 hK.tendsto.2
    (mem_of_superset (Ioc_mem_nhdsGT hε₀) fun ε => hK.isMultiple hς) hc
  have e' : diagonal K 0 0 = v.switch (N.term.limitTerm X.2.1) :=
    hK.zero_top ▸ BoundedContinuousFunction.ext fun t => hK' _ _ _
  rw [← e'] at hs hs'
  simp only [e]
  have h1 := 𝒮.isTransportSign_iff_of_constant (s := τ) hε₀ hς hK.isLine hK'
    (endTerm_inl hK.top_top) (endTerm_inr hK.bot_bot) hc.1 hb hb' hc' hs hs' hc.even.1 hc.even.2
  rwa [one_mul] at h1

variable (hα : α ∈ criticalSet V G A₀ f) (hβ : β ∈ criticalSet V G A₀ f)
  (hA : IsFlowLine V G A₀ f α β A) (hX : X.1 = toForm V R r N.bundle (α - A₀))
  (hY : Y.1 = toForm V R r N.bundle (β - A₀))

include hα hβ hA hX hY

private theorem exists_areTerms : ∃ K, AreTerms R A₀ r f w v 𝒮 A X Y K := by
  have hc := (h.isTrajectory_toForm hf hα.1 hβ.1 hA).isFlowLine.isConnectionPath
  have h1 : ∃ a : ℝ →ᵇ N.ZeroTerm, (∀ t, a t = N.term.limitTerm (hc.isConnection t)) ∧
      Tendsto a atBot (𝓝 (N.term.limitTerm X.2.1)) ∧
        Tendsto a atTop (𝓝 (N.term.limitTerm Y.2.1)) := by
    obtain ⟨X, hX'⟩ := X
    obtain ⟨Y, hY'⟩ := Y
    obtain rfl : X = _ := hX
    obtain rfl : Y = _ := hY
    exact h.exists_limitTerm_path hf hα.1 hβ.1 hA hc hX'.1 hY'.1
  obtain ⟨a, ha, h₀, h₁⟩ := h1
  obtain ⟨K, hK, -⟩ := exists_isSwitched v.continuous_complexPart h₀ h₁
  exact ⟨K, h𝒮.areTerms h hf hw hv hA.2.2.1 hc ha hK⟩

variable [ConnectedSpace N.Slice] {j : N.bundle.cylinder.imaginaryForms.jets}
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
  (hS : N.IsVelocityOperator (fun t => toForm V R r N.bundle (A t - A₀)) j S)

include hN hS

/-- **The sign of a trajectory** is the product of the signs of the framings of its ends and the
sign of the linearised equation, which the velocity orients. -/
theorem isTrajectorySign_iff (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
    (hς' : ∃ D, OrientsMoving D (fun ε : Icc 0 ε₀ => SliceDatum.endLines v ε (.inl Y) (.inl X))
      fun ε => ς ε (.inl Y) (.inl X)) {b b' : Border PairPath PairPath} {s s' τ : ℤ}
    (hb : (cylinderData V G).IsFraming (endOperator V G f w α) b)
    (hb' : (cylinderData V G).IsFraming (endOperator V G f w β) b')
    (hs : 𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b s)
    (hs' : 𝒮.HasSign (v.switch (N.term.limitTerm Y.2.1)) (fun ε => ς ε (.inl Y) (.inr Y)) b' s') :
    IsTrajectorySign V G f w b b' A τ ↔ τ = s * s' * ς 0 (.inl Y) (.inl X) S := by
  have h0 := h𝒮.exists_areTerms h hf hw hv hα hβ hA hX hY
  obtain ⟨K, hK⟩ := h0
  have h0 := h𝒮.hasSign_velocity h hf hN hw hv hα hβ hA hX hY hS hε₀
    (σ := fun ε => ς ε (.inl Y) (.inl X)) hς'
  obtain ⟨hA₁, hA₂⟩ := h0
  have hσ := areSmallSigns (X := X) (Y := Y) hς hε₀
  have key {c c' : Border PairPath PairPath} (h1 : c.m = 0) (h2 : c.n = 1)
      (h3 : (cylinderData V G).IsFraming (linearizedOperator V G f A) c)
      (h4 : ∀ i, 0 < c.Q (fun t => (0, fun a x => deriv (fun s => A s a x) t)) i)
      (h5 : (cylinderData V G).IsComplexFraming (transitionOperator V G f w A fun _ => 1)
        (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c') :=
    hK.isTransportSign_iff hς hε₀ (τ := τ) hb.1 hb'.1 h3.1 h5.1 hs hs'
      (hA₂ c h1 h2 h3 h4 _ hK.eq_limitTerm)
      (hK.isLine_one.hasSign_of_isComplexFraming h𝒮 h hv hK.line_comp_jetStructure hσ hK.tendsto.1
        hK.tendsto.2 (mem_of_superset (Ioc_mem_nhdsGT hε₀) fun ε => hK.isMultiple hς) h5)
      h1 h5.even
  simp only [mul_one] at key
  constructor
  · rintro ⟨c, c', h1, h2, h3, h4, h5, h6⟩
    exact (key h1 h2 h3 h4 h5).1 h6
  · intro h6
    obtain ⟨c, h1, h2, h3, h4⟩ := hA₁
    have h0 := hK.isLine_one.exists_isComplexFraming h𝒮 h hw hv hK.line_comp_jetStructure hσ
      hK.tendsto.1 hK.tendsto.2
    obtain ⟨c', h5⟩ := h0
    exact ⟨c, c', h1, h2, h3, h4, h5, (key h1 h2 h3 h4 h5).2 h6⟩

end IsReadBy

end WeightedSpaces

end FurtherProofs.Orbifold
