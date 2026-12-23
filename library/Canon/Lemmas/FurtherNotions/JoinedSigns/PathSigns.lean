/-
The signs of the orientations of paths of singular connections.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitTransport
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathTerms
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.TrajectorySigns
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines

/-!
# Signs of paths of connections

An orientation of a path of singular connections and orientations of its two ends are compared by
transport to the complex linear parts of the operators.  The signs of operators over the cylinder of
an orbifold multiply if the cylinder is cut.  So the transported sign is the product of the signs of
three framings.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isTransportSign_switched_iff`: operators which
  are switched to their complex linear parts.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isTransportSign_path_iff`: **paths.**
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple complexSigns diagonal diagonal_apply
  tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)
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
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) : ∃ K, IsSwitched P c c₀ c₁ K := by
  obtain ⟨g, hg, hg₀, hg₁⟩ := exists_continuousMap c.continuous h₀ h₁
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := exists_continuousMap (x := 1) (y := 0)
    (Real.smoothTransition.continuous.comp continuous_neg)
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht =>
      (Real.smoothTransition.one_of_one_le (by linarith)).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (Real.smoothTransition.zero_of_nonpos (by linarith)).symm))
  refine ⟨⟨fun z => (1 - θ z.1) • g z.2 + θ z.1 • P (g z.2), by fun_prop⟩,
    ⟨fun p q t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [diagonal_apply, ← EReal.coe_add, hθ, hθ₀, hθ₁, hg, hg₀, hg₁]

private theorem one_sub_one_smul_add (x y : Z) : (1 - 1 : ℝ) • x + (1 : ℝ) • y = y := by simp

private theorem continuous_smul_sub (p q : Z →L[ℝ] Z) :
    Continuous fun b : Z →L[ℝ] Z => (1 / 2 : ℝ) • (b - p ∘L b ∘L p - q) := by fun_prop

end Terms

namespace SliceDatum

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {ι : Type*} {x : ι → N.ZeroTerm} {ε₀ : ℝ}
  {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns}

private theorem UnitForm.continuous_complexPart (v : N.UnitForm) : Continuous v.complexPart :=
  continuous_smul_sub v.product (v.product ∘L v.commutator)

/-- The signs for one pair of limits. -/
theorem AreLimitSigns.areSmallSigns (h : AreLimitSigns v x ε₀ ς) (s t : ι ⊕ ι) :
    N.AreSmallSigns (s.elim x fun i => v.complexPart (x i)) (t.elim x fun i => v.complexPart (x i))
      (ς t s) := by
  refine ⟨?_, ε₀, h.pos, h.orientsMoving t s⟩
  filter_upwards [Ioc_mem_nhdsGT h.pos] with ε hε
  exact ⟨h.isInvertible hε s, h.isInvertible hε t⟩

end SliceDatum

namespace WeightedSpaces

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G} {θ β : Form}
  {A : ℝ → Form} {D : ℝ → ℝ → PairPath → PairPath} {D₁ : PairPath → PairPath} {ι : Type*}
  {x : ι → N.ZeroTerm} {ε₀ : ℝ} {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i j : ι}

namespace IsReadBy

/-- Complex framings of complex linear operators have the sign one. -/
theorem hasSign_of_isComplexFraming (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    {a c : ℝ →ᵇ N.ZeroTerm} (hD : 𝒮.IsLine D₁ c) (hc : ∀ t, c t = v.complexPart (a t))
    (h₀ : Tendsto c atBot (𝓝 (v.complexPart (x i))))
    (h₁ : Tendsto c atTop (𝓝 (v.complexPart (x j)))) {b : Border PairPath PairPath}
    (hb : (cylinderData V G).IsComplexFraming D₁ (fun u t => complexStructure G w (u t))
      (fun u t => complexStructure G w (u t)) b) : 𝒮.HasSign c (ς (.inr j) (.inr i)) b 1 := by
  refine hD.hasSign_of_isComplexFraming h𝒮 h hv (v.line_comp_jetStructure hc)
    (hς.areSmallSigns (.inr i) (.inr j)) h₀ h₁ ?_ hb
  filter_upwards [Ioc_mem_nhdsGT hς.pos] with ε hε n m S hS
  refine hς.isMultiple hε j i S ⟨_, ?_, ?_, mem_singleton_iff.1 hS⟩ <;> simp only [neg_one_mul]
  · exact (h₁.comp tendsto_neg_atBot_atTop).sub_const _
  · exact (h₀.comp tendsto_neg_atTop_atBot).sub_const _

/-- **The transported sign** along operators which are switched at another time to their complex
linear parts is the product of the signs of framings of the operator and of its two limits. -/
theorem isTransportSign_switched_iff (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {a : ℝ →ᵇ N.ZeroTerm} {x₀ x₁ : N.ZeroTerm} (h₀ : Tendsto a atBot (𝓝 x₀))
    (h₁ : Tendsto a atTop (𝓝 x₁)) (hς : SliceDatum.AreLimitSigns v x ε₀ ς) {s t : ι ⊕ ι}
    (hs : x₀ = s.elim x fun k => v.complexPart (x k)) (hi : v.complexPart x₀ = v.complexPart (x i))
    (ht : x₁ = t.elim x fun k => v.complexPart (x k)) (hj : v.complexPart x₁ = v.complexPart (x j))
    (hD : ∀ p q (c : ℝ →ᵇ N.ZeroTerm), (∀ t, c t =
      (1 - Real.smoothTransition (-(t + p))) • a (t + q) +
        Real.smoothTransition (-(t + p)) • v.complexPart (a (t + q))) → 𝒮.IsLine (D p q) c)
    (hD₁ : ∀ c : ℝ →ᵇ N.ZeroTerm, (∀ t, c t = v.complexPart (a t)) → 𝒮.IsLine D₁ c) :
    (∃ c, (cylinderData V G).IsComplexFraming D₁
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c) ∧
    ∀ c, (cylinderData V G).IsComplexFraming D₁
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c →
    ∀ {k p q : Border PairPath PairPath} {sk sp sq τ : ℤ}, (cylinderData V G).IsTestBorder k →
      (cylinderData V G).IsTestBorder p → (cylinderData V G).IsTestBorder q →
      𝒮.HasSign a (ς t s) k sk → 𝒮.HasSign (v.switch x₀) (ς s (.inr i)) p sp →
      𝒮.HasSign (v.switch x₁) (ς t (.inr j)) q sq → ((cylinderData V G).IsTransportSign
        (fun T r => D (T * (1 - 2 * r)) (T * (2 * r - 1)))
        (fun T => (k.transport (shift T) (shift (-T))).append (p.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append (q.transport (shift T) (shift (-T))))
        τ ↔ τ = k.productSign p * (sk * sp * sq)) := by
  obtain ⟨K, hK⟩ := exists_isSwitched v.continuous_complexPart h₀ h₁
  have hD' (p q : ℝ) : 𝒮.IsLine (D p q) (diagonal K p q) := hD p q _ (hK.diagonal_coe p q)
  have hD₁' : 𝒮.IsLine D₁ (diagonal K ⊥ 0) := hD₁ _ hK.diagonal_bot
  have h2 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  have t₀ : Tendsto (diagonal K ⊥ 0) atBot (𝓝 (v.complexPart (x i))) :=
    hi ▸ hK.bot_bot ▸ tendsto_diagonal h2 (tendsto_coe_add_atBot EReal.zero_ne_top)
  have t₁ : Tendsto (diagonal K ⊥ 0) atTop (𝓝 (v.complexPart (x j))) :=
    hj ▸ hK.bot_top ▸ tendsto_diagonal h2 (tendsto_coe_add_atTop EReal.zero_ne_bot)
  refine ⟨hD₁'.exists_isComplexFraming h𝒮 h hw hv (v.line_comp_jetStructure hK.diagonal_bot)
    (hς.areSmallSigns (.inr i) (.inr j)) t₀ t₁, fun c hc {k p q sk sp sq τ} kt pt qt hk hp hq => ?_⟩
  have hc' := h𝒮.hasSign_of_isComplexFraming h hv hς hD₁' hK.diagonal_bot t₀ t₁ hc
  have ek : diagonal K ⊤ 0 = a := BoundedContinuousFunction.ext hK.diagonal_top
  have ep : diagonal K 0 ⊥ = v.switch x₀ := BoundedContinuousFunction.ext hK.zero_bot
  have eq : diagonal K 0 ⊤ = v.switch x₁ := BoundedContinuousFunction.ext hK.zero_top
  rw [← ek] at hk
  rw [← ep] at hp
  rw [← eq] at hq
  have h3 := isTransportSign_iff_of_areLimitSigns (s := τ) (i' := .inr i) (j' := .inr j) hς hD'
    (hK.top_bot.trans hs) (hK.bot_bot.trans hi) (hK.top_top.trans ht) (hK.bot_top.trans hj) kt hc.1
    pt qt hk hc' hp hq hc.even.1 hc.even.2
  rwa [one_mul] at h3

variable [CompactSpace (Cover (𝓡 3) N.Slice)] (h𝒮 : 𝒮.IsReadBy R r)
  (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
  (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
  (hA : ∀ t, A t ∈ configurationSpace V G A₀)
  (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (A t - A₀)) {a : ℝ →ᵇ N.ZeroTerm}
  (ha : ∀ t, a t = N.term.limitTerm (hc.isConnection t)) (h₀ : Tendsto a atBot (𝓝 (x i)))
  (h₁ : Tendsto a atTop (𝓝 (x j))) (hς : SliceDatum.AreLimitSigns v x ε₀ ς)

include h𝒮 h hf hw hv hA hc ha h₀ h₁ hς

/-- **The transported sign along a path of connections** is the product of the signs of a framing of
the path and of framings of its two ends. -/
theorem isTransportSign_path_iff :
    (∃ c, (cylinderData V G).IsComplexFraming (transitionOperator V G f w A fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c) ∧
    ∀ c, (cylinderData V G).IsComplexFraming (transitionOperator V G f w A fun _ => 1)
      (fun u t => complexStructure G w (u t)) (fun u t => complexStructure G w (u t)) c →
    ∀ {k p q : Border PairPath PairPath} {sk sp sq τ : ℤ}, (cylinderData V G).IsTestBorder k →
      (cylinderData V G).IsTestBorder p → (cylinderData V G).IsTestBorder q →
      𝒮.HasSign a (ς (.inl j) (.inl i)) k sk →
      𝒮.HasSign (v.switch (x i)) (ς (.inl i) (.inr i)) p sp →
      𝒮.HasSign (v.switch (x j)) (ς (.inl j) (.inr j)) q sq → ((cylinderData V G).IsTransportSign
        (fun T r => transitionOperator V G f w (fun t => A (t - T + 2 * r * T)) (gluingCutoff T r))
        (fun T => (k.transport (shift T) (shift (-T))).append (p.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append (q.transport (shift T) (shift (-T))))
        τ ↔ τ = k.productSign p * (sk * sp * sq)) := by
  have e (T r : ℝ) :
      transitionOperator V G f w (fun t => A (t - T + 2 * r * T)) (gluingCutoff T r) =
      transitionOperator V G f w (fun t => A (t + T * (2 * r - 1)))
        fun t => Real.smoothTransition (-(t + T * (1 - 2 * r))) :=
    congrArg₂ (transitionOperator V G f w) (funext fun t => congrArg A (by ring))
      (funext fun t => congrArg Real.smoothTransition (by ring))
  simp only [e]
  exact h𝒮.isTransportSign_switched_iff h hw hv h₀ h₁ hς (s := .inl i) (t := .inl j) rfl rfl rfl rfl
    (D := fun p q => transitionOperator V G f w (fun t => A (t + q))
      fun t => Real.smoothTransition (-(t + p)))
    (fun p q c hc' => h𝒮.isLine_transitionOperator h hf hw hv (fun t => hA (t + q)) (hc.comp_add q)
      (by fun_prop) fun t => (hc' t).trans (congrArg (fun x =>
        (1 - Real.smoothTransition (-(t + p))) • x +
          Real.smoothTransition (-(t + p)) • v.complexPart x) (ha (t + q))))
    fun c hc' => h𝒮.isLine_transitionOperator h hf hw hv hA hc continuous_const fun t =>
      (hc' t).trans ((congrArg v.complexPart (ha t)).trans (one_sub_one_smul_add _ _).symm)

end IsReadBy

end WeightedSpaces

end FurtherProofs.Orbifold
