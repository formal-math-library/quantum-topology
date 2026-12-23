/-
Transported signs over a bordism, for borders whose functions are not bounded.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Deformation
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadDeformation

/-!
# Transported signs over a bordism

Over a four-orbifold with one incoming and one outgoing end the linearised operator changes to a
complex linear operator from the incoming to the outgoing end.  At both ends of this path the
operator is glued from one over the orbifold and one over the cylinder over an end.  So transport
along the path compares a border of the incoming limit with one of the outgoing limit.  The
functions of the borders may be evaluations at points.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsDeformation`: operators between spaces of
  sections which change from one operator to another.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsDeformation.transportSign_iff`: **the
  transported sign** for one weight.
-/

open scoped BoundedContinuousFunction Manifold Topology
open Set Filter Manifold MeasureTheory SingularInstanton
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open InstantonKnot (BorderFunction ImaginaryForm IsOperatorClass complexSigns)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The operators `A a` between spaces of sections over a bordism **change from** `L` **to** `C` at
the time `-a`, with the weight `exp (ε t)`; `A₀` and `A₁` are the operators `L` and `C` with this
weight.  The operators gain a derivative.  The functions in `Q` separate the sections and are nearly
bounded far from each end. -/
structure IsDeformation {N : Fin 1 ⊕ Fin 1 → SliceDatum (𝓡 3)}
    {W : F.Ends N (Sum.elim (fun _ => -1) fun _ => 1)} {τ : M → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : W.IsClock τ c) (L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)
    (ε : ℝ) {U Y : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]
    {U0 : Submodule ℝ U} {Y0 : Submodule ℝ Y} {Q0 : Set (U → ℝ)}
    (R : Realisation U0 Y0 Q0 F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume))
    (ν : Seminorm ℝ U0) (μ : Seminorm ℝ Y0) (A : ℝ → U → Y) (A₀ A₁ : U → Y) (Q : Set (U → ℝ)) :
    Prop where
  realises (a : ℝ) : R.Realises (A a) (F.withWeight (hτ.isExponent.const_mul ε)
    (F.switch (hτ.isBoundedCutoff a) L C))
  realises_left : R.Realises A₀ (F.withWeight (hτ.isExponent.const_mul ε) L)
  realises_right : R.Realises A₁ (F.withWeight (hτ.isExponent.const_mul ε) C)
  exists_le : ∃ C, ∀ a (u : U0) (v : Y0), A a u = v → ν u ≤ C * (‖R.emb u‖ + μ v)
  isLinearMap {q} : q ∈ Q → IsLinearMap ℝ fun u : U0 => q u
  exists_abs_le {q} : q ∈ Q → ∀ e, ∀ d > 0, ∃ C, ∀ᶠ r in atTop, ∀ u : U0,
    |q u| ≤ d * ν u + C * ‖((W.pieces e r).cut (R.emb u)).1‖
  eq_zero (u : U0) : (∀ q ∈ Q, q u = 0) → u = 0

/-- The functions of two borders side by side. -/
private theorem append_mem {U Y : Type*} {b b' : Border U Y} {Q : Set (U → ℝ)}
    (h : ∀ i, (b.Q · i) ∈ Q) (h' : ∀ i, (b'.Q · i) ∈ Q) : ∀ i, ((b.append b').Q · i) ∈ Q := by
  obtain ⟨m, n, ψ, q, M⟩ := b
  obtain ⟨m', n', ψ', q', M'⟩ := b'
  refine fun i => i.addCases (fun i => ?_) fun i => ?_
  · exact (congrArg (· ∈ Q) (funext fun u => Fin.append_left (q u) (q' u) i)).mpr (h i)
  · exact (congrArg (· ∈ Q) (funext fun u => Fin.append_right (q u) (q' u) i)).mpr (h' i)

variable {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {τ : M → ℝ} {c : Fin 1 ⊕ Fin 1 → ℝ} {hτ : Ends.IsClock W τ c}
  {L C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {ε : ℝ} {U Y : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y] {U0 : Submodule ℝ U}
  {Y0 : Submodule ℝ Y} {Q0 Q : Set (U → ℝ)}
  {R : Realisation U0 Y0 Q0 F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {ν : Seminorm ℝ U0} {μ : Seminorm ℝ Y0} {A : ℝ → U → Y} {A₀ A₁ : U → Y}

/-- **The transported sign over a bordism** for one weight `exp (ε t)` is the product of the signs
of the borders of the linearised operator and of its limits, up to their order. -/
theorem IsDeformation.transportSign_iff (hA : Ends.IsDeformation (W := W) hτ L C ε R ν μ A A₀ A₁ Q)
    {β₁ γ₁ : N₁.ZeroTerm} {β₀ γ₀ : N₀.ZeroTerm} (hL : L ∈ Cobordism.operators W β₁ β₀)
    (hC : C ∈ Cobordism.operators W γ₁ γ₀) {w : F.TwoForm} {σ₁ σ₀ δ}
    (hδ : Cobordism.AreRelativeSigns W w (β₁ - ε • .id ℝ _) (γ₁ - ε • .id ℝ _)
      (β₀ - ε • .id ℝ _) (γ₀ - ε • .id ℝ _) σ₁ σ₀ δ)
    {b₁ : ℝ →ᵇ N₁.ZeroTerm} (hb₁ : ∀ t, b₁ t = (1 - endTransition t) • β₁ + endTransition t • γ₁)
    {b₀ : ℝ →ᵇ N₀.ZeroTerm} (hb₀ : ∀ t, b₀ t = (1 - endTransition t) • β₀ + endTransition t • γ₀)
    {g : Border U Y} {s : ℤ} (hg : R.HasReadSign (F.withWeight (hτ.isExponent.const_mul ε) L) δ g s)
    (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q) {f : Border U Y}
    (hf : R.HasReadSign (F.withWeight (hτ.isExponent.const_mul ε) C)
      (complexSigns w.jetStructure w.lpStructure) f 1) (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q)
    (hfm : Even f.m) {m₁ n₁ m₀ n₀ : ℕ} {ψ₁ : ℝ → Fin m₁ → Y} {q₁ : ℝ → U → Fin n₁ → ℝ}
    {M₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {ψ₀ : ℝ → Fin m₀ → Y} {q₀ : ℝ → U → Fin n₀ → ℝ}
    {M₀ : Matrix (Fin n₀) (Fin m₀) ℝ} {s₁ s₀ : ℤ} (hq₁ : ∀ t i, (fun u => q₁ t u i) ∈ Q)
    (hq₀ : ∀ t i, (fun u => q₀ t u i) ∈ Q)
    (h₁ : R.HasPlacedSign ν μ atTop (fun r => (W.pieces (.inl 0) r).swap)
      (N₁.line (b₁ - .const ℝ (ε • .id ℝ _))) σ₁ (fun r => ψ₁ (2 * r + (3 - c (.inl 0))))
      (fun r => q₁ (2 * r + (3 - c (.inl 0)))) M₁ s₁)
    (h₀ : R.HasPlacedSign ν μ atTop (fun r => (W.pieces (.inr 0) r).swap)
      (N₀.line (b₀ - .const ℝ (ε • .id ℝ _))) σ₀ (fun r => ψ₀ (2 * r + (3 + c (.inr 0))))
      (fun r => q₀ (2 * r + (3 + c (.inr 0)))) M₀ s₀) (t : ℤ) :
    (∀ᶠ a in atTop, TransportSign (fun r => A (a * (1 - 2 * r))) U0 Y0 Q
      (g.append ⟨m₁, n₁, ψ₁ a, q₁ a, M₁⟩) (f.append ⟨m₀, n₀, ψ₀ a, q₀ a, M₀⟩) t) ↔
        t = (-1) ^ (g.m * (m₁ + n₁)) * (s * (s₁ * s₀)) := by
  obtain ⟨γ, hγ, hm₁, hm₀⟩ := hδ.exists_multiplies
  have hP (e : Fin 1 ⊕ Fin 1) : InstantonKnot.IsExhausting atTop (W.pieces e) :=
    W.isEndSystem.isExhausting_pieces e (ImaginaryForm 4) _ _
  have hQ {q : U → ℝ} (hq : q ∈ Q) (e : Fin 1 ⊕ Fin 1) := And.intro (hA.isLinearMap hq)
    (hA.exists_abs_le hq e)
  let K (a : ℝ) := F.withWeight (hτ.isExponent.const_mul ε) (F.switch (hτ.isBoundedCutoff a) L C)
  have hK (a : ℝ) := Cobordism.withWeight_mem hτ (Cobordism.switch_mem hτ hL hC a) ε
  have hK' : Continuous K :=
    (continuous_switch hτ.isBoundedCutoff L C).sub continuous_const
  have k₁ : ∀ᶠ a in atTop, R.HasReadSign (K a) γ (g.append ⟨m₁, n₁, ψ₁ a, q₁ a, M₁⟩)
      ((-1) ^ (g.m * (m₁ + n₁)) * (s * s₁)) := by
    refine hg.eventually_append hA.realises_left (hP (.inl 0)) (W.isEndSystem.tendsto_glueF _ _ _ _)
      (W.isEndSystem.tendsto_glue _ _ _ _) (fun i => hQ (hgQ i) (.inl 0)) hA.realises hA.exists_le
      hγ hm₁ hK (Cobordism.withWeight_mem hτ hL ε) (SliceDatum.line_transition_mem hb₁ ε).1 ?_ h₁
    have h2 := Ends.isSplitting_withWeight (W := W) (hτ.isExponent.const_mul ε) (k := .inl 0)
      (a := ε) (c := ε * c (.inl 0)) (R := 0)
      (fun p hp => by rw [hτ.apply_map _ p hp, mul_add])
      (Cobordism.isSplitting_switch_left hτ hL hC hb₁)
    simp only [add_sub_assoc] at h2
    exact h2
  have k₀ : ∀ᶠ a in atTop, R.HasReadSign (K (-a)) γ (f.append ⟨m₀, n₀, ψ₀ a, q₀ a, M₀⟩)
      ((-1) ^ (f.m * (m₀ + n₀)) * (1 * s₀)) := by
    refine hf.eventually_append (A := fun a => K (-a)) hA.realises_right (hP (.inr 0))
      (W.isEndSystem.tendsto_glueF _ _ _ _) (W.isEndSystem.tendsto_glue _ _ _ _)
      (fun i => hQ (hfQ i) (.inr 0)) (fun a => hA.realises (-a))
      (hA.exists_le.imp fun C hC a => hC (-a)) hγ hm₀ (fun a => hK (-a))
      (Cobordism.withWeight_mem hτ hC ε) (SliceDatum.line_transition_mem hb₀ ε).2 ?_ h₀
    have h2 := Ends.isSplitting_withWeight (W := W) (hτ.isExponent.const_mul ε) (k := .inr 0)
      (a := ε) (c := ε * c (.inr 0)) (R := 0)
      (fun p hp => by rw [hτ.apply_map _ p hp, mul_add])
      (Cobordism.isSplitting_switch_right hτ hL hC hb₀)
    simp only [add_assoc] at h2
    exact h2
  rw [(hfm.mul_right _).neg_one_pow, one_mul, one_mul] at k₀
  rw [← mul_assoc s, ← mul_assoc]
  exact Realisation.eventually_transportSign_iff (hP (.inr 0)) (fun q hq => hQ hq (.inr 0))
    hA.eq_zero hA.realises hK' hA.exists_le (InstantonKnot.sub_mem_of_mem_endClass hP) hγ hK k₁ k₀
    (fun a => append_mem hgQ (hq₁ a)) (fun a => append_mem hfQ (hq₀ a)) t

end FurtherProofs.Orbifold.QuaternionBundle.Ends
