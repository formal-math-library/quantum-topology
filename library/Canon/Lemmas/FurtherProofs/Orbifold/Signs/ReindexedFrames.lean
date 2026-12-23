/-
Signs over orbifolds in other frames for the ends in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ReindexedSystem
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems

/-!
# Signs in other frames and the order of the ends

The ends of a four-orbifold are listed in another way, and the signs of the equations are given in
the frames of another metric.  It does not matter what is done first.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.unique`: the ends in a given order.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.exists_isInFrames`: **the signs**.
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {W : F.Ends N ε} {V V₁ : F.Ends N' ε'} {e : κ' ≃ κ}

/-- The ends in a given order are unique. -/
theorem unique (h : V.IsReindexed W e) (h₁ : V₁.IsReindexed W e) : V = V₁ := by
  refine h.elim (motive := fun {N' ε'} V => ∀ V₁ : F.Ends N' ε', V₁.IsReindexed W e → V = V₁)
    (fun V₁ h₁ => ?_) V₁ h₁
  obtain ⟨-, -, h1, h2⟩ := h₁
  obtain ⟨w, _, t, _⟩ := V₁
  obtain rfl : w = fun k => W.endAt (e k) := funext fun k => eq_of_heq (h2 k)
  obtain rfl : t = W.time := h1
  rfl

variable [I.Boundaryless] {G : T.Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}

/-- The ends in other frames. -/
theorem inFrames (h : V.IsReindexed W e) (hG' : ∀ x, 0 < V.time x → G.toFun x = 1) :
    (V.inFrames hG').IsReindexed (W.inFrames hG) e :=
  h.elim (motive := fun V => ∀ hG' : ∀ x, 0 < V.time x → G.toFun x = 1,
    (V.inFrames hG').IsReindexed (W.inFrames hG) e)
      (fun _ => (W.inFrames hG).isReindexed_comp e) hG'

variable [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {Q : Perturbation F} {r : κ → ℕ} {r' : κ' → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {d' : ∀ k, (N' k).CriticalClass → ZMod 2}
  {o : ∀ k, (N k).Signs} {o' : ∀ k, (N' k).Signs}

/-- **Signs in other frames** for the ends in another order.  What holds for them holds for a system
of signs in the frames which belong to this order. -/
theorem exists_isInFrames (h : V.IsReindexed W e) (hG' : ∀ x, 0 < V.time x → G.toFun x = 1)
    (hr : ∀ k, r' k = r (e k)) (hd : ∀ k, HEq (d' k) (d (e k))) (ho : ∀ k, HEq (o' k) (o (e k)))
    {σ : W.SignSystem Q r d o} {τ : (W.inFrames hG).SignSystem (Q.inFrames W hG) r d o}
    (hτ : τ.IsInFrames hG σ) {motive : ∀ Q' : Perturbation (F.stretch G),
      (V.inFrames hG').SignSystem Q' r' d' o' → Prop}
    (H : motive _ ((h.inFrames hG').signSystem hr hd ho τ)) :
    ∃ τ' : (V.inFrames hG').SignSystem (Q.inFrames V hG') r' d' o',
      τ'.IsInFrames hG' (h.signSystem hr hd ho σ) ∧ motive _ τ' := by
  refine h.elim (motive := fun {N' ε'} V => ∀ (h : V.IsReindexed W e)
    (hG' : ∀ x, 0 < V.time x → G.toFun x = 1) (d' : ∀ k, (N' k).CriticalClass → ZMod 2)
    (o' : ∀ k, (N' k).Signs) (hd : ∀ k, HEq (d' k) (d (e k))) (ho : ∀ k, HEq (o' k) (o (e k)))
    (motive : ∀ Q' : Perturbation (F.stretch G), (V.inFrames hG').SignSystem Q' r' d' o' → Prop),
    motive _ ((h.inFrames hG').signSystem hr hd ho τ) →
      ∃ τ' : (V.inFrames hG').SignSystem (Q.inFrames V hG') r' d' o',
        τ'.IsInFrames hG' (h.signSystem hr hd ho σ) ∧ motive _ τ')
    (fun h hG' d' o' hd ho _ H => ⟨(h.inFrames hG').signSystem hr hd ho τ,
      fun {Λ _ _ _ P} hP hP' hPG x z p q S hS hi => ?_, H⟩) h hG' d' o' hd ho _ H
  have h' := h.inFrames (hG := hG) hG'
  exact hτ (h.isOver_iff.1 hP) (h'.isOver_iff.1 hP') hPG (h.limits x)
    ⟨z.1, (h'.withLimits_eq (h'.heq_limits x)).subset z.2⟩ hS hi

end FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed
