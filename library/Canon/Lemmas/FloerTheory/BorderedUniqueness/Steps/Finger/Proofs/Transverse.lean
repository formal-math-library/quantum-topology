/-
Lemmas only: a finger that no lower circle feels matches the generators one to one.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts

/-!
# Opposite waves of transverse cores

When the lower circles cross the cores transversely, off the zeros of the sine, small waves of
either sign are shifts of the cores, so their generators are matched one to one in either order.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_isFingerBirth_of_transverse`: the matching.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isAdmissible_withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ}

/-- **Opposite waves of transverse cores are matched.** -/
theorem eventually_isFingerBirth_of_transverse
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G) (ha : a ≠ 0)
    (hx₀ : CurveFamily.Crosses D.lower (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet D.lower) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (withCircles (isDiagramFamily_lower D) hX hxX).IsAdmissible ∧
      (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible ∧
      ∃ (E : Type) (_ : Fintype E)
        (e : Slide.CoreGenerator hX hxX ⊕ (E ⊕ E) ≃ Slide.CoreGenerator hY hxY),
        IsFingerBirth D G (-(c * a), 0) (c * a, 0) hX hY hxX hxY e := by
  obtain ⟨τ, hτ, ε, -, hshift⟩ := exists_waveShifts (ι := Bool) hc₀ hx₀ hQ hwit hG hoff
    (U := fun _ => univ) fun _ _ => univ_mem
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| < τ :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun c : ℝ => |c * a|) (by fun_prop) 0 0
      (by simp)).eventually_lt_const hτ)
  filter_upwards [hsmall, self_mem_nhdsWithin] with c hcτ (hc : 0 < c) hX hxX hY hxY
  obtain ⟨hd, hx, e, he⟩ := hshift (fun s => cond s (c * a) (-(c * a))) fun s => by
    cases s <;> simpa using hcτ
  have hne : c * a ≠ -(c * a) := fun h => mul_ne_zero hc.ne' ha (by linarith)
  let σ := (Equiv.sumEmpty _ (Empty ⊕ Empty)).trans ((e false).symm.trans (e true))
  have hσ : ∀ g, σ (.inl (e false g)) = e true g := fun g => by simp [σ]
  refine ⟨isAdmissible_withCircles _ hX hxX (he.witness false),
    isAdmissible_withCircles _ hY hxY (he.witness true), Empty, inferInstance, σ,
    fun hXY h3 => ?_, fun hYX h3 => ?_, fun A => Eventually.of_forall fun _ i => i.elim,
    fun θ p hp => ?_, fun θ p hp => ?_⟩
  · have hR : (fun x y : SymmetricProductSpace D.Surface D.d =>
        ∃ g, g.1 = x ∧ (σ (.inl g)).1 = y) = fun x y => ∃ g, (e false g).1 = x ∧ (e true g).1 = y :=
      funext₂ fun x y => propext ((e false).surjective.exists.trans
        (exists_congr fun g => by rw [hσ]))
    exact hR.symm ▸ (he.matched false true hne.symm hXY h3).2
  · have hR : (fun y x : SymmetricProductSpace D.Surface D.d =>
        ∃ g, g.1 = x ∧ (σ (.inl g)).1 = y) = fun y x => ∃ g, (e true g).1 = y ∧ (e false g).1 = x :=
      funext₂ fun y x => propext ((e false).surjective.exists.trans
        (exists_congr fun g => by rw [hσ]; exact and_comm))
    exact hR.symm ▸ (he.matched true false hne hYX h3).2
  all_goals
    rcases p with x | i
    swap
    · exact i.elim
    refine he.acyclic ((e false).symm x) (Relation.TransGen.lift
      (Sum.elim (e false).symm fun i : Empty => i.elim) ?_ _ _ hp)
    rintro (u | i) (v | j) ⟨huv, f, hdom, hfw, hnn⟩
    all_goals first | exact i.elim | exact j.elim | skip
  · obtain ⟨_, hu, hf⟩ := hdom.resolve_right fun ⟨i, _⟩ => i.elim
    obtain rfl := Sum.inl.inj hu
    exact ⟨fun h => huv (congrArg Sum.inl ((e false).symm.injective h)), false, true, θ, f,
      by simpa [σ] using hf, hfw, hnn⟩
  · obtain ⟨_, hv, hf⟩ := hdom.resolve_right fun ⟨i, _⟩ => i.elim
    obtain rfl := Sum.inl.inj hv
    refine ⟨fun h => huv (congrArg Sum.inl ((e false).symm.injective h)), true, false, θ, f,
      by simpa [σ] using hf, hfw, fun z hz => hnn z ?_⟩
    obtain ⟨⟨-, hz₁⟩, hz₂⟩ := hz
    exact ⟨⟨mem_univ z, fun h => h.elim (fun h => hz₁ (Or.inl h)) hz₂⟩, fun h => hz₁ (Or.inr h)⟩

end FloerTheory.BorderedUniqueness.Finger

end
