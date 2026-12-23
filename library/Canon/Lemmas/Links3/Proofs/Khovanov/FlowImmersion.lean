import Canon.Lemmas.Links3.Khovanov.SquareFlow
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.Published3.Khovanov.FlowImmersion

/-!
# Neat immersions of flow categories and their coherent framings

The proofs give the points and the frames of the morphisms of a flow category by functions that are
defined near the permutohedra. Their values on the permutohedra are the official neat immersions and
coherent framings. The framings in the topological sense of the proofs are the official ones without
the smooth conditions.

## Main results

* `Published3.Links.FlowImmersion.isNeatImmersion_iff`
* `Published3.Links.FlowImmersion.isCoherentFraming_iff`
* `Published3.Links.FlowImmersion.isCoherentFraming_iff_exists_flowFraming`
-/

universe u

open CategoryTheory Filter StatementNotions StatementNotions.FlowCategory StatementNotions.KhovanovFlow
open scoped ContDiff Topology

namespace Published3.Links.FlowImmersion

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- **Neat immersions.** The points `ι f` form a neat immersion of a flow category exactly when they
are the values of an immersion of the proofs, which is defined near the permutohedra. -/
theorem isNeatImmersion_iff {ι : PointMap F d} : IsNeatImmersion b ι ↔
    ∃ v : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d,
      IsImmersed b v ∧ ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y), v f.1 f.2 = ι f := by
  constructor
  · intro h
    choose U v hU hv h' using h.exists_contDiffOn
    have e ⦃x y : FlowCategory F⦄ (f : x ⟶ y) : v f.1 f.2 = ι f := (h' f.1 f.2).2.1
    refine ⟨v, ⟨fun x y f => ?_, fun x y z f g => ?_, fun x y f => e f ▸ (h.1 f).1,
      fun x y f τ hτ => (h' f.1 f.2).2.2.1 τ (vectorSpan_permutohedron _ ▸ hτ),
      fun x y z f g i hi h₁ h₂ => ?_, fun x y f => e f ▸ (h.1 f).2,
      fun x y f i h₁ h₂ h₀ => (h.3 f i h₁ h₂).1 (e f ▸ h₀)⟩, e⟩
    · exact eventually_of_mem ((hU f.1).mem_nhds (h' f.1 f.2).1) fun p hp =>
        (hv f.1).contDiffAt ((hU f.1).mem_nhds hp)
    · rw [e, e, e, h.map_comp]
    · have h₃ : y.level b < i := by simp only [level]; omega
      have h₄ : i < x.level b := by simp only [level]; omega
      obtain ⟨τ, hτ, h₅⟩ := (h' (f ≫ g).1 (f ≫ g).2).2.2.2 i h₃ h₄
        ((congrArg (fun w => w.ofLp (.inl i)) (e (f ≫ g))).trans
          ((h.3 (f ≫ g) i h₃ h₄).2 ⟨z, f, g, hi.symm, rfl⟩))
      exact ⟨τ, vectorSpan_permutohedron _ ▸ hτ, h₅⟩
  · rintro ⟨v, hv, e⟩
    refine ⟨fun x y f => e f ▸ ⟨hv.isBetween f, hv.nonneg f⟩,
      fun x y z f g => by rw [← e, ← e, ← e, hv.comp],
      fun x y f i h₁ h₂ => ⟨fun h₀ => hv.exists_comp_eq f i h₁ h₂ (e f ▸ h₀), ?_⟩, fun x y s => ?_⟩
    · rintro ⟨z, g, h, hz, rfl⟩
      rw [← e, hv.comp, PiLp.add_apply, (hv.isBetween g).1 i fun h => h.1.ne hz,
        (hv.isBetween h).1 i fun h => h.2.ne' hz, add_zero]
    · refine ⟨{p | ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (v s) q}, v s, isOpen_setOfPred_eventually_nhds,
        fun q hq => hq.self_of_nhds.contDiffWithinAt, fun p => ?_⟩
      let f : x ⟶ y := (s, p)
      refine ⟨hv.eventually_contDiffAt f, e f,
        fun τ hτ => hv.eq_zero f τ (vectorSpan_permutohedron _ ▸ hτ), fun i h₁ h₂ h₀ => ?_⟩
      obtain ⟨z, g, h, hz, hf⟩ := hv.exists_comp_eq f i h₁ h₂ h₀
      obtain ⟨τ, hτ, h⟩ := hv.exists_eq_single g h i hz.symm
        (lt_of_add_lt_add_left (h₁.trans_eq hz.symm)) (lt_of_add_lt_add_left (hz.trans_lt h₂))
      rw [hf] at h
      exact ⟨τ, vectorSpan_permutohedron _ ▸ hτ, h⟩

/-- **Coherent framings.** Let `v` be an immersion of the proofs. The vectors `φ f k` form a
coherent framing of its values exactly when they are the values of a frame of `v` in the sense of
the proofs, which is defined near the permutohedra. -/
theorem isCoherentFraming_iff
    {v : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → FlowSpace d} (hv : IsImmersed b v)
    {φ : FrameMap F d} : IsCoherentFraming b (fun _ _ f => v f.1 f.2) φ ↔
      ∃ w : ∀ ⦃x y : FlowCategory F⦄, x.Sheet y → (Fin n → ℝ) → (Σ i : Fin N, Fin (d i)) →
        FlowSpace d, IsFrame b v w ∧ ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y), w f.1 f.2 = φ f := by
  constructor
  · intro h
    choose U v' w hU hv' hw h' using h.exists_contDiffOn
    have e ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k) : w f.1 k f.2 = φ f k := (h' f.1 f.2).2.2.1 k
    refine ⟨fun x y s p k => w s k p, ⟨fun x y f k => ?_, fun x y z f g k => ?_,
      fun x y f k => e f k ▸ h.1 f k, fun x y f k hk => (e f k).trans (h.2 f k hk),
      fun x y f c τ hτ hc k h₁ h₂ => ?_⟩, fun x y f => funext (e f)⟩
    · exact eventually_of_mem ((hU f.1).mem_nhds (h' f.1 f.2).1) fun p hp =>
        (hw f.1 k).contDiffAt ((hU f.1).mem_nhds hp)
    · simp only [e, h.map_comp, Pi.add_apply]
    · have hs : (∑ k : {k : Σ i : Fin N, Fin (d i) // y.level b ≤ k.1 ∧ k.1 < x.level b},
          c k • w f.1 k f.2) = ∑ k, c k • w f.1 k f.2 :=
        Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => by
          rw [e, h.2 f k fun h => hk ⟨⟨k, h⟩, rfl⟩, smul_zero]) fun _ => rfl
      refine Fintype.linearIndependent_iff.1 (h' f.1 f.2).2.2.2 (fun k => c k) ?_ ⟨k, h₁, h₂⟩
      rw [← vectorSpan_permutohedron] at hτ
      simp only [← map_smul, ← map_sum, hs, hc]
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨τ, hτ, ?_⟩
      exact fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) f.2.2
        (((hv' f.1).contDiffAt ((hU f.1).mem_nhds (h' f.1 f.2).1)).differentiableAt (by simp))
        ((hv.contDiffAt f).differentiableAt (by simp)) (fun p hp => (h' f.1 ⟨p, hp⟩).2.1) hτ
  · rintro ⟨w, hw, e⟩
    refine ⟨fun x y f k => e f ▸ hw.isBetween f k, fun x y f k hk => e f ▸ hw.eq_zero f k hk,
      fun x y z f g => funext fun k => ?_, fun x y s => ?_⟩
    · rw [Pi.add_apply, ← e, ← e, ← e, hw.comp]
    · obtain ⟨U, v', w', hU, hv', hw', h⟩ := (hw.isFramedFamily hv).2 s
      have hm : ContDiff ℝ ∞ fun p : Fin n → ℝ => ((0 : ℝ), p) := contDiff_prodMk_right 0
      refine ⟨(fun p => ((0 : ℝ), p)) ⁻¹' U, fun p => v' (0, p), fun k p => w' k (0, p),
        hU.preimage hm.continuous, hv'.comp hm.contDiffOn fun _ h => h,
        fun k => (hw' k).comp hm.contDiffOn fun _ h => h, fun p => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h 0 p
      exact ⟨h₁, h₂, fun k => (h₃ k).trans (congrFun (e (show x ⟶ y from (s, p))) k), h₄.2.2⟩

/-- **Framings.** The coherent framings of the neat immersions of a flow category are the framings
in the topological sense of the proofs that are smooth on the permutohedra and have there the
derivatives of a framed neat immersion. -/
theorem isCoherentFraming_iff_exists_flowFraming (hN : b + n ≤ N) {ι : PointMap F d}
    {φ : FrameMap F d} : IsNeatImmersion b ι ∧ IsCoherentFraming b ι φ ↔
      ∃ I : FlowFraming (FlowCategory F) (level b) d, I.immersion = ι ∧ I.frame = φ ∧
        ∀ ⦃x y : FlowCategory F⦄ (s : x.Sheet y), ∃ (U : Set (Fin n → ℝ))
          (v : (Fin n → ℝ) → FlowSpace d)
          (w : (Σ i : Fin N, Fin (d i)) → (Fin n → ℝ) → FlowSpace d),
          IsOpen U ∧ ContDiffOn ℝ ∞ v U ∧ (∀ k, ContDiffOn ℝ ∞ (w k) U) ∧
            ∀ p : permutohedron (dropped x.vertex y.vertex), p.1 ∈ U ∧
              v p = ι (show x ⟶ y from (s, p)) ∧ (∀ k, w k p = φ (show x ⟶ y from (s, p)) k) ∧
              IsNeatAt (y.level b) (x.level b)
                (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) (fderiv ℝ v p) (v p)
                fun k => w k p := by
  constructor
  · rintro ⟨hι, hφ⟩
    obtain ⟨v, hv, e⟩ := isNeatImmersion_iff.1 hι
    obtain rfl : (fun _ _ f => v f.1 f.2) = ι := by
      funext x y f
      exact e f
    obtain ⟨w, hw, e⟩ := (isCoherentFraming_iff hv).1 hφ
    obtain rfl : (fun _ _ f => w f.1 f.2) = φ := by
      funext x y f
      exact e f
    have h := hw.isFramedFamily hv
    refine ⟨h.framing hN 0, rfl, rfl, fun x y s => ?_⟩
    obtain ⟨U, v', w', hU, hv', hw', h⟩ := h.2 s
    have hm : ContDiff ℝ ∞ fun p : Fin n → ℝ => ((0 : ℝ), p) := contDiff_prodMk_right 0
    exact ⟨(fun p => ((0 : ℝ), p)) ⁻¹' U, fun p => v' (0, p), fun k p => w' k (0, p),
      hU.preimage hm.continuous, hv'.comp hm.contDiffOn fun _ h => h,
      fun k => (hw' k).comp hm.contDiffOn fun _ h => h, h 0⟩
  · rintro ⟨I, rfl, rfl, h⟩
    refine ⟨⟨fun x y f => ⟨I.isBetween_immersion f, I.immersion_nonneg f⟩, I.immersion_comp,
      I.immersion_eq_zero_iff, fun x y s => ?_⟩, ⟨I.isBetween_frame, I.frame_eq_zero,
        fun x y z f g => funext (I.frame_comp f g), fun x y s => ?_⟩⟩
    · obtain ⟨U, v, w, hU, hv, -, h⟩ := h s
      exact ⟨U, v, hU, hv, fun p => ⟨(h p).1, (h p).2.1, (h p).2.2.2.1, (h p).2.2.2.2.1⟩⟩
    · obtain ⟨U, v, w, hU, hv, hw, h⟩ := h s
      exact ⟨U, v, w, hU, hv, hw, fun p => ⟨(h p).1, (h p).2.1, (h p).2.2.1, (h p).2.2.2.2.2⟩⟩

end Published3.Links.FlowImmersion
