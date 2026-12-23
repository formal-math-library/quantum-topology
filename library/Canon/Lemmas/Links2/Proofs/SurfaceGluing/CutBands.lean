/-
Bands along a tangle of a cut surface and along its inverse image in the pieces.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.States

/-!
# Bands along a tangle and along its inverse image

Let bands run along a stated tangle of a cut surface and cross the cuts vertically.  The pieces into
which the cuts divide the bands run along the inverse image of the tangle, and with the compatible
states they are exactly the lifts of the bands.

## Main definitions and results

* `Published2.Links.SurfaceGluing.IsCutBandsOf`: bands along a stated tangle which cross the cuts.
* `Published2.Links.SurfaceGluing.IsCutBandsOf.exists_bijOn`: the bands of the pieces.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The bands of `T` run along the framed curves of `α`, and they cross the cuts vertically and
transversally. -/
def IsCutBandsOf (α : Canon.Skein.StatedTangle S.punctured)
    (T : StatedSurfaceTangle (𝓡∂ 2) S.punctured) : Prop :=
  ∃ (c : Fin α.numLoops → ℝ × ℝ → S.punctured × ℝ) (a : Fin α.numArcs → ℝ × ℝ → S.punctured × ℝ),
    CrossesCuts G c a ∧ T.1 = (bandSystemSet c a, bandEnds a fun j b => α.state (j, b)) ∧
    (∀ i t, Follows (α.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0))) ∧
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Follows (α.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0))

variable {G} {α : Canon.Skein.StatedTangle S.punctured}
  {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}

theorem IsCutBandsOf.isBandsOf (h : IsCutBandsOf G α T) : IsBandsOf α T := by
  obtain ⟨c, a, hc, h⟩ := h
  exact ⟨c, a, hc.isTangleParam, h⟩

/-- The bands are vertically transverse to the cuts. -/
theorem IsCutBandsOf.isJointlyVerticallyTransverse (h : IsCutBandsOf G α T) :
    T.IsJointlyVerticallyTransverse (cut G) := by
  obtain ⟨c, a, hc, hT, -⟩ := h
  refine ⟨_, _, c, a, _, hc.isTangleParam, hT, fun d => ⟨hc.closed d, hc.arcs d, ?_⟩⟩
  rw [hT]
  exact hc.heights d

/-- **Inverse images are preimages, and compatible states are lifts.**  Let the gluing be an
official one, let bands `T` which cross the cuts run along a stated tangle `α`, and let `β` be the
inverse image of `α` in the sense of the proofs.  With any states there are bands along `β` which
are the preimage of `T` in the official sense, and for the states compatible with `α` they are the
official lifts of `T`, each of them once. -/
theorem IsCutBandsOf.exists_bijOn {κ : Type*} {a b : κ → Set (Σ k, (G.piece k).punctured)}
    (hG : SurfaceGluing.IsGluing
      (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)
      (Manifold.Orientation.ofOther S.puncturedOrientation) a b fun x => G.proj x.1 x.2)
    (h : IsCutBandsOf G α T)
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β) :
    ∃ T₁ : (∀ k, (β k).End → ℤˣ) → ∀ k, StatedSurfaceTangle (𝓡∂ 2) (G.piece k).punctured,
      (∀ s k, IsBandsOf ⟨β k, s k⟩ (T₁ s k)) ∧ (∀ s, QuantumTrace.IsPreimage hG T (T₁ s)) ∧
      BijOn T₁ {s | G.IsCompatibleState α β s} (QuantumTrace.lifts hG T) := by
  have hT := h.isBandsOf
  obtain ⟨c, a, hc, hTe, hl, ha⟩ := h
  choose c' a' hp hs hl' ha' using hc.exists_param_along (T := α.toTangle) (fun w hw => by
    rcases hw with hw | hw
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
      exact .inl ⟨i, t, hl i t⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
      exact .inr ⟨j, t, ht, ha j t ht⟩) (fun x hx => by
    rcases hx with hx | hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, rfl⟩), (hl i t).1⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩), (ha j t ht).1⟩) hβ
  have h₁ : ∀ (s : ∀ k, (β k).End → ℤˣ) k,
      IsBandsOf ⟨β k, s k⟩ (StatedTangle.ofParam (hp k) fun j b => s k (j, b)) := fun s k =>
    ⟨c' k, a' k, hp k, rfl, hl' k, ha' k⟩
  have hpre : ∀ s : ∀ k, (β k).End → ℤˣ, QuantumTrace.IsPreimage hG T
      fun k => StatedTangle.ofParam (hp k) fun j b => s k (j, b) := fun s k => by
    rw [show T.1.1 = bandSystemSet c a from congrArg Prod.fst hTe]
    exact hs k
  refine ⟨fun s k => StatedTangle.ofParam (hp k) fun j b => s k (j, b), h₁, hpre,
    fun s hs => (mem_lifts_iff hG hT hβ (h₁ s) (hpre s)).2 hs, fun s _ s' _ e => ?_,
    fun T' hT' => ?_⟩
  · funext k e'
    have e1 := endPoint_mem (h₁ s k) e'
    rw [show StatedTangle.ofParam (hp k) (fun j b => s k (j, b)) = _ from congrFun e k] at e1
    exact StatedTangle.eq_of_mem_ends _ e1 (endPoint_mem (h₁ s' k) e')
  · have hB : ∀ k, (T' k).1.1 = bandSystemSet (c' k) (a' k) := fun k =>
      (hT'.1 k).trans (hpre (fun _ _ => 1) k).symm
    choose σ hσ using fun k => (T' k).exists_labels_of_bands_eq (hp k) (hB k)
    have e : (fun k => StatedTangle.ofParam (hp k) fun j b => σ k j b) = T' :=
      funext fun k => Subtype.ext (Prod.ext (hB k).symm (hσ k).symm)
    refine ⟨fun k e => σ k e.1 e.2, ?_, e⟩
    exact (mem_lifts_iff hG hT hβ (h₁ _) (hpre _)).1 (e ▸ hT')

end Published2.Links.SurfaceGluing
