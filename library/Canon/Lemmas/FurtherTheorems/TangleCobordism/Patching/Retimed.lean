import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Restriction

/-!
# Steps as movies of tangle cobordisms

What a tangle cobordism shows between two times, its part between these times shows from the time
`0` to the time `1`.  So every step is a movie of a cobordism between the tangles of its two frames.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsRetimed`: a surface with its time changed.

## Main results

* `FurtherTheorems.TangleCobordism.exists_presents`: the cobordism of a step.
-/

open Set Filter FurtherTheorems.TangleMovie
open scoped Topology ContDiff

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε} {A A' : Set ((ℝ × ℝ × ℝ) × ℝ)}
  {r t : ℝ} {σ : ℝ → ℝ} {R : F.diagram.Mark → G.diagram.Mark → Prop}

/-- The set `A'` shows at the time `τ` what `A` shows at the time `σ τ`, from the time `r` on, which
is `σ 0`, to the time `t`, which is `σ 1`. -/
structure IsRetimed (A A' : Set ((ℝ × ℝ × ℝ) × ℝ)) (σ : ℝ → ℝ) (r t : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  strictMono : StrictMono σ
  zero : σ 0 = r
  one : σ 1 = t
  mem_iff : ∀ x τ, (x, τ) ∈ A' ↔ (x, σ τ) ∈ A

namespace IsRetimed

variable (h : IsRetimed A A' σ r t)
include h

theorem mem_Icc {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : σ τ ∈ Icc r t :=
  ⟨h.zero ▸ h.strictMono.monotone hτ.1, h.one ▸ h.strictMono.monotone hτ.2⟩

theorem exists_eq {t₀ : ℝ} (h₀ : t₀ ∈ Ioo r t) : ∃ τ₀ ∈ Ioo (0 : ℝ) 1, σ τ₀ = t₀ := by
  obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc zero_le_one h.contDiff.continuous.continuousOn
    (show t₀ ∈ Icc (σ 0) (σ 1) by rw [h.zero, h.one]; exact Ioo_subset_Icc_self h₀)
  exact ⟨τ, ⟨h.strictMono.lt_iff_lt.1 (h.zero ▸ h₀.1), h.strictMono.lt_iff_lt.1 (h.one ▸ h₀.2)⟩,
    rfl⟩

theorem isTrace {Φ : ℝ → TangleB F.numArcs F.numCircles} (hΦ : IsTrace A F G r t Φ) :
    IsTrace A' F G 0 1 (Φ ∘ σ) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := hΦ
  refine ⟨⟨fun s => (h1 _).trans (h1 _).symm, fun s => (h2 _).trans (h2 _).symm,
    fun i => (h3 i).comp ((h.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    fun i => (h4 i).comp ((h.contDiff.comp contDiff_fst).prodMk contDiff_snd)⟩, ?_, ?_,
    fun τ hτ => ⟨(h7 _ (h.mem_Icc hτ)).1,
      fun x => (h.mem_iff x τ).trans ((h7 _ (h.mem_Icc hτ)).2 x)⟩⟩
  · rw [Function.comp, h.zero, h5]
  · rwa [Function.comp, h.one]

theorem isStillOff {U : Set (ℝ × ℝ)} (hU : IsStillOff A F r t U) : IsStillOff A' F 0 1 U :=
  ⟨hU.1, fun τ hτ x hx => (h.mem_iff x τ).trans (hU.2 _ (h.mem_Icc hτ) x hx)⟩

theorem isErasure (hs : IsErasure A F G r t R) : IsErasure A' F G 0 1 R :=
  ⟨h.isStillOff hs.1, hs.2⟩

theorem isPlaneIsotopy (hs : IsPlaneIsotopy A F G r t R) : IsPlaneIsotopy A' F G 0 1 R := by
  obtain ⟨Φ, g, h1, h2, h3, h4, h5, h6⟩ := hs
  refine ⟨Φ ∘ σ, g ∘ σ, h.isTrace h1,
    h2.comp ((h.contDiff.comp contDiff_fst).prodMk contDiff_snd), fun p => ?_,
    fun τ => h4 _, fun τ hτ => h5 _ (h.mem_Icc hτ), ?_⟩
  · rw [Function.comp, h.zero, h3]
  · rwa [Function.comp, h.one]

theorem isReidemeisterStep (hs : IsReidemeisterStep A F G r t R) :
    IsReidemeisterStep A' F G 0 1 R := by
  obtain ⟨Φ, c, ρ, t₀, h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨τ₀, hτ₀, rfl⟩ := h.exists_eq h2
  refine ⟨Φ ∘ σ, c, ρ, τ₀, h.isTrace h1, hτ₀, h3, fun τ hτ => (h4 _ (h.mem_Icc hτ)).trans
    h.strictMono.injective.ne_iff, fun τ hτ => h5 _ (h.mem_Icc hτ), ?_⟩
  rwa [Function.comp, h.one]

theorem isCircleStep {lt : ℝ → ℝ → Prop} (hlt : ∀ {u v}, lt u v → lt (σ u) (σ v))
    (hs : IsCircleStep A F G r t R lt) : IsCircleStep A' F G 0 1 R lt := by
  obtain ⟨c, ρ, y, t₀, q, h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨τ₀, hτ₀, rfl⟩ := h.exists_eq h1
  exact ⟨c, ρ, y, τ₀, q ∘ σ, hτ₀, h2, h.isStillOff h3,
    fun τ hτ x hx => (h.mem_iff x τ).trans (h4 _ (h.mem_Icc hτ) x hx),
    fun τ hτ => ⟨fun hl => (h5 _ (h.mem_Icc hτ)).1 (hlt hl),
      fun hl => (h5 _ (h.mem_Icc hτ)).2 (hlt hl)⟩, h6⟩

theorem isSaddleStep (hs : IsSaddleStep A F G r t R) : IsSaddleStep A' F G 0 1 R := by
  obtain ⟨e, y, t₀, γ, h1, h2, h3, h4, h5, h6⟩ := hs
  obtain ⟨τ₀, hτ₀, rfl⟩ := h.exists_eq h1
  have hl := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => h.mem_Icc hτ
  exact ⟨e, y, τ₀, fun q τ => γ q (σ τ), hτ₀, h.isStillOff h2,
    fun τ hτ p hp x hx => (h.mem_iff x τ).trans (h3 _ (hl τ hτ) p hp x hx),
    fun τ hτ => h4 _ (hl τ hτ), h5.imp
      (fun h5 τ hτ => ⟨fun h6 => (h5 _ (hl τ hτ)).1 (h.strictMono h6),
        fun h6 => (h5 _ (hl τ hτ)).2 (h.strictMono h6)⟩)
      fun h5 τ hτ => ⟨fun h6 => (h5 _ (hl τ hτ)).1 (h.strictMono h6),
        fun h6 => (h5 _ (hl τ hτ)).2 (h.strictMono h6)⟩, h6⟩

end IsRetimed

/-- The movie of one step. -/
def Step.movie (s : Step F G) : Movie F G :=
  @Quiver.Path.cons _ (movieQuiver ε) _ _ _ (@Quiver.Path.nil _ (movieQuiver ε) F) s

/-- **Every step is a movie**: it presents a cobordism between the tangles of its two frames. -/
theorem exists_presents (s : Step F G) :
    ∃ S : TangleMovie.TangleCobordism F.tangle G.tangle, (Step.movie s).Presents S := by
  obtain ⟨κ, R, F₀, F₁, S, r, t, hrt, hr, ht, h⟩ := s
  obtain ⟨S', σ, hσ, hm, h0, h1, hS⟩ := exists_restriction S hrt hr ht
  have hs : IsRetimed S.carrier S'.carrier σ r t := ⟨hσ, hm, h0, h1, hS⟩
  obtain ⟨δ, hδ, hb⟩ := S'.bottom'
  obtain ⟨δ', hδ', ht⟩ := S'.top'
  have hi : S'.IsotopicB S' := ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, image_id _, fun _ _ h => h⟩
  refine ⟨S', S', hi, 0, fun τ hτ => hb τ (lt_of_le_of_lt hτ hδ), one_pos,
    (gt_mem_nhds hδ).mono hb, (lt_mem_nhds (sub_lt_self 1 hδ')).mono ht, ?_⟩
  rcases κ with _ | _ | _ | _ | _ | _
  · exact h.imp hs.isErasure hs.isErasure
  · exact hs.isPlaneIsotopy h
  · exact hs.isReidemeisterStep h
  · exact hs.isCircleStep (fun h => hm h) h
  · exact hs.isCircleStep (fun h => hm h) h
  · exact hs.isSaddleStep h

end FurtherTheorems.TangleCobordism
