/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Ends
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Step

/-!
# Closed movies of tangle cobordisms

Let all frames of a movie be closed by the mirror image of the tangle of the first frame.  The
closed cobordisms of the steps, stacked one after the other, are then isotopic to one link
cobordism, which depends only on the tangle cobordism that the movie presents.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsKept`: a property of closed movies that is kept by isotopies and
  by adding a step.

## Main result

* `FurtherTheorems.TangleCobordism.exists_closedCobordism`: the closed cobordism has these properties.
-/

open Set Filter
open scoped Topology

namespace FurtherTheorems.TangleCobordism

open Knot (LinkCobordism)
open FurtherTheorems.TangleMovie (Frame Movie Step movieQuiver)

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T : TangleB k l} {c d c' d' : Fin k ≃ Fin k₀}

theorem EndsAgree.unique (h : EndsAgree T₀ T c d) (h' : EndsAgree T₀ T c' d') : c = c' ∧ d = d' :=
  ⟨Equiv.ext fun i => (T₀.arc_injective _ _ 0 (by simp) 0 (by simp)
    ((h.start i).symm.trans (h'.start i))).1, Equiv.ext fun i => (T₀.arc_injective _ _ 1 (by simp) 1
      (by simp) ((h.stop i).symm.trans (h'.stop i))).1⟩

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G H : Frame ε}

/-- The tangle of a frame runs on along the half-lines outside the box. -/
theorem hasRays_tangle (F : Frame ε) : HasRays F.tangle := hasRays F.isPlaced.1

/-- A property of closed movies that begin with the frame `F`, with their link cobordisms, is kept
by isotopies and by adding a closed step, and the movie without steps has it. -/
structure IsKept (F : Frame ε) (P : ∀ {G : Frame ε} {c d : Fin G.numArcs ≃ Fin F.numArcs}
    (he : EndsAgree F.tangle G.tangle c d), Movie F G →
      LinkCobordism (closeLink (hasRays_tangle F) (hasRays_tangle F) (.refl F.tangle))
        (closeLink (hasRays_tangle F) (hasRays_tangle G) he) → Prop) : Prop where
  congr : ∀ {G : Frame ε} {c d} (he : EndsAgree F.tangle G.tangle c d) (m : Movie F G) {X Y},
    X.IsotopicB Y → P he m X → P he m Y
  nil : P (.refl F.tangle) (@Quiver.Path.nil _ (movieQuiver ε) F) (LinkCobordism.cylinder _)
  cons : ∀ {G H : Frame ε} {c d c' d'} (he : EndsAgree F.tangle G.tangle c d)
    (he' : EndsAgree F.tangle H.tangle c' d') (m : Movie F G) (s : Step G H) {X} {F₁ : Frame ε}
    {S : TangleMovie.TangleCobordism F.tangle F₁.tangle} {r t : ℝ}
    {E : LinkCobordism (closeLink (hasRays_tangle F) (hasRays_tangle G) he)
      (closeLink (hasRays_tangle F) (hasRays_tangle H) he')},
    P he m X → S.Shows G H s.kind s.marks r t → IsClosedPart F.tangle S.carrier r t E →
      P he' (@Quiver.Path.cons _ (movieQuiver ε) _ _ _ m s) (X.stack E)

variable {P : ∀ {G : Frame ε} {c d : Fin G.numArcs ≃ Fin F.numArcs}
  (_ : EndsAgree F.tangle G.tangle c d), Movie F G →
    LinkCobordism (closeLink (hasRays_tangle F) (hasRays_tangle F) (.refl F.tangle))
      (closeLink (hasRays_tangle F) (hasRays_tangle G) ‹_›) → Prop}

/-- While a tangle cobordism shows a movie, its closed surface has the properties of the closed
movie. -/
theorem exists_isPart_of_isShownBy (hP : IsKept F P) {F₁ : Frame ε}
    (S : TangleMovie.TangleCobordism F.tangle F₁.tangle) {C : Surface (R3 × ℝ)}
    (hC : IsClosing (hasRays_tangle F) (S.carrier, S.coframe) C) (m : Movie F G) {t : ℝ}
    (h : Movie.IsShownBy S m t) (ht : ∀ᶠ τ in 𝓝 t, S.HasLevel G.tangle τ)
    {c d : Fin G.numArcs ≃ Fin F.numArcs} (he : EndsAgree F.tangle G.tangle c d) :
    ∃ X, P he m X ∧ ∃ r u, r < u ∧ (∀ τ < u, S.HasLevel F.tangle τ) ∧ IsPart C r t X := by
  induction m generalizing t with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (EndsAgree.refl F.tangle).unique he
    have h : ∀ τ ≤ t, S.HasLevel F.tangle τ := h
    obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 ht
    refine ⟨_, hP.nil, t - 1, t, sub_one_lt t, fun τ hτ => h τ hτ.le, isPart_cylinder (sub_one_lt t)
      (I := Iio (t + δ)) isOpen_Iio (fun τ hτ => hτ.2.trans_lt (lt_add_of_pos_right t hδ))
      (hC.agreeOn_cylinder isOpen_Iio _ _ fun τ hτ => ?_)⟩
    rcases le_or_gt τ t with h1 | h1
    · exact h τ h1
    · exact hδt (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith [mem_Iio.1 hτ])
  | cons m s ih =>
    obtain ⟨r, hm, hs⟩ := h
    obtain ⟨c', d', he'⟩ := exists_endsAgree S hs.2.1.self_of_nhds
    obtain ⟨X, hX, r₀, u, hu, hF, hXr⟩ := ih hm hs.2.1 he'
    obtain ⟨E, hE, hE'⟩ := exists_isClosedPart hC hs.1 hs.2.1 hs.2.2.1 (hasRays_tangle _)
      (hasRays_tangle _) he' he
    exact ⟨_, hP.cons he' he m s hX hs hE', r₀, u, hu, hF, hXr.stack hE⟩

/-- The closed surface of a tangle cobordism is that of a link cobordism. -/
theorem exists_agreeOn_isClosing {k₁ l₁ : ℕ} {T₁ : TangleB k₁ l₁} {h₀ : HasRays T₀}
    {S : TangleMovie.TangleCobordism T₀ T₁} {C : Surface (R3 × ℝ)}
    (hC : IsClosing h₀ (S.carrier, S.coframe) C) (h₁ : HasRays T₁) {c d : Fin k₁ ≃ Fin k₀}
    (he : EndsAgree T₀ T₁ c d) :
    ∃ X : LinkCobordism (closeLink h₀ h₀ (.refl T₀)) (closeLink h₀ h₁ he),
      AgreeOn univ (ofCobordism X) C := by
  obtain ⟨δ, hδ, hb⟩ := S.bottom'
  obtain ⟨δ', hδ', ht⟩ := S.top'
  refine exists_linkCobordism (fun p hp => hC.exists_chart S.exists_chart' hp)
    (hC.isCompact S.isClosed' 0 1) (lt_min hδ hδ')
    (hC.agreeOn_cylinder isOpen_Iio _ _ fun τ hτ => hb τ (hτ.trans_le (min_le_left _ _)))
    (hC.agreeOn_cylinder isOpen_Ioi _ _ fun τ hτ => ht τ ?_)
  exact (sub_le_sub_left (min_le_right δ δ') 1).trans_lt hτ

/-- **The closed cobordism of a tangle cobordism.** It has every property of the closed movies that
present the tangle cobordism. -/
theorem exists_closedCobordism (S : TangleMovie.TangleCobordism F.tangle G.tangle) :
    ∃ (c d : Fin G.numArcs ≃ Fin F.numArcs) (he : EndsAgree F.tangle G.tangle c d)
      (X : LinkCobordism (closeLink (hasRays_tangle F) (hasRays_tangle F) (.refl F.tangle))
        (closeLink (hasRays_tangle F) (hasRays_tangle G) he)),
      IsClosedPart F.tangle S.carrier 0 1 X ∧ ∀ z : Movie F G, z.Presents S →
        ∀ P : ∀ {G : Frame ε} {c d : Fin G.numArcs ≃ Fin F.numArcs}
          (he : EndsAgree F.tangle G.tangle c d), Movie F G →
            LinkCobordism (closeLink (hasRays_tangle F) (hasRays_tangle F) (.refl F.tangle))
              (closeLink (hasRays_tangle F) (hasRays_tangle G) he) → Prop,
          IsKept F P → P he z X := by
  have h₀ := hasRays_tangle F
  obtain ⟨δ₁, hδ₁, ht⟩ := S.top'
  obtain ⟨c, d, he⟩ := exists_endsAgree S (ht 1 (sub_lt_self 1 hδ₁))
  obtain ⟨C, hC⟩ := exists_isClosing h₀ S
  obtain ⟨X, hX⟩ := exists_agreeOn_isClosing hC (hasRays_tangle G) he
  refine ⟨c, d, he, X, fun u hu x => ?_, fun z ⟨S', hS, hz⟩ P hP => ?_⟩
  · rw [sub_zero, one_mul, zero_add, ← hC.mem_iff]
    exact hX.mem_iff _ (mem_univ _)
  obtain ⟨C', hC'⟩ := exists_isClosing h₀ S'
  obtain ⟨X', hX'⟩ := exists_agreeOn_isClosing hC' (hasRays_tangle G) he
  obtain ⟨δ, hδ, hb'⟩ := S'.bottom'
  obtain ⟨δ', hδ', ht'⟩ := S'.top'
  obtain ⟨E, hE, r, u, hu, hF, hEr⟩ := exists_isPart_of_isShownBy hP S' hC' z hz
    ((lt_mem_nhds (sub_lt_self 1 hδ')).mono ht') he
  have h1 := hEr.change_left (a' := 0) (hC'.agreeOn_cylinder (I := Iio (max u δ)) isOpen_Iio h₀
    (.refl _) fun τ hτ => (lt_max_iff.1 hτ).elim (hF τ) (hb' τ)) (hu.trans_le (le_max_left _ _))
    (hδ.trans_le (le_max_right _ _)) one_pos
  exact hP.congr he z (isotopicB_of_isClosing hS hC hC' hX hX').symm
    (hP.congr he z (h1.isotopicB (isPart_of_agreeOn hX')) hE)

end FurtherTheorems.TangleCobordism
