/-
Chains of framings on intervals, which carry orientations along a family of maps.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Chains of framings

The sign of transport along a family of linear maps is read from a subdivision of the unit
interval and a border on each of its parts.  Here the same data are built part by part, on any
interval, so that they can be cut at every point and joined.

## Main definitions

* `SingularInstanton.FramesOn`: a border frames the maps of an interval continuously.
* `SingularInstanton.FramingChain`: the chains, with their signs.

## Main results

* `SingularInstanton.transportSign_iff_framingChain`: transport is a chain on the unit interval.
* `SingularInstanton.FramingChain.trans`, `SingularInstanton.FramingChain.split`: chains are
  joined and cut.
-/

open Set

namespace SingularInstanton

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

/-- The border `g` frames the maps `D t` with `a ≤ t ≤ b`, and the solutions of its extended
equations depend continuously on `t`. -/
def FramesOn (D : ℝ → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) (a b : ℝ)
    (g : Border U T) : Prop :=
  (∀ t ∈ Icc a b, g.IsFraming (D t) U0 T0 Q0) ∧ ∀ w ∈ T0, ∀ y : Fin g.n → ℝ,
    ContinuousOn (fun t => (Border.solve (D t) U0 g.ψ g.Q g.M (w, y)).2) (Icc a b) ∧
      ∀ q ∈ Q0,
        ContinuousOn (fun t => q (Border.solve (D t) U0 g.ψ g.Q g.M (w, y)).1) (Icc a b)

/-- A chain of framings from the border `f₀` of the map `D a` to the border `f₁` of `D b`, with
the sign that it gives: one framing of all the maps, or a framing of the maps up to some point,
followed by a chain from there. -/
inductive FramingChain (D : ℝ → U → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ)) :
    ℝ → ℝ → Border U T → Border U T → ℤ → Prop
  | single {a b : ℝ} {f₀ f₁ g : Border U T} (hab : a < b) (hg : FramesOn D U0 T0 Q0 a b g) :
    FramingChain D U0 T0 Q0 a b f₀ f₁
      (relSign (D a) U0 T0 Q0 f₀ g * relSign (D b) U0 T0 Q0 g f₁)
  | cons {a b c : ℝ} {f₀ f₁ g : Border U T} {s : ℤ} (hab : a < b)
    (hg : FramesOn D U0 T0 Q0 a b g) (h : FramingChain D U0 T0 Q0 b c g f₁ s) :
    FramingChain D U0 T0 Q0 a c f₀ f₁ (relSign (D a) U0 T0 Q0 f₀ g * s)

section

variable {D : ℝ → U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {a b c : ℝ}
  {f₀ f₁ g : Border U T} {s : ℤ}

/-- A framing of the maps of an interval frames those of a smaller one. -/
theorem FramesOn.mono {a' b' : ℝ} (h : FramesOn D U0 T0 Q0 a b g) (ha : a ≤ a') (hb : b' ≤ b) :
    FramesOn D U0 T0 Q0 a' b' g :=
  ⟨fun t ht => h.1 t (Icc_subset_Icc ha hb ht), fun w hw y =>
    ⟨((h.2 w hw y).1).mono (Icc_subset_Icc ha hb),
      fun q hq => ((h.2 w hw y).2 q hq).mono (Icc_subset_Icc ha hb)⟩⟩

/-- A chain lives on an interval. -/
theorem FramingChain.lt (h : FramingChain D U0 T0 Q0 a b f₀ f₁ s) : a < b := by
  induction h with
  | single hab _ => exact hab
  | cons hab _ _ ih => exact hab.trans ih

/-- A chain is a subdivision with a border on each part. -/
theorem FramingChain.exists_subdivision (h : FramingChain D U0 T0 Q0 a b f₀ f₁ s) :
    ∃ (N : ℕ) (r : Fin (N + 2) → ℝ) (g : Fin (N + 1) → Border U T),
      r 0 = a ∧ r (Fin.last (N + 1)) = b ∧ StrictMono r ∧
        (∀ i : Fin (N + 1), FramesOn D U0 T0 Q0 (r i.castSucc) (r i.succ) (g i)) ∧
        relSign (D a) U0 T0 Q0 f₀ (g 0) *
          (∏ i : Fin N, relSign (D (r i.succ.castSucc)) U0 T0 Q0 (g i.castSucc) (g i.succ)) *
          relSign (D b) U0 T0 Q0 (g (Fin.last N)) f₁ = s := by
  induction h with
  | @single a b f₀ f₁ g hab hg =>
    refine ⟨0, ![a, b], fun _ => g, rfl, rfl, ?_, fun i => ?_, by simp⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact hab
    · fin_cases i
      exact hg
  | @cons a b c f₀ f₁ g s hab hg _ ih =>
    obtain ⟨N, r, k, h0, h1, hm, hk, rfl⟩ := ih
    refine ⟨N + 1, Fin.cons a r, Fin.cons g k, rfl, ?_, ?_, fun i => ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, h1]
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [h0] using hab
      · simpa using hm (Fin.castSucc_lt_succ (i := i))
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [h0] using hg
      · simpa using hk i
    · rw [Fin.prod_univ_succ, ← Fin.succ_last]
      simp only [← Fin.succ_castSucc, Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, h0]
      ring

/-- A subdivision with a border on each part is a chain. -/
theorem framingChain_of_subdivision {N : ℕ} {r : Fin (N + 2) → ℝ} {g : Fin (N + 1) → Border U T}
    (hm : StrictMono r)
    (hg : ∀ i : Fin (N + 1), FramesOn D U0 T0 Q0 (r i.castSucc) (r i.succ) (g i)) :
    FramingChain D U0 T0 Q0 (r 0) (r (Fin.last (N + 1))) f₀ f₁
      (relSign (D (r 0)) U0 T0 Q0 f₀ (g 0) *
        (∏ i : Fin N, relSign (D (r i.succ.castSucc)) U0 T0 Q0 (g i.castSucc) (g i.succ)) *
        relSign (D (r (Fin.last (N + 1)))) U0 T0 Q0 (g (Fin.last N)) f₁) := by
  induction N generalizing f₀ with
  | zero => simpa using FramingChain.single (hm Fin.zero_lt_one) (hg 0)
  | succ N ih =>
    have h := ih (f₀ := g 0) (r := fun i => r i.succ) (g := fun i => g i.succ)
      (fun i j hij => hm (Fin.succ_lt_succ_iff.2 hij)) fun i => hg i.succ
    have := FramingChain.cons (f₀ := f₀) (hm Fin.zero_lt_one) (hg 0) h
    rw [Fin.prod_univ_succ, ← Fin.succ_last (N + 1), ← Fin.succ_last N]
    simpa only [Fin.castSucc_zero, ← Fin.succ_castSucc, ← Fin.succ_last, mul_assoc] using this

/-- **Transport is a chain** on the unit interval. -/
theorem transportSign_iff_framingChain :
    TransportSign D U0 T0 Q0 f₀ f₁ s ↔
      (∀ t ∈ Icc (0 : ℝ) 1, IsLinearOn (D t) U0 T0) ∧ FramingChain D U0 T0 Q0 0 1 f₀ f₁ s := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨N, r, g, h0, h1, hm, hf, hc, rfl⟩
    have := framingChain_of_subdivision (f₀ := f₀) (f₁ := f₁) hm fun i => ⟨hf i, hc i⟩
    rwa [h0, h1] at this
  · obtain ⟨N, r, g, h0, h1, hm, hg, hs⟩ := h.exists_subdivision
    exact ⟨N, r, g, h0, h1, hm, fun i => (hg i).1, fun i => (hg i).2, hs⟩

end

variable {D : ℝ → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {a b c : ℝ} {f₀ f₁ g k : Border U T} {s s' : ℤ}

/-- The first framing of a chain is exchanged for another. -/
theorem FramingChain.change_left (hD : IsLinearMap ℝ fun u : U0 => D a u)
    (h : FramingChain D (U0 : Set U) T0 Q0 a b g f₁ s) (hk : k.IsFraming (D a) U0 T0 Q0)
    (hg : g.IsFraming (D a) U0 T0 Q0) :
    FramingChain D (U0 : Set U) T0 Q0 a b k f₁ (relSign (D a) (U0 : Set U) T0 Q0 k g * s) := by
  have key : ∀ {l : Border U T}, l.IsFraming (D a) U0 T0 Q0 →
      relSign (D a) (U0 : Set U) T0 Q0 k g * relSign (D a) (U0 : Set U) T0 Q0 g l =
        relSign (D a) (U0 : Set U) T0 Q0 k l := fun hl =>
    relSign_mul hD hk hg hl (hk.index_eq hD hg) (hg.index_eq hD hl)
  cases h with
  | single hab hl =>
    rw [← mul_assoc, key (hl.1 a ⟨le_rfl, hab.le⟩)]
    exact .single hab hl
  | cons hab hl h =>
    rw [← mul_assoc, key (hl.1 a ⟨le_rfl, hab.le⟩)]
    exact .cons hab hl h

/-- The last framing of a chain is exchanged for another. -/
theorem FramingChain.change_right (hD : IsLinearMap ℝ fun u : U0 => D b u)
    (h : FramingChain D (U0 : Set U) T0 Q0 a b f₀ g s) (hk : k.IsFraming (D b) U0 T0 Q0)
    (hg : g.IsFraming (D b) U0 T0 Q0) :
    FramingChain D (U0 : Set U) T0 Q0 a b f₀ k (s * relSign (D b) (U0 : Set U) T0 Q0 g k) := by
  induction h with
  | single hab hl =>
    have hb := hl.1 _ ⟨hab.le, le_rfl⟩
    rw [mul_assoc, relSign_mul hD hb hg hk (hb.index_eq hD hg) (hg.index_eq hD hk)]
    exact .single hab hl
  | cons hab hl _ ih =>
    rw [mul_assoc]
    exact .cons hab hl (ih hD hk hg)

/-- **Chains are joined** at a common framing. -/
theorem FramingChain.trans (hD : ∀ t ∈ Icc a c, IsLinearMap ℝ fun u : U0 => D t u)
    (h : FramingChain D (U0 : Set U) T0 Q0 a b f₀ g s)
    (h' : FramingChain D (U0 : Set U) T0 Q0 b c g f₁ s') (hg : g.IsFraming (D b) U0 T0 Q0) :
    FramingChain D (U0 : Set U) T0 Q0 a c f₀ f₁ (s * s') := by
  induction h with
  | single hab hl =>
    rw [mul_assoc]
    exact .cons hab hl (h'.change_left (hD _ ⟨hab.le, h'.lt.le⟩) (hl.1 _ ⟨hab.le, le_rfl⟩) hg)
  | cons hab hl h ih =>
    rw [mul_assoc]
    exact .cons hab hl (ih (fun t ht => hD t ⟨hab.le.trans ht.1, ht.2⟩) h' hg)

/-- **Chains are cut** at every point. -/
theorem FramingChain.split (hD : ∀ t ∈ Icc a c, IsLinearMap ℝ fun u : U0 => D t u)
    (h : FramingChain D (U0 : Set U) T0 Q0 a c f₀ f₁ s) (hab : a < b) (hbc : b < c) :
    ∃ g s₁ s₂, g.IsFraming (D b) U0 T0 Q0 ∧ FramingChain D (U0 : Set U) T0 Q0 a b f₀ g s₁ ∧
      FramingChain D (U0 : Set U) T0 Q0 b c g f₁ s₂ ∧ s₁ * s₂ = s := by
  have self : ∀ {l : Border U T}, l.IsFraming (D b) U0 T0 Q0 →
      relSign (D b) (U0 : Set U) T0 Q0 l l = 1 := fun hl =>
    relSign_self hl U0.zero_mem T0.zero_mem (hD b ⟨hab.le, hbc.le⟩).map_zero
  induction h with
  | @single a c f₀ f₁ g hac hg =>
    have hb := hg.1 b ⟨hab.le, hbc.le⟩
    exact ⟨g, _, _, hb, .single hab (hg.mono le_rfl hbc.le), .single hbc (hg.mono hab.le le_rfl),
      by rw [self hb]; ring⟩
  | @cons a e c f₀ f₁ g s hae hg h ih =>
    rcases lt_trichotomy b e with hbe | rfl | heb
    · have hb := hg.1 b ⟨hab.le, hbe.le⟩
      exact ⟨g, _, _, hb, .single hab (hg.mono le_rfl hbe.le),
        .cons hbe (hg.mono hab.le le_rfl) h, by rw [self hb]; ring⟩
    · have hb := hg.1 b ⟨hab.le, le_rfl⟩
      exact ⟨g, _, _, hb, .single hab hg, h, by rw [self hb]; ring⟩
    · obtain ⟨k, s₁, s₂, hk, h₁, h₂, rfl⟩ :=
        ih (fun t ht => hD t ⟨hae.le.trans ht.1, ht.2⟩) heb hbc
      exact ⟨k, _, s₂, hk, .cons hae hg h₁, h₂, by ring⟩

end SingularInstanton
