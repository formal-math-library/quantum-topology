/-
The geometry of a birth of a pair of critical points on a component of a link: the link after
the birth is joined by families of Morse links to a link with a straight piece and an inserted
zigzag.
-/
import Canon.Lemmas.Kontsevich.Link.Hybrid
import Canon.Lemmas.Kontsevich.Link.Straighten
import Canon.Lemmas.Kontsevich.Link.Insert
import Canon.Lemmas.Kontsevich.Link.WindowMatch
import Canon.Lemmas.Kontsevich.Link.FoldWindow
import Canon.Lemmas.Kontsevich.Link.BirthCount
import Canon.Lemmas.Kontsevich.Invariance.BirthGeometry

/-!
# The geometry of a birth, for links

Let a smooth family `F` of links have a simple birth of a pair of critical points of the height
on the component `i` at the time `e`, the other links near `e` being Morse links.  For a time
`u` on the side of the pair and a time `v` on the other side,
`Kontsevich.LinkInvariance.exists_birth_geometry` joins `F v` by steps (families of Morse links
with pairwise different critical values off finitely many times) to a Morse link `L` whose
component `i` is straight near a parameter `s₁`, and joins `F u` by steps to the links obtained
from `L` by inserting a zigzag of any small size at `s₁`.

The chain is that of the knot case on the component `i`, the other components standing still:
the window of the birth (`exists_isFoldWindow`); the hybrid link (`exists_hybrid`); the
straightening in the window (`exists_straight`); the zigzags in the straight piece
(`exists_insert`); the size and the place of the zigzag whose critical points are those of `F u`
(`Invariance.exists_size_place`); and the step between the hybrid link and the link with that
zigzag (`morseStep_of_same_pattern`).

## Main results

* `morseJoined_of_same_side`: the links of one side of a birth are joined by steps.
* `exists_birth_geometry`: the geometry of a birth.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance (ZigzagProfile)

variable {k : ℕ}

/-! ### Links of one side of a birth -/

/-- Two links of the family on the same side of the time of a birth or death, in an interval of
times in which the other links are Morse links, are joined by steps. -/
theorem morseJoined_of_same_side {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {e ρ : ℝ}
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    {w₁ w₂ : ℝ} (h₁ : w₁ ∈ Icc (e - ρ) (e + ρ)) (h₂ : w₂ ∈ Icc (e - ρ) (e + ρ))
    (h : 0 < (w₁ - e) * (w₂ - e)) : MorseJoined (F w₁) (F w₂) := by
  have step : ∀ a b : ℝ, a ∈ Icc (e - ρ) (e + ρ) → b ∈ Icc (e - ρ) (e + ρ) →
      0 < (a - e) * (b - e) → a ≤ b → MorseStep (F a) (F b) := by
    intro a b ha hb hab hle
    have hne : ∀ u ∈ Icc a b, u ≠ e := by
      intro u hu hue
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hab with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith [hu.1]
      · linarith [hu.2]
    have hmem : ∀ u ∈ Icc a b, u ∈ Icc (e - ρ) (e + ρ) :=
      fun u hu => ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    exact ⟨F, a, b, S, hF, hle, rfl, rfl, fun u hu => hM u (hmem u hu) (hne u hu),
      fun u hu huS => hS u (hmem u hu) (hne u hu) huS⟩
  rcases le_total w₁ w₂ with hle | hle
  · exact (step w₁ w₂ h₁ h₂ h hle).joined
  · exact (step w₂ w₁ h₂ h₁ (by rwa [mul_comm]) hle).joined.symm

/-! ### The geometry of a birth -/

/-- **The geometry of a birth.**  Let `u` be a time on the side of the pair and `v` a time on
the other side of a birth on the component `i` in a smooth family of links that are Morse links
off the time of the birth.  Then `F v` is joined by steps to a Morse link `L` whose component
`i` is straight near a parameter `s₁`, in a direction that is not horizontal, ascends or
descends with the third derivative of the height at the birth and is not vertical; the height
of `s₁` is not a critical value of `L`; for every small size there is a Morse link, `L` with a
zigzag of that size inserted at `s₁`, that is joined by steps to `F u`; and `F u` has two
critical points more than `F v` on the component `i` and as many on the others. -/
theorem exists_birth_geometry {F : ℝ → Link3 k} (hF : IsSmoothFamily F) {e : ℝ} {i : Fin k}
    {s₀ ρ : ℝ} (hbd : IsBirthDeathAt F e i s₀) (hρ : 0 < ρ)
    (hM : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → (F w).IsMorse) (S : Finset ℝ)
    (hS : ∀ w ∈ Icc (e - ρ) (e + ρ), w ≠ e → w ∉ S → HasDistinctCriticalValues (F w))
    (Z : ZigzagProfile) {u v : ℝ} (hu : u ∈ Icc (e - ρ) (e + ρ))
    (hv : v ∈ Icc (e - ρ) (e + ρ)) (hub : (u - e) * birthSign F e i s₀ < 0)
    (hvb : 0 < (v - e) * birthSign F e i s₀) :
    ∃ (L : Link3 k) (s₁ ρ' εs : ℝ) (V : EuclideanSpace ℝ (Fin 3)), L.IsMorse ∧
      MorseJoined (F v) L ∧ 0 < εs ∧ 0 < ρ' ∧
      (∀ s, |s - s₁| ≤ ρ' → L i s = L i s₁ + (s - s₁) • V) ∧
      0 < iteratedDeriv 3 ((F e).height i) s₀ * V 2 ∧ (V 0 ≠ 0 ∨ V 1 ≠ 0) ∧
      (∀ j x, deriv (L.height j) x = 0 → L.height j x ≠ L.height i s₁) ∧
      (∀ ε, 0 < ε → ε ≤ εs →
        ∃ L' : Link3 k, IsInsert Z.toFun L i s₁ ε L' ∧ L'.IsMorse ∧ MorseJoined (F u) L') ∧
      numCritical (F u) i = numCritical (F v) i + 2 ∧
      ∀ j, j ≠ i → numCritical (F u) j = numCritical (F v) j := by
  obtain ⟨r, ρ₁, ν₀, ν₁, d, c, η, hW⟩ := exists_isFoldWindow hF hbd
  obtain ⟨ρ₂, hρ₂, hρ₂₁, -, hHyb⟩ := exists_hybrid hF hbd hW hρ hM S hS
  have hWf := hW.fold
  have hr := hWf.r_pos
  have hd := hWf.d_pos
  have hve : v ≠ e := by
    rintro rfl
    simp at hvb
  have hue : u ≠ e := by
    rintro rfl
    simp at hub
  -- a time `v'` on the side of `v`, near `e` and off `S`
  obtain ⟨v', hv'mem, hv'side, hv'near, hv'S⟩ :=
    Invariance.exists_near_same_side hv hve hρ₂ S
  have hv'bs : 0 < (v' - e) * birthSign F e i s₀ :=
    Invariance.mul_pos_of_mul_pos_of_mul_pos hv'side hvb
  have hv'ne : v' ≠ e := by
    rintro rfl
    simp at hv'bs
  have hv'ρ₁ : |v' - e| ≤ ρ₁ := hv'near.le.trans hρ₂₁
  have hvv' : MorseJoined (F v) (F v') :=
    morseJoined_of_same_side hF hM S hS hv hv'mem (by rwa [mul_comm])
  have hv'M := hM v' hv'mem hv'ne
  have hv'S' := hS v' hv'mem hv'ne hv'S
  -- the straightened link
  have hBase : IsWindowBase (F v') i s₀ r d ((F e).height i s₀) η :=
    ⟨⟨hWf.r_pos, hWf.r_lt, hWf.d_pos, hWf.sep v' hv'ρ₁, hWf.level_out v' hv'ρ₁⟩,
      hW.sep_other v' hv'ρ₁, hW.level_other v' hv'ρ₁⟩
  obtain ⟨K, ρK, V, hρK, hρKr, hstepK, hKM, hKS, hKstr, hKmod, hKh⟩ :=
    exists_straight hBase hv'M hv'S' (ν₀ := ν₀) (ν₁ := ν₁)
      (σ := iteratedDeriv 3 ((F e).height i) s₀)
      (fun s hs => lt_of_lt_of_le hWf.c_pos (hWf.graph v' hv'ρ₁ s hs))
      (hWf.nopair v' hv'ρ₁ hv'bs)
      (fun s hs => lt_trans (hWf.level_in v' hv'ρ₁ s hs) (half_lt_self hWf.η_pos))
      (κ := d / 8) (by positivity)
  -- the zigzags in the straight piece
  have hBaseK : IsWindowBase K i s₀ r (d - d / 8) ((F e).height i s₀) η :=
    hBase.of_modif hKmod (by linarith only [hd])
  obtain ⟨ε₀, hε₀, hε₀ρ, hIns⟩ :=
    exists_insert Z hBaseK hKM hKS hρK hρKr hKstr hKmod.modif.graph hKh hKmod.modif.level
      (κ := d / 8) (by positivity)
  -- a time `u'` on the side of `u`, so near `e` that its zigzag fits
  have hQP : 0 < Z.xQ - Z.xP := sub_pos.2 Z.xP_lt_xQ
  have hQP2 : Z.xQ - Z.xP < 2 := by linarith only [Z.neg_one_lt_xP, Z.xQ_lt_one]
  have hδ : 0 < ε₀ * (Z.xQ - Z.xP) / 4 := by positivity
  have hδε : ε₀ * (Z.xQ - Z.xP) / 4 < ε₀ / 2 := by nlinarith only [hε₀, hQP2]
  obtain ⟨ρs, hρs, hshr⟩ := hWf.shrink _ hδ
  obtain ⟨u', hu'mem, hu'side, hu'near, -⟩ :=
    Invariance.exists_near_same_side hu hue (lt_min hρ₂ hρs) ∅
  have hu'bs : (u' - e) * birthSign F e i s₀ < 0 := by
    have h1 : 0 < (u' - e) * -birthSign F e i s₀ :=
      Invariance.mul_pos_of_mul_pos_of_mul_pos hu'side (by linarith only [hub])
    linarith only [h1]
  have hu'ρ₂ : |u' - e| < ρ₂ := lt_of_lt_of_le hu'near (min_le_left _ _)
  have hu'ρ₁ : |u' - e| ≤ ρ₁ := hu'ρ₂.le.trans hρ₂₁
  have huu' : MorseJoined (F u) (F u') :=
    morseJoined_of_same_side hF hM S hS hu hu'mem (by rwa [mul_comm])
  obtain ⟨x₁, x₂, hpat⟩ := hWf.pair u' hu'ρ₁ hu'bs
  have hx₁w : |x₁ - s₀| ≤ r :=
    abs_le.2 ⟨by linarith only [hpat.1], by linarith only [hpat.2.1, hpat.2.2.1]⟩
  have hx₂w : |x₂ - s₀| ≤ r :=
    abs_le.2 ⟨by linarith only [hpat.1, hpat.2.1], by linarith only [hpat.2.2.1]⟩
  have hx₁δ : |x₁ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4 :=
    hshr u' (hu'near.le.trans (min_le_right _ _)) x₁ hx₁w hpat.2.2.2.1
  have hx₂δ : |x₂ - s₀| < ε₀ * (Z.xQ - Z.xP) / 4 :=
    hshr u' (hu'near.le.trans (min_le_right _ _)) x₂ hx₂w hpat.2.2.2.2.1
  -- the hybrid link
  obtain ⟨K₁, hstep₁, hK₁M, hK₁S, hK₁mod, hK₁in, hK₁col⟩ :=
    hHyb u' v' hu'ρ₂ hv'near hu'bs hv'bs
  have hpat₁ : Invariance.HasZigzagPattern (K₁.component i) s₀ r
      (iteratedDeriv 3 ((F e).height i) s₀) x₁ x₂ :=
    hpat.of_eq_inner hK₁in hK₁col (by linarith only [hx₁δ, hδε, hε₀ρ, hρKr, hr, hε₀])
      (by linarith only [hx₂δ, hδε, hε₀ρ, hρKr, hr, hε₀])
  -- the size and the place of the zigzag
  obtain ⟨εs, s₁, hεs, hεs₀, hs₁, e1, e2⟩ := Invariance.exists_size_place Z hpat.2.1 hx₁δ hx₂δ
  obtain ⟨⟨K₂, hK₂⟩, hprop₂, hfam₂⟩ := hIns s₁ εs hεs (by linarith only [hεs₀, hε₀]) hs₁
  obtain ⟨hK₂M, -, hK₂mod, hK₂pat⟩ := hprop₂ K₂ hK₂
  rw [e1, e2] at hK₂pat
  -- the segment between the hybrid link and the link with the zigzag
  have hseg : MorseStep K₁ K₂ :=
    morseStep_of_same_pattern hBase hK₁mod (hKmod.trans hK₂mod) (by linarith only [hd]) hK₁M
      hK₂M (hK₁S hv'S') hpat₁ hK₂pat
  -- the assembly
  have hs₁ρ : |s₁ - s₀| ≤ ρK := by linarith only [hs₁, hε₀ρ, hε₀]
  have hs₁r : |s₁ - s₀| ≤ r := by linarith only [hs₁ρ, hρKr, hr]
  have hcount := numCritical_eq_add_two_of_hybrid hW hu'ρ₁ hv'ρ₁ hu'bs hv'bs hv'M hstep₁.joined
    hK₁mod hK₁in hK₁col
  refine ⟨K, s₁, ρK - |s₁ - s₀|, εs, V, hKM, hvv'.trans hstepK.joined, hεs,
    by linarith only [hs₁, hε₀ρ, hε₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : |s - s₀| ≤ ρK := by
      have h2 : |s - s₀| ≤ |s - s₁| + |s₁ - s₀| := by
        have : s - s₀ = (s - s₁) + (s₁ - s₀) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith only [h2, hs]
    rw [hKstr s h1, hKstr s₁ hs₁ρ, add_assoc, ← add_smul]
    congr 2
    ring
  · have h1 := hKh s₀ (by simpa using hr.le)
    have h2 : deriv (K.height i) s₀ = V 2 :=
      Invariance.deriv_coord_of_straight (K := K.component i) hρK hKstr 2
    rwa [h2] at h1
  · have h1 := hKmod.modif.graph s₀ (by simpa using hr.le)
    rw [Invariance.deriv_coord_of_straight (K := K.component i) hρK hKstr 0,
      Invariance.deriv_coord_of_straight (K := K.component i) hρK hKstr 1] at h1
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h1
    simp at h1
  · intro j x h0 heq
    have h3 : |K.height i s₁ - (F e).height i s₀| < η := hKmod.modif.level s₁ hs₁r
    by_cases hj : j = i
    · subst hj
      have hk : ∀ n : ℤ, r < |x + n * (2 * Real.pi) - s₀| := by
        intro n
        by_contra hle
        have h1 := hKh (x + n * (2 * Real.pi)) (not_lt.1 hle)
        have hp : deriv (K.height j) (x + n * (2 * Real.pi)) = deriv (K.height j) x :=
          (Invariance.periodic_deriv_height (K.component j)).int_mul n x
        rw [hp, h0, mul_zero] at h1
        exact lt_irrefl _ h1
      have h2 : η ≤ |K.height j x - (F e).height j s₀| := hBaseK.base.level x hk h0
      rw [heq] at h2
      linarith only [h2, h3]
    · have h2 := hBaseK.level_other j hj x h0
      rw [heq] at h2
      linarith only [h2, h3]
  · intro ε hε hεle
    obtain ⟨⟨K', hK'⟩, hprop, -⟩ := hIns s₁ ε hε (by linarith only [hεle, hεs₀, hε₀]) hs₁
    exact ⟨K', hK', (hprop K' hK').1, ((huu'.trans hstep₁.joined).trans hseg.joined).trans
      (hfam₂ ε K' K₂ hε hεle hK' hK₂).joined.symm⟩
  · rw [huu'.numCritical_eq i, hvv'.numCritical_eq i]
    exact hcount.1
  · intro j hj
    rw [huu'.numCritical_eq j, hvv'.numCritical_eq j]
    exact hcount.2 j hj

end LinkInvariance

end Kontsevich

end
