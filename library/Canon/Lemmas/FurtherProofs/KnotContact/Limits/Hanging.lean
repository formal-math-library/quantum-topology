/-
Limits of discs of one word: discs, and buildings with one disc hanging.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ClassLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.JointWord
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Limit discs and hanging discs

Discs of one word whose limit does not break converge to a disc of this word.  If the limit breaks
at one puncture into two rigid discs, they run to a building with one disc hanging.

## Main results

* `KnotContact.DiscKind.IsRealised.exists_hasDiscs`: classes have discs.
* `KnotContact.DiscKind.HasDiscs.exists_tendsto`: limit discs.
* `KnotContact.DiscKind.HasDiscs.exists_hanging`: hanging discs.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {w : ChordWord Y} {m : ℤ}
  {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- Classes have discs. -/
theorem IsRealised.exists_hasDiscs (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (v : ℕ → 𝒟.Moduli a w m) : ∃ (k : ℕ) (b : ℕ → Fin k → ℝ) (e : Fin k → Y) (u : ℕ → ℂ → Phase),
      𝒟.HasDiscs T L R V x y v b e u := by
  have hv n : ∃ U : 𝒟.maps a w m, MapModuli.mk _ U = v n := Quotient.exists_rep (v n)
  choose U hU using hv
  obtain ⟨D, β, -, -, rfl, -⟩ := (U 0).2
  choose b u A hb hu hz hA using fun n => h𝒟.mem_maps_iff.1 (U n).2
  exact ⟨_, b, _, u, hb, hu, fun n => ⟨U n, hU n, hz n⟩⟩

/-- **Limit discs.**  Discs that converge without breaking have a limit of their word. -/
theorem HasDiscs.exists_tendsto (hv : 𝒟.HasDiscs T L R V x y v b e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (s : StarLimit 𝒯 L R V (fun _ => T) b u (x a) fun j => y (e j)) (hs : s.broken = ∅)
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r)) :
    ∃ q, Tendsto (fun n => v (s.index n)) atTop (𝓝 q) := by
  obtain ⟨r, hr, hsT⟩ := htop
  have hi i : i ∉ s.broken := by simp [hs]
  -- the letters of the limit disc
  choose f hf hf' using fun i => s.tendstoStar.existsUnique i (hi i)
  have hchord : s.chord = fun i => y (e (f i)) := funext fun i => by
    have := s.chord_source (f i) (hi _)
    rwa [hf] at this
  obtain ⟨A, A', hA, -, hw⟩ := hv.exists_words h h𝒟 s fun i => Fintype.orderIsoFinOfCardEq _ rfl
  obtain ⟨hw, hm⟩ := hw (fun i => chordLetter (e (f i))) 0 (fun i h => absurd h (hi i))
    fun j _ => ⟨rfl, by rw [← hf' _ j rfl]⟩
  -- the limit disc is one of the kind
  have hdisc := s.isEndDisc
  rw [hchord] at hA hdisc
  obtain ⟨D, hD, -, hDz, β, hβ, hβw⟩ :=
    h𝒟.exists_disc_hasArcs h.toIsSetting s.mem_target hr hsT s.strictMono_point hdisc hA
  have hmem : 𝒟.map D ∈ 𝒟.maps a w m :=
    ⟨D, β, hD, by simpa [hm] using hβ, hw.trans hβw.symm, rfl⟩
  -- the discs of the sequence are near it up to symmetries
  obtain ⟨g, hg, hg'⟩ := h𝒟.hasScalings.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hr
    hsT (one_mem _)
  choose U hU hUz using hv.exists_eq
  refine ⟨MapModuli.mk _ ⟨𝒟.map D, hmem⟩, tendsto_mk_of_isNearMap fun ε hε => ?_⟩
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz (D := 𝒟.map D) (g := 1)
    (by simp) hr.ne' (by simpa using hDz) (f := fun n => g n) (by simpa using hg')
    (E := fun _ => 𝒟.map D) (h := fun _ => 1) (r' := fun _ => 1) (fun i h => absurd h (hi i))
    (f' := 0) (fun i h => absurd h (hi i)) hε
  filter_upwards [h1] with n ⟨k, hk, hkD, _⟩
  refine ⟨⟨_, (h𝒟.move_mem_maps_iff h hT (U _).2 k (hg n)).2 hk⟩, ?_, hkD⟩
  rw [← hU]
  exact (MapModuli.mk_eq_mk.2 ⟨k, g n, hg n, rfl⟩).symm

/-- **Hanging discs.**  Discs that break at one puncture run to a building with one disc hanging, if
the two limit discs are rigid. -/
theorem HasDiscs.exists_hanging (hv : 𝒟.HasDiscs T L R V x y v b e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ y y)
    (h₀ : 𝒟₀.scalings = Units.posSubgroup ℝ) {degX : X → ℤ} {deg : Y → ℤ} {r r₀ : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr₀ : ∀ D, 𝒟₀.IsRigid D ↔ deg (𝒟₀.top D) = ∑ i, deg (𝒟₀.chord D i) + r₀)
    (s : StarLimit 𝒯 L R V (fun _ => T) b u (x a) fun j => y (e j)) {i : Fin s.arity}
    (hs : s.broken = {i}) (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r))
    (hlow : ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T₀.scale r)) {e₁ : Fin s.arity → Y}
    (he₁ : ∀ j, s.chord j = y (e₁ j)) (hdeg : degX a = ∑ j, deg (e₁ j) + r)
    (hdeg₀ : deg (e₁ i) = ∑ j with s.source j = i, deg (e j) + r₀) (C : 𝒟.Count) (C₀ : 𝒟₀.Count) :
    ∃ t : C.Hanging C₀ a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ hangingNhd t ε := by
  obtain ⟨q, hq, hqT⟩ := htop
  obtain ⟨q₀, hq₀, hqT₀⟩ := hlow
  have hi : i ∈ s.broken := by simp [hs]
  have hi' {j} (hj : j ∈ s.broken) : j = i := by simpa [hs] using hj
  let σ (i) := Fintype.orderIsoFinOfCardEq {j // s.source j = i} rfl
  obtain ⟨A, A', hA, hA', hw⟩ := hv.exists_words h h𝒟 s σ
  obtain ⟨hb, hcl⟩ := hA' i hi
  have hdisc := s.isEndDisc
  have hchord : s.chord = fun j => y (e₁ j) := funext he₁
  rw [hchord] at hA hdisc
  -- the counted upper disc
  obtain ⟨i₁, g₁, s₁, hs₁, hg₁, hfib₁, hdata₁, hmap₁⟩ :=
    h𝒟.exists_index h hT hr C s.mem_target hq hqT s.strictMono_point hdeg hdisc hA
  have key₁ {k' : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y} {β'}
      (h1 : (⟨k', b', c', β'⟩ : BoundaryList Y) =
          ⟨_, fun j => (s.point j - g₁ 0 0 * g₁ 0 1) / g₁ 0 0 ^ 2, e₁,
            fun j => ofAdd (A j 0, A j 1)⟩) :
      ∃ j, c' j = e₁ i ∧ b' j = (s.point i - g₁ 0 0 * g₁ 0 1) / g₁ 0 0 ^ 2 ∧
        ∀ z, substWord β' (Function.update (fun l => chordLetter (c' l)) j z) =
          substWord (fun j => ofAdd (A j 0, A j 1))
            (Function.update (fun l => chordLetter (e₁ l)) i z) := by
    cases h1
    exact ⟨i, rfl, rfl, fun z => rfl⟩
  obtain ⟨j₁, hj₁, hpoint, hword⟩ := key₁ hdata₁
  -- the counted lower disc
  obtain ⟨hT', hdisc'⟩ := s.isEndDisc_lower i hi
  have hdisc' := hdisc'.comp_equiv (σ i).toEquiv
  rw [he₁ i, ← hj₁] at hdisc' hcl
  have hdeg' : deg (𝒟.chord (C.disc i₁) j₁) = ∑ l, deg (e (σ i l)) + r₀ := by
    rw [hj₁, hdeg₀, Finset.sum_subtype _ (p := fun j => s.source j = i) (by simp),
      ← (σ i).toEquiv.sum_comp]
    rfl
  obtain ⟨i₂, g₂, s₂, hs₂, hg₂, hfib₂, hdata₂, hmap₂⟩ :=
    h𝒟₀.exists_index h hT₀ hr₀ C₀ hT' hq₀ hqT₀ hb hdeg' hdisc' hcl
  have key₂ {k' k : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y} {β'} {b : Fin k → ℝ} {c : Fin k → Y} {β}
      (h1 : (⟨k', b', c', β'⟩ : BoundaryList Y) = ⟨k, b, c, β⟩) :
      alternatingWord β' c' = alternatingWord β c := by
    cases h1
    rfl
  -- the word of the building
  obtain ⟨hw, hm⟩ := hw (Function.update (fun l => chordLetter (e₁ l)) i (C₀.toDiscCount.word i₂))
    (Pi.single i (C₀.fibre i₂)) (fun j hj => by
      obtain rfl := hi' hj
      simp only [Pi.single_eq_same, Function.update_self]
      exact ⟨hfib₂, key₂ hdata₂⟩) fun j hj => by
      have hj' : s.source j ≠ i := fun h => hj (h ▸ hi)
      have h1 := (he₁ _).symm.trans (s.chord_source j hj)
      rw [Pi.single_eq_of_ne hj', Function.update_of_ne hj', h𝒟.injective.2 h1]
      exact ⟨rfl, rfl⟩
  refine ⟨⟨⟨i₁, j₁, i₂⟩, (hword _).trans hw.symm, ?_⟩, fun ε hε => ?_⟩
  · rw [hm, Finset.sum_pi_single']
    simp [hfib₁]
  -- the scalings
  obtain ⟨f, hf, hf'⟩ := h𝒟.hasScalings.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hq
    hqT hs₁
  have hpos n : 0 < s.factor n * s.lowerFactor n i :=
    mul_pos (s.pos n).2 (s.tendstoStar.pos n i hi).2.1
  have hs₂' : 0 < (s₂ : ℝ) := by simpa [h₀] using hs₂
  let f' (n : ℕ) : ℝˣ := s₂ * Units.mk0 q₀ hq₀.ne' * Units.mk0 _ (hpos n).ne'
  have hlarge : ∀ᶠ n in atTop, 𝒟.scalings = ⊥ → ε⁻¹ < (f' n : ℝ) := by
    by_cases h1 : 𝒟.scalings = ⊥
    swap
    · exact .of_forall fun n h2 => absurd h2 h1
    have h2 := (h1 ▸ h𝒟.hasScalings).tendsto (fun n => inv_pos.2 (s.pos n).2) s.tendsto_target hq
      hqT
    have h3 := (h2.inv₀ hq.ne').pos_mul_atTop (inv_pos.2 hq) (s.tendsto_lowerFactor h.toIsSetting hi
      (by rw [he₁]; exact h𝒟.action_pos.2 _))
    have h4 := h3.const_mul_atTop (mul_pos hs₂' hq₀)
    filter_upwards [h4.eventually_gt_atTop ε⁻¹] with n hn _
    simpa [f'] using hn
  -- the discs of the sequence are near the building
  choose U hU hUz using hv.exists_eq
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz hg₁
    (mul_ne_zero s₁.ne_zero hq.ne') hmap₁ hf' (E := fun _ => 𝒟₀.map (C₀.disc i₂))
    (h := fun _ => g₂) (r' := fun _ => s₂ * q₀) (fun j hj => by
      obtain rfl := hi' hj
      exact ⟨hg₂, mul_ne_zero s₂.ne_zero hq₀.ne', hmap₂⟩) (f' := fun n _ => f' n) (fun j hj => by
      obtain rfl := hi' hj
      simp [f', (hpos _).ne']) hε
  filter_upwards [h1, hlarge] with n ⟨k, hk, hkD, hkE⟩ hn
  obtain ⟨l, hl, hl1, hl2, hl3⟩ := hkE i hi
  refine ⟨U (s.index n), ⟨k, f n, hf n, hkD, fun _ => ⟨l, f' n, ⟨?_, hn⟩, ?_, hl2, hl3⟩⟩, hU _⟩
  · simpa [h₀, f', hq₀, hpos n] using hs₂'
  · rwa [← hpoint] at hl1

end DiscKind

end KnotContact
