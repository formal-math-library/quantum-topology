/-
Discs that run to a building with one disc hanging.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Near a building with one disc hanging

If discs break at one puncture, and the two discs of the limit are those of a building up to affine
maps and scalings, then the discs run to this building.

## Main results

* `KnotContact.Compactness.StarLimit.eventually_mem_hangingNhd`
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

open DiscKind.Count

variable {ι : Type*} {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ}
  {b : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι} {X Y : Type} {𝒟 : DiscKind X Y}
  {𝒟₀ : DiscKind Y Y} {C : 𝒟.Count} {C₀ : 𝒟₀.Count} {a : X} {w : ChordWord Y} {m : ℤ}

/-- **Discs that break at one puncture run to the building of the two limit discs.** -/
theorem StarLimit.eventually_mem_hangingNhd (s : StarLimit 𝒯 L R V (fun _ => T) b u c e)
    (h : IsSetting 𝒯 L R V) {i : Fin s.arity} (hs : s.broken = {i}) (hi : 0 < V.action (s.chord i))
    (hT : T.HasScalings 𝒟.scalings) (h₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    {v : ℕ → 𝒟.Moduli a w m} (hv : ∀ n, ∃ U : 𝒟.maps a w m, MapModuli.mk _ U = v n ∧
      ∀ z : ℍ, U.1 z = u n z) (t : C.Hanging C₀ a w m) {r : ℝ} (hr : 0 < r)
    (hrT : s.target.IsSame (T.scale r)) {g : SL(2, ℝ)} {q : ℝˣ} (hg : g 1 0 = 0)
    (hq : q ∈ 𝒟.scalings)
    (hmap : ∀ z : ℍ, 𝒟.map (C.disc t.1.1) z = scaleFibre (q * r) (s.map (g • z : ℍ)))
    (hpoint : 𝒟.puncture (C.disc t.1.1) t.1.2.1 = (s.point i - g 0 0 * g 0 1) / g 0 0 ^ 2)
    {g₀ : SL(2, ℝ)} {q₀ : ℝ} (hg₀ : g₀ 1 0 = 0) (hq₀ : 0 < q₀)
    (hmap₀ : ∀ z : ℍ, 𝒟₀.map (C₀.disc t.1.2.2) z = scaleFibre q₀ (s.lower i (g₀ • z : ℍ)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, v (s.index n) ∈ hangingNhd t ε := by
  have hib : i ∈ s.broken := by simp [hs]
  have hi' {j} (hj : j ∈ s.broken) : j = i := by simpa [hs] using hj
  obtain ⟨f, hf, hf'⟩ := hT.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hr hrT hq
  have hpos n : 0 < s.factor n * s.lowerFactor n i :=
    mul_pos (s.pos n).2 (s.tendstoStar.pos n i hib).2.1
  let f' (n : ℕ) : ℝˣ := Units.mk0 q₀ hq₀.ne' * Units.mk0 _ (hpos n).ne'
  have hlarge : ∀ᶠ n in atTop, 𝒟.scalings = ⊥ → ε⁻¹ < (f' n : ℝ) := by
    by_cases h1 : 𝒟.scalings = ⊥
    swap
    · exact .of_forall fun n h2 => absurd h2 h1
    have h2 := (h1 ▸ hT).tendsto (fun n => inv_pos.2 (s.pos n).2) s.tendsto_target hr hrT
    have h3 := ((h2.inv₀ hr.ne').pos_mul_atTop (inv_pos.2 hr)
      (s.tendsto_lowerFactor h hib hi)).const_mul_atTop hq₀
    filter_upwards [h3.eventually_gt_atTop ε⁻¹] with n hn _
    simpa [f'] using hn
  choose U hU hUz using hv
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz hg
    (mul_ne_zero q.ne_zero hr.ne') hmap hf' (E := fun _ => 𝒟₀.map (C₀.disc t.1.2.2))
    (h := fun _ => g₀) (r' := fun _ => q₀) (fun j hj => by
      obtain rfl := hi' hj
      exact ⟨hg₀, hq₀.ne', hmap₀⟩) (f' := fun n _ => f' n) (fun j hj => by
      obtain rfl := hi' hj
      simp [f', (hpos _).ne']) hε
  filter_upwards [h1, hlarge] with n ⟨k, hk, hkD, hkE⟩ hn
  obtain ⟨l, hl, hl1, hl2, hl3⟩ := hkE i hib
  refine ⟨U (s.index n), ⟨k, f n, hf n, hkD, fun _ => ⟨l, f' n, ⟨?_, hn⟩, ?_, hl2, hl3⟩⟩, hU _⟩
  · simp [h₀, f', hq₀, hpos n]
  · rwa [← hpoint] at hl1

end KnotContact.Compactness
