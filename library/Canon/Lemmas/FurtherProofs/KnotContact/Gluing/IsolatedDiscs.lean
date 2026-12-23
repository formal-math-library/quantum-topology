/-
The rigid discs of a kind are isolated up to the symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Isolated
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SymmetryVelocity
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Maps

/-!
# Rigid discs of a kind are isolated

## Main results

* `KnotContact.Gluing.MarkedDisc.IsRegular.eventually_isMoved`: regular discs.
* `KnotContact.DiscKind.IsMarked.eventually_isMoved`,
  `KnotContact.DiscKind.IsMarkedDouble.eventually_isMoved`: the discs of a kind.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {N : Phase → Phase} {X Y : Type} {x : X → ι} {y : Y → ι}

/-- **Rigid discs are isolated.**  If a regular disc has as many equations as there are symmetries,
the discs with its ends that are near it are moved copies of it. -/
theorem Gluing.MarkedDisc.IsRegular.eventually_isMoved {k n : ℕ} {D : MarkedDisc k n}
    (hD : D.IsRegular 𝒯 L N) (hG : IsGluingSetting 𝒯 L R V N δ) (hT : D.target ∈ 𝒯)
    {G : Subgroup ℝˣ} (hs : D.target.HasScalings G)
    (hn : G = ⊥ ∧ n = 2 ∨ G = Units.posSubgroup ℝ ∧ n = 3) (hb : StrictMono D.point) {c : ι}
    {e : Fin k → ι} (hdisc : IsEndDisc D.target L R V D.point c e D.map)
    (hlt : G ≠ ⊥ → k = 1 → ∑ i, V.action (e i) < V.action c) {u : HalfMap}
    (hu : ∀ z : ℍ, u z = D.map z) :
    ∀ᶠ v in 𝓝[cylinderMaps D.target L R V c e] u, HalfMap.IsMoved G u v := by
  obtain ⟨hspread, δ₀, hδ₀, hf⟩ := hD
  have hδ := hG.pos
  obtain ⟨⟨m, C, M, hf⟩, -⟩ := hf (min δ δ₀ / 2) ⟨by positivity, by
    linarith [min_le_right δ δ₀, lt_min hδ hδ₀]⟩
  have h1 := D.hasCoordinates hG.toIsSetting hG.isConfined hG.isRetraction (by positivity)
    (by linarith [min_le_left δ δ₀]) hG.hasRate hT hspread hb hdisc hf hu
  refine h1.eventually_isMoved hn (fun g c hc hg v hv => ?_) fun a b c hc h0 => ?_
  · obtain ⟨hc0, hcT⟩ := hs.isSame_scale hc
    exact move_mem_cylinderMaps hG.toIsSetting hT hg hc0 hcT hv
  · refine eq_zero_of_symmetryVelocity hG.toIsSetting hT hdisc ?_ fun z hz => ?_
    · by_cases h2 : G = ⊥
      · exact .inl (hc h2)
      · exact .inr ⟨(hs.resolve_right fun h3 => h2 h3.1).2, hlt h2⟩
    · have h2 := toComplex_eventuallyEq hu hz
      refine Eq.trans ?_ (congrFun h0 ⟨z, hz⟩)
      rw [symmetryVelocity, ← h2.fderiv_eq, show D.map z = _ from (hu ⟨z, hz⟩).symm]
      rfl

/-- The marked discs of a kind are isolated. -/
theorem DiscKind.IsMarked.eventually_isMoved {𝒟 : DiscKind X Y} (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) {d : 𝒟.Disc} {n : ℕ}
    {D : MarkedDisc (𝒟.arity d) n} (hD : 𝒟.IsMarked id 𝒯 T L R V N x y d D) :
    ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top d)) fun i => y (𝒟.chord d i)] 𝒟.map d,
      HalfMap.IsMoved 𝒟.scalings (𝒟.map d) v := by
  have hdisc := hD.isEndDisc
  obtain rfl := hD.target
  exact hD.isRegular.eventually_isMoved hG hT h𝒟.hasScalings hD.card
    (hD.point ▸ (h𝒟.exists_isEndDisc d).1) hdisc hD.action_lt hD.map

/-- The marked discs of a kind with two positive punctures are isolated. -/
theorem DiscKind.IsMarkedDouble.eventually_isMoved {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
    {flip : ι → ι} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) {d : 𝒟.Disc} {n : ℕ}
    {D : MarkedDisc (𝒟.arity d + 1) n}
    (hD : IsMarkedDouble second id K p 𝒯 T L R V flip N x y d D) :
    ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top d).1) (Fin.snoc (fun i => y (𝒟.chord d i))
      (flip (x (𝒟.top d).2)) : Fin (𝒟.arity d + 1) → ι)] 𝒟.map d,
        HalfMap.IsMoved 𝒟.scalings (𝒟.map d) v := by
  obtain ⟨hb, hdisc, hsides⟩ := hD.isDoubleDisc
  obtain rfl := hD.target
  rw [← hD.point] at hb hdisc
  refine hD.isRegular.eventually_isMoved hG hT h𝒟.hasScalings hD.card hb hdisc (fun _ h1 => ?_)
    hD.map
  have h2 : 𝒟.arity d = 0 := by omega
  have h3 := hsides.action_neg
  rw [Fintype.sum_eq_single (Fin.last _) fun i hi => absurd (Fin.ext (by simp; omega)) hi]
  exact h3.trans (h𝒟.action_pos.1 _)

end KnotContact

end
