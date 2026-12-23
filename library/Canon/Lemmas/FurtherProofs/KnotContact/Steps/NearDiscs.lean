/-
Regular discs persist when the structure changes a little.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinkChords
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Confined
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FamilyRates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RigidSlice
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Persistence
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SameEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.StripLimits

/-!
# Discs near a regular one

Let cylindrical structures converge.  Near a regular disc for the limit there are discs with the
same ends for the structures of the sequence.  If the dimension is one, which leaves the symmetries
alone, then for large indices these are the same up to the symmetries.

## Main results

* `KnotContact.LinkDisc.IsRegular.eventually_exists`: there are near discs.
* `KnotContact.LinkDisc.IsRegular.eventually_isMoved`: up to the symmetries there is one only.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {K : SpaceKnot} {p : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {R : ℝ} {T : Target}

namespace LinkDisc

/-- Maps of the open half plane that are discs with the ends of `D`. -/
theorem exists_hasSameEnds (hJ : IsCylindrical J₁) (hnd : HasMorseLinkChords K p)
    (hT : T ∈ cylindricalTargets J₁) (D : LinkDisc K p J₀) {v : HalfMap}
    (hv : v ∈ cylinderMaps T (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      (.ofLinkChord D.top, false) fun i => (.ofLinkChord (D.chord i), D.isPositive i)) :
    ∃ E : LinkDisc K p J₁, E.HasSameEnds D ∧ E.isDisc.halfMap = v := by
  obtain ⟨b, u, hb, ⟨-, Z, e, hZ, he, hu⟩, h0⟩ := hv
  obtain rfl : Z = Finset.univ.image b := Finset.coe_injective (by
    rw [← hZ, Finset.coe_image, Finset.coe_univ, image_univ])
  have h := hu.isDisc hJ (isLagrangianCone_union hnd.notMem) (Chord.isNondegenerate_union hnd) hT hb
  refine ⟨⟨_, b, hb, D.isPositive, u, D.top, D.chord, D.shape, h.contDiffOn, h.fibre_ne_zero,
    h.holomorphic, h.boundary, h.asymptotic_top, fun i => by
      have h1 := h.asymptotic i
      rw [he] at h1
      exact h1, hJ⟩, ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, ContinuousMap.ext fun z => (h0 z).symm⟩

/-- A disc with one finite puncture whose chords have different degrees is no cylinder. -/
private theorem action_lt {𝒯 : Set Target} {k : ℕ} {x : Fin k → ℝ} {c : LinkChord K p}
    {a : Fin k → LinkChord K p} {s : Fin k → Bool} {w : ℂ → Phase}
    {V : Cylinders (Chord (conormalCone K ∪ fibreCone p) × Bool)}
    (h : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V) (hT : T ∈ 𝒯) (hk : k = 1)
    (hw : IsEndDisc T (conormalCone K ∪ fibreCone p) R V x (.ofLinkChord c, false)
      (fun i => (.ofLinkChord (a i), s i)) w)
    (hdim : (c.degree : ℤ) + ∑ i, (if s i then ((a i).degree : ℤ) else -((a i).degree : ℤ)) = 1) :
    ∑ i, V.action (.ofLinkChord (a i), s i) < V.action (.ofLinkChord c, false) := by
  subst hk
  refine (hw.sum_action_le h hT).lt_of_ne fun h1 => ?_
  rw [Fin.sum_univ_one] at h1 hdim
  have h2 := hw.eq_of_action_eq h hT h1
  rw [Prod.mk.injEq] at h2
  rw [h2.2, Chord.linkEquiv.injective h2.1] at hdim
  simp at hdim

variable {J : ℕ → Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J₀}

/-- Existence and uniqueness of near discs, for sequences. -/
private theorem exists_tendsto_and (hD : D.IsRegular) (hnd : HasMorseLinkChords K p)
    (hJ₀ : IsAdmissible J₀) (hJ : ∀ m, IsAdmissible (J m)) (hlim : StructureTendsto R J J₀) :
    (∃ v : ℕ → HalfMap, Tendsto v atTop (𝓝 D.isDisc.halfMap) ∧
      ∀ᶠ m in atTop, ∃ E : LinkDisc K p (J m), E.HasSameEnds D ∧ E.isDisc.halfMap = v m) ∧
    (D.dimension = 1 → ∀ E E' : ∀ m, LinkDisc K p (J m), (∀ m, (E m).HasSameEnds D) →
      (∀ m, (E' m).HasSameEnds D) →
      Tendsto (fun m => (E m).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap) →
      Tendsto (fun m => (E' m).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap) → ∀ᶠ m in atTop,
        HalfMap.IsMoved (Units.posSubgroup ℝ) (E m).isDisc.halfMap (E' m).isDisc.halfMap) := by
  obtain ⟨R', hR'0, hRL, hstd₀, hstd, h𝒯, hS⟩ := hlim.exists_isSetting hJ₀ hJ hnd
  set 𝒯 : Set Target := {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)}
  have hL := hS.isLagrangianCone
  have hfin := finite_chord_union hnd
  have hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured := by
    rintro T (hT | ⟨n, hT⟩)
    exacts [⟨hJ₀.1.congr hT.1, hT.2⟩, ⟨(hJ n).1.congr hT.1, hT.2⟩]
  let T₀ : Target := ⟨J₀, fun x => ‖x.2‖⁻¹⟩
  have hT₀ : T₀ ∈ cylindricalTargets J₀ := ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hconf := hS.isConfined hR'0 hRL fun T hT x hx hxR v => by
    rcases hT with hT | ⟨n, hT⟩
    · rw [hT.1 hx, hstd₀ x hx hxR]
    · rw [hT.1 hx, hstd n x hx hxR]
  obtain ⟨δ₀, hδ₀, hrate⟩ := exists_hasRate_family h𝒯 hc hL (Chord.isNondegenerate_union hnd) R'
  obtain ⟨N, hN⟩ := exists_isRetraction K hnd.notMem
  -- the disc with its equations
  obtain ⟨n, ρ, f, hn, -, -, hspread, δ₁, hδ₁, hframed⟩ := D.exists_markedDisc hnd hD hN (𝒯 := 𝒯)
    (T := T₀) (Or.inl hT₀) (eqOn_refl _ _)
  obtain ⟨δ, hδ, hδlt⟩ := exists_between (lt_min hδ₀ hδ₁)
  obtain ⟨hδδ₀, hδδ₁⟩ := lt_min_iff.1 hδlt
  obtain ⟨⟨m, C, M, hclosedPiece⟩, m', C', M', hopenPiece⟩ := hframed δ ⟨hδ, hδδ₁⟩
  set E : MarkedDisc D.arity n := ⟨T₀, D.puncture, D.toFun, ρ, f⟩
  have hinj := D.puncture_strictMono.injective
  have hend : IsEndDisc T₀ _ R' (chordCylinders _) D.puncture (.ofLinkChord D.top, false)
      (fun i => (.ofLinkChord (D.chord i), D.isPositive i)) D.toFun :=
    ⟨hinj, Finset.univ.image D.puncture, Function.extend D.puncture
      (fun i => (.ofLinkChord (D.chord i), D.isPositive i)) fun _ => (.ofLinkChord D.top, false),
      by simp, fun i => hinj.extend_apply _ _ i, hasCylinderEnds_of_isDisc hT₀ hRL hR'0 hstd₀
        D.isDisc fun i => hinj.extend_apply _ _ i⟩
  let T : ℕ → Target := fun n => ⟨J n, fun x => ‖x.2‖⁻¹⟩
  have hT (n : ℕ) : T n ∈ cylindricalTargets (J n) := ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hT𝒯 (n : ℕ) : T n ∈ 𝒯 := Or.inr ⟨n, hT n⟩
  refine ⟨?_, fun hdim F F' hF hF' h1 h2 => ?_⟩
  · obtain ⟨v, hv, hvD⟩ := E.exists_tendsto hS hc hconf hN hδ hδδ₀ hrate (Or.inl hT₀) hspread
      D.puncture_strictMono hend hclosedPiece (u := D.isDisc.halfMap) (fun _ => rfl) hT𝒯
      (hlim.tendstoTarget hT hT₀)
    exact ⟨v, hvD, hv.mono fun j hj => exists_hasSameEnds (hJ j).1 hnd (hT j) D hj⟩
  · obtain rfl : n = 3 := by omega
    have hslice : E.IsSlice N (Units.posSubgroup ℝ) := MarkedDisc.isSlice hS hN hδ hδδ₀ hrate
      (Or.inl hT₀) hspread hend hopenPiece (Or.inr ⟨rfl, rfl, fun s hs =>
        isSame_scale_of_isCylindrical hJ₀.1 hT₀ hs, fun h1 => ?_⟩)
    · exact E.eventually_isMoved hS hc hN hδ hδδ₀ hrate (Or.inl hT₀) hspread
        D.puncture_strictMono hend hclosedPiece (u := D.isDisc.halfMap) (fun _ => rfl) hslice hT𝒯
        (hlim.tendstoTarget hT hT₀) (fun m => (hF m).halfMap_mem (hT m) hR'0 hRL (hstd m))
        (fun m => (hF' m).halfMap_mem (hT m) hR'0 hRL (hstd m)) h1 h2
    · exact action_lt hS (Or.inl hT₀) h1 hend hdim

/-- **Regular discs persist**: near a regular disc for the limit there are discs with the same ends
for the structures of the sequence. -/
theorem IsRegular.eventually_exists (hD : D.IsRegular) (hnd : HasMorseLinkChords K p)
    (hJ₀ : IsAdmissible J₀) (hJ : ∀ m, IsAdmissible (J m)) (hlim : StructureTendsto R J J₀)
    {U : Set HalfMap} (hU : U ∈ 𝓝 D.isDisc.halfMap) :
    ∀ᶠ m in atTop, ∃ E : LinkDisc K p (J m), E.HasSameEnds D ∧ E.isDisc.halfMap ∈ U := by
  obtain ⟨⟨v, hv, h⟩, -⟩ := exists_tendsto_and hD hnd hJ₀ hJ hlim
  filter_upwards [h, hv.eventually hU] with m ⟨E, h1, h2⟩ h3 using ⟨E, h1, h2 ▸ h3⟩

/-- **Only one disc is near a regular one** up to the symmetries, if the dimension is one. -/
theorem IsRegular.eventually_isMoved (hD : D.IsRegular) (hdim : D.dimension = 1)
    (hnd : HasMorseLinkChords K p) (hJ₀ : IsAdmissible J₀) (hJ : ∀ m, IsAdmissible (J m))
    (hlim : StructureTendsto R J J₀) {E E' : ∀ m, LinkDisc K p (J m)}
    (hE : ∀ m, (E m).HasSameEnds D) (hE' : ∀ m, (E' m).HasSameEnds D)
    (ht : Tendsto (fun m => (E m).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap))
    (ht' : Tendsto (fun m => (E' m).isDisc.halfMap) atTop (𝓝 D.isDisc.halfMap)) :
    ∀ᶠ m in atTop,
      HalfMap.IsMoved (Units.posSubgroup ℝ) (E m).isDisc.halfMap (E' m).isDisc.halfMap :=
  (exists_tendsto_and hD hnd hJ₀ hJ hlim).2 hdim E E' hE hE' ht ht'

end LinkDisc

end KnotContact

end
