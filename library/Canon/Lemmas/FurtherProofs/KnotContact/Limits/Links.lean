/-
Limits of the discs of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Hanging
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.HangingApart
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SameEnds

/-!
# Limits of the discs of a link

The discs of a link with one word and one parameter have limits, or they run to a rigid disc with a
rigid disc hanging at one puncture.  Limits are unique, and such buildings have disjoint
neighbourhoods, which shrink to nothing.

## Main results

* `KnotContact.CountData.IsGeneric.tendsto_or`: compactness.
* `KnotContact.CountData.IsGeneric.t2Space`: limits are unique.
* `KnotContact.CountData.IsGeneric.exists_notMem`,
  `KnotContact.CountData.IsGeneric.exists_disjoint`: the neighbourhoods of buildings.
-/

open Set Filter Topology
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

/-- Discs that are no cylinders, by their degrees, have a limit of two levels. -/
theorem Compactness.IsSetting.nonempty_starLimit_of_ne {ι : Type*} {𝒯 : Set Target} {L : Set Phase}
    {R : ℝ} {V : Cylinders ι} (h : IsSetting 𝒯 L R V) {deg : ι → ℤ}
    (hdeg : ∀ T ∈ 𝒯, ∀ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
      IsEndDisc T L R V b c e w → 0 < V.action c → (∀ i, 0 < V.action (e i)) →
        (m = 1 → ∑ i, V.action (e i) < V.action c) → ∑ i, deg (e i) < deg c)
    {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (he : ∀ i, 0 < V.action (e i)) (hc : 0 < V.action c) (hne : deg c ≠ ∑ i, deg (e i))
    (hi : deg c ≤ ∑ i, deg (e i) + 2) : Nonempty (StarLimit 𝒯 L R V T a u c e) := by
  refine h.nonempty_starLimit hdeg ha hu he hc (fun hk => ?_) hi
  subst hk
  refine ((hu 0).2.sum_action_le h (hu 0).1).lt_of_ne fun heq => hne ?_
  rw [Fin.sum_univ_one] at heq ⊢
  rw [(hu 0).2.eq_of_action_eq h (hu 0).1 heq]

namespace CountData

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {X : Type}
  {M : CountData K p X}

theorem isRigid_iff (D : (M.kind J).Disc) : (M.kind J).IsRigid D ↔
    (M.degree ((M.kind J).top D) : ℤ) = ∑ i, (M.degree ((M.kind J).chord D i) : ℤ) + 1 := by
  exact_mod_cast Iff.rfl

variable {C : (M.kind J).Count} {a : X} {w : ChordWord X} {m : ℤ}

/-- The degree of the joint word of two rigid discs. -/
theorem degree_eq (t : C.Hanging C a w m) :
    (M.degree a : ℤ) = toAdd (wordDegree (fun b => (M.degree b : ℤ)) w) + 2 := by
  have h1 := t.degree_eq (degX := fun b => (M.degree b : ℤ)) (deg := fun b => (M.degree b : ℤ))
    (fun D => (isRigid_iff D).1) fun D => (isRigid_iff D).1
  rwa [add_assoc] at h1

/-- A rigid disc is no cylinder. -/
theorem cylinder_ne {D : (M.kind J).Disc} (hM : Function.Injective M.cylinder)
    (hD : (M.kind J).IsRigid D) (hk : (M.kind J).arity D = 1) (i : Fin ((M.kind J).arity D)) :
    M.cylinder ((M.kind J).chord D i) ≠ M.cylinder ((M.kind J).top D) := fun h1 => by
  have h2 := (isRigid_iff D).1 hD
  rw [Finset.sum_eq_single i (fun j _ hj => absurd (Fin.ext (by omega)) hj) (by simp), hM h1] at h2
  omega

namespace IsGeneric

variable (h : M.IsGeneric J) (hne : Nonempty (C.Hanging C a w m))
include h hne

/-- The discs with the joint word of two rigid discs have limits of two levels. -/
theorem exists_hasSize : ∃ R : ℝ,
    IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      M.cylinderFraming ∧
    (M.kind J).IsRealised id ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) M.cylinderFraming M.exponent M.cylinder M.cylinder ∧
    HasSize (cylindricalTargets J) ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)) ((M.kind J).maps a w m)
      ((chordCylinders _).size (M.cylinder a) -
        toAdd (wordDegree (fun b => (chordCylinders _).size (M.cylinder b)) w)) := by
  obtain ⟨R, hR⟩ := h.exists_isRealised
  obtain ⟨hs, h𝒟⟩ := hR R le_rfl
  obtain ⟨deg, hdeg, hlt⟩ := h.exists_degree hs.toIsSetting
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨R, hs, h𝒟, ?_⟩
  obtain ⟨t⟩ := hne
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  have hw := degree_eq t
  rw [toAdd_wordDegree_alternatingWord] at hw
  rw [toAdd_wordDegree_alternatingWord]
  refine (hasSize_cylinderMaps hs.toIsSetting hT fun b u hb hu => ?_).mono
    (h𝒟.isOpenPart hs hT β e).subset
  exact hs.toIsSetting.nonempty_starLimit_of_ne hlt hb (fun n => ⟨hT, hu n⟩)
    (fun i => h𝒟.action_pos.2 (e i)) (h𝒟.action_pos.1 a) (by simp only [hdeg, hw]; omega)
      (by simp only [hdeg, hw]; omega)

/-- **Compactness.**  Discs of a link with one word and one parameter have a limit, or run to a
building with one disc hanging, after passing to a subsequence. -/
theorem tendsto_or (v : ℕ → (M.kind J).Moduli a w m) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (v ∘ k) atTop (𝓝 q)) ∨
      ∃ t : C.Hanging C a w m, ∃ k : ℕ → ℕ, StrictMono k ∧
        ∀ ε > 0, ∀ᶠ n in atTop, v (k n) ∈ hangingNhd t ε := by
  obtain ⟨R, hR⟩ := h.exists_isRealised
  obtain ⟨hs, h𝒟⟩ := hR R le_rfl
  obtain ⟨deg, hdeg, hlt⟩ := h.exists_degree hs.toIsSetting
  obtain ⟨k, b, e, u, hv⟩ := h𝒟.exists_hasDiscs v
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hsame {T} (hT' : T ∈ cylindricalTargets J) :
      ∃ r : ℝ, 0 < r ∧ T.IsSame ((⟨J, fun x => ‖x.2‖⁻¹⟩ : Target).scale r) :=
    ⟨1, one_pos, by rw [Target.scale_one]; exact hT'⟩
  -- the degree of the word
  obtain ⟨t⟩ := id hne
  obtain ⟨B, hB⟩ := hv.exists_hasClasses hs h𝒟
  have hw : (M.degree a : ℤ) = ∑ i, (M.degree (e i) : ℤ) + 2 := by
    have h1 := degree_eq t
    rwa [(hB 0).2.1, toAdd_wordDegree_alternatingWord] at h1
  have hpos := h𝒟.action_pos
  obtain ⟨s⟩ := hs.toIsSetting.nonempty_starLimit_of_ne hlt hv.strictMono
    (fun n => ⟨hT, hv.isEndDisc n⟩) (fun i => hpos.2 (e i)) (hpos.1 a)
    (by simp only [hdeg, hw]; omega) (by simp only [hdeg, hw]; omega)
  obtain hbr | ⟨i, hi, h1, h2⟩ := s.broken_eq_empty_or hs.toIsSetting hlt (fun i => hpos.2 (e i))
    (hpos.1 a) (by simp only [hdeg, hw]; omega)
  · obtain ⟨q, hq⟩ := hv.exists_tendsto hs hT h𝒟 s hbr (hsame s.mem_target)
    exact .inl ⟨q, s.index, s.strictMono_index, hq⟩
  · have hchord (j : Fin s.arity) : ∃ b, s.chord j = M.cylinder b := by
      by_cases hj : j ∈ s.broken
      · obtain ⟨hT', hw⟩ := s.isEndDisc_lower j hj
        obtain ⟨b, hb⟩ := h.mem_range_cylinder hT' (hw.comp_equiv (Fintype.equivFin _).symm)
          (s.action_pos hs.toIsSetting (fun i => hpos.2 (e i)) j)
        exact ⟨b, hb.symm⟩
      · obtain ⟨i, rfl, -⟩ := s.tendstoStar.existsUnique j hj
        exact ⟨_, s.chord_source i hj⟩
    choose e₁ he₁ using hchord
    obtain ⟨t, ht⟩ := hv.exists_hanging (degX := fun b => (M.degree b : ℤ))
      (deg := fun b => (M.degree b : ℤ)) hs hT h𝒟 hT h𝒟 rfl isRigid_iff isRigid_iff s hi
      (hsame s.mem_target) (hsame (s.isEndDisc_lower i (hi ▸ mem_singleton i)).1) he₁
      (by simpa only [he₁, hdeg] using h1) (by simpa only [he₁, hdeg] using h2) C C
    exact .inr ⟨t, s.index, s.strictMono_index, ht⟩

/-- **Limits are unique.** -/
theorem t2Space : T2Space ((M.kind J).Moduli a w m) := by
  obtain ⟨R, -, h𝒟, hA⟩ := h.exists_hasSize hne
  exact hA.t2Space h𝒟.hasScalings

omit hne in
/-- **No disc is near a building.** -/
theorem exists_notMem (t : C.Hanging C a w m) (q : (M.kind J).Moduli a w m) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q, q' ∉ hangingNhd t ε := by
  obtain ⟨R, hs, h𝒟, hA⟩ := h.exists_hasSize ⟨t⟩
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hne := fun D => cylinder_ne (J := J) (D := D) h𝒟.injective.1
  exact hA.exists_notMem h𝒟.hasScalings
    (t.isBuildingOf hs hT h𝒟 hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩) hne hne) q

omit hne in
/-- **Buildings have disjoint neighbourhoods.** -/
theorem exists_disjoint {t t' : C.Hanging C a w m} (ht : t ≠ t') :
    ∃ ε > 0, Disjoint (hangingNhd t ε) (hangingNhd t' ε) := by
  obtain ⟨R, hs, h𝒟, hA⟩ := h.exists_hasSize ⟨t⟩
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hne := fun D => cylinder_ne (J := J) (D := D) h𝒟.injective.1
  exact exists_disjoint_hangingNhd hs hT h𝒟 hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩) hne hne hA ht

end IsGeneric

end CountData

end KnotContact

end
