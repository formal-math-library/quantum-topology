/-
Limits of the discs of a link with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleHanging
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleSplit
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.LeibnizApart
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Links

/-!
# Limits of the discs of a link with two positive punctures

The discs of a link with two positive punctures, one word and one parameter have limits, or they run
to a building of the Leibniz rule.  Limits are unique, and such buildings are apart.

## Main results

* `KnotContact.CountData.IsGenericProduct.tendsto_or`: compactness.
* `KnotContact.CountData.IsGenericProduct.t2Space`: limits are unique.
* `KnotContact.CountData.IsGenericProduct.exists_notMem`,
  `KnotContact.CountData.IsGenericProduct.exists_disjoint`: the neighbourhoods of buildings.
-/

open Set Filter Topology
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.CountData.IsGenericProduct

open Compactness DiscKind.Count

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {C : (M.kind J).Count} {P : (M.productKind cocap J).Count} {a : LinkChord K p × LinkChord K p}
  {w : ChordWord (LinkChord K p)} {m : ℤ} (h : M.IsGenericProduct cocap J)

include h

theorem degree_chord (c : LinkChord K p) : M.degree c = c.degree := by rw [degree, h.chord_eq]

theorem isRigid_iff (D : (M.kind J).Disc) : (M.kind J).IsRigid D ↔
    (((M.kind J).top D).degree : ℤ) = ∑ i, (((M.kind J).chord D i).degree : ℤ) + 1 := by
  simp only [← h.degree_chord]
  exact CountData.isRigid_iff D

omit h in
theorem isRigid_product_iff (D : (M.productKind cocap J).Disc) :
    (M.productKind cocap J).IsRigid D ↔ (((M.productKind cocap J).top D).1.degree : ℤ) +
      ((M.productKind cocap J).top D).2.degree =
        ∑ i, (((M.productKind cocap J).chord D i).degree : ℤ) + 1 := by
  exact_mod_cast Iff.rfl

/-- The degree of the joint word of a building. -/
theorem degree_eq (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) :
    (a.1.degree + a.2.degree : ℤ) = toAdd (wordDegree (fun b => (b.degree : ℤ)) w) + 2 := by
  have h1 {b} (i : C.index b) := (h.isRigid_iff _).1 (C.isRigid i)
  have h2 {b} (i : P.index b) := (isRigid_product_iff _).1 (P.isRigid i)
  simp only [C.top_eq, P.top_eq] at h1 h2
  rcases t with t | t | t
  · have h3 := t.toAdd_wordDegree (deg := fun b => (b.degree : ℤ))
    rw [C.top_eq] at h3
    linarith [h1 t.1.2.2, h2 t.1.1]
  · linarith [h1 t.1.top, h2 t.1.centre, t.toAdd_wordDegree (deg := fun b => (b.degree : ℤ))]
  · linarith [h1 t.1.top, h2 t.1.centre, t.toAdd_wordDegree (deg := fun b => (b.degree : ℤ))]

/-- Discs with two positive ends and at most two parameters have a limit of two levels. -/
theorem nonempty_starLimit {R : ℝ} (hS : IsSetting (cylindricalTargets J)
      (conormalCone K ∪ fibreCone p) R (chordCylinders (conormalCone K ∪ fibreCone p))) {T : Target}
    (hT : T ∈ cylindricalTargets J) {k : ℕ} {e : Fin k → LinkChord K p}
    (hdeg : (a.1.degree + a.2.degree : ℤ) = ∑ i, ((e i).degree : ℤ) + 2) {b : ℕ → Fin k → ℝ}
    {b' : ℕ → ℝ} {u : ℕ → ℂ → Phase}
    (hu : ∀ n, IsDoubleDisc K p T (conormalCone K ∪ fibreCone p) R (chordCylinders _) (b n) (b' n)
      (M.cylinder a.1) (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) (u n)) :
    Nonempty (StarLimit (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
        (M.cylinder a.1) (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) :
          Fin (k + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool)) := by
  refine hS.nonempty_starLimit_of_sides (isLagrangianCone_conormalCone K)
    (isLagrangianCone_fibreCone p) M.coordinates.disjoint (deg := linkDegree)
    (fun T hT m b c e w hw hs hne => h.sum_linkDegree_lt hS hT hw hs hne) (fun n => (hu n).1)
    (fun n => ⟨hT, (hu n).2.1⟩) (M.chord a.1).length_pos (fun n => (hu n).2.2) ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, linkDegree_flip, h.linkDegree_cylinder]
  linarith

variable (hne : Nonempty (P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m))
include hne

/-- The sizes of the discs with the joint word of a building. -/
theorem exists_hasSize : ∃ R : ℝ,
    IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
      M.cylinderFraming ∧
    (M.kind J).IsRealised id ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) M.cylinderFraming M.exponent M.cylinder M.cylinder ∧
    (M.productKind cocap J).IsRealisedDouble secondPuncture id ⟨J, fun x => ‖x.2‖⁻¹⟩
      (conormalCone K ∪ fibreCone p) R (chordCylinders _) M.cylinderFraming flipCylinder M.cylinder
        M.cylinder ∧
    HasSize (cylindricalTargets J) ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)) ((M.productKind cocap J).maps a w m)
      ((chordCylinders _).size (M.cylinder a.1) -
        (toAdd (wordDegree (fun b => (chordCylinders _).size (M.cylinder b)) w) +
          (chordCylinders _).size (flipCylinder (M.cylinder a.2)))) := by
  obtain ⟨R₁, hR₁⟩ := h.exists_isRealised
  obtain ⟨R₂, hR₂⟩ := h.exists_isRealisedDouble
  obtain ⟨hs, h𝒟⟩ := hR₁ (max R₁ R₂) (le_max_left _ _)
  obtain ⟨-, h𝒟₀⟩ := hR₂ (max R₁ R₂) (le_max_right _ _)
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨t⟩ := hne
  have hw := h.degree_eq t
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  rw [toAdd_wordDegree_alternatingWord] at hw
  exact ⟨_, hs, h𝒟, h𝒟₀, h𝒟₀.hasSize hs.toIsSetting hT fun b b' u hu =>
    h.nonempty_starLimit hs.toIsSetting hT hw hu⟩

/-- **Limits are unique.** -/
theorem t2Space : T2Space ((M.productKind cocap J).Moduli a w m) := by
  obtain ⟨R, -, -, h𝒟₀, hA⟩ := h.exists_hasSize hne
  exact hA.t2Space h𝒟₀.hasScalings

omit hne in
/-- **No disc is near a building.** -/
theorem exists_notMem (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m)
    (q : (M.productKind cocap J).Moduli a w m) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q, q' ∉ leibnizNhd secondPuncture t ε := by
  obtain ⟨R, hs, h𝒟, h𝒟₀, hA⟩ := h.exists_hasSize ⟨t⟩
  exact exists_notMem_leibnizNhd hs ⟨fun _ _ => rfl, fun _ _ => rfl⟩ M.isFlip h𝒟 rfl h𝒟₀ rfl
    (fun D => cylinder_ne (J := J) (D := D) h𝒟.injective.1) hA t q

omit hne in
/-- **Buildings are apart.** -/
theorem exists_disjoint
    {t t' : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m} (ht : t ≠ t') :
    ∃ ε > 0, Disjoint (leibnizNhd secondPuncture t ε) (leibnizNhd secondPuncture t' ε) := by
  obtain ⟨R, hs, h𝒟, h𝒟₀, hA⟩ := h.exists_hasSize ⟨t⟩
  exact exists_disjoint_leibnizNhd hs ⟨fun _ _ => rfl, fun _ _ => rfl⟩ M.isFlip h𝒟 rfl h𝒟₀ rfl
    (fun D => cylinder_ne (J := J) (D := D) h𝒟.injective.1) hA ht

/-- **Compactness.**  Discs of a link with two positive punctures, one word and one parameter have a
limit, or run to a building of the Leibniz rule, after passing to a subsequence. -/
theorem tendsto_or (v : ℕ → (M.productKind cocap J).Moduli a w m) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (v ∘ k) atTop (𝓝 q)) ∨
      ∃ t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m, ∃ k : ℕ → ℕ,
        StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, v (k n) ∈ leibnizNhd secondPuncture t ε := by
  obtain ⟨R, hs, h𝒟, h𝒟₀, -⟩ := h.exists_hasSize hne
  rw [h.exponent_eq] at h𝒟
  have hS := hs.toIsSetting
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hsame {T} (hT' : T ∈ cylindricalTargets J) :
      ∃ r : ℝ, 0 < r ∧ T.IsSame ((⟨J, fun x => ‖x.2‖⁻¹⟩ : Target).scale r) :=
    ⟨1, one_pos, by rw [Target.scale_one]; exact hT'⟩
  obtain ⟨t⟩ := hne
  have hw := h.degree_eq t
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  rw [toAdd_wordDegree_alternatingWord] at hw
  obtain ⟨b, b', u, hv⟩ := h𝒟₀.exists_hasDoubleDiscs v
  have hu := hv.isDoubleDisc
  obtain ⟨s⟩ := h.nonempty_starLimit hS hT hw hu
  obtain hbr | ⟨i, hi, h1, h2⟩ := s.broken_eq_empty_or_of_sides (isLagrangianCone_conormalCone K)
    (isLagrangianCone_fibreCone p) (fun n => (hu n).2.2) hS (deg := linkDegree)
    (fun T hT m b c e w hw hs hne => h.sum_linkDegree_lt hS hT hw hs hne) (by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, linkDegree_flip, h.linkDegree_cylinder]
      linarith)
  · obtain ⟨q, hq⟩ := hv.exists_tendsto hs hT
      (fun i h0 h1 => fst_map_neg_one_ne i (h1.trans h0.symm)) M.coordinates.disjoint h𝒟₀ s hbr
        (hsame s.mem_target)
    exact .inl ⟨q, s.index, s.strictMono_index, hq⟩
  have hlow := hsame (s.isEndDisc_lower i (hi ▸ mem_singleton i)).1
  -- the letters and their degrees
  have := Nonempty.intro a.1
  have hletter (j) (hj : 0 < (chordCylinders _).action (s.chord j)) :=
    (h.exists_cylinder_eq (s.chord j)).1 hj
  choose! e₁ he₁ using hletter
  have hpos (j) (hj : j ≠ s.source (Fin.last k)) :=
    s.action_chord_pos_of_ne (fun n => (hu n).2.2) hS hj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s.source (Fin.last k))), ← Finset.filter_ne',
    h.linkDegree_cylinder, Finset.sum_congr rfl fun j hj => by
      rw [← he₁ j (hpos j (Finset.mem_filter.1 hj).2), h.linkDegree_cylinder]] at h1
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    linkDegree_flip, h.linkDegree_cylinder] at h2
  rw [← Finset.sum_filter] at h2
  obtain rfl | hlast := eq_or_ne i (s.source (Fin.last k))
  · rw [if_pos rfl] at h2
    obtain hneg | hpos' := (hS.action_ne_zero (s.chord (s.source (Fin.last k)))).lt_or_gt
    · obtain ⟨c, hc⟩ := (h.exists_cylinder_eq _).2 hneg
      rw [← hc, linkDegree_flip, h.linkDegree_cylinder] at h1 h2
      obtain ⟨t, ht⟩ := hv.exists_right (deg := fun c => (c.degree : ℤ)) hs hT M.isFlip h𝒟 h𝒟₀
        h.isRigid_iff isRigid_product_iff s rfl hi (hsame s.mem_target) hlow hc.symm
        (fun j hj => (he₁ j (hpos j hj)).symm) (by linarith) (by linarith) C P
      exact .inr ⟨.inr (.inr t), s.index, s.strictMono_index, ht⟩
    · have hall (j) : s.chord j = M.cylinder (e₁ j) := (he₁ j (by
        obtain rfl | hj := eq_or_ne j (s.source (Fin.last k))
        exacts [hpos', hpos j hj])).symm
      rw [hall, h.linkDegree_cylinder] at h1 h2
      obtain ⟨t, ht⟩ := hv.exists_left (deg := fun c => (c.degree : ℤ)) hs hT M.isFlip h𝒟 h𝒟₀
        h.isRigid_iff isRigid_product_iff s rfl hi (hsame s.mem_target) hlow hall
        (by rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ (s.source (Fin.last k))),
          ← Finset.filter_ne']) (by linarith) C P
      exact .inr ⟨.inr (.inl t), s.index, s.strictMono_index, ht⟩
  · have hbr : s.source (Fin.last k) ∉ s.broken := by simpa [hi] using hlast.symm
    rw [s.chord_source _ hbr, Fin.snoc_last, linkDegree_flip, h.linkDegree_cylinder] at h1
    rw [if_neg hlast.symm, ← he₁ i (hpos i hlast), h.linkDegree_cylinder] at h2
    obtain ⟨t, ht⟩ := hv.exists_hanging (degX := fun c => (c.degree : ℤ))
      (deg := fun c => (c.degree : ℤ)) hs hT
      (fun i h0 h1 => fst_map_neg_one_ne i (h1.trans h0.symm)) M.isFlip h𝒟₀ hT h𝒟 rfl
      isRigid_product_iff h.isRigid_iff s hi hlast (hsame s.mem_target) hlow
      (fun j hj => (he₁ j (hpos j hj)).symm) (by linarith) (by linarith) P C
    exact .inr ⟨.inl t, s.index, s.strictMono_index, ht⟩

end KnotContact.CountData.IsGenericProduct

end
