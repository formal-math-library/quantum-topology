/-
The degrees of discs of a link with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Turn
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLimit

/-!
# Degrees of discs of a link with two positive punctures

The cylinders of the setting of a link have the degrees of their chords, with the other sign if
their ends are exchanged.  For generic data a disc that is no cylinder has a top of larger degree
than its other ends together, if its ends are positive, or if one is negative and the boundary
changes there from the conormal to the fibre: such a disc has two positive punctures, or it is one
with one positive puncture, turned about.

## Main definition

* `KnotContact.Compactness.linkDegree`: the degree of a cylinder.

## Main result

* `KnotContact.CountData.IsGenericProduct.sum_linkDegree_lt`
-/

noncomputable section

namespace KnotContact

open Compactness

namespace Compactness

variable {ι : Type*} {flip : ι → ι} {m : ℕ}

/-- A chord does not end where it begins. -/
theorem fst_map_neg_one_ne {L : Set Phase} (c : Chord L × Bool) :
    ((chordCylinders L).map c (-1)).1 ≠ ((chordCylinders L).map c 1).1 := by
  have h1 : halfLog 1 = 0 := by
    simpa using halfLog_exp (w := 0) (by simp) (by simp [Real.pi_pos.le])
  have h2 : halfLog (-1) = Real.pi * Complex.I := by
    simpa using halfLog_exp (w := Real.pi * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  have h3 : (chordCylinders L).action c ≠ 0 := by
    obtain ⟨c, _ | _⟩ := c
    exacts [c.length_pos.ne', neg_ne_zero.2 c.length_pos.ne']
  have h4 : (cylinderStart c).2 ≠ 0 :=
    norm_ne_zero_iff.1 ((norm_cylinderStart c).trans_ne one_ne_zero)
  rw [chordCylinders_map, chordCylinders_map]
  simp [flowStrip, flowLine, h1, h2, h3, h4, Real.pi_ne_zero]

/-- What a disc turned about gains at its ends. -/
theorem sum_turn {A : Type*} [AddCommGroup A] {f : ι → A} (hf : ∀ i, f (flip i) = -f i)
    (e : Fin m → ι) (i₀ : Fin m) (c : ι) :
    ∑ i, f (if i = i₀ then flip c else e i) - f (flip (e i₀)) = ∑ i, f (e i) - f c := by
  have h1 (i : Fin m) : f (if i = i₀ then flip c else e i) =
      f (e i) - if i = i₀ then f (e i₀) + f c else 0 := by
    obtain rfl | hi := eq_or_ne i i₀
    · simp [hf]
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_ite_eq', hf]
  simp
  abel

/-- The degree of a cylinder over a chord of a link: that of the chord, with the other sign if the
ends are exchanged. -/
def linkDegree {K : SpaceKnot} {p : Space} (c : Chord (conormalCone K ∪ fibreCone p) × Bool) : ℤ :=
  bif c.2 then -(Chord.linkEquiv.symm c.1).degree else (Chord.linkEquiv.symm c.1).degree

theorem linkDegree_flip {K : SpaceKnot} {p : Space}
    (c : Chord (conormalCone K ∪ fibreCone p) × Bool) :
    linkDegree (flipCylinder c) = -linkDegree c := by
  obtain ⟨c, _ | _⟩ := c <;> simp [linkDegree, flipCylinder]

end Compactness

namespace CountData

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {R : ℝ}

theorem linkDegree_cylinder {X : Type} (M : CountData K p X) (a : X) :
    linkDegree (M.cylinder a) = M.degree a := rfl

variable {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}

/-- All cylinders are those of letters, or these with their ends exchanged. -/
theorem IsGenericProduct.exists_cylinder_eq (h : M.IsGenericProduct cocap J)
    (c : Chord (conormalCone K ∪ fibreCone p) × Bool) :
    (0 < (chordCylinders _).action c → ∃ a, M.cylinder a = c) ∧
      ((chordCylinders _).action c < 0 → ∃ a, flipCylinder (M.cylinder a) = c) := by
  obtain ⟨c, b⟩ := c
  obtain ⟨c, rfl⟩ := Chord.linkEquiv.surjective c
  have h1 : M.cylinder c = (.ofLinkChord c, false) := by rw [cylinder, h.chord_eq]
  constructor
  · intro hc
    obtain rfl : b = false := snd_eq_false_of_action_pos hc
    exact ⟨c, h1⟩
  · intro hc
    obtain _ | _ := b
    · exact absurd hc (Chord.length_pos _).not_gt
    · exact ⟨c, by rw [h1]; rfl⟩

theorem IsGenericProduct.linkDegree_cylinder (h : M.IsGenericProduct cocap J) (a : LinkChord K p) :
    linkDegree (M.cylinder a) = a.degree := by
  rw [M.linkDegree_cylinder, degree, h.chord_eq]

/-- The dimension of a disc with two positive punctures. -/
theorem IsGenericProduct.dimension_eq (D : (M.productKind cocap J).Disc) :
    D.1.dimension = ((M.productKind cocap J).top D).1.degree +
      ((M.productKind cocap J).top D).2.degree -
        ∑ i, (((M.productKind cocap J).chord D i).degree : ℤ) := by
  obtain ⟨D, n, ⟨c, e⟩, hn, hc, ⟨h1, h2⟩, he⟩ := D
  obtain ⟨k, x, hx, q, u, a, d, h0, h3, h4, h5, h6, h7, h8, h9⟩ := D
  have hk : n + 1 = k := hn
  subst hk
  dsimp only [Fin.cast_eq_self] at h1 h2 he
  have h10 : (∑ i, if q i = true then ((d i).degree : ℤ) else -((d i).degree : ℤ)) =
      ∑ i, -((e i).degree : ℤ) + c.degree := by
    rw [Fin.sum_univ_castSucc, h1, h2]
    simp [he]
  have h11 : LinkDisc.dimension (J := J)
      ⟨n + 1, x, hx, q, u, a, d, h0, h3, h4, h5, h6, h7, h8, h9⟩ =
        a.degree + ∑ i, if q i = true then ((d i).degree : ℤ) else -((d i).degree : ℤ) := rfl
  rw [h11, h10, Finset.sum_neg_distrib]
  change (a.degree : ℤ) + (-∑ i, ((e i).degree : ℤ) + c.degree) =
    a.degree + c.degree - ∑ i, ((e i).degree : ℤ)
  ring

/-- **Degrees of discs with two positive ends.**  A disc of the setting of a link with positive
ends, but perhaps for one at which the boundary changes from the conormal to the fibre, that is no
cylinder, has a top of larger degree than its other ends together. -/
theorem IsGenericProduct.sum_linkDegree_lt (h : M.IsGenericProduct cocap J)
    (hS : IsSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p))) {T : Target}
    (hT : T ∈ cylindricalTargets J) {m : ℕ}
    {b : Fin m → ℝ} {c : Chord (conormalCone K ∪ fibreCone p) × Bool}
    {e : Fin m → Chord (conormalCone K ∪ fibreCone p) × Bool} {w : ℂ → Phase}
    (hw : IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b c e w)
    (hs : 0 < (chordCylinders _).action c ∧ (∀ i, 0 < (chordCylinders _).action (e i)) ∨
      ∃ i, HasSides (chordCylinders _) (conormalCone K) (fibreCone p) b e i w)
    (hne : m = 1 → ∑ i, (chordCylinders _).action (e i) < (chordCylinders _).action c) :
    ∑ i, linkDegree (e i) < linkDegree c := by
  -- one positive end
  have h1 {m : ℕ} {b : Fin m → ℝ} {c : Chord (conormalCone K ∪ fibreCone p) × Bool}
      {e : Fin m → Chord (conormalCone K ∪ fibreCone p) × Bool} {w : ℂ → Phase}
      (hw : IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b c e w)
      (hc : 0 < (chordCylinders _).action c) (he : ∀ i, 0 < (chordCylinders _).action (e i))
      (hne : m = 1 → ∑ i, (chordCylinders _).action (e i) < (chordCylinders _).action c) :
      ∑ i, linkDegree (e i) < linkDegree c := by
    obtain ⟨deg, hdeg, hlt⟩ := h.exists_degree hS
    have h2 := hlt T hT m b c e w hw hc he hne
    obtain ⟨a, rfl⟩ := (h.exists_cylinder_eq c).1 hc
    choose l hl using fun i => (h.exists_cylinder_eq (e i)).1 (he i)
    obtain rfl : (fun i => M.cylinder (l i)) = e := funext hl
    simpa only [hdeg, M.linkDegree_cylinder] using h2
  obtain ⟨hc, he⟩ | ⟨i₀, hs⟩ := hs
  · exact h1 hw hc he hne
  obtain hc | hc := lt_or_ge 0 ((chordCylinders _).action c)
  · obtain ⟨k, σ, hσ, hd⟩ := hs.exists_isDoubleDisc hS
      (fun i h0 h2 => fst_map_neg_one_ne i (h2.trans h0.symm)) hw
    obtain ⟨a, rfl⟩ := (h.exists_cylinder_eq c).1 hc
    obtain ⟨a', ha'⟩ := (h.exists_cylinder_eq (e i₀)).2 hs.action_neg
    choose l hl using fun i : Fin k => (h.exists_cylinder_eq (e (σ i.castSucc))).1
      (hs.action_pos _ (hσ ▸ σ.injective.ne (Fin.castSucc_lt_last i).ne))
    rw [← ha', ← funext hl] at hd
    obtain ⟨D, hD, hDl, -, -⟩ := h.exists_disc hS hT (a := (a, a')) hd
    have h2 := D.1.one_le_dimension h.hasMorseLinkChords (h.isRegular_product D) fun h3 =>
      Bool.noConfusion ((h3.2 _).2.symm.trans D.2.2.2.choose_spec.2.1.1)
    have h3 : ∑ i, (((M.productKind cocap J).chord D i).degree : ℤ) = ∑ i, ((l i).degree : ℤ) :=
      congrArg (fun t : Σ k, (Fin k → ℝ) × (Fin k → LinkChord K p) =>
        ∑ i, ((t.2.2 i).degree : ℤ)) hDl
    rw [dimension_eq, hD, h3] at h2
    rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc, hσ, ← ha', linkDegree_flip,
      h.linkDegree_cylinder, h.linkDegree_cylinder]
    simp only [← hl, h.linkDegree_cylinder]
    linarith
  · have h2 := hw.turn hS M.isFlip.map_flip M.isFlip.action_flip hT i₀
    have h3 := sum_turn (f := (chordCylinders (conormalCone K ∪ fibreCone p)).action)
      M.isFlip.action_flip e i₀ c
    have h4 := h1 h2 ?_ (fun i => ?_) fun hm => ?_
    · have h5 := sum_turn linkDegree_flip e i₀ c
      linarith
    · rw [M.isFlip.action_flip]
      exact neg_pos.2 hs.action_neg
    · split_ifs with hi
      · rw [M.isFlip.action_flip]
        exact neg_pos.2 (hc.lt_of_ne (hS.action_ne_zero c))
      · exact hs.action_pos i hi
    · linarith [hne hm]

end CountData

end KnotContact
