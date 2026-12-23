/-
The degrees of the cylinders of a link.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OtherDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PositiveFraming

/-!
# The degrees of the cylinders of a link

For a generic structure the cylinders of the setting of a link have degrees: those of the letters
at letters, and a disc that is no cylinder has a top of larger degree than its other ends together.

## Main results

* `KnotContact.CountData.IsGeneric.exists_degree`: the degrees.
-/

open Set

noncomputable section

namespace KnotContact.CountData

open Compactness

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {R : ℝ} {X : Type}
  {M : CountData K p X}

/-- If the ends at the punctures of a disc are letters, so is that at infinity. -/
theorem IsGeneric.mem_range_cylinder (h : M.IsGeneric J) {T : Target}
    (hT : T ∈ cylindricalTargets J) {m : ℕ} {b : Fin m → ℝ}
    {c : Chord (conormalCone K ∪ fibreCone p) × Bool} {l : Fin m → X} {w : ℂ → Phase}
    (hw : IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b c
      (fun i => M.cylinder (l i)) w) (hc : 0 < (chordCylinders _).action c) :
    c ∈ range M.cylinder := by
  obtain ⟨c, _ | _⟩ := c
  swap
  · exact absurd hc (neg_neg_of_pos c.length_pos).not_gt
  obtain ⟨d, rfl⟩ := Chord.linkEquiv.surjective c
  suffices hd : d ∈ range M.chord by
    obtain ⟨a, rfl⟩ := hd
    exact ⟨a, rfl⟩
  obtain hr | hr := h.range_eq
  swap
  · exact hr.1 ▸ mem_univ d
  have hF : ∀ c, (M.framing c).IsOver (c.cylinder false) := fun c => (h.framing c).2
  have hp (x : X) : (M.chord x).IsPure := hr.subset (mem_range_self x)
  have hb : StrictMono (b ∘ Tuple.sort b) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hw.1.comp (Tuple.sort b).injective)
  have hd := (hw.comp_equiv (Tuple.sort b)).isDisc h.isAdmissible.1 h.hasMorseLinkChords hT
    hb
  have h1 := (hd.isFramedDisc (hF _) fun i => hF _).fst_curve_ne
    (fun i => (hp _).fst_curve_ne (hF _)) (hF _).fst_curve_ne
  exact hr.superset ⟨d.start_mem.resolve_right fun h2 => h1.1
    ((congrArg Prod.fst ((hF d).endAt_fst false)).trans h2.1), d.finish_mem.resolve_right
      fun h2 => h1.2 ((congrArg Prod.fst ((hF d).endAt_fst true)).trans h2.1)⟩

/-- **Degrees of the cylinders**: those of the letters, and a disc that is no cylinder has a top of
larger degree than its other ends together. -/
theorem IsGeneric.exists_degree (h : M.IsGeneric J)
    (hs : IsSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p))) :
    ∃ deg : Chord (conormalCone K ∪ fibreCone p) × Bool → ℤ,
      (∀ a, deg (M.cylinder a) = M.degree a) ∧ ∀ T ∈ cylindricalTargets J, ∀ (m : ℕ)
        (b : Fin m → ℝ) (c : Chord (conormalCone K ∪ fibreCone p) × Bool)
        (e : Fin m → Chord (conormalCone K ∪ fibreCone p) × Bool) (w : ℂ → Phase),
        IsEndDisc T (conormalCone K ∪ fibreCone p) R (chordCylinders _) b c e w →
          0 < (chordCylinders _).action c → (∀ i, 0 < (chordCylinders _).action (e i)) →
            (m = 1 → ∑ i, (chordCylinders _).action (e i) < (chordCylinders _).action c) →
              ∑ i, deg (e i) < deg c := by
  obtain ⟨deg, hdeg, hoff⟩ := hs.exists_degree (range M.cylinder)
    fun i => (Chord.linkEquiv.symm i.1).degree
  refine ⟨deg, fun a => hdeg (mem_range_self a), fun T hT m b c e w hw hc he hne => ?_⟩
  by_cases hP : ∃ i, e i ∉ range M.cylinder
  · exact hoff T hT m b c e w hw he hne hP
  push Not at hP
  choose l hl using hP
  obtain rfl : (fun i => M.cylinder (l i)) = e := funext hl
  obtain ⟨a, rfl⟩ := h.mem_range_cylinder hT hw hc
  have hn := h.hasMorseLinkChords
  have hJ := h.isAdmissible.1
  set σ := Tuple.sort b
  have hb : StrictMono (b ∘ σ) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hw.1.comp σ.injective)
  have hd := (hw.comp_equiv σ).isDisc hJ hn hT hb
  have hdim := (LinkDisc.ofIsDisc hJ hd).one_le_dimension hn
    (h.isRegular ⟨_, (a, l ∘ σ), rfl, fun _ => ⟨rfl, rfl⟩⟩) fun ⟨h1, h2⟩ => by
      obtain rfl : m = 1 := h1
      have h3 : M.chord (l (σ 0)) = M.chord a := (h2 (0 : Fin 1)).1
      have h4 := hne rfl
      rw [Subsingleton.elim (σ 0) 0] at h3
      rw [Fin.sum_univ_one] at h4
      exact h4.ne (congrArg LinkChord.length h3)
  have h5 : ∑ i, ((M.chord (l (σ i))).degree : ℤ) < (M.chord a).degree := by
    have h6 : (1 : ℤ) ≤ (M.chord a).degree + ∑ i, -((M.chord (l (σ i))).degree : ℤ) := hdim
    rw [Finset.sum_neg_distrib] at h6
    linarith
  rw [Equiv.sum_comp σ fun i => ((M.chord (l i)).degree : ℤ)] at h5
  rw [Finset.sum_congr rfl fun i _ => hdeg (mem_range_self (l i))]
  exact h5.trans_eq (hdeg (mem_range_self a)).symm

end KnotContact.CountData

end
