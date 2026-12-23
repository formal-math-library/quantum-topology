/-
Lemmas only: the sectors at a vertex of the refined lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Refine
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineRegular
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector

/-!
# Sectors at a vertex of the refined lattice

A sector at a vertex of the fine lattice lies over a coarse sector.  Since acute sectors are
connected by steps on the axes on which two of their octants differ, conversely two fine octants
over one coarse sector are in one fine sector.

## Main results

* `FloerLinks.Lattice.sameSector_subsheets_iff`: sectors at a fine vertex.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {M : ℕ} {sheets : Set Square} {v : Vertex} {o o' : Octant}

/-- Off the coarse planes the coarse octant has the upper side. -/
theorem side_coarseOctant_of_not_on {p : Plane} (h : ¬OnCoarse M v p) :
    (coarseOctant M v o).side p = true := by
  cases p <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.side]

/-- On all three coarse planes the octants are the coarse ones. -/
theorem coarseOctant_eq_self (h : ∀ p, OnCoarse M v p) (o : Octant) : coarseOctant M v o = o :=
  Octant.ext_side fun p => side_coarseOctant_of_on (h p)

/-- Octants of one coarse octant are in one sector. -/
theorem sameSector_of_coarseOctant_eq (hM : 0 < M)
    (h : coarseOctant M v o = coarseOctant M v o') :
    SameSector (subsheets M sheets) v o o' := by
  have step : ∀ (a : Octant) (q : Plane), (OnCoarse M v q → a.side q = o'.side q) →
      ∃ b, SameSector (subsheets M sheets) v a b ∧ b.side q = o'.side q ∧
        ∀ r, r ≠ q → b.side r = a.side r := fun a q ha => by
    by_cases e : a.side q = o'.side q
    · exact ⟨a, .refl, e, fun _ _ => rfl⟩
    · refine ⟨a.flip q, SameSector.flip fun he => e (ha
        ((isExposed_refine_iff hM (S := sheets) fun _ => Iff.rfl).1 he).1), ?_,
        fun r hr => a.side_flip_of_ne hr⟩
      rw [Octant.side_flip_self]
      revert e
      cases a.side q <;> cases o'.side q <;> simp
  have hside : ∀ q, OnCoarse M v q → o.side q = o'.side q := fun q hq => by
    have := congrArg (fun a : Octant => a.side q) h
    simpa only [side_coarseOctant_of_on hq] using this
  obtain ⟨a, ha, ax, arest⟩ := step o .yz (hside _)
  obtain ⟨b, hb, hby, brest⟩ := step a .xz fun hq => (arest _ (by decide)).trans (hside _ hq)
  obtain ⟨c, hc, hcz, crest⟩ := step b .xy fun hq => by
    rw [brest _ (by decide), arest _ (by decide)]
    exact hside _ hq
  refine (ha.trans (hb.trans hc)).trans (?_ : SameSector _ v c o')
  rw [show c = o' from Octant.ext_side fun q => by
    cases q
    · exact hcz
    · rw [crest _ (by decide), hby]
    · rw [crest _ (by decide), brest _ (by decide), ax]]
  exact .refl

/-- **Sectors at a fine vertex.** -/
theorem sameSector_subsheets_iff (hM : 0 < M) (hac : IsAcuteAt sheets (coarseCube M v)) :
    SameSector (subsheets M sheets) v o o' ↔
      SameSector sheets (coarseCube M v) (coarseOctant M v o) (coarseOctant M v o') := by
  refine ⟨fun h => h.coarseOctant hM fun _ => Iff.rfl, fun h => hac.induction_toward h
    (P := fun a b => ∀ u u', coarseOctant M v u = a → coarseOctant M v u' = b →
      SameSector (subsheets M sheets) v u u') ?_ ?_ ?_ o o' rfl rfl⟩
  · rintro a u u' hu hu'
    exact sameSector_of_coarseOctant_eq hM (hu.trans hu'.symm)
  all_goals
    rintro a b p hp hne ih u u' rfl rfl
    have hon : OnCoarse M v p := by
      by_contra hn
      exact hne (by rw [side_coarseOctant_of_not_on hn, side_coarseOctant_of_not_on hn])
  · exact (SameSector.flip fun he =>
      hp ((isExposed_refine_iff hM (S := sheets) fun _ => Iff.rfl).1 he).2).trans
      (ih _ _ (coarseOctant_flip_of_on hon) rfl)
  · exact (ih _ _ rfl (coarseOctant_flip_of_on hon)).trans
      (SameSector.flip fun he =>
        hp ((isExposed_refine_iff hM (S := sheets) fun _ => Iff.rfl).1 he).2).symm

end FloerLinks.Lattice
