/-
Lemmas only: old faces seen by a new sector.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineVertex
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer

/-!
# Old faces seen by a new sector

In the refined lattice let sheets be added so that, where a vertex lies on two coarse planes, none
of them is in a coarse plane inside an old sector that reaches old sheets there.  Then a new
sector sees every old face that its old sector sees near a point: a copy of the face, moved only
off the coarse planes, is exposed in the new sector, weighted and with the same negative side.

## Main results

* `FloerLinks.Lattice.exists_kept_face`: the copy of an old face.
-/

open Grid.Cubical

noncomputable section

namespace FloerLinks.Lattice

variable {M : ℕ} {sheets sheets' : Set Square} {v : Vertex} {o a : Octant} {q : Plane}
  {p : ℝ × ℝ × ℝ}

/-- **A new sector sees a copy of each old face near the point.** -/
theorem exists_kept_face {neg : Square → Bool} (hM : 0 < M)
    (hac : IsAcuteAt sheets (coarseCube M v)) (hsub : subsheets M sheets ⊆ sheets')
    (hneg : ∀ s ∈ sheets, ∀ t t', IsSubsquare M s t → IsSubsquare M s t' → neg t = neg t')
    (hline : ∀ r r', r ≠ r' → OnCoarse M v r → OnCoarse M v r' →
      (∃ b s, SameSector (subsheets M sheets) v o b ∧ IsExposed (subsheets M sheets) v b s) → ∀ b,
      SameSector (subsheets M sheets) v o b → ∀ s, OnCoarse M v s →
        IsExposed sheets' v b s → IsExposed (subsheets M sheets) v b s)
    (h₀ : 0 < sectorFun sheets' v o p) (ha : SameSector (subsheets M sheets) v o a)
    (he : IsExposed (subsheets M sheets) v a q) (hw : 0 < octantWeight v a p)
    (hw' : 0 < octantWeight v (a.flip q) p) :
    ∃ a', SameSector sheets' v o a' ∧ IsExposed (subsheets M sheets) v a' q ∧
      IsExposed sheets' v a' q ∧ 0 < octantWeight v a' p ∧
      0 < octantWeight v (a'.flip q) p ∧
      neg (octantFace v a' q) = neg (octantFace v a q) ∧ a'.side q = a.side q := by
  classical
  obtain ⟨b, hb, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₀.ne'
  replace hb := mem_sector.1 hb
  replace hwb : 0 < octantWeight v b p := (octantWeight_nonneg v b p).lt_of_ne' hwb
  have hex : ∀ c r, IsExposed (subsheets M sheets) v c r ↔ OnCoarse M v r ∧
      IsExposed sheets (coarseCube M v) (coarseOctant M v c) r := fun c r =>
    isExposed_refine_iff hM fun _ => Iff.rfl
  have hacf : IsAcuteAt (subsheets M sheets) v := hac.refine hM fun _ => Iff.rfl
  have hon : OnCoarse M v q := ((hex a q).1 he).1
  let f : Plane → Bool := fun r => if OnCoarse M v r then a.side r else b.side r
  let a' : Octant := (f .yz, f .xz, f .xy)
  have hf : ∀ r, a'.side r = f r := fun r => by cases r <;> rfl
  have hfon : ∀ r, OnCoarse M v r → a'.side r = a.side r := fun r hr => by
    rw [hf]; exact if_pos hr
  have hfoff : ∀ r, ¬OnCoarse M v r → a'.side r = b.side r := fun r hr => by
    rw [hf]; exact if_neg hr
  have hco : coarseOctant M v a' = coarseOctant M v a := Octant.ext_side fun r => by
    by_cases hr : OnCoarse M v r
    · rw [side_coarseOctant_of_on hr, side_coarseOctant_of_on hr, hfon r hr]
    · rw [side_coarseOctant_of_not_on hr, side_coarseOctant_of_not_on hr]
  have hold : SameSector (subsheets M sheets) v o a' :=
    ha.trans (sameSector_of_coarseOctant_eq hM hco.symm)
  have he' : IsExposed (subsheets M sheets) v a' q := by
    rw [hex] at he ⊢
    exact ⟨he.1, hco ▸ he.2⟩
  have hwa' : 0 < octantWeight v a' p := octantWeight_pos_iff.2 fun r => by
    by_cases hr : OnCoarse M v r
    · exact hfon r hr ▸ octantWeight_pos_iff.1 hw r
    · exact hfoff r hr ▸ octantWeight_pos_iff.1 hwb r
  have hwa'' : 0 < octantWeight v (a'.flip q) p := octantWeight_pos_iff.2 fun r => by
    rcases eq_or_ne r q with rfl | hr
    · have := octantWeight_pos_iff.1 hw' r
      rw [Octant.side_flip_self] at this ⊢
      rwa [hfon r hon]
    · rw [Octant.side_flip_of_ne _ hr]
      exact octantWeight_pos_iff.1 hwa' r
  refine ⟨a', ?_, he', hsub he', hwa', hwa'', ?_, hfon q hon⟩
  swap
  · obtain ⟨s, hs, hsq⟩ := he'
    obtain ⟨t, ht, htq⟩ := he
    obtain rfl : s = t := by
      rw [isSubsquare_octantFace_iff hM] at hsq htq
      rw [hsq.2, htq.2, hco]
    exact hneg s hs _ _ hsq htq
  refine hb.trans ?_
  have hbold : SameSector (subsheets M sheets) v o b := hb.of_subset hsub
  by_cases h2 : ∃ r, r ≠ q ∧ OnCoarse M v r
  · -- on two coarse planes no added sheet is met on the way
    obtain ⟨r, hrq, hr⟩ := h2
    refine hacf.induction_toward (hbold.symm.trans hold)
      (P := fun x y => (∀ s, x.side s ≠ y.side s → OnCoarse M v s) →
        SameSector (subsheets M sheets) v o x → SameSector (subsheets M sheets) v o y →
          SameSector sheets' v x y)
      (fun x _ _ _ => .refl) ?_ ?_
      (fun s hs => by_contra fun hn => hs (hfoff s hn).symm) hbold hold
    · intro x y s hs hne ih hd hx hy
      refine (SameSector.flip fun h =>
        hs (hline r q hrq hr hon ⟨a, q, ha, he⟩ x hx s (hd s hne) h)).trans
        (ih (fun u hu => hd u fun e => hu ?_) (hx.trans (SameSector.flip hs)) hy)
      rwa [Octant.side_flip_of_ne _ fun h : u = s => hne (h ▸ e)]
    · intro x y s hs hne ih hd hx hy
      refine (ih (fun u hu => hd u fun e => hu ?_) hx (hy.trans (SameSector.flip hs))).trans
        (SameSector.flip fun h => hs (hline r q hrq hr hon ⟨a, q, ha, he⟩ y hy s (hd s hne) h)).symm
      rwa [Octant.side_flip_of_ne _ fun h : u = s => hne (h ▸ e)]
  · -- on one coarse plane the two octants agree on it
    push Not at h2
    have hq : b.side q = a'.side q := by
      refine hacf b a' q (hbold.symm.trans hold) ?_ he'
      by_cases h : b.side q = a'.side q
      · rwa [show b = a' from Octant.ext_side fun r => (eq_or_ne r q).elim (fun e => e ▸ h)
          fun hr => (hfoff r (h2 r hr)).symm]
      · rwa [show b = a'.flip q from Octant.ext_side fun r => by
          rcases eq_or_ne r q with rfl | hr
          · rw [Octant.side_flip_self]
            exact Bool.eq_not.2 h
          · rw [Octant.side_flip_of_ne _ hr]
            exact (hfoff r (h2 r hr)).symm, isExposed_flip_iff]
    rw [show b = a' from Octant.ext_side fun r =>
      (eq_or_ne r q).elim (fun e => e ▸ hq) fun hr => (hfoff r (h2 r hr)).symm]

end FloerLinks.Lattice
