/-
Lemmas only: the sectors of a layout at a vertex of a finer lattice, seen from a coarse vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Refine
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector

/-!
# Octants over a coarse vertex

A vertex of the refined lattice lies over a coarse vertex seen from a side when on each axis it is
the refined coarse vertex or is inside the coarse interval on that side.  Its octants then lie over
octants of the coarse vertex.  When the sheets are acute, two octants are in one sector exactly
when the octants under them are.  After an extension of the layout in another region the exposed
and the negative faces are read off the octants under them.

## Main results

* `FloerLinks.Lattice.IsOver.sameSector_iff`: sectors of subdivided sheets.
* `FloerLinks.Lattice.Layout.IsExtension.isNegFace_over_iff`: negative faces of an extension
  outside its region.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {M : ℕ}

/-- On each axis the fine vertex is the refined coarse one or is inside the coarse interval on
the side of `t`. -/
def IsOver (M : ℕ) (v' v : Vertex) (t : Octant) : Prop :=
  ∀ p, normalCoord p v' = M * normalCoord p v ∨ ¬(M : ℤ) ∣ normalCoord p v' ∧
    normalCoord p v' / M = normalCoord p v - if t.side p then 0 else 1

/-- The coarse octant under an octant: the same side on the axes where the vertex is on a coarse
plane, and the side of `t` on the others. -/
def overOctant (M : ℕ) (v' : Vertex) (t o : Octant) : Octant :=
  (if (M : ℤ) ∣ normalCoord .yz v' then o.1 else t.1,
    if (M : ℤ) ∣ normalCoord .xz v' then o.2.1 else t.2.1,
    if (M : ℤ) ∣ normalCoord .xy v' then o.2.2 else t.2.2)

/-- The sides of the coarse octant. -/
theorem side_overOctant (M : ℕ) (v' : Vertex) (t o : Octant) (p : Plane) :
    (overOctant M v' t o).side p =
      if (M : ℤ) ∣ normalCoord p v' then o.side p else t.side p := by
  cases p <;> rfl

/-- Below a point off the coarse lattice is the same coarse interval. -/
theorem sub_one_ediv_of_not_dvd (hM : 0 < M) {x : ℤ} (h : ¬(M : ℤ) ∣ x) :
    (x - 1) / (M : ℤ) = x / M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h₁ := Int.mul_ediv_add_emod x M
  have h₂ := Int.emod_nonneg x hM'.ne'
  have h₃ := Int.emod_lt_of_pos x hM'
  have h₄ : 0 < x % M := lt_of_le_of_ne h₂ fun e => h (Int.dvd_of_emod_eq_zero e.symm)
  rw [Int.ediv_eq_iff_of_pos hM']
  constructor <;> nlinarith

variable {S F : Set Square} {v v' : Vertex} {t o a b : Octant} {p : Plane}

/-- On a coarse plane the vertices agree. -/
theorem IsOver.eq_of_dvd (h : IsOver M v' v t) (hp : (M : ℤ) ∣ normalCoord p v') :
    normalCoord p v' = M * normalCoord p v :=
  (h p).elim id fun h => absurd hp h.1

/-- **The cubes under the octants.** -/
theorem IsOver.coarseCube_octantCube (h : IsOver M v' v t) (hM : 0 < M) (o : Octant) :
    coarseCube M (octantCube v' o) = octantCube v (overOctant M v' t o) := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ext_normalCoord fun p => ?_
  rw [show normalCoord p (coarseCube M (octantCube v' o)) = normalCoord p (octantCube v' o) / M by
    cases p <;> rfl, normalCoord_octantCube, normalCoord_octantCube, side_overOctant]
  by_cases hp : (M : ℤ) ∣ normalCoord p v'
  · rw [if_pos hp, h.eq_of_dvd hp]
    cases o.side p
    · simp [mul_sub_one_ediv hM]
    · simp [Int.mul_ediv_cancel_left _ hM']
  · rw [if_neg hp, ← ((h p).resolve_left fun e => hp ⟨_, e⟩).2]
    cases o.side p
    · simp [sub_one_ediv_of_not_dvd hM hp]
    · simp

/-- A subdividing face is on a coarse plane. -/
theorem dvd_of_isSubsquare_octantFace {s : Square} (h : IsSubsquare M s (octantFace v' o p)) :
    (M : ℤ) ∣ normalCoord p v' := by
  obtain ⟨c, q⟩ := s
  obtain ⟨e, h⟩ := h
  cases p <;> cases q <;> simp [octantFace] at e <;> exact ⟨_, h.2.2⟩

/-- On a coarse plane a face subdivides the face of the octant under it. -/
theorem IsOver.isSubsquare_octantFace (h : IsOver M v' v t) (hM : 0 < M)
    (hp : (M : ℤ) ∣ normalCoord p v') :
    IsSubsquare M (octantFace v (overOctant M v' t o) p) (octantFace v' o p) := by
  have e := h.coarseCube_octantCube hM o
  cases p
  · exact ⟨rfl, congrArg Vertex.x e, congrArg Vertex.y e, h.eq_of_dvd hp⟩
  · exact ⟨rfl, congrArg Vertex.x e, congrArg Vertex.z e, h.eq_of_dvd hp⟩
  · exact ⟨rfl, congrArg Vertex.y e, congrArg Vertex.z e, h.eq_of_dvd hp⟩

/-- **Exposure between subdivided sheets.** -/
theorem IsOver.isExposed_subsheets_iff (h : IsOver M v' v t) (hM : 0 < M) :
    IsExposed (subsheets M S) v' o p ↔
      (M : ℤ) ∣ normalCoord p v' ∧ IsExposed S v (overOctant M v' t o) p := by
  refine ⟨fun ⟨s, hs, hsub⟩ => ?_, fun ⟨hp, he⟩ => ⟨_, he, h.isSubsquare_octantFace hM hp⟩⟩
  have hp := dvd_of_isSubsquare_octantFace hsub
  exact ⟨hp, by rwa [hsub.eq hM (h.isSubsquare_octantFace hM hp)] at hs⟩

/-- Flipping across a coarse plane flips the coarse octant. -/
theorem overOctant_flip (hp : (M : ℤ) ∣ normalCoord p v') (o : Octant) :
    overOctant M v' t (o.flip p) = (overOctant M v' t o).flip p := by
  cases p <;> simp [overOctant, Octant.flip, hp]

/-- Flipping on another axis keeps the coarse octant. -/
theorem overOctant_flip_of_not_dvd (hp : ¬(M : ℤ) ∣ normalCoord p v') (o : Octant) :
    overOctant M v' t (o.flip p) = overOctant M v' t o := by
  cases p <;> simp [overOctant, Octant.flip, hp]

/-- Octants over different sides are on a coarse plane. -/
theorem dvd_of_side_ne (h : (overOctant M v' t a).side p ≠ (overOctant M v' t b).side p) :
    (M : ℤ) ∣ normalCoord p v' := by
  by_contra hp
  simp [side_overOctant, hp] at h

/-- Octants over one coarse octant are joined across the squares inside the coarse cube. -/
theorem sameSector_of_overOctant_eq
    (hF : ∀ c q, overOctant M v' t c = overOctant M v' t a → IsExposed F v' c q →
      (M : ℤ) ∣ normalCoord q v')
    (h : overOctant M v' t a = overOctant M v' t b) : SameSector F v' a b := by
  have move : ∀ (q : Plane) (c : Octant), overOctant M v' t c = overOctant M v' t a →
      ∃ c', SameSector F v' c c' ∧ overOctant M v' t c' = overOctant M v' t a ∧
        c'.side q = b.side q ∧ ∀ r, r ≠ q → c'.side r = c.side r := by
    intro q c hc
    by_cases hq : c.side q = b.side q
    · exact ⟨c, .refl, hc, hq, fun _ _ => rfl⟩
    · have hd : ¬(M : ℤ) ∣ normalCoord q v' := fun hd => hq (by
        simpa [side_overOctant, hd] using congrArg (Octant.side · q) (hc.trans h))
      refine ⟨c.flip q, SameSector.flip fun he => hd (hF c q hc he),
        (overOctant_flip_of_not_dvd hd c).trans hc, ?_, fun r hr => c.side_flip_of_ne hr⟩
      rw [Octant.side_flip_self]
      cases hb : b.side q <;> simp_all
  obtain ⟨c₁, s₁, h₁, e₁, -⟩ := move .xy a rfl
  obtain ⟨c₂, s₂, h₂, e₂, k₂⟩ := move .xz c₁ h₁
  obtain ⟨c₃, s₃, -, e₃, k₃⟩ := move .yz c₂ h₂
  have e : c₃ = b := Octant.ext_side fun q => by
    cases q
    · rw [k₃ _ (by decide), k₂ _ (by decide), e₁]
    · rw [k₃ _ (by decide), e₂]
    · exact e₃
  exact e ▸ (s₁.trans s₂).trans s₃

/-- **Sectors over a coarse vertex**, for sheets that are the subdivided ones at the octants over
the coarse sector. -/
theorem IsOver.sameSector_iff (hac : IsAcuteAt S v)
    (hF : ∀ c q, SameSector S v (overOctant M v' t o) (overOctant M v' t c) →
      (IsExposed F v' c q ↔
        (M : ℤ) ∣ normalCoord q v' ∧ IsExposed S v (overOctant M v' t c) q)) :
    SameSector F v' o a ↔ SameSector S v (overOctant M v' t o) (overOctant M v' t a) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · induction hs with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      obtain ⟨q, hq, rfl⟩ := hcd
      by_cases hd : (M : ℤ) ∣ normalCoord q v'
      · rw [overOctant_flip hd]
        exact ih.trans (SameSector.flip fun he => hq ((hF c q ih).2 ⟨hd, he⟩))
      · rwa [overOctant_flip_of_not_dvd hd]
  · refine hac.induction_toward hs (P := fun x y => SameSector S v (overOctant M v' t o) x →
      SameSector S v (overOctant M v' t o) y → ∀ c d, overOctant M v' t c = x →
        overOctant M v' t d = y → SameSector F v' c d) ?_ ?_ ?_ .refl hs o a rfl rfl
    · intro x hx _ c d hc hd
      refine sameSector_of_overOctant_eq (fun e q he hexp => ?_) (hc.trans hd.symm)
      exact ((hF e q (by rw [he, hc]; exact hx)).1 hexp).1
    · intro x y q hq hne ih hx hy c d hc hd
      subst hc hd
      have hdv := dvd_of_side_ne hne
      refine (SameSector.flip fun he => hq ((hF c q hx).1 he).2).trans
        (ih (hx.trans (SameSector.flip hq)) hy (c.flip q) d (overOctant_flip hdv c) rfl)
    · intro x y q hq hne ih hx hy c d hc hd
      subst hc hd
      have hdv := dvd_of_side_ne hne
      refine (ih hx (hy.trans (SameSector.flip hq)) c (d.flip q) rfl (overOctant_flip hdv d)).trans
        (SameSector.flip fun he => hq ((hF d q hy).1 he).2).symm

namespace Layout.IsExtension

variable {L L' : Layout} {c₀ : Vertex}

/-- **Exposure outside the region of an extension.** -/
theorem isExposed_over_iff (h : L.IsExtension L' M c₀) (hv : IsOver M v' v t)
    (hout : ¬SameRegion L.sheets c₀ (octantCube v (overOctant M v' t a))) :
    IsExposed L'.sheets v' a p ↔
      (M : ℤ) ∣ normalCoord p v' ∧ IsExposed L.sheets v (overOctant M v' t a) p := by
  rw [← hv.isExposed_subsheets_iff h.pos]
  refine ⟨fun he => h.mem_subsheets (up := a.side p) he ?_, fun he => h.subsheets_subset he⟩
  rwa [cubeOn_octantFace, hv.coarseCube_octantCube h.pos]

/-- **Negative faces outside the region of an extension.** -/
theorem isNegFace_over_iff (h : L.IsExtension L' M c₀) (hv : IsOver M v' v t)
    (hout : ¬SameRegion L.sheets c₀ (octantCube v (overOctant M v' t a))) :
    IsNegFace L'.sheets L'.neg v' a p ↔
      (M : ℤ) ∣ normalCoord p v' ∧ IsNegFace L.sheets L.neg v (overOctant M v' t a) p := by
  unfold IsNegFace
  rw [h.isExposed_over_iff hv hout, and_assoc]
  refine and_congr_right fun hp => and_congr_right fun he => ?_
  rw [(h.keep _ he _ (hv.isSubsquare_octantFace h.pos hp)).2.1, side_overOctant, if_pos hp]

end Layout.IsExtension

end FloerLinks.Lattice
