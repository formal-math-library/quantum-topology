/-
Lemmas only: sectors after sheets are added.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Slope

/-!
# Sectors after sheets are added

More sheets make smaller sectors, so their smoothed indicators are smaller.  The indicator of an
acute sector drops at a point exactly when an added sheet is weighted there on both sides.

## Main results

* `FloerLinks.Lattice.sectorFun_le_of_subset`: added sheets lower the indicator.
* `FloerLinks.Lattice.exists_added_face_of_lt`: where it drops, an added sheet is weighted.
* `FloerLinks.Lattice.sectorFun_lt_of_added_face`: at a weighted added sheet it drops.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets sheets' : Set Square} {v : Vertex} {o a b : Octant} {p : ℝ × ℝ × ℝ} {q : Plane}

/-- Fewer sheets make larger sectors. -/
theorem SameSector.of_subset (hsub : sheets ⊆ sheets') (h : SameSector sheets' v o a) :
    SameSector sheets v o a :=
  Relation.ReflTransGen.mono (fun _ _ ⟨r, hr, e⟩ => ⟨r, fun he => hr (hsub he), e⟩) _ _ h

/-- An octant is weighted exactly when each of its sides is. -/
theorem octantWeight_pos_iff :
    0 < octantWeight v a p ↔ ∀ r, 0 < sideWeight (a.side r) (pointCoord r p - normalCoord r v) :=
  ⟨fun h r => (sideWeight_nonneg _ _).lt_of_ne' (prod_ne_zero_iff.1 h.ne' r (mem_planes r)),
    fun h => prod_pos fun r _ => h r⟩

/-- Moving a weighted octant towards a weighted one keeps it weighted. -/
theorem octantWeight_pos_flip (ha : 0 < octantWeight v a p) (hb : 0 < octantWeight v b p)
    (h : a.side q ≠ b.side q) : 0 < octantWeight v (a.flip q) p := by
  rw [octantWeight_pos_iff] at ha hb ⊢
  intro r
  rcases eq_or_ne r q with rfl | hr
  · rw [Octant.side_flip_self, ← Bool.eq_not.2 (Ne.symm h)]
    exact hb r
  · rw [Octant.side_flip_of_ne _ hr]
    exact ha r

/-- Across a face weighted on both sides the point lies in the overlap. -/
theorem abs_sub_lt_of_octantWeight_pos (ha : 0 < octantWeight v a p)
    (hb : 0 < octantWeight v (a.flip q) p) : |pointCoord q p - normalCoord q v| < 1 / 4 := by
  have h₁ := (octantWeight_pos_iff.1 ha) q
  have h₂ := (octantWeight_pos_iff.1 hb) q
  rw [Octant.side_flip_self] at h₂
  set x := pointCoord q p - (normalCoord q v : ℝ)
  obtain ⟨hl, hr⟩ : 0 < step x ∧ 0 < 1 - step x := by
    cases h : a.side q <;> simp [sideWeight, h] at h₁ h₂ <;> constructor <;> linarith
  refine abs_lt.2 ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · rw [step_of_le (by linarith)] at hl
    exact lt_irrefl _ hl
  · rw [step_of_ge h] at hr
    linarith

/-- Added sheets lower the indicator of a sector. -/
theorem sectorFun_le_of_subset (hsub : sheets ⊆ sheets') :
    sectorFun sheets' v o p ≤ sectorFun sheets v o p :=
  sum_le_sum_of_subset_of_nonneg (fun _ h => mem_sector.2 ((mem_sector.1 h).of_subset hsub))
    fun c _ _ => octantWeight_nonneg v c p

/-- **Where the indicator drops, an added sheet is weighted on both sides.** -/
theorem exists_added_face_of_lt (hac : IsAcuteAt sheets v) (hsub : sheets ⊆ sheets')
    (h₀ : 0 < sectorFun sheets' v o p) (h : sectorFun sheets' v o p < sectorFun sheets v o p) :
    ∃ a r, SameSector sheets' v o a ∧ IsExposed sheets' v a r ∧ ¬IsExposed sheets v a r ∧
      0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip r) p := by
  obtain ⟨a, ha, hwa⟩ := exists_ne_zero_of_sum_ne_zero h₀.ne'
  obtain ⟨b, hb, hb', hwb⟩ : ∃ b, SameSector sheets v o b ∧ ¬SameSector sheets' v o b ∧
      0 < octantWeight v b p := by
    by_contra! hn
    refine h.not_ge (le_of_eq ?_)
    refine (sum_subset (fun _ hc => mem_sector.2 ((mem_sector.1 hc).of_subset hsub))
      fun c hc hc' => le_antisymm (hn c (mem_sector.1 hc) fun e => hc' (mem_sector.2 e))
        (octantWeight_nonneg v c p)).symm
  have hsa := mem_sector.1 ha
  refine (hac.induction_toward ((hsa.of_subset hsub).symm.trans hb)
    (P := fun x y => SameSector sheets' v o x → 0 < octantWeight v x p →
      0 < octantWeight v y p → SameSector sheets' v o y ∨
        ∃ a r, SameSector sheets' v o a ∧ IsExposed sheets' v a r ∧ ¬IsExposed sheets v a r ∧
          0 < octantWeight v a p ∧ 0 < octantWeight v (a.flip r) p)
    (fun x hx _ _ => Or.inl hx) ?_ ?_ hsa ((octantWeight_nonneg v a p).lt_of_ne' hwa)
      hwb).resolve_left hb'
  · intro x y r hr hne ih hx hwx hwy
    by_cases he : IsExposed sheets' v x r
    · exact .inr ⟨x, r, hx, he, hr, hwx, octantWeight_pos_flip hwx hwy hne⟩
    · exact ih (hx.trans (SameSector.flip he)) (octantWeight_pos_flip hwx hwy hne) hwy
  · intro x y r hr hne ih hx hwx hwy
    have hwy' := octantWeight_pos_flip hwy hwx (Ne.symm hne)
    rcases ih hx hwx hwy' with h' | h'
    · by_cases he : IsExposed sheets' v (y.flip r) r
      · exact .inr ⟨y.flip r, r, h', he, fun e => hr (isExposed_flip_iff.1 e), hwy',
          by rwa [Octant.flip_flip]⟩
      · have := h'.trans (SameSector.flip he)
        rw [Octant.flip_flip] at this
        exact .inl this
    · exact .inr h'

/-- **At a weighted added sheet the indicator drops.** -/
theorem sectorFun_lt_of_added_face (hac' : IsAcuteAt sheets' v) (hsub : sheets ⊆ sheets')
    (ha : SameSector sheets' v o a) (he : IsExposed sheets' v a q)
    (hne : ¬IsExposed sheets v a q) (hw : 0 < octantWeight v (a.flip q) p) :
    sectorFun sheets' v o p < sectorFun sheets v o p :=
  sum_lt_sum_of_subset (fun _ h => mem_sector.2 ((mem_sector.1 h).of_subset hsub))
    (mem_sector.2 ((ha.of_subset hsub).trans (SameSector.flip hne)))
    (fun h => (hac'.sameSector_flip_iff (o := a) (p := q)).1 (ha.symm.trans (mem_sector.1 h)) he)
    hw fun c _ _ => octantWeight_nonneg v c p

/-- An exposed face weighted on its own side has a positive exposed weight on its axis. -/
theorem exposedWeight_pos (ha : SameSector sheets v o a) (he : IsExposed sheets v a q)
    (hw : 0 < octantWeight v a p) : 0 < exposedWeight sheets v o q p := by
  classical
  exact sum_pos' (fun _ _ => crossWeight_nonneg _ _ _) ⟨a, mem_filter.2 ⟨mem_sector.2 ha, he⟩,
    prod_pos fun r _ => octantWeight_pos_iff.1 hw r⟩

/-- The slope of a sector along one axis. -/
theorem fderiv_sectorFun_axis {d : Plane → ℤ} (hd : IsDirection sheets v o d) {e : ℝ × ℝ × ℝ}
    (he : ∀ r, r ≠ q → pointCoord r e = 0) :
    fderiv ℝ (sectorFun sheets v o) p e = -(pointCoord q e * d q *
      (deriv step (pointCoord q p - normalCoord q v) * exposedWeight sheets v o q p)) := by
  have hf : HasFDerivAt (sectorFun sheets v o) (fderiv ℝ (sectorFun sheets v o) p)
      ((fun t : ℝ => p + t • e) 0) := by
    simpa using (contDiff_sectorFun.differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
  rw [(hf.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl).unique
      (hasDerivAt_sectorFun hd p e 0), zero_smul, add_zero]
  refine congrArg Neg.neg (sum_eq_single q (fun r _ hr => ?_) fun h => absurd (mem_planes q) h)
  rw [he r hr, zero_mul, zero_mul]

end FloerLinks.Lattice
