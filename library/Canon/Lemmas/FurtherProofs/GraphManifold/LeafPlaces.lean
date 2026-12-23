/-
Automorphisms of leaf orders that move no fixed point of another one along a line.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPairs
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSlope

/-!
# Ends that are not vertical

The fixed points of the fibre `h` separate the points of a leaf order.  The curve `s` round an end
that is not vertical moves some point without passing a fixed point of `h`, and at a torus it keeps
a line without fixed points of `h`.  Two such lines are equal if no fixed point of `h` separates
them.

## Main results

* `LeafOrder.exists_forall_above_iff`: the point.
* `LeafOrder.exists_isLine_of_not_isVertical`: the line.
* `LeafOrder.apply_mem_iff`: what keeps the line.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {J J' : Set L} {g h s : L ≃o L} {w x y : L}

theorem apply_eq_of_cmp (hs : ¬ IsVertical h s) (hw : h w = w) (h' : Cmp w (s w)) : s w = w := by
  by_contra hne
  exact hs (.inl ⟨w, hw, h'.imp (fun h => h.lt_of_ne' hne) fun h => h.lt_of_ne hne⟩)

variable [IsLeafOrder L]

theorem not_nested_of_not_isVertical (hs : ¬ IsVertical h s) (hw : h w = w) :
    ¬ Nested w (s w) ∧ ¬ Nested (s w) w := by
  refine not_or.1 fun h' => ?_
  have h₁ := apply_eq_of_cmp hs hw ((cmp_or_alternates h').resolve_right fun h => hs (.inr h))
  rcases h' with h' | h'
  exacts [h'.ne h₁.symm, h'.ne h₁]

/-- If an automorphism moves a point upwards, it moves upwards what lies in between. -/
theorem lt_apply_of_le_of_lt (h₁ : x ≤ w) (h₂ : w < s x) : w < s w :=
  lt_apply_of_mem_axis (h₁.trans_lt h₂)
    ⟨1, (s.symm_apply_le.2 (h₁.trans h₂.le)).trans h₁, h₂.le⟩

/-- The curve round an end that is not vertical moves some point without passing a fixed point of
the fibre. -/
theorem exists_forall_above_iff (hs : ¬ IsVertical h s) :
    ∃ x, ∀ w, h w = w → (Above w x ↔ Above w (s x)) := by
  obtain ⟨x, hx⟩ := not_forall_not.1 fun h => hs (.inr h)
  refine ⟨x, fun w hw => ⟨fun h₁ => ?_, fun h₁ => ?_⟩⟩
  all_goals by_contra h₂
  · obtain ⟨h₃, h₄⟩ := le_and_lt_of_cmp hx.symm h₂ h₁
    have h₅ := lt_apply_of_le_of_lt (s := s⁻¹) h₃ (by simpa using h₄)
    exact hs (.inl ⟨w, hw, .inr (s.lt_symm_apply.1 h₅)⟩)
  · obtain ⟨h₃, h₄⟩ := le_and_lt_of_cmp hx h₂ h₁
    exact hs (.inl ⟨w, hw, .inl (lt_apply_of_le_of_lt h₃ h₄)⟩)

/-- A torus that is not vertical keeps a line without fixed points of the fibre. -/
theorem exists_isLine_of_not_isVertical (hc : Commute s h) (hno : ∀ x, h x = x → s x ≠ x)
    (hh : ¬ Alternates h) (hs : ¬ IsVertical h s) :
    ∃ J, IsLine J ∧ (∀ x, s x ∈ J ↔ x ∈ J) ∧ (∀ x, h x ∈ J ↔ x ∈ J) ∧ ∀ x ∈ J, h x ≠ x := by
  obtain ⟨x, h₁, h₂⟩ | h' | h' | h' := exists_fixed_or_keepAxis hc
  · exact absurd h₁ (hno x h₂)
  · obtain ⟨e, t, ht, -, -, hs', hh'⟩ := h'
    have hJ := isLine_axis ht.le
    exact ⟨_, hJ, hs', hh', fun x hx h₁ =>
      hno x h₁ (apply_eq_of_cmp hs h₁ (hJ.cmp x hx _ ((hs' x).2 hx)))⟩
  · exact absurd (.inr h') hs
  · exact absurd h' hh

/-- A fixed point of `h` does not separate two points of a line without fixed points of `h`. -/
theorem above_iff_of_mem_line (hJ : IsLine J) (hh : ∀ x ∈ J, h x ≠ x) (hx : x ∈ J) (hy : y ∈ J)
    (hw : h w = w) : Above w x ↔ Above w y := by
  have key {x y} (hx : x ∈ J) (hy : y ∈ J) (h₁ : Above w x) : Above w y := by
    by_contra h₂
    have h₃ := le_and_lt_of_cmp (hJ.cmp y hy x hx) h₂ h₁
    exact hh w (hJ.ordConnected.out hy hx ⟨h₃.1, h₃.2.le⟩) hw
  exact ⟨key hx hy, key hy hx⟩

/-- Between two invariant lines without fixed points, one beyond the end of the other, lies a fixed
point. -/
theorem exists_fixed_of_forall_above (hJ : IsLine J) (hhJ : ∀ x, h x ∈ J ↔ x ∈ J)
    (hh : ∀ x ∈ J, h x ≠ x) (hy : ∀ j ∈ J, Above j y) (h' : Cmp (h y) y) :
    ∃ l, h l = l ∧ (∀ j ∈ J, j ≤ l) ∧ (y = l ∨ Above l y) := by
  have hmax : ∀ j ∈ J, ∃ i ∈ J, j < i := fun j hj => by
    rcases hJ.cmp j hj _ ((hhJ j).2 hj) with h₁ | h₁
    · exact ⟨_, (hhJ j).2 hj, h₁.lt_of_ne' (hh j hj)⟩
    · exact ⟨h.symm j, (hhJ _).1 (by simpa using hj), h.lt_symm_apply.2 (h₁.lt_of_ne (hh j hj))⟩
  obtain ⟨l, hl⟩ := exists_isExit hJ hmax hy
  exact ⟨l, ((hl.map h hhJ).of_mem hJ hmax hy h').unique hJ hl, hl.le, hl.eq_or_above⟩

/-- Two invariant lines without fixed points that are not separated by a fixed point are equal. -/
theorem eq_of_forall_above_iff (hJ : IsLine J) (hJ' : IsLine J') (hhJ : ∀ x, h x ∈ J ↔ x ∈ J)
    (hhJ' : ∀ x, h x ∈ J' ↔ x ∈ J') (hh : ∀ x ∈ J, h x ≠ x) (hh' : ∀ x ∈ J', h x ≠ x) (hx : x ∈ J)
    (hy : y ∈ J') (h' : ∀ w, h w = w → (Above w x ↔ Above w y)) : J = J' := by
  by_cases hne : (J ∩ J').Nonempty
  · obtain ⟨z, hz, hz'⟩ := hne
    exact (subset_of_invariant (f := fun _ : Unit => h) hJ hJ' (fun _ => hhJ) (fun _ => hhJ')
      (fun ⟨s, hs, h₁⟩ => hh s hs (h₁ ())) hz hz').antisymm
      (subset_of_invariant (f := fun _ : Unit => h) hJ' hJ (fun _ => hhJ') (fun _ => hhJ)
        (fun ⟨s, hs, h₁⟩ => hh' s hs (h₁ ())) hz' hz)
  have hyy := hJ'.cmp _ ((hhJ' y).2 hy) y hy
  have hside {j a b} (hj : j ∈ J) (ha : a ∈ J') (hb : b ∈ J') (h₁ : Above j a) : Above j b := by
    by_contra h₂
    have h₃ := le_and_lt_of_cmp (hJ'.cmp b hb a ha) h₂ h₁
    exact hne ⟨j, hj, hJ'.ordConnected.out hb ha ⟨h₃.1, h₃.2.le⟩⟩
  by_cases hall : ∀ j ∈ J, Above j y
  · obtain ⟨l, hl, h₁, rfl | h₂⟩ := exists_fixed_of_forall_above hJ hhJ hh hall hyy
    exacts [absurd hl (hh' y hy), absurd ((h' l hl).2 h₂) (not_above_of_le (h₁ x hx))]
  by_cases hnone : ∃ j ∈ J, Above j y
  · push Not at hall
    obtain ⟨⟨b, hb, hb'⟩, ⟨j, hj⟩⟩ := And.intro hall hnone
    have hK (k) : h k ∈ {j ∈ J | Above j y} ↔ k ∈ {j ∈ J | Above j y} := by
      refine (and_congr_right fun hk => ?_).trans (and_congr_left' (hhJ k))
      rw [← above_map h (l := k)]
      exact ⟨hside hk hy ((hhJ' y).2 hy), hside hk ((hhJ' y).2 hy) hy⟩
    obtain ⟨s, hs, h₁⟩ := exists_fixed_of_bounded (f := fun _ : Unit => h) hJ (fun _ => hhJ)
      (fun k hk => hk.1) ⟨j, hj⟩ (fun _ => hK) hb fun k hk =>
        (hJ.cmp k hk.1 b hb).resolve_right fun h => hb' (hk.2.of_le h)
    exact absurd (h₁ ()) (hh s hs)
  · push Not at hnone
    have hb (j) (hj : j ∈ J) : Below j y := ⟨fun e => hne ⟨j, hj, e ▸ hy⟩, hnone j hj⟩
    obtain ⟨l, hl, h₁, rfl | h₂⟩ := exists_fixed_of_forall_above (h := h.dual)
      (y := OrderDual.toDual y) hJ.dual hhJ hh
      (fun j hj => above_toDual (l := OrderDual.ofDual j) |>.2 (hb j hj)) hyy.symm
    · exact absurd hl (hh' y hy)
    · refine absurd ((h' (OrderDual.ofDual l) hl).1 (above_of_lt ?_))
        (above_toDual (l := OrderDual.ofDual l) |>.1 h₂).2
      exact (show OrderDual.ofDual l ≤ x from h₁ x hx).lt_of_ne' fun e => hh x hx (e ▸ hl)

/-- A line without fixed points of `h` is kept by what commutes with `h` and does not move the line
across a fixed point of `h`. -/
theorem apply_mem_iff (hJ : IsLine J) (hhJ : ∀ x, h x ∈ J ↔ x ∈ J) (hh : ∀ x ∈ J, h x ≠ x)
    (hc : Commute g h) (hx : x ∈ J) (h' : ∀ w, h w = w → (Above w x ↔ Above w (g x))) (y : L) :
    g y ∈ J ↔ y ∈ J := by
  have hc' (y) : h (g.symm y) = g.symm (h y) :=
    (g.symm_apply_eq.2 (by simpa using (DFunLike.congr_fun hc (g.symm y)).symm)).symm
  have hJ' : IsLine (g.symm ⁻¹' J) := ⟨⟨g x, by simpa⟩,
    hJ.ordConnected.preimage_mono g.symm.monotone,
    fun a ha b hb => (hJ.cmp _ ha _ hb).imp g.symm.le_iff_le.1 g.symm.le_iff_le.1⟩
  have h₁ : J = g.symm ⁻¹' J := eq_of_forall_above_iff hJ hJ' hhJ
    (fun y => by rw [Set.mem_preimage, ← hc', hhJ, Set.mem_preimage]) hh
    (fun y hy e => hh _ hy (by rw [hc', e])) hx (by simpa) h'
  exact (Set.ext_iff.1 h₁ (g y)).trans (by simp)

end FurtherProofs.GraphManifold.LeafOrder
