import Canon.Lemmas.FurtherNotions.SingularManifold.Profile

/-!
# The coordinates form a profile

The coordinates of a stratum are a smooth embedding in which changing a small distance changes one
coordinate.
-/

open Bundle HigherBord Set Function Real

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem) {i i' : Fin k} {j : Fin (k + 1)}

section Foot

omit C in
/-- The point beneath a point of an open stratum of a link is in an open stratum. -/
theorem indicator_mem_openLinkPoints {j : Fin ((i : ℕ) + 1)} {j' : Fin ((i : ℕ) + 1)} (hj : j ≤ j')
    {x : S.linkPoints i j} (hx : x ∈ S.openLinkPoints i j)
    (h : ((stratumCoords i (j' : ℕ)).indicator x.1.1, x.1.2) ∈ S.linkPoints i j') :
    (⟨((stratumCoords i (j' : ℕ)).indicator x.1.1, x.1.2), h⟩ : S.linkPoints i j') ∈
      S.openLinkPoints i j' := by
  intro i'' hi''
  show (stratumCoords i (j' : ℕ)).indicator x.1.1 (radialCoord i i'') ≠ 0
  rw [indicator_of_mem ((ConeSpace.radialCoord_mem_stratumCoords_iff i'' _).2 hi'')]
  exact hx i'' ((Fin.le_def.1 hj).trans hi'')

/-- The point of a less deep stratum beneath follows a change of the distance. -/
theorem foot_slide_of_lt (h' : (j : ℕ) ≤ i') (hi : i' < i) (hne : Nonempty (S.Stratum i'.succ))
    {y : S.Stratum j} (hy : C.height i j y < 4 * C.a) (hy' : C.height i' j y < 4 * C.a) {r : ℝ}
    (h0 : 0 < r) (hr : r < 4 * C.a) :
    C.foot i' j hne (C.slide i j (r, y)) = C.slide i i'.succ (r, C.foot i' j hne y) := by
  have h : (j : ℕ) ≤ i := h'.trans hi.le
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h y hy
  have h1 := C.slide_eq h hx (C.height_pos i j y) hy h0 hr e
  obtain ⟨h2, h3⟩ := C.height_link i i' j h' hi x hx _ (C.height_pos i j y) hy y e
  have h4 : x.1.1 (radialCoord i i') < 4 * C.a := by
    rw [h2] at hy'
    exact (min_lt_iff.1 hy').resolve_right (lt_irrefl _)
  obtain ⟨h5, h6⟩ := (h3 h4).2 hne
  obtain ⟨h7, h8⟩ := ((C.height_link i i' j h' hi x hx _ h0 hr _ h1).2 h4).2 hne
  refine Subtype.ext (h8.trans ?_)
  exact (C.slide_eq (j := i'.succ) hi (indicator_mem_openLinkPoints
    (j' := linkIdx (i := i) (j := i'.succ) hi) (Fin.le_def.2 (h'.trans (Nat.le_succ _))) hx h5)
    (C.height_pos i j y) hy h0 hr h6).symm

/-- The point of a deeper stratum beneath does not change with the distance from a less deep one. -/
theorem foot_slide_of_gt (h : (j : ℕ) ≤ i') (hi : i' < i) (hne : Nonempty (S.Stratum i.succ))
    {y : S.Stratum j} (hy : C.height i j y < 4 * C.a) (hy' : C.height i' j y < 4 * C.a) {r : ℝ}
    (h0 : 0 < r) (hr : r < 4 * C.a) :
    C.foot i j hne (C.slide i' j (r, y)) = C.foot i j hne y := by
  have h' : (j : ℕ) ≤ i := h.trans hi.le
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h' y hy
  obtain ⟨h2, h3⟩ := C.height_link i i' j h hi x hx _ (C.height_pos i j y) hy y e
  have h4 : x.1.1 (radialCoord i i') < 4 * C.a := by
    rw [h2] at hy'
    exact (min_lt_iff.1 hy').resolve_right (lt_irrefl _)
  obtain ⟨h5, h6⟩ := (h3 h4).1 r h0 hr
  rw [(C.apply_cone i j h' hne x hx _ (C.height_pos i j y) hy y e).2.1,
    (C.apply_cone i j h' hne _ (update_mem_openLinkPoints hx h0 h5) _ (C.height_pos i j y) hy _
      h6).2.1]

end Foot

/-- The levelled distance from a deeper stratum is smooth. -/
theorem contMDiff_levelOff_height (h : (j : ℕ) ≤ i) : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞
    fun y : S.Stratum j => levelOff C.a (C.height i j y) := by
  have ha := C.pos
  intro y
  rcases lt_or_ge (C.height i j y) (4 * C.a) with hy | hy
  · exact (contDiff_levelOff.contMDiff.comp_contMDiffOn (C.smooth_height i j h)).contMDiffAt
      ((isOpen_lt (C.continuous_height i j h) continuous_const).mem_nhds hy)
  · refine (contMDiffAt_const (c := 3 * C.a)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (C.continuous_height i j h)).mem_nhds
      (show 3 * C.a < C.height i j y by linarith)] with x hx
    exact levelOff_of_three_mul_le ha (le_of_lt hx)

variable {C} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ} (B : C.IsBody r β)

include B

/-- The coordinates that come from a deeper stratum are smooth. -/
theorem IsBody.contMDiff_part (h : (j : ℕ) ≤ i) (q : ℕ) : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞
    fun y : S.Stratum j => C.part β i j y q := by
  have ha := C.pos
  by_cases hne : Nonempty (S.Stratum i.succ)
  · have e : (fun y : S.Stratum j => C.part β i j y q) = fun y =>
        cutOff C.a (C.height i j y) • β i.succ (C.foot i j hne y) q := funext fun y => by
      rw [part, dif_pos hne]
      rfl
    rw [e]
    intro y
    rcases lt_or_ge (C.height i j y) (4 * C.a) with hy | hy
    · have h1 := (contDiff_cutOff (a := C.a)).contMDiff.comp_contMDiffOn (C.smooth_height i j h)
      have h2 := (B.smooth i.succ q).comp_contMDiffOn (C.smooth_foot i j hne h)
      exact (h1.smul h2).contMDiffAt
        ((isOpen_lt (C.continuous_height i j h) continuous_const).mem_nhds hy)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (C.continuous_height i j h)).mem_nhds
        (show 2 * C.a < C.height i j y by linarith)] with x hx
      rw [cutOff_of_two_mul_le ha (le_of_lt hx), zero_smul]
  · have e : (fun y : S.Stratum j => C.part β i j y q) = fun y => 0 := funext fun y => by
      rw [part, dif_neg hne]
      rfl
    rw [e]
    exact contMDiff_const

/-- The coordinates of a stratum are smooth. -/
theorem IsBody.contMDiff_profile (q : ℕ) : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞
    fun y : S.Stratum j => C.profile β j y q := by
  simp only [profile, Pi.add_apply, Finset.sum_apply]
  refine (B.smooth j q).add (contMDiff_finsetSum fun i _ => ?_)
  by_cases hi : (j : ℕ) ≤ i
  · simp only [if_pos hi, Pi.add_apply]
    refine ContMDiff.add ?_ (B.contMDiff_part hi q)
    by_cases hq : q = radialCoord k i
    · subst hq
      simp only [Pi.single_eq_same]
      exact C.contMDiff_levelOff_height hi
    · simp only [Pi.single_eq_of_ne hq]
      exact contMDiff_const
  · simp only [if_neg hi]
    exact contMDiff_const

/-- Small distances can be changed without changing the coordinates that come from the deeper
strata. -/
theorem IsBody.part_slide (h : (j : ℕ) ≤ i) (h' : (j : ℕ) ≤ i') {y : S.Stratum j} {s : ℝ}
    (hy : C.height i j y ≤ C.a) (h0 : 0 < s) (hs : s ≤ C.a) :
    C.part β i' j (C.slide i j (s, y)) = C.part β i' j y := by
  have ha := C.pos
  have hy4 : C.height i j y < 4 * C.a := by linarith
  have hs4 : s < 4 * C.a := by linarith
  unfold part
  split_ifs with hne
  · by_cases e : i' = i
    · subst e
      rw [C.height_slide h hy4 h0 hs4, C.foot_slide h hne hy4 h0 hs4, cutOff_of_le ha hs,
        cutOff_of_le ha hy]
    · rw [C.height_slide_of_ne h h' e hy4 h0 hs4]
      rcases lt_or_ge (C.height i' j y) (2 * C.a) with hy' | hy'
      · have hy4' : C.height i' j y < 4 * C.a := by linarith
        rcases lt_or_gt_of_ne e with hi | hi
        · rw [C.foot_slide_of_lt h' hi hne hy4 hy4' h0 hs4]
          rw [B.slide i'.succ i hi _ s (by rwa [C.height_foot i i' j h' hi hne y hy4']) h0 hs]
        · rw [C.foot_slide_of_gt h hi hne hy4' hy4 h0 hs4]
      · rw [cutOff_of_two_mul_le ha hy', zero_smul, zero_smul]
  · rfl

/-- The coordinates are constant along the collars, but for the radial coordinate. -/
theorem IsBody.profile_slide (h : (j : ℕ) ≤ i) {y : S.Stratum j} {s : ℝ}
    (hy : C.height i j y ≤ C.a) (h0 : 0 < s) (hs : s ≤ C.a) {q : ℕ} (hq : q ≠ radialCoord k i) :
    C.profile β j (C.slide i j (s, y)) q = C.profile β j y q := by
  have ha := C.pos
  have hy4 : C.height i j y < 4 * C.a := by linarith
  have hs4 : s < 4 * C.a := by linarith
  simp only [profile, Pi.add_apply, Finset.sum_apply]
  rw [B.slide j i h y s hy h0 hs]
  refine congrArg _ (Finset.sum_congr rfl fun i' _ => ?_)
  split_ifs with h'
  · rw [Pi.add_apply, Pi.add_apply, B.part_slide h h' hy h0 hs]
    by_cases e : i' = i
    · subst e
      rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq]
    · rw [C.height_slide_of_ne h h' e hy4 h0 hs4]
  · rfl

/-- The coordinates of a stratum are bounded. -/
theorem IsBody.exists_abs_profile_le : ∃ R, ∀ (y : S.Stratum j) q, |C.profile β j y q| ≤ R := by
  obtain ⟨R, hR⟩ := B.bounded
  have ha := C.pos
  refine ⟨R + ∑ _i : Fin k, (3 * C.a + |R|), fun y q => ?_⟩
  rw [profile, Pi.add_apply, Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add (hR _ _ _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)))
  split_ifs with hi
  · rw [Pi.add_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hq : q = radialCoord k i
      · subst hq
        rw [Pi.single_eq_same, abs_of_pos (levelOff_pos ha (C.height_pos i j y))]
        exact levelOff_le ha
      · rw [Pi.single_eq_of_ne hq, abs_zero]
        linarith
    · unfold part
      split_ifs with hne
      · rw [Pi.smul_apply, smul_eq_mul, abs_mul, ← one_mul |R|]
        exact mul_le_mul abs_cutOff_le ((hR _ _ _).trans (le_abs_self R)) (abs_nonneg _) zero_le_one
      · rw [Pi.zero_apply, abs_zero]
        exact abs_nonneg R
  · rw [Pi.zero_apply, abs_zero]
    linarith [abs_nonneg R]

/-- **The stratum in coordinates.** -/
theorem IsBody.isProfile (j : Fin (k + 1)) :
    IsProfile (n - (j : ℕ)) C.a (fun i : Deeper k j => C.height i.1 j) (fun i => C.slide i.1 j)
      (fun i => (⟨radialCoord k i.1, radialCoord_lt.trans_le B.le⟩ : Fin r))
      fun y p => C.profile β j y p where
  injective_pos i i' h := Subtype.ext (eq_of_radialCoord_eq (congrArg Fin.val h))
  smooth := contMDiff_pi_space.2 fun p => B.contMDiff_profile p
  apply_pos i y := B.profile_radial i.2
  apply_slide i y s hy h0 hs p hp := B.profile_slide i.2 hy h0 hs fun e => hp (Fin.ext e)
  injective y y' h := by
    have h1 : ∀ q, q < r → C.profile β j y q = C.profile β j y' q := fun q hq => congrFun h ⟨q, hq⟩
    refine B.injective j y y' (funext fun q => ?_) fun i hi => ?_
    · by_cases hq : IsBlock k j q
      · by_cases hr : q < r
        · rw [← B.profile_self hq, ← B.profile_self hq, h1 q hr]
        · rw [← B.profile_self hq, ← B.profile_self hq, B.profile_eq_zero_of_le (not_lt.1 hr),
            B.profile_eq_zero_of_le (not_lt.1 hr)]
      · rw [B.eq_zero hq, B.eq_zero hq]
    · rw [← B.profile_radial hi, ← B.profile_radial hi, h1 _ (radialCoord_lt.trans_le B.le)]
  immersive y := by
    have hΦ : MDifferentiableAt (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ)
        (fun (y : S.Stratum j) (p : Fin r) => C.profile β j y p) y :=
      (contMDiff_pi_space.2 fun p : Fin r => B.contMDiff_profile (p : ℕ)).mdifferentiableAt
        (by simp)
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : ∀ q, q < r →
        mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (fun y => C.profile β j y q) y v = 0 := fun q hq =>
      (mfderiv_coord hΦ v ⟨q, hq⟩).symm.trans (congrFun hv _)
    refine B.immersive j y v (fun q => ?_) fun i hi => ?_
    · by_cases hq : IsBlock k j q ∧ q < r
      · have e : (fun y => β j y q) = fun y => C.profile β j y q :=
          funext fun y => (B.profile_self hq.1).symm
        rw [e]
        exact h1 q hq.2
      · have e : (fun y => β j y q) = fun y => 0 := funext fun y => by
          by_contra h0
          exact hq (B.block j y q h0)
        rw [e, mfderiv_const]
        rfl
    · have e : (fun y => levelOff C.a (C.height i j y)) =
          fun y => C.profile β j y (radialCoord k i) :=
        funext fun y => (B.profile_radial hi).symm
      rw [e]
      exact h1 _ (radialCoord_lt.trans_le B.le)
  isBounded := by
    obtain ⟨R, hR⟩ := B.exists_abs_profile_le (j := j)
    refine isBounded_iff_forall_norm_le.2 ⟨|R|, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun p => (hR y p).trans (le_abs_self R)

end ConeMaps.CollarSystem

end CobordismSingularities
