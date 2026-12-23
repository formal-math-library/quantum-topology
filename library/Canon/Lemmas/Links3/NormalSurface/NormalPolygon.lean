/-
Normal polygons and the polygon pieces of the library.
-/
import Canon.Lemmas.NormalSurface.Gluing.SurfacePolygons
import Canon.Published3.NormalSurface.NormalPolygon

/-!
# Normal polygons and polygon pieces

A disc is bounded by a normal curve exactly when it is a polygon piece on whose boundary no two
sides that are next to one side lie in one face.

This file is a lemma library.
-/

namespace Published3.NormalSurface

open Set Metric Topology _root_.NormalSurface Surface

variable {n : ℕ} [NeZero n] {D : Set (stdSimplex ℝ (Fin 4))}

/-- Two steps on. -/
theorem add_one_add_one (l : Fin n) : l + 1 + 1 = l + 2 :=
  (add_assoc l 1 1).trans (congrArg (l + ·) (Fin.ext (Nat.add_mod 1 1 n).symm))

/-- A side starts where the one before it ends. -/
theorem rim_start (l : Fin n) : rim n ((l : ℕ) + (0 : ℝ)) = rim n (((l - 1 : Fin n) : ℕ) + 1) := by
  have h1 : (((l - 1 : Fin n) : ℕ) + 1) % n = (l : ℕ) := by
    have := congrArg Fin.val (sub_add_cancel l 1)
    rwa [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at this
  have h2 := rim_mod_add (NeZero.ne n) (((l - 1 : Fin n) : ℕ) + 1) 0
  rw [h1] at h2
  rw [h2, Nat.cast_add, Nat.cast_one, add_zero]

/-- Different sides start at different points. -/
theorem eq_of_rim_start {l m : Fin n} (h : rim n ((l : ℕ) + (0 : ℝ)) = rim n ((m : ℕ) + (0 : ℝ))) :
    l = m := by
  obtain ⟨k, hk⟩ := (rim_eq_rim_iff (NeZero.ne n)).1 h
  have hk' : (l : ℤ) = m + k * n := by
    simp only [add_zero] at hk
    exact_mod_cast hk
  have := congrArg (· % (n : ℤ)) hk'
  simp only [Int.add_mul_emod_self_right] at this
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast m.2)] at this
  exact Fin.ext (by exact_mod_cast this)

/-- A point of a polygon piece lies in the faces of the sides that it is on. -/
theorem eq_zero_iff_rim {h : ℂ → stdSimplex ℝ (Fin 4)} {face : Fin n → Fin 4}
    (hP : IsPolygonPiece D h face) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (i : Fin 4) :
    (h z : Fin 4 → ℝ) i = 0 ↔ ∃ l, face l = i ∧ ∃ s ∈ Icc (0 : ℝ) 1, z = rim n (l + s) := by
  constructor
  · intro hi
    obtain ⟨l, s, hs, e⟩ := hP.exists_rim (hP.image_eq ▸ mem_image_of_mem h hz) hi
    obtain rfl := hP.injOn (rim_mem_closedBall _ _) hz e
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rcases (hP.start l i).1 hi with rfl | rfl
      · exact ⟨l - 1, rfl, 1, by simp, rim_start l⟩
      · exact ⟨l, rfl, 0, by simp, rfl⟩
    · exact ⟨l, ((hP.side l s ⟨hs0, hs.2⟩ i).1 hi).symm, s, ⟨hs.1, hs.2.le⟩, rfl⟩
  · rintro ⟨l, rfl, s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact (hP.start l _).2 (.inr rfl)
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact (hP.corner l _).2 (.inl rfl)
    · exact (hP.side l s ⟨hs0, hs1⟩ _).2 rfl

/-- **Normal polygons are polygon pieces** without a side that returns to the edge it came from. -/
theorem isNormalPolygon_iff : IsNormalPolygon n D ↔
    ∃ h face, IsPolygonPiece D (n := n) h face ∧ ∀ l, face l ≠ face (l + 2) := by
  constructor
  · rintro ⟨f, face, hf, rfl, hz, hface⟩
    have hface : ∀ l, face l ≠ face (l + 1) ∧ face l ≠ face (l + 2) := fun l => by
      have := hface l
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact this.1
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    classical
    let h : ℂ → stdSimplex ℝ (Fin 4) := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else f ⟨0, h0⟩
    have hh : ∀ z : closedBall (0 : ℂ) 1, h z = f z := fun z => dif_pos z.2
    have hrim : ∀ (l : Fin n) (s : ℝ) i, (h (rim n (l + s)) : Fin 4 → ℝ) i = 0 ↔
        ∃ m, face m = i ∧ ∃ u ∈ Icc (0 : ℝ) 1, rim n (l + s) = rim n (m + u) := fun l s i => by
      rw [hh ⟨_, rim_mem_closedBall _ _⟩]
      exact hz ⟨_, rim_mem_closedBall _ _⟩ i
    refine ⟨h, face, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun l => (hface l).1⟩, fun l => (hface l).2⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hf.continuous.congr fun z => (hh z).symm
    · intro z hz w hw e
      rw [hh ⟨z, hz⟩, hh ⟨w, hw⟩] at e
      exact congrArg Subtype.val (hf.injective e)
    · rw [image_eq_range]
      exact congrArg range (funext hh)
    · intro z hz' i hi
      rw [hh ⟨z, ball_subset_closedBall hz'⟩] at hi
      obtain ⟨l, -, s, -, e⟩ := (hz _ i).1 hi
      have := congrArg norm e
      rw [Circle.norm_coe] at this
      exact (mem_ball_zero_iff.1 hz').ne this
    · intro l t ht i
      rw [hrim]
      constructor
      · rintro ⟨m, rfl, u, hu, e⟩
        rw [Fin.ext (eq_of_rim_eq l.2 m.2 ht hu e).1]
      · rintro rfl
        exact ⟨l, rfl, t, Ioo_subset_Icc_self ht, rfl⟩
    · intro l i
      rw [hrim]
      constructor
      · rintro ⟨m, rfl, u, hu, e⟩
        have hl := rim_start (l + 1)
        rw [add_sub_cancel_right] at hl
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · exact .inr (congrArg face (eq_of_rim_start (e.symm.trans hl.symm)))
        rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · have hm := rim_start (m + 1)
          rw [add_sub_cancel_right] at hm
          exact .inl (congrArg face (add_right_cancel
            (eq_of_rim_start ((hm.trans e.symm).trans hl.symm))))
        · exact absurd (eq_of_rim_eq m.2 l.2 ⟨hu0, hu1⟩ (by simp) e.symm).2 hu1.ne
      · rintro (rfl | rfl)
        · exact ⟨l, rfl, 1, by simp, rfl⟩
        · refine ⟨l + 1, rfl, 0, by simp, ?_⟩
          rw [rim_start, add_sub_cancel_right]
  · rintro ⟨h, face, hP, hface⟩
    refine ⟨fun z => h z, face, ?_, ?_, fun z i => ?_, fun l => ?_⟩
    · exact (hP.continuousOn.domRestrict.isClosedEmbedding hP.injOn.injective).isEmbedding
    · rw [← hP.image_eq]
      exact (image_eq_range h _).symm
    · exact eq_zero_iff_rim hP z.2 i
    · have := hP.face_ne (l + 1)
      rw [add_one_add_one] at this
      simp [hP.face_ne l, hface l, this]

end Published3.NormalSurface
