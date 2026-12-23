import Canon.Lemmas.Surface.PolygonSurface.Basic
import Canon.Published2.PolygonalPresentation.Basic

/-!
# The points of a surface glued from polygons

A point inside a polygon is not glued to any other point, a point inside a side is glued to the
points at the same time of the sides with the same letter only, and corners are glued to corners
only.  The image of a closed part of a side is therefore closed in the glued space, and the image of
an open part of the inside of a polygon is open.
-/

open Metric Set Surface

namespace Published2.PolygonalPresentation

variable {ι L : Type*} {P : PolygonalPresentation ι L}

/-- The point of a side at the time `t`, when the side is run in the direction of its letter. -/
noncomputable def Side.along (s : P.Side) (t : ℝ) : Σ _ : ι, closedBall (0 : ℂ) 1 :=
  s.point (if s.label.2 then t else 1 - t)

/-- The points of the sides lie on the boundary circle. -/
theorem norm_along (s : P.Side) (t : ℝ) : ‖((s.along t).2 : ℂ)‖ = 1 :=
  Circle.norm_coe _

/-- The points of a side that is run counterclockwise, by the parameter of the boundary circle. -/
theorem coe_point (s : P.Side) (t : ℝ) :
    ((s.point t).2 : ℂ) = rim (P.word s.1).length ((s.2 : ℕ) + t) := by
  rw [rim, mul_div_assoc]
  rfl

/-- The points of a side that is run in the direction of its letter. -/
theorem coe_along (s : P.Side) (t : ℝ) :
    ((s.along t).2 : ℂ) = rim (P.word s.1).length ((s.2 : ℕ) + turnParam (!s.label.2) t) := by
  have h : ∀ b : Bool, (if b then t else 1 - t) = turnParam (!b) t := by
    rintro (_ | _) <;> simp [turnParam]
  rw [← h]
  exact coe_point s _

/-- Two points are glued directly exactly when they are the points at the same time of two sides
with the same letter, which are run in the direction of this letter. -/
theorem glue_iff {x y : Σ _ : ι, closedBall (0 : ℂ) 1} : P.Glue x y ↔
    ∃ s s' : P.Side, s.label.1 = s'.label.1 ∧
      ∃ t ∈ Icc (0 : ℝ) 1, x = s.along t ∧ y = s'.along t := by
  have hI : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  constructor
  · rintro (⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩)
    · refine ⟨s, s', by rw [h], if s.label.2 then t else 1 - t, ?_, ?_, ?_⟩
      · split_ifs
        exacts [ht, hI ht]
      · unfold Side.along
        split_ifs <;> simp
      · unfold Side.along
        rw [← h]
        split_ifs <;> simp
    · refine ⟨s, s', by rw [h], if s.label.2 then t else 1 - t, ?_, ?_, ?_⟩
      · split_ifs
        exacts [ht, hI ht]
      · unfold Side.along
        split_ifs <;> simp
      · unfold Side.along
        rw [h]
        cases s'.label.2 <;> simp
  · rintro ⟨s, s', h, t, ht, rfl, rfl⟩
    unfold Side.along
    rcases hs : s.label.2 with _ | _ <;> rcases hs' : s'.label.2 with _ | _ <;>
      simp only [reduceIte, Bool.false_eq_true]
    · exact .same s s' (Prod.ext h (hs.trans hs'.symm)) _ (hI ht)
    · have := Glue.inverse s s' (Prod.ext h (by rw [hs, hs']; rfl)) _ (hI ht)
      rwa [sub_sub_cancel] at this
    · exact .inverse s s' (Prod.ext h (by rw [hs, hs']; rfl)) _ ht
    · exact .same s s' (Prod.ext h (hs.trans hs'.symm)) _ ht

/-- A point inside a side lies on no other side. -/
theorem eq_of_along_eq {r s : P.Side} {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : r.along t = s.along u) : r = s ∧ t = u := by
  obtain ⟨i, k⟩ := r
  obtain ⟨j, l⟩ := s
  obtain rfl : i = j := congrArg Sigma.fst h
  have h' := congrArg (fun x => (x.2 : ℂ)) h
  rw [coe_along, coe_along] at h'
  obtain ⟨hkl, htu⟩ := eq_of_rim_eq k.2 l.2 (turnParam_mem_Ioo.2 ht) (turnParam_mem_Icc.2 hu) h'
  obtain rfl : k = l := Fin.ext hkl
  refine ⟨rfl, ?_⟩
  have := congrArg (turnParam (!(Side.label (P := P) ⟨i, k⟩).2)) htu
  rwa [turnParam_self, turnParam_self] at this

/-- A point inside a polygon is glued to no other point. -/
theorem mk_eq_mk_iff_of_norm_lt {x y : Σ _ : ι, closedBall (0 : ℂ) 1} (hx : ‖(x.2 : ℂ)‖ < 1) :
    Quot.mk P.Glue x = Quot.mk P.Glue y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  let f : P.Realisation → Prop := Quot.lift (x = ·) (by
    intro y z hyz
    obtain ⟨s, s', -, t, -, rfl, rfl⟩ := glue_iff.1 hyz
    refine propext (iff_of_false ?_ ?_) <;>
    · rintro rfl
      exact hx.ne (norm_along _ _))
  exact (congrArg f h).mp rfl

/-- A point inside a side is glued to the points at the same time of the sides with the same letter.
-/
theorem mk_along_eq_mk_iff {s : P.Side} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {y : Σ _ : ι, closedBall (0 : ℂ) 1} : Quot.mk P.Glue (s.along t) = Quot.mk P.Glue y ↔
      ∃ r : P.Side, r.label.1 = s.label.1 ∧ y = r.along t := by
  refine ⟨fun h => ?_, fun ⟨r, hr, hy⟩ =>
    Quot.sound (glue_iff.2 ⟨s, r, hr.symm, t, Ioo_subset_Icc_self ht, rfl, hy⟩)⟩
  have key : ∀ r r' : P.Side, ∀ u ∈ Icc (0 : ℝ) 1, r.label.1 = r'.label.1 →
      (∃ q : P.Side, q.label.1 = s.label.1 ∧ r.along u = q.along t) →
        ∃ q : P.Side, q.label.1 = s.label.1 ∧ r'.along u = q.along t := by
    rintro r r' u hu hr ⟨q, hq, h⟩
    obtain ⟨rfl, rfl⟩ := eq_of_along_eq ht hu h.symm
    exact ⟨r', hr.symm.trans hq, rfl⟩
  let f : P.Realisation → Prop :=
    Quot.lift (fun x => ∃ q : P.Side, q.label.1 = s.label.1 ∧ x = q.along t) (by
      intro y z hyz
      obtain ⟨r, r', hr, u, hu, rfl, rfl⟩ := glue_iff.1 hyz
      exact propext ⟨key r r' u hu hr, key r' r u hu hr.symm⟩)
  exact (congrArg f h).mp ⟨s, rfl, rfl⟩

/-- Every point of the boundary circle of a polygon lies on a side. -/
theorem exists_along_eq {x : Σ _ : ι, closedBall (0 : ℂ) 1} (hx : ‖(x.2 : ℂ)‖ = 1) :
    ∃ s : P.Side, ∃ t ∈ Icc (0 : ℝ) 1, x = s.along t := by
  obtain ⟨i, z, hz⟩ := x
  have hn : (P.word i).length ≠ 0 := fun h => P.word_ne_nil i (List.length_eq_zero_iff.1 h)
  obtain ⟨u, hu, rfl⟩ := exists_rim_eq hn hx
  let s : P.Side := ⟨i, ⌊u⌋₊, (Nat.floor_lt hu.1).2 hu.2⟩
  refine ⟨s, turnParam (!s.label.2) (u - ⌊u⌋₊), turnParam_mem_Icc.2
    ⟨sub_nonneg.2 (Nat.floor_le hu.1), by linarith [Nat.lt_floor_add_one u]⟩, ?_⟩
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  rw [coe_along, turnParam_self]
  exact congrArg (rim _) (add_sub_cancel (⌊u⌋₊ : ℝ) u).symm

/-- The ends of a side are corners: one is where the side begins, the other is where the next side
begins. -/
theorem exists_point_zero_eq (s : P.Side) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ r : P.Side, s.point t = r.point 0 := by
  rcases ht with rfl | rfl
  · exact ⟨s, rfl⟩
  obtain ⟨i, k⟩ := s
  have hn : 0 < (P.word i).length := k.pos
  let r : P.Side := ⟨i, ((k : ℕ) + 1) % (P.word i).length, Nat.mod_lt _ hn⟩
  have h : ((Side.point (P := P) ⟨i, k⟩ 1).2 : ℂ) = (r.point 0).2 := by
    rw [coe_point, coe_point, rim_mod_add hn.ne' ((k : ℕ) + 1) 0, Nat.cast_succ, add_zero]
  exact ⟨r, Sigma.ext rfl (heq_of_eq (Subtype.ext h))⟩

/-- The ends of a side are corners, in whichever direction it is run. -/
theorem exists_along_eq_point (s : P.Side) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ r : P.Side, s.along t = r.point 0 :=
  exists_point_zero_eq s (by rcases ht with rfl | rfl <;> split_ifs <;> simp)

/-- A corner is an end of the side that begins there. -/
theorem exists_point_eq_along (s : P.Side) : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ s.point 0 = s.along t := by
  unfold Side.along
  cases s.label.2
  · exact ⟨1, .inr rfl, by simp⟩
  · exact ⟨0, .inl rfl, by simp⟩

/-- A corner is not glued to a point inside a side. -/
theorem mk_along_ne_mk_point {s r : P.Side} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Quot.mk P.Glue (s.along t) ≠ Quot.mk P.Glue (r.point 0) := fun h => by
  obtain ⟨q, -, hq⟩ := (mk_along_eq_mk_iff ht).1 h
  obtain ⟨u, hu, h0⟩ := exists_point_eq_along r
  obtain ⟨-, rfl⟩ := eq_of_along_eq ht (by rcases hu with rfl | rfl <;> simp) (hq.symm.trans h0)
  rcases hu with rfl | rfl
  exacts [ht.1.false, ht.2.false]

/-- **Corners are glued to corners only.** -/
theorem exists_point_of_mk_eq {s : P.Side} {y : Σ _ : ι, closedBall (0 : ℂ) 1}
    (h : Quot.mk P.Glue (s.point 0) = Quot.mk P.Glue y) : ∃ r : P.Side, y = r.point 0 := by
  have key : ∀ r r' : P.Side, ∀ u ∈ Icc (0 : ℝ) 1, (∃ q : P.Side, r.along u = q.point 0) →
      ∃ q : P.Side, r'.along u = q.point 0 := by
    rintro r r' u hu ⟨q, hq⟩
    obtain ⟨t, ht, hqt⟩ := exists_point_eq_along q
    refine exists_along_eq_point r' ?_
    by_contra hu'
    push Not at hu'
    obtain ⟨-, rfl⟩ := eq_of_along_eq ⟨lt_of_le_of_ne hu.1 hu'.1.symm, lt_of_le_of_ne hu.2 hu'.2⟩
      (by rcases ht with rfl | rfl <;> simp) (hq.trans hqt)
    tauto
  let f : P.Realisation → Prop := Quot.lift (fun x => ∃ q : P.Side, x = q.point 0) (by
    intro y z hyz
    obtain ⟨r, r', -, u, hu, rfl, rfl⟩ := glue_iff.1 hyz
    exact propext ⟨key r r' u hu, key r' r u hu⟩)
  exact (congrArg f h).mp ⟨s, rfl⟩

/-- The points of a side depend continuously on the time. -/
theorem continuous_along (s : P.Side) : Continuous s.along := by
  refine (continuous_sigmaMk (σ := fun _ : ι => closedBall (0 : ℂ) 1)).comp
    (Continuous.subtype_mk ?_ _)
  cases s.label.2 <;> simp only [reduceIte, Bool.false_eq_true] <;> fun_prop

/-- A set is closed if its part in every polygon is closed. -/
theorem isClosed_of_forall_polygon {C : Set P.Realisation}
    (h : ∀ i, IsClosed {z : closedBall (0 : ℂ) 1 | Quot.mk P.Glue ⟨i, z⟩ ∈ C}) : IsClosed C :=
  isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 h)

/-- **The image of a closed part of a side is closed.** -/
theorem isClosed_image_along (s : P.Side) {C : Set ℝ} (hC : IsClosed C) (hC' : C ⊆ Icc 0 1) :
    IsClosed ((fun t => Quot.mk P.Glue (s.along t)) '' C) := by
  refine isClosed_of_forall_polygon fun i => ?_
  let A (k : Fin (P.word i).length) : Set (closedBall (0 : ℂ) 1) :=
    {z | (Side.label (P := P) ⟨i, k⟩).1 = s.label.1 ∧
      z ∈ (fun t => (Side.along (P := P) ⟨i, k⟩ t).2) '' C}
  let B : Set (closedBall (0 : ℂ) 1) := {z | (∃ k, z = (Side.point (P := P) ⟨i, k⟩ 0).2) ∧
    Quot.mk P.Glue ⟨i, z⟩ ∈ (fun t => Quot.mk P.Glue (s.along t)) '' C}
  have hA (k) : IsClosed (A k) := by
    by_cases h : (Side.label (P := P) ⟨i, k⟩).1 = s.label.1
    · simp only [A, h, true_and]
      refine ((isCompact_Icc.of_isClosed_subset hC hC').image ?_).isClosed
      refine Continuous.subtype_mk ?_ _
      cases (Side.label (P := P) ⟨i, k⟩).2 <;> simp only [reduceIte, Bool.false_eq_true] <;>
        fun_prop
    · simp [A, h]
  have hB : B.Finite := (finite_range fun k => (Side.point (P := P) ⟨i, k⟩ 0).2).subset
    fun z hz => hz.1.imp fun _ h => h.symm
  convert (isClosed_iUnion_of_finite hA).union hB.isClosed using 1
  ext z
  constructor
  · rintro ⟨t, ht, h⟩
    by_cases h01 : t = 0 ∨ t = 1
    · obtain ⟨r, hr⟩ := exists_along_eq_point s h01
      obtain ⟨⟨j, k⟩, hq⟩ := exists_point_of_mk_eq ((congrArg (Quot.mk P.Glue) hr).symm.trans h)
      obtain rfl : i = j := congrArg Sigma.fst hq
      exact .inr ⟨⟨k, eq_of_heq (Sigma.mk.inj hq).2⟩, t, ht, h⟩
    · push Not at h01
      obtain ⟨⟨j, k⟩, hk, hq⟩ := (mk_along_eq_mk_iff ⟨lt_of_le_of_ne (hC' ht).1 h01.1.symm,
        lt_of_le_of_ne (hC' ht).2 h01.2⟩).1 h
      obtain rfl : i = j := congrArg Sigma.fst hq
      exact .inl (mem_iUnion.2 ⟨k, hk, t, ht, (eq_of_heq (Sigma.mk.inj hq).2).symm⟩)
  · rintro (h | h)
    · obtain ⟨k, hk, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨t, ht, Quot.sound (glue_iff.2 ⟨s, ⟨i, k⟩, hk.symm, t, hC' ht, rfl, rfl⟩)⟩
    · exact h.2

/-- **The image of an open part of the inside of a polygon is open.** -/
theorem isOpen_image_polygon (i : ι) {U : Set (closedBall (0 : ℂ) 1)} (hU : IsOpen U)
    (hU' : ∀ z ∈ U, ‖(z : ℂ)‖ < 1) : IsOpen ((fun z => Quot.mk P.Glue ⟨i, z⟩) '' U) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 fun j => ?_)
  by_cases hij : i = j
  · subst hij
    convert hU using 1
    ext z
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, h⟩
    exact (eq_of_heq (Sigma.mk.inj ((mk_eq_mk_iff_of_norm_lt (hU' w hw)).1 h)).2) ▸ hw
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨w, hw, h⟩
    exact hij (congrArg Sigma.fst ((mk_eq_mk_iff_of_norm_lt (hU' w hw)).1 h))

end Published2.PolygonalPresentation
