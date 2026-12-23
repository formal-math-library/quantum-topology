/-
Noncrossing bands along a circle: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Surface.Bands.Basic
import Canon.Published2.NoncrossingBands

/-!
# Noncrossing bands along a circle

The proofs and the official notion cut a circle into arcs and join them in pairs by bands that do
not cross.  The arcs of the proofs start at real numbers, the official ones at points of the circle
that has these numbers as coordinates, and the two conditions that the bands do not cross are
written differently.

## Main results

* `Published2.Links.Bands.noncrossingBands`: the official bands of the bands of the proofs.
* `Published2.Links.Bands.noncrossingBands_bands`: every family of official bands arises in this
  way.
-/

open Set Published2.NoncrossingChords

namespace Published2.Links.Bands

variable {L : ℝ} [hL : Fact (0 < L)] {a b x : ℝ}

/-- The offset of a point of the circle from another one. -/
theorem coe_add_toIcoMod (a x : ℝ) :
    (a : AddCircle L) + (toIcoMod hL.out 0 (x - a) : ℝ) = x := by
  have h := toIcoMod_add_toIcoDiv_zsmul hL.out 0 (x - a)
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-toIcoDiv hL.out 0 (x - a), by rw [neg_smul]; linarith⟩

/-- Two points of the circle are equal when their offset is zero. -/
theorem toIcoMod_eq_zero_iff : toIcoMod hL.out 0 (x - a) = 0 ↔ (a : AddCircle L) = x := by
  refine ⟨fun h ↦ by simpa [h] using coe_add_toIcoMod (L := L) a x, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff L).1 (sub_eq_zero.2 h.symm)
  rw [show x - a = n • L + 0 from hn.symm.trans (add_zero _).symm, toIcoMod_zsmul_add,
    toIcoMod_apply_left]

/-- A point lies between two others when its offset lies between theirs. -/
theorem sbtw_iff : sbtw (a : AddCircle L) x b ↔
    0 < toIcoMod hL.out 0 (x - a) ∧ toIcoMod hL.out 0 (x - a) < toIcoMod hL.out 0 (b - a) := by
  rw [sbtw_iff_not_btw, btw_cyclic, QuotientAddGroup.btw_coe_iff', not_le]
  have h0 := AddCommGroup.modEq_iff_toIcoMod_eq_left hL.out (a := 0) (b := x - a)
  by_cases hx : 0 ≡ x - a [PMOD L]
  · rw [h0.1 hx, (AddCommGroup.modEq_iff_toIocMod_eq_right hL.out).1 hx]
    simp [(toIcoMod_mem_Ico' hL.out (b - a)).2.le]
  · rw [← (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod hL.out).1 hx]
    exact (and_iff_right ((toIcoMod_mem_Ico' _ _).1.lt_of_ne' (mt h0.2 hx))).symm

/-- **The official bands** of the bands of the proofs, with the same arcs, widths and pairs. -/
def noncrossingBands (B : Surface.Bands L) : NoncrossingBands L B.Index where
  start i := B.start i
  width := B.len
  width_pos := B.len_pos
  existsUnique_arc x := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, hi⟩ := B.exists_mem t
    refine ⟨i, ⟨_, ⟨(toIcoMod_mem_Ico' _ _).1, hi⟩, coe_add_toIcoMod _ _⟩, ?_⟩
    rintro j ⟨s, hs, hj⟩
    by_contra hij
    have h1 := B.disjoint i j (Ne.symm hij)
    have h2 := B.disjoint j i hij
    have h0 : B.pos i i < B.pos i j := by
      rw [Surface.Bands.pos_self]
      exact (B.len_pos i).trans_le h1
    rw [Surface.Bands.toIcoMod_sub_of_lt h0, Surface.Bands.pos_self] at h2
    have h3 := (toIcoMod_mem_Ico' hL.out (t - B.start i)).1
    have h4 : ((s + B.pos i j - toIcoMod hL.out 0 (t - B.start i) : ℝ) : AddCircle L) = 0 := by
      have e1 := coe_add_toIcoMod (L := L) (B.start i) (B.start j)
      have e2 := coe_add_toIcoMod (L := L) (B.start i) t
      rw [AddCircle.coe_sub, AddCircle.coe_add, sub_eq_zero, Surface.Bands.pos]
      refine add_left_cancel (a := (B.start i : AddCircle L)) ?_
      rw [add_left_comm, e1, e2, add_comm]
      exact hj
    have h5 : B.len i ≤ B.pos i j := h1
    refine (show 0 < s + B.pos i j - toIcoMod hL.out 0 (t - B.start i) by linarith [hs.1]).ne'
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L) (a := 0) ⟨?_, ?_⟩ ⟨le_rfl, ?_⟩).1 h4) <;>
      linarith [hs.1, hs.2, hL.out]
  opposite := B.mate
  involutive := B.mate_mate
  opposite_ne := B.mate_ne
  width_opposite := B.len_mate
  isNoncrossing := by
    have key (i j : B.Index) (h : sbtw (B.start i : AddCircle L) (B.start j) (B.start (B.mate i))) :
        ¬ sbtw (B.start (B.mate i) : AddCircle L) (B.start (B.mate j)) (B.start i) := by
      rw [sbtw_iff] at h
      rw [sbtw_cyclic, sbtw_iff]
      exact fun h' ↦ (Surface.Bands.mem_Ioo_mate (root := i) (Surface.Bands.pos_self.trans_lt h.1)
        h.2).2.not_gt h'.2
    rintro i j a b x y hi hj
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key i j
    · simpa [B.mate_mate] using key i (B.mate j)
    · simpa [B.mate_mate] using key (B.mate i) j
    · simpa [B.mate_mate] using key (B.mate i) (B.mate j)

/-- Different arcs start at different points. -/
theorem start_injective {ι : Type*} [Finite ι] (N : NoncrossingBands L ι) :
    Function.Injective N.start := fun i j h ↦
  (N.existsUnique_arc (N.start j)).unique ⟨0, ⟨le_rfl, N.width_pos i⟩, by simp [h]⟩
    ⟨0, ⟨le_rfl, N.width_pos j⟩, by simp⟩

/-- The bands of the proofs with given official bands: each arc starts at the coordinate in `[0, L)`
of its first point. -/
noncomputable def bands {ι : Type} [Finite ι] (N : NoncrossingBands L ι) : Surface.Bands L :=
  let st (i : ι) : ℝ := AddCircle.equivIco L 0 (N.start i)
  have hst (i : ι) : (st i : AddCircle L) = N.start i := AddCircle.coe_equivIco
  { Index := ι
    fintypeIndex := Fintype.ofFinite ι
    L_pos := hL.out
    start := st
    len := N.width
    mate := N.opposite
    len_pos := N.width_pos
    mate_mate := N.involutive
    mate_ne := N.opposite_ne
    len_mate := N.width_opposite
    exists_mem t := by
      obtain ⟨i, ⟨s, hs, hi⟩, -⟩ := N.existsUnique_arc t
      refine ⟨i, lt_of_not_ge fun h ↦ ?_⟩
      have h1 := toIcoMod_mem_Ico' hL.out (t - st i)
      have h2 : (s : AddCircle L) = (toIcoMod hL.out 0 (t - st i) : ℝ) :=
        add_left_cancel ((hi.trans (coe_add_toIcoMod (st i) t).symm).trans (by rw [hst]))
      have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L) (a := 0)
        ⟨hs.1, by linarith [hs.2, h1.2]⟩ (by simpa using h1)).1 h2
      linarith [hs.2]
    disjoint i j hij := by
      by_contra! h
      refine hij ((N.existsUnique_arc (N.start j)).unique ⟨_, ⟨(toIcoMod_mem_Ico' _ _).1, h⟩, ?_⟩
        ⟨0, ⟨le_rfl, N.width_pos j⟩, by simp⟩)
      rw [← hst, ← hst, coe_add_toIcoMod]
    noncrossing i := by
      refine ⟨i, .inl rfl, fun j hj h ↦ lt_of_not_ge fun h' ↦ ?_⟩
      have hne (k : ι) (hk : k ≠ i) : 0 < toIcoMod hL.out 0 (st k - st i) :=
        (toIcoMod_mem_Ico' _ _).1.lt_of_ne' fun h ↦ hk (start_injective N (by
          rw [← hst, ← hst, toIcoMod_eq_zero_iff.1 h]))
      refine N.isNoncrossing i j (N.start i) (N.start (N.opposite i)) (N.start j)
        (N.start (N.opposite j)) rfl rfl ?_ ?_
      · rw [← hst, ← hst, ← hst, sbtw_iff]
        exact ⟨hne j hj, h⟩
      · rw [sbtw_cyclic, ← hst, ← hst, ← hst, sbtw_iff]
        refine ⟨hne _ (N.opposite_ne i), h'.lt_of_ne fun h ↦ hj ?_⟩
        refine N.involutive.injective (start_injective N ?_)
        rw [← hst, ← hst, ← coe_add_toIcoMod (st i), ← h, coe_add_toIcoMod] }

/-- **Every family of official bands** on a circle comes from bands of the proofs. -/
theorem noncrossingBands_bands {ι : Type} [Finite ι] (N : NoncrossingBands L ι) :
    noncrossingBands (bands N) = N := by
  have h : (noncrossingBands (bands N)).start = N.start := funext fun i ↦ AddCircle.coe_equivIco
  cases N
  simp_all [noncrossingBands, bands]

end Published2.Links.Bands
