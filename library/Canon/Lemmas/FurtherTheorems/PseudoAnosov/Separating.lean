/-
Complete leaves between two points.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.HeightLeaf
import Canon.Lemmas.Surface.FlatCover.Sides

/-!
# Complete leaves between two points

The leaves close to a complete leaf, on the side of a given point, separate that point from the
leaf.  So the part of the surface farther than `r` from a point `x` is bounded by complete leaves,
except for countably many values `r`, and one of these leaves separates `x` from a given point.

* `FurtherTheorems.PseudoAnosov.exists_square`: natural squares around regular points.
* `FurtherTheorems.PseudoAnosov.exists_vdist_eq_sub`: the distance decreases towards the point.
* `FurtherTheorems.PseudoAnosov.exists_countable_separating`: the separating leaf.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {l m : ℝ → X}

/-- A regular point is the centre of a natural square inside each of its neighbourhoods. -/
theorem exists_square {x : X} (hx : ∀ q, D.point q ≠ some x) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ r > 0, ∃ F : ℂ → X, IsNatural D.charts F (Ioo (-r) r ×ℂ Ioo (-r) r) ∧ F 0 = x ∧
      MapsTo F (Ioo (-r) r ×ℂ Ioo (-r) r) N := by
  obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
  have hmem : e.symm ⁻¹' N ∩ e.target ∈ 𝓝 (e x) :=
    inter_mem ((e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      (by rwa [e.left_inv hxe])) (e.open_target.mem_nhds (e.map_source hxe))
  obtain ⟨r, hr, hsub⟩ := exists_rectangle_subset hmem
  have hmaps : ∀ z ∈ Ioo (-r) r ×ℂ Ioo (-r) r, z + e x ∈ e.symm ⁻¹' N ∩ e.target := fun z hz =>
    hsub ⟨⟨by simpa using by linarith [hz.1.1], by simpa using by linarith [hz.1.2]⟩,
      ⟨by simpa using by linarith [hz.2.1], by simpa using by linarith [hz.2.2]⟩⟩
  refine ⟨r, hr, fun z => e.symm (z + e x), ?_, by simp [e.left_inv hxe], fun z hz =>
    (hmaps z hz).1⟩
  simpa using (D.isNatural_symm he).comp_affine 1 (e x) fun z hz => by
    simpa using (hmaps z hz).2

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {U W : Set X}

/-- Around a point of a complete leaf there is a natural square with its lower and its upper half
on the two given sides. -/
theorem exists_square_of_side (P : D.IsIrreducible) (hl : D.IsHSeg l univ)
    (h : IsSidePair (range l) U W) (t : ℝ) :
    ∃ r > 0, ∃ F : ℂ → X, IsNatural D.charts F (Ioo (-r) r ×ℂ Ioo (-r) r) ∧ F 0 = l t ∧
      ∀ w ∈ Ioo (-r) r ×ℂ Ioo (-r) r, (w.im = 0 → F w ∈ range l) ∧ (w.im < 0 → F w ∈ U) ∧
        (0 < w.im → F w ∈ W) := by
  obtain ⟨r, hr, F, hF, hF0, -⟩ := exists_square (hl.point_ne (mem_univ t)) univ_mem
  set Q := Ioo (-r) r ×ℂ Ioo (-r) r
  have h0 : (0 : ℂ) ∈ Q := ⟨by simpa using hr, by simpa using hr⟩
  obtain ⟨U', W', h', hQ⟩ := rectangle_sides P hl hF h0 ⟨t, hF0.symm⟩
  simp only [zero_im] at hQ
  have hhalf : ((r / 2 : ℝ) : ℂ) * I ∈ Q := ⟨by simpa using hr, by simp; constructor <;> linarith⟩
  have hup := (hQ _ hhalf).2.1 (by simpa using hr)
  have heq : ∀ {A B A' B' : Set X}, IsSidePair (range l) A B → IsSidePair (range l) A' B' →
      ∀ z ∈ A, z ∈ A' → A' = A ∧ B' = B := fun {A B A' B'} s s' z hz hz' => by
    have h1 : A' = A := by rw [← s.connectedComponentIn_eq hz, s'.connectedComponentIn_eq hz']
    obtain ⟨y, hy⟩ : B'.Nonempty := by
      obtain ⟨v, hv⟩ := s'.nonempty
      exact (mem_closure_iff_nhds.1 (s'.subset_closure_right hv) univ univ_mem).right
    have hyB : y ∈ B := (s.union_eq.symm.subset (s'.symm.notMem_of_mem_left hy)).resolve_left
      fun g => disjoint_left.1 s'.disjoint (h1 ▸ g) hy
    exact ⟨h1, by rw [← s.symm.connectedComponentIn_eq hyB, s'.symm.connectedComponentIn_eq hy]⟩
  rcases h.union_eq.symm.subset (h'.notMem_of_mem_left hup) with hU | hW
  · -- the upper half is on the side `U`
    obtain ⟨rfl, rfl⟩ := heq h h' _ hU hup
    refine ⟨r, hr, fun z => F (-z), ?_, by simpa using hF0, fun w hw => ?_⟩
    · have := hF.comp_affine (-1) 0 (U := Q) fun z hz => show _ ∈ _ ×ℂ _ from
        ⟨by simp; constructor <;> linarith [hz.1.1, hz.1.2],
          by simp; constructor <;> linarith [hz.2.1, hz.2.2]⟩
      simpa using this
    · have := hQ (-w) ⟨by simp; constructor <;> linarith [hw.1.1, hw.1.2],
          by simp; constructor <;> linarith [hw.2.1, hw.2.2]⟩
      simpa using this
  · obtain ⟨rfl, rfl⟩ := heq h.symm h' _ hW hup
    exact ⟨r, hr, F, hF, hF0, fun w hw => ⟨(hQ w hw).1, (hQ w hw).2.2, (hQ w hw).2.1⟩⟩

/-- **The leaves near a complete leaf separate it from a given point.** On a vertical segment which
ends on a complete leaf on the side of a regular point, a leaf has that point below and the end
above. -/
theorem exists_leaf_between (P : D.IsIrreducible) {a b : ℝ} (hab : a < b)
    (hm : D.IsVSeg m (Icc a b)) (hl : D.IsHSeg l univ) (hl0 : l 0 = m b)
    (h : IsSidePair (range l) W U) (hmU : ∀ t ∈ Ico a b, m t ∈ U) {x : X} (hx : x ∈ U)
    (hxr : ∀ q, D.point q ≠ some x) :
    ∃ t ∈ Ioo a b, ∃ l' U' W', D.IsHSeg l' univ ∧ l' 0 = m t ∧ IsSidePair (range l') W' U' ∧
      x ∈ U' ∧ ∀ t' ∈ Ioc t b, m t' ∈ W' := by
  set S := {t ∈ Ioo a b | ∃ l', D.IsHSeg l' univ ∧ l' 0 = m t}
  have hS : ∀ t, ∃ l', t ∈ S → D.IsHSeg l' univ ∧ l' 0 = m t := fun t => by
    by_cases ht : t ∈ S
    · exact ht.2.imp fun _ h _ => h
    · exact ⟨l, fun g => absurd g ht⟩
  choose L hL using hS
  have hside := fun t (ht : t ∈ S) => leaf_sides P (hL t ht).1 ordConnected_Icc hm
    (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) ht.1.1 ht.1.2 ⟨0, (hL t ht).2⟩
  have hstack : IsLeafStack D m a b S L (fun t => connectedComponentIn (range (L t))ᶜ (m b))
      (fun t => connectedComponentIn (range (L t))ᶜ (m a)) :=
    { isVSeg := hm
      subset := fun t ht => ⟨ht.1.1.le, ht.1.2⟩
      exists_gt := fun s hs => by
        obtain ⟨t, ht, l', hl'⟩ := hm.exists_complete (max_lt hs hab) fun t ht =>
          ⟨(max_lt_iff.1 ht.1).2.le, ht.2.le⟩
        exact ⟨t, ⟨⟨(max_lt_iff.1 ht.1).2, ht.2⟩, l', hl'⟩, (max_lt_iff.1 ht.1).1⟩
      isHSeg := fun t ht => (hL t ht).1
      apply_zero := fun t ht => (hL t ht).2
      sides := fun t ht => (hside t ht).1
      below := fun t ht => (hside t ht).2.2
      above := fun t ht => (hside t ht).2.1 }
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hstack.mem_iUnion_of_mem P hl hl0 h hmU hx hxr)
  exact ⟨t, ht.1, L t, _, _, (hL t ht).1, (hL t ht).2, (hside t ht).1, hxt, fun t' ht' =>
    (hside t ht).2.1 t' ⟨ht.1.1.le.trans ht'.1.le, ht'.2⟩ ht'.1⟩

/-- Towards a given point the vertical distance from it decreases at the unit rate. -/
theorem exists_vdist_eq_sub (P : D.IsIrreducible) {a b : ℝ} (hab : a < b)
    (hm : D.IsVSeg m (Icc a b)) (hl : D.IsHSeg l univ) (hl0 : l 0 = m b)
    (h : IsSidePair (range l) W U) (hmU : ∀ t ∈ Ico a b, m t ∈ U) {x : X} (hx : x ∈ U)
    (hxr : ∀ q, D.point q ≠ some x) :
    ∃ c ∈ Ioo a b, ∀ t ∈ Ioc c b, vdist D x (m t) = vdist D x (m b) - (b - t) := by
  obtain ⟨c, hc, l', U', W', hl', hl'0, h', hxU, hW⟩ :=
    exists_leaf_between P hab hm hl hl0 h hmU hx hxr
  have key : ∀ t ∈ Ioc c b, vdist D x (m t) = vdist D x (m c) + (t - c) := fun t ht => by
    rw [vdist_eq_add hl' h'.symm hxU (hW t ht) 0, hl'0, vdist_vseg P hm ordConnected_Icc
      ⟨hc.1.le, hc.2.le⟩ ⟨hc.1.le.trans ht.1.le, ht.2⟩, abs_sub_comm, abs_of_pos (sub_pos.2 ht.1)]
  refine ⟨c, hc, fun t ht => ?_⟩
  rw [key t ht, key b ⟨hc.2, le_rfl⟩]
  ring

/-- **The separating leaf.** Except for countably many values, each value between zero and the
distance of two points is the distance of the first point from a complete leaf which separates
them. -/
theorem exists_countable_separating (P : D.IsIrreducible) {x : X} (hxr : ∀ q, D.point q ≠ some x) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ y, ∀ r ∈ Ioo 0 (vdist D x y), r ∉ E → ∃ l U W,
      D.IsHSeg l univ ∧ IsSidePair (range l) U W ∧ x ∈ U ∧ y ∈ W ∧ vdist D x (l 0) = r := by
  have := D.countable_special
  refine ⟨{r | ∃ q p, D.point q = some p ∧ vdist D x p = r} ∪
    {r | ∃ q k, ∀ᶠ t : ℝ in 𝓝[>] 0, vdist D x (D.quarter q k t) = r}, .union ?_ ?_,
    fun y r hr hrE => ?_⟩
  · refine (countable_range fun q => (D.point q).elim 0 fun p => vdist D x p).mono ?_
    rintro r ⟨q, p, hq, rfl⟩
    exact ⟨q, by simp [hq]⟩
  · have : {r | ∃ q k, ∀ᶠ t : ℝ in 𝓝[>] 0, vdist D x (D.quarter q k t) = r} =
        ⋃ p : D.Special × ℤ, {r | ∀ᶠ t : ℝ in 𝓝[>] 0, vdist D x (D.quarter p.1 p.2 t) = r} := by
      ext r; simp
    rw [this]
    refine countable_iUnion fun p => Set.Subsingleton.countable fun r hr r' hr' => ?_
    obtain ⟨t, h1, h2⟩ := (Eventually.and (mem_ofPred_eq ▸ hr) (mem_ofPred_eq ▸ hr')).exists
    exact h1.symm.trans h2
  -- the component of `y` in the part farther than `r`
  set O := {z | r < vdist D x z}
  have hcont : Continuous fun z => vdist D x z := (isHeight_vdist D x).continuous
  have hO : IsOpen O := isOpen_lt continuous_const hcont
  set C := connectedComponentIn O y
  have hCo : IsOpen C := hO.connectedComponentIn
  have hyC : y ∈ C := mem_connectedComponentIn hr.2
  have hCO : ∀ w ∈ C, r < vdist D x w := fun w hw => connectedComponentIn_subset O y hw
  obtain ⟨z, hzC, hz⟩ : ∃ z ∈ closure C, z ∉ C := by
    by_contra! h
    have hcl : IsClopen C := ⟨isClosed_of_closure_subset h, hCo⟩
    have hxC : x ∈ C := (hcl.eq_univ ⟨y, hyC⟩).symm ▸ mem_univ x
    exact (hCO x hxC).not_ge (by simpa using hr.1.le)
  have hzr : vdist D x z = r := by
    refine le_antisymm (le_of_not_gt fun h => hz ?_) ?_
    · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hzC _ (hO.connectedComponentIn (x := z))
        (mem_connectedComponentIn h)
      have hz := mem_connectedComponentIn (F := O) h
      rwa [connectedComponentIn_eq hw1, ← connectedComponentIn_eq hw2] at hz
    · exact closure_minimal (fun w hw => (hCO w hw).le)
        (isClosed_le continuous_const hcont) hzC
  -- its frontier consists of complete leaves
  have hzreg : ∀ q, D.point q ≠ some z := fun q hq => hrE (Or.inl ⟨q, z, hq, hzr⟩)
  obtain ⟨e, he, hze⟩ := D.exists_chart z hzreg
  obtain ⟨l, hl, hl0⟩ : ∃ l, D.IsHSeg l univ ∧ l 0 = z := by
    refine (exists_leaf_or_segment_of_mem_source he hze).resolve_right ?_
    rintro ⟨q, k, m, τ, b, hτ, hτb, hm, hgerm, hmτ⟩
    refine hrE (Or.inr ⟨q, k, ?_⟩)
    filter_upwards [hgerm, Ioo_mem_nhdsGT (hτ.trans hτb)] with t ht htb
    have h1 := vdist_hseg hm ordConnected_Ioo ⟨hτ, hτb⟩ htb
    have h2 := abs_vdist_sub_le D x (m τ) (m t)
    rw [h1, hmτ, hzr, ht] at h2
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h2)).symm
  have hlr : ∀ t, vdist D x (l t) = r := fun t => by
    have h2 := abs_vdist_sub_le D x (l t) (l 0)
    rw [vdist_hseg hl ordConnected_univ (mem_univ _) (mem_univ _), hl0, hzr] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have hxl : x ∉ range l := by
    rintro ⟨t, rfl⟩
    simpa using (hlr t).trans_gt hr.1
  obtain ⟨U₀, W₀, h₀⟩ := exists_isSidePair P hl
  obtain ⟨U, W, h, hxU⟩ : ∃ U W, IsSidePair (range l) U W ∧ x ∈ U := by
    rcases h₀.union_eq.symm.subset hxl with h | h
    exacts [⟨_, _, h₀, h⟩, ⟨_, _, h₀.symm, h⟩]
  refine ⟨l, U, W, hl, h, hxU, ?_, hlr 0⟩
  have hdisj : Disjoint C (range l) := disjoint_right.2 fun w ⟨t, ht⟩ hw =>
    (hCO w hw).ne' (ht ▸ hlr t)
  -- near `z` the component lies on the far side
  obtain ⟨ρ, hρ, F, hF, hF0, hside⟩ := exists_square_of_side P hl h 0
  set Q := Ioo (-ρ) ρ ×ℂ Ioo (-ρ) ρ
  have hQo : IsOpen Q := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ0 : (0 : ℂ) ∈ Q := ⟨by simpa using hρ, by simpa using hρ⟩
  have hm : D.IsVSeg (fun t : ℝ => F ((t : ℂ) * I)) (Icc (-(ρ / 2)) 0) := by
    simpa using isVSeg_comp hF 1 0 (s := Icc (-(ρ / 2)) 0) fun t ht => show _ ∈ _ ×ℂ _ from
      ⟨by simpa using hρ, by simp; constructor <;> linarith [ht.1, ht.2]⟩
  obtain ⟨c, hc, hdec⟩ := exists_vdist_eq_sub P (by linarith) hm hl (by simpa using hF0.symm)
    h.symm (fun t ht => (hside _ ⟨by simpa using hρ, by
      simp; constructor <;> linarith [ht.1, ht.2]⟩).2.1 (by simpa using ht.2)) hxU hxr
  have hnear : F '' (Q ∩ {w | c < w.im}) ∈ 𝓝 z := by
    rw [← hl0, ← hF0, ← D.map_nhds_eq hF hQo hQ0]
    exact image_mem_map (inter_mem (hQo.mem_nhds hQ0)
      ((isOpen_lt continuous_const continuous_im).mem_nhds (by simpa using hc.2)))
  obtain ⟨_, ⟨w, ⟨hwQ, hcw⟩, rfl⟩, hwC⟩ := mem_closure_iff_nhds.1 hzC _ hnear
  have hwW : F w ∈ W := by
    refine (hside w hwQ).2.2 (lt_of_not_ge fun hle => ?_)
    refine (hCO _ hwC).not_ge ?_
    have h1 := vdist_le_of_isNatural hF (convex_reProdIm (convex_Ioo _ _) (convex_Ioo _ _)) hwQ
      (show ((w.im : ℝ) : ℂ) * I ∈ Q from ⟨by simpa using hρ, by simpa using hwQ.2⟩)
    have h2 := hdec w.im ⟨hcw, hle⟩
    have h3 := abs_vdist_sub_le D x (F w) (F (w.im * I))
    simp only [ofReal_zero, zero_mul, hF0, hlr] at h2
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, sub_self,
      abs_zero] at h1
    linarith [(abs_le.1 (h3.trans h1)).2]
  exact h.symm.subset_of_mem isPreconnected_connectedComponentIn hdisj hwC hwW hyC

end FurtherTheorems.PseudoAnosov
