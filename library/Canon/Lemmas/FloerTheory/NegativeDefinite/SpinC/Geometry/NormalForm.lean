/-
Every class of fields on a trace is glued from maps on the ends and a homotopy.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.TraceModel

/-!
# The normal form of fields on a trace

A field independent of `T` off the centre and finitely many points of whole orbits is read along
the orbits: at the ends it gives two maps and along the whole orbits a homotopy between them.
Sliding the point at which it is read from the point itself to the one with the same parameter
deforms it into the glued field, off the orbits of the exceptional points.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.IsRegular`: ends on the boundary, the exterior
  dense, whole orbits on one-manifolds.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_of_fields`: the normal form.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (D : TraceModel X M N)

/-- The ends lie on the boundary, the whole orbits are dense, and finitely many of them lie with
the centre on a one-manifold. -/
structure IsRegular : Prop where
  /-- The starting points from `M` are boundary points. -/
  lower_end : ∀ x ∈ D.lower.domain, D.lower.time x = 0 → ¬(𝓡∂ 4).IsInteriorPoint x
  /-- The starting points from `N` are boundary points. -/
  upper_end : ∀ x ∈ D.upper.domain, D.upper.time x = 0 → ¬(𝓡∂ 4).IsInteriorPoint x
  /-- The inner points of whole orbits are interior. -/
  interior_of_time : ∀ x ∈ D.lower.domain, x ∈ D.upper.domain → 0 < D.lower.time x →
    D.lower.time x < D.length (D.lower.base x) → (𝓡∂ 4).IsInteriorPoint x
  /-- The whole orbits are dense. -/
  thin : interior (D.lower.domain ∩ D.upper.domain)ᶜ = ∅
  /-- The orbit of a point that only reaches `N` never meets those from `M`. -/
  upper_only : ∀ x ∈ D.upper.domain \ D.lower.domain, ∀ t ∈ Icc 0 (D.upper.time x),
    D.upper.point t (D.upper.base x) ∉ D.lower.domain
  /-- Finitely many whole orbits lie with the centre on a one-manifold. -/
  lines : ∀ F : Finset M, (∀ y ∈ F, y ∉ D.core) → ∃ C : Set X, IsEmbeddedOneManifold C ∧
    D.centre ∈ C ∧ ∀ x ∈ D.lower.domain, D.lower.base x ∈ F → x ∈ C

/-- The point of a whole orbit seen from `N`. -/
theorem upper_point_eq {y : M} (hy : y ∉ D.core) {t : ℝ} (ht : t ∈ Icc 0 (D.length y)) :
    D.lower.point t y ∈ D.upper.domain ∧ D.upper.time (D.lower.point t y) = D.length y - t ∧
      D.upper.base (D.lower.point t y) = D.across y ∧
      D.upper.point (D.length y - t) (D.across y) = D.lower.point t y := by
  obtain ⟨hl, hb, ht'⟩ := D.point_length y hy t ht
  have hu : D.lower.point t y ∈ D.upper.domain := (D.mem_upper_iff _ hl).2 (by rwa [hb])
  have h1 := D.time_add _ ⟨hl, hu⟩
  have h2 := D.base_eq _ ⟨hl, hu⟩
  rw [hb] at h1 h2
  rw [ht'] at h1
  refine ⟨hu, by linarith, h2, ?_⟩
  have := D.upper.point_time _ hu
  rw [h2] at this
  rwa [show D.upper.time (D.lower.point t y) = D.length y - t by linarith] at this

/-- A later parameter on the orbit of a point. -/
theorem phase_phasePoint {q : ℝ × M} (hq : q.1 ∈ Icc (0 : ℝ) 1) (hy : q.2 ∉ D.core) :
    D.phasePoint q ∈ D.lower.domain ∩ D.upper.domain ∧ D.lower.base (D.phasePoint q) = q.2 ∧
      D.lower.time (D.phasePoint q) = (1 + q.1) * D.length q.2 / 3 ∧
      (1 + q.1) * D.length q.2 / 3 ∈ Ioo 0 (D.length q.2) := by
  have hL := D.length_pos _ hy
  have hm : (1 + q.1) * D.length q.2 / 3 ∈ Ioo 0 (D.length q.2) :=
    ⟨by have := hq.1; positivity, by nlinarith [hq.2]⟩
  obtain ⟨hl, hb, ht⟩ := D.point_length _ hy _ (Ioo_subset_Icc_self hm)
  exact ⟨⟨hl, (D.mem_upper_iff _ hl).2 (hb.symm ▸ hy)⟩, hb, ht, hm⟩

variable {D}

open Classical in
/-- **The normal form.**  Fields with first field `T`, exceptional only at the centre and at
points of whole orbits, have the class of a glued field, whose maps are their readings at the
ends. -/
theorem exists_joinData_of_fields [T2Space X] [T1Space M] (hD : D.IsRegular)
    (F : IndependentFields X) (hfst : ∀ x ∉ F.points, F.fst x = D.T x)
    (hpts : ∀ x ∈ F.points, x = D.centre ∨ x ∈ D.lower.domain ∩ D.upper.domain) :
    ∃ (P : Finset (ℝ × M)) (G : D.JoinData (P : Set (ℝ × M)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      (pairOfFields oX g F).spinC = (pairOfFields oX g (gluedFields G hP)).spinC ∧
      (∀ y, G.lowerMap y = D.lower.read _ (F.snd (D.lower.point 0 y))) ∧
      ∀ y, G.upperMap y = D.upper.read _ (F.snd (D.upper.point 0 y)) := by
  -- reading the field along the orbits
  let u : X → ℝ × ℂ := fun x => D.lower.read x (F.snd x)
  let u' : X → ℝ × ℂ := fun x => D.upper.read x (F.snd x)
  have huc : ContinuousOn u (D.lower.domain \ F.points) :=
    D.lower.continuousOn_read.comp (F.continuousOn_snd.mono fun x hx => hx.2) fun x hx => hx.1
  have hu'c : ContinuousOn u' (D.upper.domain \ F.points) :=
    D.upper.continuousOn_read.comp (F.continuousOn_snd.mono fun x hx => hx.2) fun x hx => hx.1
  have hu0 : ∀ {R : OrbitReading X M D.T} {x}, x ∈ R.domain → x ∉ F.points →
      R.read x (F.snd x) ≠ 0 := fun {R x} hx hxP h0 => by
    obtain ⟨c, hc'⟩ := R.exists_eq_add x hx (F.snd x)
    rw [h0, map_zero, zero_add] at hc'
    have := (LinearIndependent.pair_iff.1 (hfst x hxP ▸ F.independent x hxP) (-c) 1
      (by rw [one_smul, hc', neg_smul, neg_add_cancel])).2
    exact one_ne_zero this
  have hu'0 : ∀ {x}, x ∈ D.upper.domain → x ∉ F.points → u' x ≠ 0 := fun {x} hx hxP h0 => by
    obtain ⟨c, hc'⟩ := D.upper.exists_eq_add x hx (F.snd x)
    rw [show D.upper.read x (F.snd x) = 0 from h0, map_zero, zero_add] at hc'
    have := (LinearIndependent.pair_iff.1 (hfst x hxP ▸ F.independent x hxP) (-c) 1
      (by rw [one_smul, hc', neg_smul, neg_add_cancel])).2
    exact one_ne_zero this
  -- exceptional points are inner points of whole orbits
  have hne : ∀ x ∈ F.points, x ≠ D.centre →
      0 < D.lower.time x ∧ D.lower.time x < D.length (D.lower.base x) := fun x hx hxc => by
    obtain ⟨hl, hu⟩ := (hpts x hx).resolve_left hxc
    refine ⟨(D.lower.time_nonneg x hl).lt_of_ne fun h => hD.lower_end x hl h.symm (F.isInterior x hx),
      ?_⟩
    rw [← D.time_add x ⟨hl, hu⟩]
    exact lt_add_of_pos_right _ ((D.upper.time_nonneg x hu).lt_of_ne
      fun h => hD.upper_end x hu h.symm (F.isInterior x hx))
  let P : Finset (ℝ × M) := (F.points.erase D.centre).image fun x =>
    (D.lower.time x / D.length (D.lower.base x), D.lower.base x)
  have hPmem : ∀ q ∈ P, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∉ D.core := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hxc, hxP⟩ := Finset.mem_erase.1 hx
    obtain ⟨hl, hu⟩ := (hpts x hxP).resolve_left hxc
    have hy := (D.mem_upper_iff x hl).1 hu
    obtain ⟨h0, h1⟩ := hne x hxP hxc
    exact ⟨⟨div_pos h0 (D.length_pos _ hy), (div_lt_one (D.length_pos _ hy)).2 h1⟩, hy⟩
  have hlow0 : ∀ y, D.lower.point 0 y ∈ D.lower.domain ∧ D.lower.base (D.lower.point 0 y) = y ∧
      D.lower.time (D.lower.point 0 y) = 0 := fun y => by
    obtain ⟨x, hx, rfl⟩ := D.lower.exists_foot y
    exact D.lower.point_mem x hx 0 (left_mem_Icc.2 (D.lower.time_nonneg x hx))
  have hup0 : ∀ y, D.upper.point 0 y ∈ D.upper.domain ∧ D.upper.base (D.upper.point 0 y) = y ∧
      D.upper.time (D.upper.point 0 y) = 0 := fun y => by
    obtain ⟨x, hx, rfl⟩ := D.upper.exists_foot y
    exact D.upper.point_mem x hx 0 (left_mem_Icc.2 (D.upper.time_nonneg x hx))
  have hlowP : ∀ y, D.lower.point 0 y ∉ F.points := fun y h =>
    hD.lower_end _ (hlow0 y).1 (hlow0 y).2.2 (F.isInterior _ h)
  have hupP : ∀ y, D.upper.point 0 y ∉ F.points := fun y h =>
    hD.upper_end _ (hup0 y).1 (hup0 y).2.2 (F.isInterior _ h)
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∉ D.core,
      D.lower.point (s * D.length y) y ∈ D.lower.domain ∩ D.upper.domain ∧
        ((s, y) ∉ P → D.lower.point (s * D.length y) y ∉ F.points) := fun s hs y hy => by
    have hL := D.length_pos _ hy
    have ht : s * D.length y ∈ Icc 0 (D.length y) :=
      ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
    obtain ⟨hl, hb, ht'⟩ := D.point_length _ hy _ ht
    refine ⟨⟨hl, (D.upper_point_eq hy ht).1⟩, fun hn hx => hn (Finset.mem_image.2
      ⟨_, Finset.mem_erase.2 ⟨fun e => D.centre_notMem.1 (e ▸ hl), hx⟩, ?_⟩)⟩
    rw [hb, ht', mul_div_cancel_right₀ s hL.ne']
  have hreadmid : ∀ {s : ℝ} {y : M}, s ∈ Icc (0 : ℝ) 1 → y ∉ D.core →
      u' (D.lower.point (s * D.length y) y) = D.transfer y (u (D.lower.point (s * D.length y) y)) :=
    fun {s y} hs hy => by
      have h := (hmid s hs y hy).1
      have hb := (D.point_length _ hy (s * D.length y)
        ⟨mul_nonneg hs.1 (D.length_pos _ hy).le,
          mul_le_of_le_one_left (D.length_pos _ hy).le hs.2⟩).2.1
      show D.upper.read _ _ = _
      rw [D.read_eq _ h, hb]
  let G : D.JoinData (P : Set (ℝ × M)) :=
    { lowerMap := fun y => u (D.lower.point 0 y)
      upperMap := fun y => u' (D.upper.point 0 y)
      joining := fun s y => u (D.lower.point (s * D.length y) y)
      continuous_lowerMap := huc.comp_continuous (D.lower.continuousOn_point.comp_continuous
        (continuous_const.prodMk continuous_id) fun y => by
          obtain ⟨x, hx, hb⟩ := D.lower.exists_foot y
          exact ⟨x, hx, hb, left_mem_Icc.2 (D.lower.time_nonneg x hx)⟩)
        fun y => ⟨(hlow0 y).1, hlowP y⟩
      continuous_upperMap := hu'c.comp_continuous (D.upper.continuousOn_point.comp_continuous
        (continuous_const.prodMk continuous_id) fun y => by
          obtain ⟨x, hx, hb⟩ := D.upper.exists_foot y
          exact ⟨x, hx, hb, left_mem_Icc.2 (D.upper.time_nonneg x hx)⟩)
        fun y => ⟨(hup0 y).1, hupP y⟩
      mem_Ioo := fun q hq => (hPmem q hq).1
      continuousOn_joining := by
        refine huc.comp (D.lower.continuousOn_point.comp
          ((continuous_fst.continuousOn.mul (D.continuousOn_length.comp
            continuous_snd.continuousOn fun q hq => hq.1.2)).prodMk continuous_snd.continuousOn)
          fun q hq => ?_) fun q hq =>
            ⟨(hmid q.1 hq.1.1 q.2 hq.1.2).1.1, (hmid q.1 hq.1.1 q.2 hq.1.2).2 hq.2⟩
        have hy : q.2 ∉ D.core := hq.1.2
        have hL := D.length_pos _ hy
        obtain ⟨hl, hb, ht⟩ := D.point_length _ hy _ (right_mem_Icc.2 hL.le)
        exact ⟨_, hl, hb, by rw [ht]; exact ⟨mul_nonneg hq.1.1.1 hL.le,
          mul_le_of_le_one_left hL.le hq.1.1.2⟩⟩
      lowerMap_ne_zero := fun y => hu0 (hlow0 y).1 (hlowP y)
      upperMap_ne_zero := fun y => hu'0 (hup0 y).1 (hupP y)
      joining_ne_zero := fun q hq =>
        hu0 (hmid q.1 hq.1.1 q.2 hq.1.2).1.1 ((hmid q.1 hq.1.1 q.2 hq.1.2).2 hq.2)
      joining_zero := fun y hy => by rw [zero_mul]
      joining_one := fun y hy => by
        have h := hreadmid (s := 1) (right_mem_Icc.2 zero_le_one) hy
        rw [← h, one_mul]
        congr 1
        have h' := (D.upper_point_eq hy (right_mem_Icc.2 (D.length_pos _ hy).le)).2.2.2
        rwa [sub_self, eq_comm] at h' }
  have hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q) := fun q hq _ => by
    obtain ⟨⟨hl, hu⟩, hb, ht, hm⟩ :=
      D.phase_phasePoint (Ioo_subset_Icc_self (hPmem q hq).1) (hPmem q hq).2
    exact hD.interior_of_time _ hl hu (ht.symm ▸ hm.1) (by rw [hb, ht]; exact hm.2)
  refine ⟨P, G, hP, ?_, fun y => rfl, fun y => rfl⟩
  -- the one-manifold and the sliding of the point at which the field is read
  obtain ⟨C, hC, hcC, hline⟩ := hD.lines (P.image Prod.snd) fun y hy => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact (hPmem q hq).2
  have hFC : (F.points : Set X) ⊆ C := fun x hx => by
    by_cases hxc : x = D.centre
    · exact hxc ▸ hcC
    · exact hline x ((hpts x hx).resolve_left hxc).1
        (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hxc, hx⟩), rfl⟩)
  have hGC : ((gluedFields G hP).points : Set X) ⊆ C := fun x hx => by
    simp only [gluedFields, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨q, ⟨hq, hy⟩, rfl⟩
    · exact hcC
    · obtain ⟨h, hb, -⟩ := D.phase_phasePoint (Ioo_subset_Icc_self (hPmem q hq).1) hy
      exact hline _ h.1 (Finset.mem_image.2 ⟨q, hq, hb.symm⟩)
  let tl : ℝ → X → ℝ := fun σ x => (1 - σ) * D.lower.time x +
    σ * if x ∈ D.upper.domain then D.phase x * D.length (D.lower.base x) else 0
  let tu : ℝ → X → ℝ := fun σ x => (1 - σ) * D.upper.time x +
    σ * if x ∈ D.lower.domain then (1 - D.phase x) * D.length (D.lower.base x) else 0
  let pl : ℝ → X → X := fun σ x => D.lower.point (tl σ x) (D.lower.base x)
  let pu : ℝ → X → X := fun σ x => D.upper.point (tu σ x) (D.upper.base x)
  have hover : ∀ {σ : ℝ} {x}, σ ∈ Icc (0 : ℝ) 1 → x ∈ D.lower.domain → x ∈ D.upper.domain →
      pl σ x ∈ D.lower.domain ∩ D.upper.domain ∧ D.lower.base (pl σ x) = D.lower.base x ∧
        pu σ x = pl σ x ∧ tl σ x ∈ Icc 0 (D.length (D.lower.base x)) := fun {σ x} hσ hl hu => by
    have hy := (D.mem_upper_iff x hl).1 hu
    have hL := D.length_pos _ hy
    have hτ : D.lower.time x ∈ Icc 0 (D.length (D.lower.base x)) :=
      ⟨D.lower.time_nonneg x hl, by
        have := D.time_add x ⟨hl, hu⟩
        linarith [D.upper.time_nonneg x hu]⟩
    have hφ : D.phase x * D.length (D.lower.base x) ∈ Icc 0 (D.length (D.lower.base x)) :=
      ⟨mul_nonneg (D.phase_mem x).1 hL.le, mul_le_of_le_one_left hL.le (D.phase_mem x).2⟩
    have ht : tl σ x ∈ Icc 0 (D.length (D.lower.base x)) := by
      have := (convex_Icc (0 : ℝ) (D.length (D.lower.base x))) hτ hφ (sub_nonneg.2 hσ.2) hσ.1
        (by ring)
      simpa [tl, hu] using this
    obtain ⟨h1, h2, -⟩ := D.point_length _ hy _ ht
    obtain ⟨h3, -, -, h4⟩ := D.upper_point_eq hy ht
    refine ⟨⟨h1, h3⟩, h2, ?_, ht⟩
    show D.upper.point _ _ = D.lower.point _ _
    rw [D.base_eq x ⟨hl, hu⟩, ← h4]
    congr 1
    have := D.time_add x ⟨hl, hu⟩
    simp only [tl, tu, if_pos hl, if_pos hu]
    rw [← this]
    ring
  have hpl : ∀ {σ : ℝ} {x}, σ ∈ Icc (0 : ℝ) 1 → x ∈ D.lower.domain → x ∉ C →
      pl σ x ∈ D.lower.domain \ F.points ∧
        ∃ z ∈ D.lower.domain, D.lower.base z = D.lower.base x ∧ tl σ x ∈ Icc 0 (D.lower.time z) := by
    intro σ x hσ hl hxC
    have hbase : pl σ x ∈ D.lower.domain ∧ D.lower.base (pl σ x) = D.lower.base x ∧
        ∃ z ∈ D.lower.domain, D.lower.base z = D.lower.base x ∧
          tl σ x ∈ Icc 0 (D.lower.time z) := by
      by_cases hu : x ∈ D.upper.domain
      · obtain ⟨h1, h2, -, h4⟩ := hover hσ hl hu
        obtain ⟨h5, h6, h7⟩ := D.point_length _ ((D.mem_upper_iff x hl).1 hu) _
          (right_mem_Icc.2 (D.length_pos _ ((D.mem_upper_iff x hl).1 hu)).le)
        exact ⟨h1.1, h2, _, h5, h6, h7.symm ▸ h4⟩
      · have ht : tl σ x ∈ Icc 0 (D.lower.time x) := by
          have := D.lower.time_nonneg x hl
          simp only [tl, if_neg hu, mul_zero, add_zero]
          exact ⟨mul_nonneg (sub_nonneg.2 hσ.2) this,
            mul_le_of_le_one_left this (by linarith [hσ.1])⟩
        obtain ⟨h1, h2, -⟩ := D.lower.point_mem x hl _ ht
        exact ⟨h1, h2, x, hl, rfl, ht⟩
    obtain ⟨h1, h2, h3⟩ := hbase
    refine ⟨⟨h1, fun hp => hxC (hline x hl (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _
      (Finset.mem_erase.2 ⟨fun e => D.centre_notMem.1 (e ▸ h1), hp⟩), h2⟩))⟩, h3⟩
  have hpu : ∀ {σ : ℝ} {x}, σ ∈ Icc (0 : ℝ) 1 → x ∈ D.upper.domain → x ∉ C →
      pu σ x ∈ D.upper.domain \ F.points ∧
        ∃ z ∈ D.upper.domain, D.upper.base z = D.upper.base x ∧ tu σ x ∈ Icc 0 (D.upper.time z) := by
    intro σ x hσ hu hxC
    by_cases hl : x ∈ D.lower.domain
    · obtain ⟨h1, -, h3, h4⟩ := hover hσ hl hu
      have hy := (D.mem_upper_iff x hl).1 hu
      obtain ⟨h5, h6, h7, -⟩ := D.upper_point_eq hy (left_mem_Icc.2 (D.length_pos _ hy).le)
      refine ⟨⟨h3 ▸ h1.2, h3 ▸ (hpl hσ hl hxC).1.2⟩, _, h5, ?_, ?_⟩
      · rw [h7, D.base_eq x ⟨hl, hu⟩]
      · rw [h6, sub_zero]
        have e : tu σ x = D.length (D.lower.base x) - tl σ x := by
          simp only [tl, tu, if_pos hl, if_pos hu]
          rw [← D.time_add x ⟨hl, hu⟩]
          ring
        rw [e]
        exact ⟨by linarith [h4.2], by linarith [h4.1]⟩
    · have ht : tu σ x ∈ Icc 0 (D.upper.time x) := by
        have := D.upper.time_nonneg x hu
        simp only [tu, if_neg hl, mul_zero, add_zero]
        exact ⟨mul_nonneg (sub_nonneg.2 hσ.2) this,
          mul_le_of_le_one_left this (by linarith [hσ.1])⟩
      obtain ⟨h1, -, -⟩ := D.upper.point_mem x hu _ ht
      refine ⟨⟨h1, fun hp => ?_⟩, x, hu, rfl, ht⟩
      rcases hpts _ hp with e | e
      · exact D.centre_notMem.2 (e ▸ h1)
      · exact hD.upper_only x ⟨hu, hl⟩ _ ht e.1
  let V : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x := fun σ x => D.mixed x (u (pl σ x)) (u' (pu σ x))
  have hVrel : ∀ {σ : ℝ} {x}, σ ∈ Icc (0 : ℝ) 1 → x ∈ D.lower.domain → x ∈ D.upper.domain →
      u' (pu σ x) = D.transfer (D.lower.base x) (u (pl σ x)) := fun {σ x} hσ hl hu => by
    obtain ⟨h1, h2, h3, -⟩ := hover hσ hl hu
    rw [h3]
    show D.upper.read _ _ = _
    rw [D.read_eq _ h1, h2]
  have hVc : ContinuousOn (fun q : ℝ × X => (⟨q.2, V q.1 q.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ Cᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro z
    let Z := ↥(Icc (0 : ℝ) 1 ×ˢ Cᶜ : Set (ℝ × X))
    have hb : Continuous fun z : Z => z.1.2 := continuous_snd.comp continuous_subtype_val
    have hs : Continuous fun z : Z => z.1.1 := continuous_fst.comp continuous_subtype_val
    refine D.continuousAt_mixed (b := fun z : Z => z.1.2) (u := fun z : Z => u (pl z.1.1 z.1.2))
      (u' := fun z : Z => u' (pu z.1.1 z.1.2)) hb.continuousAt
      (fun e => z.2.2 (e ▸ hcC)) (fun hl => ?_) fun hu => ?_
    · have hn := D.lower.isOpen_domain.mem_nhds hl
      have hbase := (D.lower.continuousOn_base.continuousAt hn).comp
        (f := fun z : Z => z.1.2) hb.continuousAt
      have hφ : ContinuousAt (fun x => if x ∈ D.upper.domain then
          D.phase x * D.length (D.lower.base x) else 0) z.1.2 := by
        by_cases hu : z.1.2 ∈ D.upper.domain
        · refine ((D.continuousAt_phase hl hu).mul ((D.continuousOn_length.continuousAt
            (D.isClosed_core.isOpen_compl.mem_nhds ((D.mem_upper_iff _ hl).1 hu))).comp
              (D.lower.continuousOn_base.continuousAt hn))).congr ?_
          filter_upwards [D.upper.isOpen_domain.mem_nhds hu] with w hw
          rw [if_pos hw]
          rfl
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [D.eventually_phase_eq_zero hl hu] with w ⟨_, hw⟩
          by_cases hwu : w ∈ D.upper.domain
          · rw [if_pos hwu, hw hwu, zero_mul]
          · rw [if_neg hwu]
      have ht : ContinuousAt (fun z : Z => (tl z.1.1 z.1.2, D.lower.base z.1.2)) z :=
        ((((continuousAt_const.sub hs.continuousAt).mul
          ((D.lower.continuousOn_time.continuousAt hn).comp (f := fun z : Z => z.1.2)
            hb.continuousAt))).add (hs.continuousAt.mul (hφ.comp (f := fun z : Z => z.1.2) hb.continuousAt))).prodMk hbase
      have hp : ContinuousAt (fun z : Z => pl z.1.1 z.1.2) z := by
        refine (D.lower.continuousOn_point _ (hpl z.2.1 hl z.2.2).2).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
        filter_upwards [hb.continuousAt.preimage_mem_nhds hn] with w hw
        exact (hpl w.2.1 hw w.2.2).2
      refine (huc _ (hpl z.2.1 hl z.2.2).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, ?_⟩)
      filter_upwards [hb.continuousAt.preimage_mem_nhds hn] with w hw
      exact (hpl w.2.1 hw w.2.2).1
    · have hn := D.upper.isOpen_domain.mem_nhds hu
      have hbase := (D.upper.continuousOn_base.continuousAt hn).comp
        (f := fun z : Z => z.1.2) hb.continuousAt
      have hφ : ContinuousAt (fun x => if x ∈ D.lower.domain then
          (1 - D.phase x) * D.length (D.lower.base x) else 0) z.1.2 := by
        by_cases hl : z.1.2 ∈ D.lower.domain
        · refine (((continuousAt_const (y := (1 : ℝ))).sub (D.continuousAt_phase hl hu)).mul
            ((D.continuousOn_length.continuousAt
              (D.isClosed_core.isOpen_compl.mem_nhds ((D.mem_upper_iff _ hl).1 hu))).comp
              (D.lower.continuousOn_base.continuousAt (D.lower.isOpen_domain.mem_nhds hl)))).congr ?_
          filter_upwards [D.lower.isOpen_domain.mem_nhds hl] with w hw
          rw [if_pos hw]
          rfl
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [D.eventually_phase_eq_one hu hl] with w ⟨_, hw⟩
          by_cases hwl : w ∈ D.lower.domain
          · rw [if_pos hwl, hw hwl, sub_self, zero_mul]
          · rw [if_neg hwl]
      have ht : ContinuousAt (fun z : Z => (tu z.1.1 z.1.2, D.upper.base z.1.2)) z :=
        ((((continuousAt_const.sub hs.continuousAt).mul
          ((D.upper.continuousOn_time.continuousAt hn).comp (f := fun z : Z => z.1.2)
            hb.continuousAt))).add (hs.continuousAt.mul (hφ.comp (f := fun z : Z => z.1.2) hb.continuousAt))).prodMk hbase
      have hp : ContinuousAt (fun z : Z => pu z.1.1 z.1.2) z := by
        refine (D.upper.continuousOn_point _ (hpu z.2.1 hu z.2.2).2).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)
        filter_upwards [hb.continuousAt.preimage_mem_nhds hn] with w hw
        exact (hpu w.2.1 hw w.2.2).2
      refine (hu'c _ (hpu z.2.1 hu z.2.2).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, ?_⟩)
      filter_upwards [hb.continuousAt.preimage_mem_nhds hn] with w hw
      exact (hpu w.2.1 hw w.2.2).1
  have hpl0 : ∀ x ∈ D.lower.domain, pl 0 x = x := fun x hl => by
    simp [pl, tl, D.lower.point_time x hl]
  have hpu0 : ∀ x ∈ D.upper.domain, pu 0 x = x := fun x hu => by
    simp [pu, tu, D.upper.point_time x hu]
  have hcx : ∀ x ∉ C, x ≠ D.centre := fun x hx e => hx (e ▸ hcC)
  -- straight to the mixed field, then sliding
  let W : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x := fun σ x =>
    if σ ≤ 1 / 2 then (1 - 2 * σ) • F.snd x + (2 * σ) • V 0 x else V (2 * σ - 1) x
  refine pairOfFields_spinC_eq hC hFC hGC (T := fun _ => D.T) (v := W)
    (D.continuousOn_T.comp continuous_snd.continuousOn fun q hq => hcx _ hq.2) ?_
    (fun σ hσ x hx => ?_) fun x hx => ⟨(hfst x fun h => hx (hFC h)).symm, ?_, rfl, ?_⟩
  · refine ContinuousOn.congr (f := fun q : ℝ × X => if q.1 ≤ 1 / 2 then
        (⟨q.2, (1 - 2 * q.1) • F.snd q.2 + (2 * q.1) • V 0 q.2⟩ : TangentBundle (𝓡∂ 4) X)
        else ⟨q.2, V (2 * q.1 - 1) q.2⟩) (ContinuousOn.if ?_ ?_ ?_) fun q _ => by
      simp only [W]
      split <;> rfl
    · rintro q ⟨-, hq⟩
      have hq' : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq
      rw [hq']
      norm_num
    · refine (Manifold.continuousOn_tangent_smul_add_smul (σ := fun q : ℝ × X => F.snd q.2)
        (τ := fun q : ℝ × X => V 0 q.2) ?_ ?_ (by fun_prop) (by fun_prop)).mono inter_subset_left
      · exact F.continuousOn_snd.comp continuous_snd.continuousOn fun q hq h => hq.2 (hFC h)
      · exact hVc.comp (f := fun q : ℝ × X => ((0 : ℝ), q.2))
          (continuous_const.prodMk continuous_snd).continuousOn
          fun q hq => ⟨left_mem_Icc.2 zero_le_one, hq.2⟩
    · refine hVc.comp (f := fun q : ℝ × X => (2 * q.1 - 1, q.2)) (by fun_prop) fun q hq => ?_
      have h2 : 1 / 2 ≤ q.1 := closure_minimal (s := {p : ℝ × X | ¬p.1 ≤ 1 / 2})
        (t := {p : ℝ × X | 1 / 2 ≤ p.1}) (fun p hp => (not_le.1 hp).le)
        (isClosed_le continuous_const continuous_fst) hq.2
      exact ⟨⟨by linarith, by linarith [hq.1.1.2]⟩, hq.1.2⟩
  · by_cases hσ2 : σ ≤ 1 / 2
    · simp only [W, if_pos hσ2]
      by_cases hl : x ∈ D.lower.domain
      · refine D.lower.linearIndependent hl (D.T_ne_zero x (hcx x hx)) ?_
        rw [map_add, map_smul, map_smul]
        show (1 - 2 * σ) • u x + (2 * σ) • D.lower.read x (D.mixed x _ _) ≠ 0
        rw [D.read_mixed hl fun hu => hVrel (left_mem_Icc.2 zero_le_one) hl hu, hpl0 x hl,
          ← add_smul, sub_add_cancel, one_smul]
        exact hu0 hl fun h => hx (hFC h)
      · have hu := (D.mem_or x (hcx x hx)).resolve_left hl
        refine D.upper.linearIndependent hu (D.T_ne_zero x (hcx x hx)) ?_
        rw [map_add, map_smul, map_smul]
        show (1 - 2 * σ) • u' x + (2 * σ) • D.upper.read x (D.mixed x _ _) ≠ 0
        rw [mixed, if_neg hl, D.upper.read_push x hu, hpu0 x hu, ← add_smul, sub_add_cancel,
          one_smul]
        exact hu'0 hu fun h => hx (hFC h)
    · simp only [W, if_neg hσ2]
      have hσ' : 2 * σ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 hσ2], by linarith [hσ.2]⟩
      exact D.linearIndependent_mixed (hcx x hx) (fun hl hu => hVrel hσ' hl hu)
        (fun hl => hu0 (hpl hσ' hl hx).1.1 (hpl hσ' hl hx).1.2)
        fun hl => hu'0 (hpu hσ' ((D.mem_or x (hcx x hx)).resolve_left hl) hx).1.1
          (hpu hσ' ((D.mem_or x (hcx x hx)).resolve_left hl) hx).1.2
  · simp [W]
  · show W 1 x = D.glue G.lowerMap G.upperMap G.joining x
    simp only [W, if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num)]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    by_cases hl : x ∈ D.lower.domain
    · have e : u (pl 1 x) = D.lowerValue G.lowerMap G.joining x := by
        unfold lowerValue
        split <;> rename_i hu <;> simp [pl, tl, G, hu]
      show D.mixed x _ _ = D.mixed x _ _
      rw [e]
      by_cases hu : x ∈ D.upper.domain
      · rw [hVrel (right_mem_Icc.2 zero_le_one) hl hu, e]
        congr 1
        rw [upperValue, if_pos hl, lowerValue, if_pos hu]
      · simp only [mixed, if_pos hl, if_neg hu]
    · have hu := (D.mem_or x (hcx x hx)).resolve_left hl
      show D.mixed x _ _ = D.mixed x _ _
      simp only [mixed, if_neg hl, upperValue]
      congr 2
      simp [pu, tu, hl]

end FloerTheory.NegativeDefinite.SpinC.TraceModel

end
