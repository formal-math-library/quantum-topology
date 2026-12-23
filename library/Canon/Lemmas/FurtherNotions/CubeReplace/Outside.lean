/-
The parts of the ribbons of a diagram outside a cube.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Gaps
import Canon.Lemmas.FurtherNotions.CubeReplace.Gates

/-!
# The outer parts of the ribbons

The ribbons of a diagram `T` are cut at the gates of a cube.  Between two neighbouring cuts a
ribbon lies inside or outside the cube; the parts outside are the outer parts.  Two outer parts
have no common parameter, and every gate is the end of one outer part.

## Main definitions

* `FurtherNotions.CubeReplace.Data.Out`: the outer parts.
* `FurtherNotions.CubeReplace.Data.Out.stop`: their ends.

## Main results

* `FurtherNotions.CubeReplace.Data.exists_out`: they cover the ribbons outside the cube.
* `FurtherNotions.CubeReplace.Data.IsGate.exists_out`: a gate is an end of an outer part.
* `FurtherNotions.CubeReplace.Data.Out.eq_of_mem`: outer parts are disjoint.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace.Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {T : Diagram A B} {F : Diagram X Y} (D : Data T F)

/-- The image of the open cube is open. -/
theorem isOpen_image : IsOpen (D.Φ '' openCube) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := openCube_subset_Icc hx
  have hopen : IsOpen openCube := ((isOpen_Ioo.prod isOpen_Ioo).preimage
    (continuous_fst.prodMk continuous_snd.fst)).inter (isOpen_Ioo.preimage continuous_snd.snd)
  have h1 : ∀ᶠ q in 𝓝 (D.Φ x), D.Ψ q ∈ openCube :=
    D.contDiff_inverse.continuous.continuousAt.eventually
      (by rw [(D.left x hx').self_of_nhds]; exact hopen.mem_nhds hx)
  filter_upwards [h1, D.right x hx'] with q hq hq'
  exact ⟨_, hq, hq'⟩

/-- The parameter `s` of the ribbon `r` of `T` is a gate. -/
def AtGate (r : Fin T.graph.ribbons) (s : ℝ) : Prop :=
  ∃ top, ∃ a ∈ (if top then Y else X).pts, T.strand r s = D.Φ (a.1.1, a.1.2, level top)

/-- The parameters at which a ribbon is cut: its ends and the gates. -/
def cuts (r : Fin T.graph.ribbons) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) 1 | s = 0 ∨ s = 1 ∨ D.AtGate r s}

variable {D}

/-- A gate lies strictly between the ends of the ribbon. -/
theorem AtGate.mem_Ioo {r : Fin T.graph.ribbons} {s : ℝ} (h : D.AtGate r s)
    (hs : s ∈ Icc (0 : ℝ) 1) : s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨top, a, ha, h⟩ := h
  exact D.mem_Ioo_of_strand_eq hs ha h

/-- A gate lies in the image of the closed cube. -/
theorem AtGate.mem_cube {r : Fin T.graph.ribbons} {s : ℝ} (h : D.AtGate r s) :
    T.strand r s ∈ D.cube := by
  obtain ⟨top, a, ha, h⟩ := h
  exact ⟨_, mem_Icc_of_mem_pts ha, h.symm⟩

/-- A gate is the end of a ribbon of `F`. -/
theorem AtGate.exists_isFree {r : Fin T.graph.ribbons} {s : ℝ} (h : D.AtGate r s) :
    ∃ r' e', F.graph.IsFree (r', e') ∧ T.strand r s = D.curve r' (level e') := by
  obtain ⟨top, a, ha, h⟩ := h
  obtain ⟨r', e', h'⟩ := D.straight.exists_endsAt top ha
  exact ⟨r', e', h'.1, h.trans (D.curve_level h').symm⟩

/-- A parameter of a ribbon strictly between its ends at a point where it is not met again. -/
theorem eq_of_strand_eq {r r' : Fin T.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : T.strand r s = T.strand r' s') : r = r' ∧ s = s' := by
  obtain ⟨h1, h2 | ⟨-, h2⟩⟩ := T.strand_injective r r' s s' hs (Ioo_subset_Icc_self hs') h
  · exact ⟨h1, h2⟩
  · rcases (abs_eq zero_le_one).1 h2 with h3 | h3 <;> linarith [hs.1, hs.2, hs'.1, hs'.2]

variable (D)

/-- A ribbon is cut at finitely many parameters. -/
theorem finite_cuts (r : Fin T.graph.ribbons) : (D.cuts r).Finite := by
  have h1 : {s ∈ Icc (0 : ℝ) 1 | D.AtGate r s}.Finite := by
    refine Finite.of_finite_image (f := T.strand r) ?_ fun s hs s' hs' h =>
      (eq_of_strand_eq hs.1 (hs'.2.mem_Ioo hs'.1) h).2
    refine (finite_iUnion fun top : Bool => (Boundary.finite (if top then Y else X)).image
      fun a => D.Φ (a.1.1, a.1.2, level top)).subset ?_
    rintro _ ⟨s, ⟨-, top, a, ha, h⟩, rfl⟩
    exact mem_iUnion.2 ⟨top, a, ha, h.symm⟩
  refine ((finite_singleton (0 : ℝ)).union ((finite_singleton (1 : ℝ)).union h1)).subset ?_
  rintro s ⟨hs, h | h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hs, h⟩)

/-- The ends of a ribbon are among its cuts. -/
theorem level_mem_cuts (r : Fin T.graph.ribbons) (e : Bool) : level e ∈ D.cuts r :=
  ⟨level_mem_Icc e, by cases e <;> simp [level]⟩

/-- Between two neighbouring cuts a ribbon is outside the cube if it is so at one point. -/
theorem forall_notMem_cube {r : Fin T.graph.ribbons} {a b : ℝ} (h : IsGap (D.cuts r) a b) {s : ℝ}
    (hs : s ∈ Ioo a b) (hout : T.strand r s ∉ D.cube) : ∀ s ∈ Ioo a b, T.strand r s ∉ D.cube := by
  obtain ⟨ha, hb, -, hn⟩ := h
  have hc := (T.strand_contDiff r).continuous
  intro s' hs' hin
  have hcase : ∀ t ∈ Ioo a b, T.strand r t ∈ D.cube → T.strand r t ∈ D.Φ '' openCube := by
    intro t ht hin
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.1.trans ht.1.le, ht.2.le.trans hb.1.2⟩
    refine (D.strand_cases r t ht' hin).resolve_right fun h => ?_
    rcases hn t ⟨ht', Or.inr (Or.inr h)⟩ with h1 | h1
    · exact absurd ht.1 (not_lt.2 h1)
    · exact absurd ht.2 (not_lt.2 h1)
  obtain ⟨t, ht, h1, h2⟩ := isPreconnected_Ioo (T.strand r ⁻¹' D.cubeᶜ)
    (T.strand r ⁻¹' (D.Φ '' openCube)) (D.isClosed_cube.isOpen_compl.preimage hc)
    (D.isOpen_image.preimage hc)
    (fun t ht => (em (T.strand r t ∈ D.cube)).symm.imp id (hcase t ht)) ⟨s, hs, hout⟩
    ⟨s', hs', hcase s' hs' hin⟩
  exact h1 (image_mono openCube_subset_Icc h2)

/-- The outer parts: a ribbon with two neighbouring cuts between which it is outside the cube. -/
def Out : Type :=
  {g : Fin T.graph.ribbons × ℝ × ℝ // IsGap (D.cuts g.1) g.2.1 g.2.2 ∧
    ∀ s ∈ Ioo g.2.1 g.2.2, T.strand g.1 s ∉ D.cube}

instance : Finite D.Out := by
  have h : (⋃ r, {r} ×ˢ D.cuts r ×ˢ D.cuts r).Finite :=
    finite_iUnion fun r => (finite_singleton r).prod ((D.finite_cuts r).prod (D.finite_cuts r))
  exact (h.subset fun g hg => mem_iUnion.2 ⟨g.1, rfl, hg.1.1, hg.1.2.1⟩ :
    {g : Fin T.graph.ribbons × ℝ × ℝ | IsGap (D.cuts g.1) g.2.1 g.2.2 ∧
      ∀ s ∈ Ioo g.2.1 g.2.2, T.strand g.1 s ∉ D.cube}.Finite).to_subtype

variable {D}

namespace Out

/-- The ribbon of an outer part. -/
def rib (g : D.Out) : Fin T.graph.ribbons :=
  g.1.1

/-- The end `e` of an outer part. -/
def stop (g : D.Out) (e : Bool) : ℝ :=
  if e then g.1.2.2 else g.1.2.1

variable (g : D.Out)

/-- The two ends of an outer part are neighbouring cuts of its ribbon. -/
theorem isGap : IsGap (D.cuts g.rib) (g.stop false) (g.stop true) :=
  g.2.1

/-- The first end of an outer part is smaller than the second. -/
theorem lt : g.stop false < g.stop true :=
  g.isGap.2.2.1

/-- Between its ends an outer part does not meet the cube. -/
theorem notMem_cube {s : ℝ} (hs : s ∈ Ioo (g.stop false) (g.stop true)) :
    T.strand g.rib s ∉ D.cube :=
  g.2.2 s hs

/-- The ends of an outer part are cuts of its ribbon. -/
theorem stop_mem_cuts (e : Bool) : g.stop e ∈ D.cuts g.rib := by
  cases e
  · exact g.isGap.1
  · exact g.isGap.2.1

/-- The ends of an outer part lie in the unit interval. -/
theorem stop_mem (e : Bool) : g.stop e ∈ Icc (0 : ℝ) 1 :=
  (g.stop_mem_cuts e).1

/-- The parameters of an outer part lie in the unit interval. -/
theorem mem_Icc {s : ℝ} (hs : s ∈ Icc (g.stop false) (g.stop true)) : s ∈ Icc (0 : ℝ) 1 :=
  ⟨(g.stop_mem false).1.trans hs.1, hs.2.trans (g.stop_mem true).2⟩

/-- The ends of an outer part are parameters of the outer part. -/
theorem stop_mem_Icc (e : Bool) : g.stop e ∈ Icc (g.stop false) (g.stop true) := by
  cases e
  · exact ⟨le_rfl, g.lt.le⟩
  · exact ⟨g.lt.le, le_rfl⟩

/-- Near its end `e` an outer part lies outside the cube. -/
theorem eventually_mem_Ioo (e : Bool) :
    ∀ᶠ u in 𝓝[<] (0 : ℝ), g.stop e + outward e * u ∈ Ioo (g.stop false) (g.stop true) := by
  have h : 0 < g.stop true - g.stop false := sub_pos.2 g.lt
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 h)] with u hu
  cases e <;> simp only [outward, if_true, Bool.false_eq_true, if_false] <;> constructor <;>
    linarith [hu.1, hu.2]

/-- A point of an outer part in the cube is an end. -/
theorem exists_eq_stop {s : ℝ} (hs : s ∈ Icc (g.stop false) (g.stop true))
    (h : T.strand g.rib s ∈ D.cube) : ∃ e, s = g.stop e := by
  by_contra hne
  push Not at hne
  exact g.notMem_cube ⟨lt_of_le_of_ne hs.1 (hne false).symm, lt_of_le_of_ne hs.2 (hne true)⟩ h

/-- No point of an outer part is strictly inside the cube. -/
theorem notMem_image {s : ℝ} (hs : s ∈ Icc (g.stop false) (g.stop true)) :
    T.strand g.rib s ∉ D.Φ '' openCube := by
  intro h
  obtain ⟨e, rfl⟩ := g.exists_eq_stop hs (image_mono openCube_subset_Icc h)
  have h1 : Tendsto (fun u => g.stop e + outward e * u) (𝓝[<] 0) (𝓝 (g.stop e)) := by
    have h2 : Continuous fun u => g.stop e + outward e * u := by fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    simpa using h3
  obtain ⟨u, hu, hu'⟩ := ((h1.eventually ((T.strand_contDiff g.rib).continuous.continuousAt
    (D.isOpen_image.mem_nhds h))).and (g.eventually_mem_Ioo e)).exists
  exact g.notMem_cube hu' (image_mono openCube_subset_Icc hu)

/-- An end of an outer part is an end of its ribbon, outside the cube, or a gate. -/
theorem stop_cases (e : Bool) :
    (g.stop e = level e ∧ T.strand g.rib (g.stop e) ∉ D.cube) ∨ D.AtGate g.rib (g.stop e) := by
  by_cases h : D.AtGate g.rib (g.stop e)
  · exact Or.inr h
  refine Or.inl ⟨?_, fun h1 => ?_⟩
  · have h1 := (g.stop_mem_cuts e).2
    have h2 := g.lt
    have h3 := g.stop_mem (!e)
    cases e
    · rcases h1 with h1 | h1 | h1
      · exact h1
      · rw [h1] at h2
        exact absurd h2 (not_lt.2 h3.2)
      · exact absurd h1 h
    · rcases h1 with h1 | h1 | h1
      · rw [h1] at h2
        exact absurd h2 (not_lt.2 h3.1)
      · exact h1
      · exact absurd h1 h
  · exact (D.strand_cases g.rib _ (g.stop_mem e) h1).elim (g.notMem_image (g.stop_mem_Icc e)) h

end Out

/-- At a gate at an end of an outer part, the outer part is the part of the ribbon outside. -/
theorem IsGate.eq_of_stop {r' : Fin F.graph.ribbons} {e' e e₁ : Bool} {g : D.Out}
    (h : D.IsGate r' e' g.rib (g.stop e) e₁) : e₁ = e := by
  by_contra hne
  have h1 : outward e₁ = -outward e := by
    cases e <;> cases e₁ <;> simp_all [outward]
  have h2 : ∀ᶠ u in 𝓝[<] (0 : ℝ), T.strand g.rib (g.stop e - outward e₁ * u) ∈ D.cube :=
    nhdsWithin_mono _ Iio_subset_Iic_self h.inside
  obtain ⟨u, hu, hu'⟩ := (h2.and (g.eventually_mem_Ioo e)).exists
  rw [h1, neg_mul, sub_neg_eq_add] at hu
  exact g.notMem_cube hu' hu

/-- The outer part at a gate. -/
theorem IsGate.exists_out {r' : Fin F.graph.ribbons} {e' e : Bool} {r : Fin T.graph.ribbons}
    {s : ℝ} (h : D.IsGate r' e' r s e) (hfree : F.graph.IsFree (r', e')) :
    ∃ g : D.Out, g.rib = r ∧ g.stop e = s := by
  have hs : s ∈ D.cuts r := by
    obtain ⟨top, a, ha⟩ := D.straight.exists_endsAt_of_isFree hfree
    exact ⟨Ioo_subset_Icc_self h.mem, Or.inr (Or.inr ⟨top, a, ha.2.1, by
      rw [h.strand_eq, D.curve_level ha]⟩)⟩
  have hfin := D.finite_cuts r
  cases e
  · obtain ⟨b, hb⟩ := exists_isGap_right hfin hs (D.level_mem_cuts r true)
      (by simpa [level] using h.mem.2)
    obtain ⟨u, hu, hu'⟩ := (h.outside.and (Ioo_mem_nhdsGT (sub_pos.2 hb.2.2.1))).exists
    simp only [outward, Bool.false_eq_true, if_false, neg_mul, one_mul, sub_neg_eq_add] at hu
    exact ⟨⟨(r, s, b), hb, D.forall_notMem_cube hb ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ hu⟩,
      rfl, rfl⟩
  · obtain ⟨a, ha⟩ := exists_isGap_left hfin (D.level_mem_cuts r false) hs
      (by simpa [level] using h.mem.1)
    obtain ⟨u, hu, hu'⟩ := (h.outside.and (Ioo_mem_nhdsGT (sub_pos.2 ha.2.2.1))).exists
    simp only [outward, if_true, one_mul] at hu
    exact ⟨⟨(r, a, s), ha, D.forall_notMem_cube ha ⟨by linarith [hu'.2], by linarith [hu'.1]⟩ hu⟩,
      rfl, rfl⟩

variable (D)

/-- The outer part at an end of a ribbon outside the cube. -/
theorem exists_out_level {r : Fin T.graph.ribbons} {e : Bool}
    (h : T.strand r (level e) ∉ D.cube) : ∃ g : D.Out, g.rib = r ∧ g.stop e = level e := by
  have hfin := D.finite_cuts r
  have hev : ∀ᶠ s in 𝓝 (level e), T.strand r s ∉ D.cube :=
    (T.strand_contDiff r).continuous.continuousAt (D.isClosed_cube.isOpen_compl.mem_nhds h)
  cases e
  · obtain ⟨b, hb⟩ := exists_isGap_right hfin (D.level_mem_cuts r false) (D.level_mem_cuts r true)
      (by simp [level])
    obtain ⟨s, hs, hs'⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hb.2.2.1)).exists
    exact ⟨⟨(r, level false, b), hb, D.forall_notMem_cube hb hs' hs⟩, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := exists_isGap_left hfin (D.level_mem_cuts r false) (D.level_mem_cuts r true)
      (by simp [level])
    obtain ⟨s, hs, hs'⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha.2.2.1)).exists
    exact ⟨⟨(r, a, level true), ha, D.forall_notMem_cube ha hs' hs⟩, rfl, rfl⟩

/-- The outer parts cover the ribbons outside the cube. -/
theorem exists_out {r : Fin T.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : T.strand r s ∉ D.cube) :
    ∃ g : D.Out, g.rib = r ∧ s ∈ Icc (g.stop false) (g.stop true) := by
  by_cases hc : s ∈ D.cuts r
  · rcases hc.2 with h1 | h1 | h1
    · obtain rfl : s = level false := h1
      obtain ⟨g, hg, hg'⟩ := D.exists_out_level h
      exact ⟨g, hg, hg' ▸ g.stop_mem_Icc false⟩
    · obtain rfl : s = level true := h1
      obtain ⟨g, hg, hg'⟩ := D.exists_out_level h
      exact ⟨g, hg, hg' ▸ g.stop_mem_Icc true⟩
    · exact absurd h1.mem_cube h
  · obtain ⟨a, b, hab, hs'⟩ := exists_isGap (D.finite_cuts r) (D.level_mem_cuts r false)
      (D.level_mem_cuts r true) (lt_of_le_of_ne hs.1 fun h => hc (h ▸ D.level_mem_cuts r false))
      (lt_of_le_of_ne hs.2 fun h => hc (h ▸ D.level_mem_cuts r true)) hc
    exact ⟨⟨(r, a, b), hab, D.forall_notMem_cube hab hs' h⟩, rfl, Ioo_subset_Icc_self hs'⟩

variable {D}

/-- Outer parts of one ribbon with a common parameter are equal. -/
theorem Out.eq_of_mem {g g' : D.Out} (hr : g.rib = g'.rib) {s : ℝ}
    (hs : s ∈ Icc (g.stop false) (g.stop true)) (hs' : s ∈ Icc (g'.stop false) (g'.stop true)) :
    g = g' := by
  -- a common end on two different sides
  have key : ∀ g g' : D.Out, g.rib = g'.rib → g.stop false = g'.stop true → False := by
    intro g g' hr h
    have hg : D.AtGate g.rib (g.stop false) := by
      refine (g.stop_cases false).resolve_left fun h1 => ?_
      have h2 := g'.lt
      rw [← h, h1.1] at h2
      exact absurd h2 (not_lt.2 (g'.stop_mem false).1)
    obtain ⟨r', e', hfree, hpt⟩ := hg.exists_isFree
    obtain ⟨top, a, ha⟩ := D.straight.exists_endsAt_of_isFree hfree
    obtain ⟨r, t, e, hgate⟩ := D.exists_isGate ha
    obtain ⟨h1, h2⟩ := eq_of_strand_eq (g.stop_mem false) hgate.mem
      (hpt.trans hgate.strand_eq.symm)
    rw [← h1, ← h2] at hgate
    have h3 := hgate.eq_of_stop
    rw [hr, h] at hgate
    have h4 := hgate.eq_of_stop
    exact Bool.false_ne_true (h3.symm.trans h4)
  have h1 : g.stop false < g'.stop true := lt_of_le_of_ne (hs.1.trans hs'.2) fun h =>
    key g g' hr h
  have h2 : g'.stop false < g.stop true := lt_of_le_of_ne (hs'.1.trans hs.2) fun h =>
    key g' g hr.symm h
  have h3 := g'.isGap
  rw [← hr] at h3
  obtain ⟨h4, h5⟩ := g.isGap.eq_of_lt h3 h1 h2
  exact Subtype.ext (Prod.ext hr (Prod.ext h4 h5))

end FurtherNotions.CubeReplace.Data

end
