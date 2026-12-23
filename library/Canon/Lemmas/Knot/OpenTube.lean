/-
Radial pushes along an open tube: the complement of the core is homeomorphic to the complement of
the closed unit tube.
-/
import Canon.Lemmas.Knot.TubeBoundary

/-!
# Pushing along an open tube

Let `ν` be an open embedding of `S¹ × ℂ` into a Hausdorff space `M`.  A map `φ` of the plane gives
the map `Knot.OpenTube.push ν φ` of `M` that sends `ν (z, w)` to `ν (z, φ w)` and fixes the points
outside the image of `ν`.  With the radial maps `Knot.Tube.radial` this gives:

* `Knot.OpenTube.closure_image_unitTube`, `Knot.OpenTube.interior_compl_image_unitTube`: the
  closure of the open unit tube `ν (S¹ × {‖w‖ < 1})` is the closed unit tube, and the interior of
  its complement is the complement of the closed unit tube;
* `Knot.OpenTube.nonempty_homeomorph_compl_core`: the complement of the core `ν (S¹ × {0})` is
  homeomorphic to the complement of the closed unit tube;
* `Knot.OpenTube.continuousAt_push_radialRetract`: the radial deformation
  `Knot.OpenTube.radialRetract` of the punctured plane onto the complement of the open unit disc
  gives a deformation of the complement of the core onto the complement of the open unit tube.
-/

open Set Metric Topology

namespace Knot.OpenTube

variable {M : Type*} {ν : Circle × ℂ → M}

open Classical in
/-- The map of `M` obtained from a map `ν` of `S¹ × ℂ` and a map `φ` of the plane: a point
`ν (z, w)` goes to `ν (z, φ w)`, and the points outside the image of `ν` are fixed. -/
noncomputable def push (ν : Circle × ℂ → M) (φ : ℂ → ℂ) (x : M) : M :=
  if h : ∃ p : Circle × ℂ, ν p = x then ν (h.choose.1, φ h.choose.2) else x

/-- The push along an injective `ν` sends `ν (z, w)` to `ν (z, φ w)`. -/
theorem push_apply (hν : Function.Injective ν) (φ : ℂ → ℂ) (p : Circle × ℂ) :
    push ν φ (ν p) = ν (p.1, φ p.2) := by
  have h : ∃ q : Circle × ℂ, ν q = ν p := ⟨p, rfl⟩
  rw [push, dif_pos h, hν h.choose_spec]

/-- The push fixes the points outside the image of `ν`. -/
theorem push_of_notMem (φ : ℂ → ℂ) {x : M} (hx : x ∉ range ν) : push ν φ x = x := by
  have h : ¬ ∃ p : Circle × ℂ, ν p = x := fun ⟨p, hp⟩ => hx ⟨p, hp⟩
  rw [push, dif_neg h]

variable [TopologicalSpace M]

/-- The push along an open embedding by `φ` is continuous at `ν (z, w)` if `φ` is continuous
at `w`. -/
theorem continuousAt_push_apply (hν : IsOpenEmbedding ν) {φ : ℂ → ℂ} {p : Circle × ℂ}
    (hφ : ContinuousAt φ p.2) : ContinuousAt (push ν φ) (ν p) := by
  have h1 : ContinuousAt (fun q : Circle × ℂ => ν (q.1, φ q.2)) p := by
    have h2 : ContinuousAt (fun q : Circle × ℂ => (q.1, φ q.2)) p :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (x := p) hφ continuousAt_snd)
    exact ContinuousAt.comp (f := fun q : Circle × ℂ => (q.1, φ q.2)) (x := p)
      hν.continuous.continuousAt h2
  have h3 : push ν φ ∘ ν = fun q : Circle × ℂ => ν (q.1, φ q.2) :=
    funext fun q => push_apply hν.injective φ q
  rw [ContinuousAt, ← hν.map_nhds_eq p, Filter.tendsto_map'_iff, h3, push_apply hν.injective]
  exact h1

/-- The closed tube of radius `R` of a continuous map `ν` into a Hausdorff space is closed. -/
theorem isClosed_image_closedTube [T2Space M] (hν : Continuous ν) (R : ℝ) :
    IsClosed (ν '' {p | ‖p.2‖ ≤ R}) := by
  have h : {p : Circle × ℂ | ‖p.2‖ ≤ R} = univ ×ˢ closedBall (0 : ℂ) R := by
    ext p
    simp
  rw [h]
  exact ((isCompact_univ.prod (isCompact_closedBall 0 R)).image hν).isClosed

/-- The push along `ν` by a map `φ` that is the identity outside the disc of radius `R` is
continuous at every point outside the closed tube of radius `R`. -/
theorem continuousAt_push_of_notMem [T2Space M] (hν : Continuous ν) (hinj : Function.Injective ν)
    {φ : ℂ → ℂ} {R : ℝ} (hφ : ∀ w, R < ‖w‖ → φ w = w) {x : M}
    (hx : x ∉ ν '' {p | ‖p.2‖ ≤ R}) : ContinuousAt (push ν φ) x := by
  have heq : ∀ y ∈ (ν '' {p | ‖p.2‖ ≤ R})ᶜ, y = push ν φ y := by
    intro y hy
    by_cases h : y ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      rw [push_apply hinj, hφ p.2]
      by_contra hw
      exact hy ⟨p, not_lt.1 hw, rfl⟩
    · exact (push_of_notMem φ h).symm
  exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
    ((isClosed_image_closedTube hν R).isOpen_compl.mem_nhds hx) heq)

/-- The closure of the open unit tube of an open embedding into a Hausdorff space is the closed
unit tube. -/
theorem closure_image_unitTube [T2Space M] (hν : IsOpenEmbedding ν) :
    closure (ν '' {p | ‖p.2‖ < 1}) = ν '' {p | ‖p.2‖ ≤ 1} := by
  refine subset_antisymm ?_ ?_
  · exact closure_minimal (image_mono fun p hp => le_of_lt (show ‖p.2‖ < 1 from hp))
      (isClosed_image_closedTube hν.continuous 1)
  · have h : {p : Circle × ℂ | ‖p.2‖ ≤ 1} ⊆ closure {p : Circle × ℂ | ‖p.2‖ < 1} := by
      rintro ⟨z, w⟩ hw
      have hw' : w ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact mem_closedBall_zero_iff.2 hw
      have h2 : ((z, w) : Circle × ℂ) ∈ closure ((univ : Set Circle) ×ˢ ball (0 : ℂ) 1) := by
        rw [closure_prod_eq, closure_univ]
        exact ⟨mem_univ _, hw'⟩
      refine closure_mono ?_ h2
      rintro ⟨z', w''⟩ ⟨-, hw''⟩
      exact mem_ball_zero_iff.1 hw''
    exact (image_mono h).trans (image_closure_subset_closure_image hν.continuous)

/-- The interior of the complement of the open unit tube is the complement of the closed unit
tube. -/
theorem interior_compl_image_unitTube [T2Space M] (hν : IsOpenEmbedding ν) :
    interior (ν '' {p | ‖p.2‖ < 1})ᶜ = (ν '' {p | ‖p.2‖ ≤ 1})ᶜ := by
  rw [interior_compl, closure_image_unitTube hν]

/-- The complement of the core circle of an open embedding of `S¹ × ℂ` into a Hausdorff space is
homeomorphic to the complement of the closed unit tube: the punctured discs are pushed radially
onto the complements of the closed unit discs, and the points outside the tube of radius `2` are
fixed. -/
theorem nonempty_homeomorph_compl_core [T2Space M] (hν : IsOpenEmbedding ν) :
    Nonempty (↥(ν '' {p | p.2 = 0})ᶜ ≃ₜ ↥(ν '' {p | ‖p.2‖ ≤ 1})ᶜ) := by
  -- the profiles of the radial maps pushing outwards and inwards
  set ρ : ℝ → ℝ := fun r => max r (1 + r / 2) with hρdef
  set σ : ℝ → ℝ := fun s => min s (2 * (s - 1)) with hσdef
  have hρc : Continuous ρ := by fun_prop
  have hσc : Continuous σ := by fun_prop
  have hρ1 : ∀ r : ℝ, 0 < r → 1 < ρ r := fun r hr => lt_max_of_lt_right (by linarith)
  have hρ2 : ∀ r : ℝ, 2 ≤ r → ρ r = r := fun r hr => max_eq_left (by linarith)
  have hσ1 : ∀ s : ℝ, 1 < s → 0 < σ s := fun s hs => lt_min (by linarith) (by linarith)
  have hσ2 : ∀ s : ℝ, 2 ≤ s → σ s = s := fun s hs => min_eq_left (by linarith)
  have hσρ : ∀ r : ℝ, 0 < r → σ (ρ r) = r := by
    intro r hr
    rcases le_total 2 r with h | h
    · rw [hρ2 r h, hσ2 r h]
    · have h1 : ρ r = 1 + r / 2 := max_eq_right (by linarith)
      rw [h1]
      exact (min_eq_right (by linarith)).trans (by ring)
  have hρσ : ∀ s : ℝ, 1 < s → ρ (σ s) = s := by
    intro s hs
    rcases le_total 2 s with h | h
    · rw [hσ2 s h, hρ2 s h]
    · have h1 : σ s = 2 * (s - 1) := min_eq_right (by linarith)
      rw [h1]
      exact (max_eq_right (by linarith)).trans (by ring)
  have hinj := hν.injective
  have hcore : ∀ p : Circle × ℂ, ν p ∈ (ν '' {p | p.2 = 0})ᶜ → p.2 ≠ 0 := by
    intro p h h0
    exact h ⟨p, h0, rfl⟩
  have hclosed : ∀ p : Circle × ℂ, ν p ∈ (ν '' {p | ‖p.2‖ ≤ 1})ᶜ → 1 < ‖p.2‖ := by
    intro p h
    by_contra hle
    exact h ⟨p, not_lt.1 hle, rfl⟩
  have hout : ∀ x ∈ (ν '' {p | p.2 = 0})ᶜ, push ν (Tube.radial ρ) x ∈ (ν '' {p | ‖p.2‖ ≤ 1})ᶜ := by
    intro x hx
    by_cases h : x ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      have hw : p.2 ≠ 0 := hcore p hx
      have hw' : 0 < ‖p.2‖ := norm_pos_iff.2 hw
      rw [push_apply hinj]
      rintro ⟨q, hq, hqp⟩
      have hq' : ‖q.2‖ ≤ 1 := hq
      rw [hinj hqp, Tube.norm_radial hw (zero_le_one.trans (hρ1 _ hw').le)] at hq'
      exact absurd (hρ1 _ hw') (not_lt.2 hq')
    · rw [push_of_notMem _ h]
      rintro ⟨q, -, hq⟩
      exact h ⟨q, hq⟩
  have hin : ∀ x ∈ (ν '' {p | ‖p.2‖ ≤ 1})ᶜ, push ν (Tube.radial σ) x ∈ (ν '' {p | p.2 = 0})ᶜ := by
    intro x hx
    by_cases h : x ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      have hw1 : 1 < ‖p.2‖ := hclosed p hx
      have hw : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw1)
      rw [push_apply hinj]
      rintro ⟨q, hq, hqp⟩
      have hq' : q.2 = 0 := hq
      have h0 : Tube.radial σ p.2 = 0 := by
        rw [hinj hqp] at hq'
        exact hq'
      have h1 : ‖Tube.radial σ p.2‖ = σ ‖p.2‖ := Tube.norm_radial hw (hσ1 _ hw1).le
      rw [h0, norm_zero] at h1
      exact (hσ1 _ hw1).ne h1
    · rw [push_of_notMem _ h]
      rintro ⟨q, -, hq⟩
      exact h ⟨q, hq⟩
  have hleft : ∀ x ∈ (ν '' {p | p.2 = 0})ᶜ,
      push ν (Tube.radial σ) (push ν (Tube.radial ρ) x) = x := by
    intro x hx
    by_cases h : x ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      have hw : p.2 ≠ 0 := hcore p hx
      have hw' : 0 < ‖p.2‖ := norm_pos_iff.2 hw
      rw [push_apply hinj, push_apply hinj,
        Tube.radial_radial hw (zero_lt_one.trans (hρ1 _ hw')), hσρ _ hw', div_self hw'.ne',
        one_smul]
    · rw [push_of_notMem _ h, push_of_notMem _ h]
  have hright : ∀ x ∈ (ν '' {p | ‖p.2‖ ≤ 1})ᶜ,
      push ν (Tube.radial ρ) (push ν (Tube.radial σ) x) = x := by
    intro x hx
    by_cases h : x ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      have hw1 : 1 < ‖p.2‖ := hclosed p hx
      have hw' : 0 < ‖p.2‖ := zero_lt_one.trans hw1
      have hw : p.2 ≠ 0 := norm_pos_iff.1 hw'
      rw [push_apply hinj, push_apply hinj, Tube.radial_radial hw (hσ1 _ hw1), hρσ _ hw1,
        div_self hw'.ne', one_smul]
    · rw [push_of_notMem _ h, push_of_notMem _ h]
  -- continuity of the two pushes
  have hcont : ∀ {τ : ℝ → ℝ}, Continuous τ → (∀ r : ℝ, 2 ≤ r → τ r = r) → ∀ x : M,
      x ∈ (ν '' {p | p.2 = 0})ᶜ → ContinuousAt (push ν (Tube.radial τ)) x := by
    intro τ hτ hτ2 x hx
    by_cases h : x ∈ range ν
    · obtain ⟨p, rfl⟩ := h
      exact continuousAt_push_apply hν (Tube.continuousAt_radial hτ (hcore p hx))
    · exact continuousAt_push_of_notMem hν.continuous hinj (R := 2)
        (fun w hw => Tube.radial_of_eq (hτ2 _ hw.le)) fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
  have hsub : (ν '' {p | ‖p.2‖ ≤ 1})ᶜ ⊆ (ν '' {p | p.2 = 0})ᶜ :=
    compl_subset_compl.2 (image_mono fun p hp => by
      have hp' : p.2 = 0 := hp
      show ‖p.2‖ ≤ 1
      rw [hp', norm_zero]
      exact zero_le_one)
  exact ⟨{
    toFun := fun x => ⟨push ν (Tube.radial ρ) x.1, hout x.1 x.2⟩
    invFun := fun x => ⟨push ν (Tube.radial σ) x.1, hin x.1 x.2⟩
    left_inv := fun x => Subtype.ext (hleft x.1 x.2)
    right_inv := fun x => Subtype.ext (hright x.1 x.2)
    continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcont hρc hρ2 x.1 x.2).comp continuous_subtype_val.continuousAt) _
    continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (hcont hσc hσ2 x.1 (hsub x.2)).comp continuous_subtype_val.continuousAt) _ }⟩

/-! ### The radial deformation onto the complement of the open unit tube -/

/-- The radial deformation of the plane onto the complement of the open unit disc, at time `t`:
a point `w` of the punctured unit disc moves along its ray to the point of norm
`(1 - t) ‖w‖ + t`, and the points of norm at least `1` are fixed. -/
noncomputable def radialRetract (t : ℝ) (w : ℂ) : ℂ := (max 1 (1 - t + t / ‖w‖) : ℝ) • w

/-- At time `0` the radial deformation is the identity. -/
theorem radialRetract_zero (w : ℂ) : radialRetract 0 w = w := by
  simp [radialRetract]

/-- The radial deformation fixes the points of norm at least `1`. -/
theorem radialRetract_of_one_le {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    radialRetract t w = w := by
  have h : 1 - t + t / ‖w‖ ≤ 1 := by
    have : t / ‖w‖ ≤ t := div_le_self ht hw
    linarith
  rw [radialRetract, max_eq_left h, one_smul]

/-- The norm of the image of a point of the punctured closed unit disc at time `t`. -/
theorem norm_radialRetract {t : ℝ} (ht0 : 0 ≤ t) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1) :
    ‖radialRetract t w‖ = (1 - t) * ‖w‖ + t := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h : 1 ≤ 1 - t + t / ‖w‖ := by
    have : t ≤ t / ‖w‖ := (le_div_iff₀ hpos).2 (by nlinarith)
    linarith
  rw [radialRetract, max_eq_right h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  field_simp

/-- The radial deformation keeps the punctured plane in itself. -/
theorem radialRetract_ne_zero (t : ℝ) {w : ℂ} (hw0 : w ≠ 0) : radialRetract t w ≠ 0 := by
  rw [radialRetract]
  exact smul_ne_zero (by positivity) hw0

/-- At time `1` the radial deformation maps the punctured plane into the complement of the open
unit disc. -/
theorem one_le_norm_radialRetract_one {w : ℂ} (hw0 : w ≠ 0) : 1 ≤ ‖radialRetract 1 w‖ := by
  rcases le_total ‖w‖ 1 with h | h
  · rw [norm_radialRetract zero_le_one hw0 h]
    simp
  · rw [radialRetract_of_one_le zero_le_one h]
    exact h

/-- The radial deformation is jointly continuous in the time and the point, off the origin. -/
theorem continuousAt_radialRetract {t : ℝ} {w : ℂ} (hw0 : w ≠ 0) :
    ContinuousAt (fun q : ℂ × ℝ => radialRetract q.2 q.1) (w, t) := by
  have hn : ContinuousAt (fun q : ℂ × ℝ => ‖q.1‖) (w, t) := by fun_prop
  have hd : ContinuousAt (fun q : ℂ × ℝ => q.2 / ‖q.1‖) (w, t) :=
    continuousAt_snd.div hn (norm_ne_zero_iff.2 hw0)
  have hm : ContinuousAt (fun q : ℂ × ℝ => max 1 (1 - q.2 + q.2 / ‖q.1‖)) (w, t) :=
    continuousAt_const.max ((continuousAt_const.sub continuousAt_snd).add hd)
  exact hm.smul continuousAt_fst

/-- The radial deformation of the complement of the core of an open embedding `ν` of `S¹ × ℂ`
into a Hausdorff space onto the complement of the open unit tube: the map
`(x, t) ↦ push ν (radialRetract t) x` is continuous at every pair whose point lies off the
core. -/
theorem continuousAt_push_radialRetract [T2Space M] (hν : IsOpenEmbedding ν) {x : M}
    (hx : x ∉ ν '' {p | p.2 = 0}) (t : unitInterval) :
    ContinuousAt (fun q : M × unitInterval => push ν (radialRetract q.2) q.1) (x, t) := by
  by_cases hr : x ∈ range ν
  · obtain ⟨p, rfl⟩ := hr
    have hp0 : p.2 ≠ 0 := fun h0 => hx ⟨p, h0, rfl⟩
    have hemb : IsOpenEmbedding (Prod.map ν (id : unitInterval → unitInterval)) :=
      hν.prodMap IsOpenEmbedding.id
    have h1 : ContinuousAt
        (fun q : (Circle × ℂ) × unitInterval => ν (q.1.1, radialRetract q.2 q.1.2)) (p, t) := by
      have h2 : ContinuousAt
          (fun q : (Circle × ℂ) × unitInterval => radialRetract q.2 q.1.2) (p, t) :=
        ContinuousAt.comp (g := fun q : ℂ × ℝ => radialRetract q.2 q.1)
          (f := fun q : (Circle × ℂ) × unitInterval => (q.1.2, (q.2 : ℝ))) (x := (p, t))
          (continuousAt_radialRetract hp0) (by fun_prop)
      have h3 : ContinuousAt
          (fun q : (Circle × ℂ) × unitInterval => (q.1.1, radialRetract q.2 q.1.2)) (p, t) :=
        ContinuousAt.prodMk (by fun_prop) h2
      exact ContinuousAt.comp (g := ν)
        (f := fun q : (Circle × ℂ) × unitInterval => (q.1.1, radialRetract q.2 q.1.2))
        (x := (p, t)) hν.continuous.continuousAt h3
    have h4 : (fun q : M × unitInterval => push ν (radialRetract q.2) q.1) ∘
        Prod.map ν (id : unitInterval → unitInterval) =
        fun q : (Circle × ℂ) × unitInterval => ν (q.1.1, radialRetract q.2 q.1.2) :=
      funext fun q => push_apply hν.injective _ q.1
    have h5 := hemb.map_nhds_eq (p, t)
    rw [ContinuousAt, show ((ν p, t) : M × unitInterval) = Prod.map ν id (p, t) from rfl, ← h5,
      Filter.tendsto_map'_iff, h4]
    have h6 : push ν (radialRetract (t : ℝ)) (ν p) = ν (p.1, radialRetract t p.2) :=
      push_apply hν.injective _ p
    simp only [Prod.map_apply, id_eq]
    rw [h6]
    exact h1
  · have hxC : x ∉ ν '' {p | ‖p.2‖ ≤ 1} := fun ⟨p, _, hp⟩ => hr ⟨p, hp⟩
    have heq : ∀ q ∈ (Prod.fst : M × unitInterval → M) ⁻¹' (ν '' {p | ‖p.2‖ ≤ 1})ᶜ,
        q.1 = push ν (radialRetract q.2) q.1 := by
      rintro ⟨y, s⟩ hy
      by_cases h : y ∈ range ν
      · obtain ⟨p, rfl⟩ := h
        have hp : 1 ≤ ‖p.2‖ := by
          by_contra hw
          exact hy ⟨p, (not_le.1 hw).le, rfl⟩
        show ν p = push ν (radialRetract (s : ℝ)) (ν p)
        rw [push_apply hν.injective, radialRetract_of_one_le s.2.1 hp]
      · exact (push_of_notMem _ h).symm
    exact continuousAt_fst.congr (Filter.eventuallyEq_of_mem
      (((isClosed_image_closedTube hν.continuous 1).isOpen_compl.preimage continuous_fst).mem_nhds
        hxC) heq)

end Knot.OpenTube
