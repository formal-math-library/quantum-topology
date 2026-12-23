/-
The pieces of the new diagram when the contents of a cube are replaced.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Outside

/-!
# The pieces of the new diagram

When the contents of a cube of a diagram `T` are replaced by a diagram `F`, the new diagram consists
of the outer parts of the ribbons of `T`, with unit speed near their ends, and of the ribbons of `F`
in the cube, changed near the gates so that they continue the ribbons of `T`.

## Main definitions

* `FurtherNotions.CubeReplace.Data.Out.curve`, `FurtherNotions.CubeReplace.Data.Out.frame`: the outer parts.
* `FurtherNotions.CubeReplace.Data.inCurve`, `FurtherNotions.CubeReplace.Data.inFrame`: the inner ribbons.
* `FurtherNotions.CubeReplace.Data.Meet`: an outer part and an inner ribbon meet at a gate.

## Main results

* `FurtherNotions.CubeReplace.Data.Meet.fits`: there the two fit together.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace.Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {T : Diagram A B} {F : Diagram X Y} {D : Data T F}

/-! ### The outer parts -/

namespace Out

variable (g : D.Out)

/-- The parameter of the ribbon at a parameter of an outer part. -/
def param : ℝ → ℝ :=
  (exists_gapParam g.lt).choose

/-- The parameter of the ribbon depends smoothly on that of the outer part. -/
theorem contDiff_param : ContDiff ℝ ∞ g.param :=
  (exists_gapParam g.lt).choose_spec.1

/-- The parameter of the ribbon grows with that of the outer part. -/
theorem deriv_param_pos (s : ℝ) : 0 < deriv g.param s :=
  (exists_gapParam g.lt).choose_spec.2.1 s

/-- The unit interval is mapped bijectively onto the interval between the ends of the outer part. -/
theorem bijOn_param : BijOn g.param (Icc 0 1) (Icc (g.stop false) (g.stop true)) :=
  (exists_gapParam g.lt).choose_spec.2.2.1

/-- Near its ends an outer part runs through its ribbon with unit speed. -/
theorem eventually_param (e : Bool) :
    ∀ᶠ u in 𝓝 (0 : ℝ), g.param (fromEnd e u) = g.stop e + outward e * u := by
  filter_upwards [(exists_gapParam g.lt).choose_spec.2.2.2 e] with u hu
  rw [param, hu]
  cases e <;> rfl

/-- The ends of the unit interval go to the ends of the outer part. -/
theorem param_level (e : Bool) : g.param (level e) = g.stop e := by
  simpa [fromEnd_zero] using (g.eventually_param e).self_of_nhds

/-- An outer part is at one of its ends only at the end of its parameters. -/
theorem eq_level_of_param {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : Bool} (h : g.param s = g.stop e) :
    s = level e :=
  g.bijOn_param.injOn hs (level_mem_Icc e) (h.trans (g.param_level e).symm)

/-- The core curve of an outer part. -/
def curve (s : ℝ) : ℝ × ℝ × ℝ :=
  T.strand g.rib (g.param s)

/-- The framing of an outer part. -/
def frame (s : ℝ) : ℝ × ℝ × ℝ :=
  T.framing g.rib (g.param s)

/-- The core curve of an outer part is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ g.curve :=
  (T.strand_contDiff g.rib).comp g.contDiff_param

/-- The framing of an outer part is smooth. -/
theorem contDiff_frame : ContDiff ℝ ∞ g.frame :=
  (T.framing_contDiff g.rib).comp g.contDiff_param

/-- The tangent of an outer part is a multiple of the tangent of its ribbon, by the chain rule. -/
theorem deriv_curve (s : ℝ) :
    deriv g.curve s = deriv g.param s • deriv (T.strand g.rib) (g.param s) :=
  (((T.strand_contDiff g.rib).differentiable (by simp) _).hasDerivAt.scomp s
    (g.contDiff_param.differentiable (by simp) s).hasDerivAt).deriv

/-- Near an end of its ribbon an outer part is the ribbon. -/
theorem eventually_eq {e : Bool} (h : g.stop e = level e) :
    ∀ᶠ s in 𝓝 (level e), g.curve s = T.strand g.rib s ∧ g.frame s = T.framing g.rib s := by
  have h1 : Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) := by
    have := (continuous_toEnd e).continuousAt (x := level e)
    rwa [ContinuousAt, toEnd_level] at this
  filter_upwards [h1.eventually (g.eventually_param e)] with s hs
  have h2 : g.param s = s := by
    rw [fromEnd_toEnd, h] at hs
    rw [hs]
    exact fromEnd_toEnd e s
  rw [curve, frame, h2]
  exact ⟨rfl, rfl⟩

end Out

/-! ### The inner ribbons -/

variable (D)

/-- The framed curve `γ`, `ν` is fit to take the place of the ribbon `r'` of `F` at its base `e'`:
if this base is free, it continues a ribbon of `T` through the gate, and otherwise it is the ribbon
near this base. -/
def IsFit (r' : Fin F.graph.ribbons) (γ ν : ℝ → ℝ × ℝ × ℝ) (e' : Bool) : Prop :=
  (F.graph.IsFree (r', e') → ∃ r s e, D.IsGate r' e' r s e ∧ ∀ᶠ u in 𝓝 (0 : ℝ),
    γ (fromEnd e' u) = T.strand r (s - outward e * u) ∧
      ν (fromEnd e' u) = T.framing r (s - outward e * u)) ∧
  (¬F.graph.IsFree (r', e') → ∀ᶠ s in 𝓝 (level e'), γ s = D.curve r' s ∧ ν s = D.frame r' s)

variable {D}

/-- Whether a framed curve is fit at a base depends on the curve near this base only. -/
theorem IsFit.congr {r' : Fin F.graph.ribbons} {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {e' : Bool}
    (h : D.IsFit r' γ ν e') (h' : ∀ᶠ s in 𝓝 (level e'), γ' s = γ s ∧ ν' s = ν s) :
    D.IsFit r' γ' ν' e' := by
  refine ⟨fun hfree => ?_, fun hfree => ?_⟩
  · obtain ⟨r, s, e, hg, hu⟩ := h.1 hfree
    refine ⟨r, s, e, hg, ?_⟩
    have h1 : Tendsto (fromEnd e') (𝓝 0) (𝓝 (level e')) := by
      have := (continuous_fromEnd e').continuousAt (x := 0)
      rwa [ContinuousAt, fromEnd_zero] at this
    filter_upwards [hu, h1.eventually h'] with u hu hu'
    rw [hu'.1, hu'.2]
    exact hu
  · filter_upwards [h.2 hfree, h'] with s hs hs'
    rw [hs'.1, hs'.2]
    exact hs

/-- One end is made fit. -/
theorem exists_isFit (r' : Fin F.graph.ribbons) {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) (e' : Bool)
    (h : ∀ᶠ s in 𝓝 (level e'), γ s = D.curve r' s ∧ ν s = D.frame r' s) :
    ∃ γ' ν' : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧ SameBand γ ν γ' ν' ∧
      D.IsFit r' γ' ν' e' ∧ ∀ᶠ s in 𝓝 (level !e'), γ' s = γ s ∧ ν' s = ν s := by
  by_cases hfree : F.graph.IsFree (r', e')
  · obtain ⟨top, a, ha⟩ := D.straight.exists_endsAt_of_isFree hfree
    obtain ⟨r, s, e, hg⟩ := D.exists_isGate ha
    obtain ⟨k, hk, hk0, hkd, hfit⟩ := hg.fits
    have hlin : ContDiff ℝ ∞ fun u : ℝ => s - outward e * u := by fun_prop
    have h1 : Tendsto (fun u => fromEnd e' (k u)) (𝓝 0) (𝓝 (level e')) := by
      have := ((continuous_fromEnd e').comp hk.continuous).continuousAt (x := 0)
      rwa [ContinuousAt, Function.comp_apply, hk0, fromEnd_zero] at this
    obtain ⟨γ', ν', h2, h3, h4, h5, h6⟩ := exists_graft hγ hν e'
      ((T.strand_contDiff r).comp hlin) ((T.framing_contDiff r).comp hlin) hk hk0 hkd (by
        filter_upwards [hfit, nhdsWithin_le_nhds (h1.eventually h.eventually_nhds)] with u hu hu'
        have h7 : γ =ᶠ[𝓝 (fromEnd e' (k u))] D.curve r' := hu'.mono fun s hs => hs.1
        rw [h7.deriv_eq, hu'.self_of_nhds.1, hu'.self_of_nhds.2]
        exact hu)
    exact ⟨γ', ν', h2, h3, h4, ⟨fun _ => ⟨r, s, e, hg, h5⟩, fun h => absurd hfree h⟩, h6⟩
  · exact ⟨γ, ν, hγ, hν, .refl γ ν, ⟨fun h => absurd h hfree, fun _ => h⟩,
      Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

variable (D)

/-- Every ribbon of `F` in the cube is changed near its free ends into one that is fit. -/
theorem exists_inner (r' : Fin F.graph.ribbons) :
    ∃ p : (ℝ → ℝ × ℝ × ℝ) × (ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ p.1 ∧ ContDiff ℝ ∞ p.2 ∧
      SameBand (D.curve r') (D.frame r') p.1 p.2 ∧ ∀ e', D.IsFit r' p.1 p.2 e' := by
  obtain ⟨γ₁, ν₁, h1, h2, h3, h4, h5⟩ := exists_isFit (D := D) r' (D.contDiff_curve r')
    (D.contDiff_frame r') true (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
  obtain ⟨γ₂, ν₂, h6, h7, h8, h9, h10⟩ := exists_isFit (D := D) r' h1 h2 false h5
  refine ⟨(γ₂, ν₂), h6, h7, h3.trans h8, fun e' => ?_⟩
  cases e'
  · exact h9
  · exact h4.congr h10

/-- The core curve of an inner ribbon. -/
def inCurve (r' : Fin F.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (D.exists_inner r').choose.1

/-- The framing of an inner ribbon. -/
def inFrame (r' : Fin F.graph.ribbons) : ℝ → ℝ × ℝ × ℝ :=
  (D.exists_inner r').choose.2

/-- The core curve of an inner ribbon is smooth. -/
theorem contDiff_inCurve (r' : Fin F.graph.ribbons) : ContDiff ℝ ∞ (D.inCurve r') :=
  (D.exists_inner r').choose_spec.1

/-- The framing of an inner ribbon is smooth. -/
theorem contDiff_inFrame (r' : Fin F.graph.ribbons) : ContDiff ℝ ∞ (D.inFrame r') :=
  (D.exists_inner r').choose_spec.2.1

/-- An inner ribbon runs through the band of the ribbon of `F` in the cube. -/
theorem sameBand (r' : Fin F.graph.ribbons) :
    SameBand (D.curve r') (D.frame r') (D.inCurve r') (D.inFrame r') :=
  (D.exists_inner r').choose_spec.2.2.1

/-- An inner ribbon is fit at both of its bases. -/
theorem isFit (r' : Fin F.graph.ribbons) (e' : Bool) :
    D.IsFit r' (D.inCurve r') (D.inFrame r') e' :=
  (D.exists_inner r').choose_spec.2.2.2 e'

/-- An inner ribbon ends where the ribbon of `F` in the cube ends. -/
theorem inCurve_level (r' : Fin F.graph.ribbons) (e' : Bool) :
    D.inCurve r' (level e') = D.curve r' (level e') := by
  obtain ⟨ψ, -, hψ, h⟩ := D.sameBand r'
  rw [(h _ (level_mem_Icc e')).1, hψ]

/-- An inner ribbon lies in the image of the closed cube. -/
theorem inCurve_mem_cube (r' : Fin F.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.inCurve r' s ∈ D.cube := by
  obtain ⟨ψ, hψ, -, h⟩ := D.sameBand r'
  rw [(h _ hs).1]
  exact D.curve_mem_cube r' (hψ.mapsTo hs)

/-! ### The gates -/

variable {D}

/-- The outer part `g` and the ribbon `r'` of `F` meet at a gate with their ends `e` and `e'`. -/
def Meet (g : D.Out) (e : Bool) (r' : Fin F.graph.ribbons) (e' : Bool) : Prop :=
  F.graph.IsFree (r', e') ∧ T.strand g.rib (g.stop e) = D.curve r' (level e')

/-- A gate at which an outer part meets a ribbon of `F` is seen by the ribbon and the end of the
outer part. -/
theorem IsGate.eq {r' : Fin F.graph.ribbons} {e' e₁ e : Bool} {r : Fin T.graph.ribbons} {s : ℝ}
    (h : D.IsGate r' e' r s e₁) {g : D.Out} (hm : Meet g e r' e') :
    r = g.rib ∧ s = g.stop e ∧ e₁ = e := by
  obtain ⟨h1, h2⟩ := eq_of_strand_eq (g.stop_mem e) h.mem (hm.2.trans h.strand_eq.symm)
  subst h1
  subst h2
  exact ⟨rfl, rfl, h.eq_of_stop⟩

/-- An outer part and a ribbon of `F` that meet do so at a gate. -/
theorem Meet.isGate {g : D.Out} {e : Bool} {r' : Fin F.graph.ribbons} {e' : Bool}
    (hm : Meet g e r' e') : D.IsGate r' e' g.rib (g.stop e) e := by
  obtain ⟨r, s, e₁, h, -⟩ := (D.isFit r' e').1 hm.1
  obtain ⟨rfl, rfl, rfl⟩ := h.eq hm
  exact h

/-- An outer part and an inner ribbon fit together where they meet. -/
theorem Meet.fits {g : D.Out} {e : Bool} {r' : Fin F.graph.ribbons} {e' : Bool}
    (hm : Meet g e r' e') : ∀ᶠ u in 𝓝 (0 : ℝ),
      g.curve (fromEnd e u) = D.inCurve r' (fromEnd e' (-u)) ∧
        g.frame (fromEnd e u) = D.inFrame r' (fromEnd e' (-u)) := by
  obtain ⟨r, s, e₁, h, hu⟩ := (D.isFit r' e').1 hm.1
  obtain ⟨rfl, rfl, rfl⟩ := h.eq hm
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  filter_upwards [hneg.eventually hu, g.eventually_param e₁] with u h1 h2
  rw [h1.1, h1.2, Out.curve, Out.frame, h2, mul_neg, sub_neg_eq_add]
  exact ⟨rfl, rfl⟩

/-- Where a ribbon of `F` has a free end, it meets an outer part. -/
theorem exists_meet {r' : Fin F.graph.ribbons} {e' : Bool} (h : F.graph.IsFree (r', e')) :
    ∃ (g : D.Out) (e : Bool), Meet g e r' e' := by
  obtain ⟨r, s, e, hg, -⟩ := (D.isFit r' e').1 h
  obtain ⟨g, rfl, rfl⟩ := hg.exists_out h
  exact ⟨g, e, h, hg.strand_eq⟩

/-- An outer part that meets a ribbon of `F` ends at a gate. -/
theorem Meet.atGate {g : D.Out} {e : Bool} {r' : Fin F.graph.ribbons} {e' : Bool}
    (hm : Meet g e r' e') : D.AtGate g.rib (g.stop e) := by
  obtain ⟨top, a, ha⟩ := D.straight.exists_endsAt_of_isFree hm.1
  exact ⟨top, a, ha.2.1, hm.2.trans (D.curve_level ha)⟩

/-- An end of an outer part meets at most one base of a ribbon of `F`. -/
theorem Meet.right_unique {g : D.Out} {e : Bool} {r₁ r₂ : Fin F.graph.ribbons} {e₁ e₂ : Bool}
    (h₁ : Meet g e r₁ e₁) (h₂ : Meet g e r₂ e₂) : r₁ = r₂ ∧ e₁ = e₂ := by
  have h := D.injOn (strand_mem_Icc F r₁ (level_mem_Icc e₁))
    (strand_mem_Icc F r₂ (level_mem_Icc e₂)) (h₁.2.symm.trans h₂.2)
  obtain ⟨h3, h4 | ⟨h4, -⟩⟩ := F.strand_injective _ _ _ _ (level_mem_Icc e₁) (level_mem_Icc e₂) h
  · exact ⟨h3, level_injective h4⟩
  · rw [h₁.1.1] at h4
    exact absurd h4 Bool.false_ne_true

/-- A base of a ribbon of `F` meets at most one end of an outer part. -/
theorem Meet.left_unique {g₁ g₂ : D.Out} {e₁ e₂ : Bool} {r : Fin F.graph.ribbons} {e : Bool}
    (h₁ : Meet g₁ e₁ r e) (h₂ : Meet g₂ e₂ r e) : g₁ = g₂ ∧ e₁ = e₂ := by
  obtain ⟨h3, h4, rfl⟩ := h₁.isGate.eq h₂
  obtain rfl := Out.eq_of_mem h3 (g₁.stop_mem_Icc e₁) (h4 ▸ g₂.stop_mem_Icc e₁)
  exact ⟨rfl, rfl⟩

end FurtherNotions.CubeReplace.Data

end
