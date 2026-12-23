/-
Readings followed by moving maps of the region of the diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Support

/-!
# Pushed readings

A reading can be followed by a map of four-space that moves with the parameter, stays in the region
of the diagram and fixes what the reading sees round its cone points and at nonnegative heights.
Where the map moves something onto the surface the composite must be transversal to it, and far
out and far down it must miss the surface.  The result is a reading with the same cone points and
the same ends.  A family
of collapses of a collar thus joins a reading to one that is constant along the collar.

## Main definitions and results

* `Reading.IsPushable Ψ Q`: the conditions on the moving map.
* `Reading.push`: the pushed reading.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo.Reading

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}

/-- The moving map `Q` can follow the reading `Ψ`. -/
structure IsPushable (Ψ : Reading P D) (Q : P × E4 → E4) : Prop where
  /-- The reading is defined off the cone points. -/
  mem_dom : ∀ q, (∀ i, q.2 ≠ Ψ.centre i q.1) → q ∈ Ψ.dom
  /-- The map is smooth at what the reading sees. -/
  contDiffAt : ∀ q ∈ Ψ.dom, ContDiffAt ℝ ∞ Q (q.1, Ψ.toFun q)
  /-- It moves that into the region. -/
  mem_region : ∀ q ∈ Ψ.dom, Q (q.1, Ψ.toFun q) ∈ diagramRegion D
  /-- Round the cone points it moves nothing. -/
  fix_ball : ∀ p i z, dist z (Ψ.centre i p) < Ψ.eta p → (p, z) ∈ Ψ.dom →
    Q (p, Ψ.toFun (p, z)) = Ψ.toFun (p, z)
  /-- At nonnegative heights it moves nothing. -/
  fix_top : ∀ p z, 0 ≤ z.2 → (p, z) ∈ Ψ.dom → Q (p, Ψ.toFun (p, z)) = Ψ.toFun (p, z)
  /-- Far out and far down it moves nothing onto the surface, locally uniformly in the
  parameter. -/
  miss_far : ∀ p₀, ∃ U ∈ 𝓝 p₀, ∃ R, ∀ p ∈ U, ∀ z, (p, z) ∈ Ψ.dom → R ≤ ‖z.1‖ ∨ z.2 ≤ -R →
    Q (p, Ψ.toFun (p, z)) ∉ D.surface.carrier
  /-- Over the surface it stands still, or the composite is transversal. -/
  transversal : ∀ q ∈ Ψ.dom, Q (q.1, Ψ.toFun q) ∈ D.surface.carrier →
    (fun y => Q (q.1, y)) =ᶠ[𝓝 (Ψ.toFun q)] id ∨
      ∀ U g, IsSurfaceEquation D.surface (diagramRegion D) U g → Q (q.1, Ψ.toFun q) ∈ U →
        Surjective fun v : R3 × ℝ => fderiv ℝ g (Q (q.1, Ψ.toFun q))
          (fderiv ℝ Q (q.1, Ψ.toFun q) (0, fderiv ℝ Ψ.toFun q (0, v)))

variable (Ψ : Reading P D) {Q : P × E4 → E4}

/-- The map of the pushed reading. -/
def pushMap (Q : P × E4 → E4) (q : P × (R3 × ℝ)) : E4 := Q (q.1, Ψ.toFun q)

variable {Ψ}

namespace IsPushable

variable (h : Ψ.IsPushable Q)
include h

theorem contDiffAt_pushMap {q : P × (R3 × ℝ)} (hq : q ∈ Ψ.dom) :
    ContDiffAt ℝ ∞ (Ψ.pushMap Q) q :=
  (h.contDiffAt q hq).comp q
    (contDiffAt_fst.prodMk (Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq)))

theorem fderiv_pushMap {q : P × (R3 × ℝ)} (hq : q ∈ Ψ.dom) (v : R3 × ℝ) :
    fderiv ℝ (Ψ.pushMap Q) q (0, v) =
      fderiv ℝ Q (q.1, Ψ.toFun q) (0, fderiv ℝ Ψ.toFun q (0, v)) := by
  have h1 := ((h.contDiffAt q hq).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hq)).differentiableAt
    (n := ∞) (by simp)).hasFDerivAt
  rw [show fderiv ℝ (Ψ.pushMap Q) q = _ from
    (h1.comp q (hasFDerivAt_fst.prodMk h2)).fderiv]
  rfl

/-- In the balls the pushed map has the values of the reading. -/
theorem pushMap_ball {p : P} {i : ι} {z : R3 × ℝ} (hz : dist z (Ψ.centre i p) < Ψ.eta p)
    (hq : (p, z) ∈ Ψ.dom) : Ψ.pushMap Q (p, z) = Ψ.toFun (p, z) :=
  h.fix_ball p i z hz hq

theorem pushMap_eventuallyEq_ball {p : P} {i : ι} {z : R3 × ℝ}
    (hz : dist z (Ψ.centre i p) < Ψ.eta p) (hq : (p, z) ∈ Ψ.dom) :
    Ψ.pushMap Q =ᶠ[𝓝 (p, z)] Ψ.toFun := by
  have hb : IsOpen {q : P × (R3 × ℝ) | dist q.2 (Ψ.centre i q.1) < Ψ.eta q.1} :=
    isOpen_lt (continuous_snd.dist ((Ψ.centre_contDiff' i).continuous.comp continuous_fst))
      (Ψ.eta_continuous'.comp continuous_fst)
  filter_upwards [hb.mem_nhds (show (p, z) ∈ {q : P × (R3 × ℝ) |
    dist q.2 (Ψ.centre i q.1) < Ψ.eta q.1} from hz), Ψ.isOpen_dom'.mem_nhds hq] with x h1 h2
  exact h.fix_ball x.1 i x.2 h1 h2

theorem isClosed_pushMap :
    IsClosed ({q | q ∈ Ψ.dom ∧ Ψ.pushMap Q q ∈ D.surface.carrier} ∪
      {q | ∃ i, q.2 = Ψ.centre i q.1}) := by
  have hoff : IsOpen {q : P × (R3 × ℝ) | ∀ i, q.2 ≠ Ψ.centre i q.1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isClosed_eq continuous_snd
      ((Ψ.centre_contDiff' i).continuous.comp continuous_fst)).isOpen_compl
  have ho : IsOpen ({q : P × (R3 × ℝ) | ∀ i, q.2 ≠ Ψ.centre i q.1} ∩
      Ψ.pushMap Q ⁻¹' D.surface.carrierᶜ) :=
    ContinuousOn.isOpen_inter_preimage
      (fun q hq => (h.contDiffAt_pushMap (h.mem_dom q hq)).continuousAt.continuousWithinAt) hoff
      (Surface.isCompact_points D.surface).isClosed.isOpen_compl
  convert ho.isClosed_compl using 1
  ext q
  simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_preimage, not_and_or,
    not_not, not_forall]
  constructor
  · rintro (⟨-, hS⟩ | hc)
    exacts [Or.inr hS, Or.inl hc]
  · intro hq
    by_cases hc : ∃ i, q.2 = Ψ.centre i q.1
    · exact Or.inr hc
    · exact Or.inl ⟨h.mem_dom q (not_exists.1 hc), hq.resolve_left hc⟩

theorem bounded_pushMap (p₀ : P) : ∃ U ∈ 𝓝 p₀,
    (∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ x, (p, (x, t)) ∈ Ψ.dom →
      Ψ.pushMap Q (p, (x, t)) ∉ D.surface.carrier) ∧
    ∀ R', ∃ R, ∀ p ∈ U, ∀ t ≤ R', ∀ x, (p, (x, t)) ∈ Ψ.dom →
      Ψ.pushMap Q (p, (x, t)) ∈ D.surface.carrier → ‖x‖ ≤ R := by
  obtain ⟨U, hU, R, hR⟩ := h.miss_far p₀
  exact ⟨U, hU, ⟨-R, fun p hp t ht x hx => hR p hp (x, t) hx (Or.inr ht)⟩, fun _ => ⟨R,
    fun p hp t _ x hx hC => le_of_not_ge fun hle => hR p hp (x, t) hx (Or.inl hle) hC⟩⟩

end IsPushable

/-- **The pushed reading.** -/
def push (h : Ψ.IsPushable Q) : Reading P D where
  dom := Ψ.dom
  isOpen_dom' := Ψ.isOpen_dom'
  toFun := Ψ.pushMap Q
  contDiffOn' q hq := (h.contDiffAt_pushMap hq).contDiffWithinAt
  mem_region' := h.mem_region
  transversal' q hq hS U g hg hU y := by
    rcases h.transversal q hq hS with he | ht
    · have e : Q (q.1, Ψ.toFun q) = Ψ.toFun q := he.eq_of_nhds
      have hd : ∀ u : E4, fderiv ℝ Q (q.1, Ψ.toFun q) (0, u) = u := fun u => by
        have h1 := ((h.contDiffAt q hq).differentiableAt (by simp)).hasFDerivAt.comp (Ψ.toFun q)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (Ψ.toFun q))
        have h2 := h1.unique ((hasFDerivAt_id (𝕜 := ℝ) (Ψ.toFun q)).congr_of_eventuallyEq he)
        exact congrArg (fun A : E4 →L[ℝ] E4 => A u) h2
      rw [show Ψ.pushMap Q q = Ψ.toFun q from e] at hS hU ⊢
      obtain ⟨v, hv⟩ := Ψ.transversal' q hq hS U g hg hU y
      refine ⟨v, ?_⟩
      show fderiv ℝ g (Ψ.toFun q) (fderiv ℝ (Ψ.pushMap Q) q (0, v)) = y
      rw [h.fderiv_pushMap hq, hd]
      exact hv
    · obtain ⟨v, hv⟩ := ht U g hg hU y
      refine ⟨v, ?_⟩
      show fderiv ℝ g _ (fderiv ℝ (Ψ.pushMap Q) q (0, v)) = y
      rw [h.fderiv_pushMap hq]
      exact hv
  centre := Ψ.centre
  centre_contDiff' := Ψ.centre_contDiff'
  eta := Ψ.eta
  eta_continuous' := Ψ.eta_continuous'
  eta_pos' := Ψ.eta_pos'
  separated' := Ψ.separated'
  centre_add_neg' := Ψ.centre_add_neg'
  tilt := Ψ.tilt
  tilt_contDiff' := Ψ.tilt_contDiff'
  tilt_pos' := Ψ.tilt_pos'
  ne_centre' := by
    rintro ⟨p, z⟩ hq hS i he
    change z = Ψ.centre i p at he
    subst he
    rw [h.pushMap_ball (i := i) (by rw [dist_self]; exact Ψ.eta_pos' p) hq] at hS
    exact Ψ.ne_centre' _ hq hS i rfl
  isClosed' := h.isClosed_pushMap
  bounded' := h.bounded_pushMap
  above' p i z hq hS hd := by
    rw [h.pushMap_ball hd hq] at hS
    exact Ψ.above' p i z hq hS hd
  input := Ψ.input
  input_preserves' := Ψ.input_preserves'
  input_contMDiff' := Ψ.input_contMDiff'
  input_symm_contMDiff' := Ψ.input_symm_contMDiff'
  mem_germ' p i z hd := by
    refine Iff.trans (and_congr_right fun hq => ?_) (Ψ.mem_germ' p i z hd)
    rw [h.pushMap_ball hd hq]
  germ' p i z hd hq hS := by
    have he := h.pushMap_eventuallyEq_ball hd hq
    rw [he.eq_of_nhds] at hS
    filter_upwards [he, Ψ.germ' p i z hd hq hS] with x h1 h2 using h1.trans h2
  output := Ψ.output
  output_preserves' := Ψ.output_preserves'
  output_contMDiff' := Ψ.output_contMDiff'
  output_symm_contMDiff' := Ψ.output_symm_contMDiff'
  mem_top' p z hz := by
    refine Iff.trans (and_congr_right fun hq => ?_) (Ψ.mem_top' p z hz)
    rw [show Ψ.pushMap Q (p, z) = _ from h.fix_top p z hz hq]
  top' p z hz hq hS := by
    rw [show Ψ.pushMap Q (p, z) = _ from h.fix_top p z hz.le hq] at hS
    filter_upwards [Ψ.top' p z hz hq hS, Ψ.isOpen_dom'.mem_nhds hq,
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds
        (show (p, z) ∈ {q : P × (R3 × ℝ) | (0 : ℝ) < q.2.2} from hz)] with x h1 h2 h3
    exact (h.fix_top x.1 x.2 (le_of_lt h3) h2).trans h1

@[simp]
theorem push_toFun (h : Ψ.IsPushable Q) (q : P × (R3 × ℝ)) :
    (push h).toFun q = Q (q.1, Ψ.toFun q) := rfl

@[simp]
theorem push_dom (h : Ψ.IsPushable Q) : (push h).dom = Ψ.dom := rfl

end Lasagna.GlTwo.Reading

end
