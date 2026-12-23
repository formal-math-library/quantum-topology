/-
A reading of an inserted diagram from readings of its two parts.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GlueInverse
import Canon.Lemmas.Lasagna.GlTwo.Reading.Insertion

/-!
# Glued readings

Let `D` be `D₁` inserted into the ball `φ` of `D₂`, and let readings of the two diagrams agree on
the middle sphere.  For small sizes the reading of `D₂` off a half ball round the cone point of `φ`
and, inside, `φ` after the reading of `D₁` in the coordinates of the gluing map are one map near
the surface, so they give a reading of `D`.

## Main definitions

* `Lasagna.GlTwo.GlueSize Ψ₂ Ψ₁`: the sizes.
* `GlueSize.glue`: the glued reading.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Finite ι₁]
  [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
  {D₁ : Lasagna.Diagram L₁ K} {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

/-- Sizes that are small enough to glue the reading `Ψ₁` in at the cone point `none` of `Ψ₂`. -/
structure GlueSize (Ψ₂ : Reading P D₂) (Ψ₁ : Reading P D₁) where
  /-- The size of the cap. -/
  size : P → ℝ
  /-- The ratio. -/
  ratio : P → ℝ
  /-- The size moves smoothly. -/
  size_contDiff' : ContDiff ℝ ∞ size
  /-- So does the ratio. -/
  ratio_contDiff' : ContDiff ℝ ∞ ratio
  /-- The size is positive. -/
  size_pos' : ∀ p, 0 < size p
  /-- The ratio is positive and at most `1`. -/
  ratio_pos' : ∀ p, 0 < ratio p ∧ ratio p ≤ 1
  /-- The inner surface lives where the heights in the cap are positive. -/
  surface_above' : ∀ p z, (p, z) ∈ Ψ₁.dom → Ψ₁.toFun (p, z) ∈ D₁.surface.carrier →
    0 < 1 + ratio p * z.2
  /-- Up to height `1` it lands deep inside the ball. -/
  surface_near' : ∀ p z, (p, z) ∈ Ψ₁.dom → Ψ₁.toFun (p, z) ∈ D₁.surface.carrier → z.2 ≤ 1 →
    dist (glueMap (Ψ₂.centre none p) (size p) (ratio p) z) (Ψ₂.centre none p) < Ψ₂.eta p / 4
  /-- So do the inner cone points. -/
  centre_near' : ∀ p j,
    dist (glueMap (Ψ₂.centre none p) (size p) (ratio p) (Ψ₁.centre j p)) (Ψ₂.centre none p) <
      Ψ₂.eta p / 4
  /-- The upper part of the glued piece is in the cap. -/
  size_lt' : ∀ p, size p * (1 + ratio p) < Ψ₂.toConed.capOf p

namespace GlueSize

variable {Ψ₂ : Reading P D₂} {Ψ₁ : Reading P D₁} (G : GlueSize Ψ₂ Ψ₁)

/-- The point of the inner parameter and space-time under a point. -/
def pull (q : P × (R3 × ℝ)) : P × (R3 × ℝ) :=
  (q.1, glueInv (Ψ₂.centre none q.1) (G.size q.1) (G.ratio q.1) q.2)

/-- The place of an inner point in the cap. -/
def push (q : P × (R3 × ℝ)) : P × (R3 × ℝ) :=
  (q.1, glueMap (Ψ₂.centre none q.1) (G.size q.1) (G.ratio q.1) q.2)

theorem pull_push (q : P × (R3 × ℝ)) : G.pull (G.push q) = q :=
  Prod.ext rfl (glueInv_glueMap (G.size_pos' _) (G.ratio_pos' _).1 (G.ratio_pos' _).2 _)

theorem push_pull (q : P × (R3 × ℝ)) : G.push (G.pull q) = q :=
  Prod.ext rfl (glueMap_glueInv (G.size_pos' _) (G.ratio_pos' _).1 (G.ratio_pos' _).2 _)

theorem contDiff_pull : ContDiff ℝ ∞ G.pull :=
  contDiff_fst.prodMk (contDiff_glueInv ((Ψ₂.centre_contDiff' none).comp contDiff_fst)
    (G.size_contDiff'.comp contDiff_fst) (G.ratio_contDiff'.comp contDiff_fst)
    (fun _ => G.size_pos' _) (fun _ => G.ratio_pos' _) contDiff_snd)

theorem contDiff_push : ContDiff ℝ ∞ G.push :=
  contDiff_fst.prodMk (contDiff_glueMap ((Ψ₂.centre_contDiff' none).comp contDiff_fst)
    (G.size_contDiff'.comp contDiff_fst) (G.ratio_contDiff'.comp contDiff_fst)
    (fun _ => (G.ratio_pos' _).1.ne') contDiff_snd)

/-- The distance from the cone point of the middle ball. -/
def fromCentre (_G : GlueSize Ψ₂ Ψ₁) (q : P × (R3 × ℝ)) : ℝ := dist q.2 (Ψ₂.centre none q.1)

theorem continuous_fromCentre : Continuous G.fromCentre :=
  continuous_snd.dist ((Ψ₂.centre_contDiff' none).continuous.comp continuous_fst)

theorem continuous_half (_G : GlueSize Ψ₂ Ψ₁) :
    Continuous fun q : P × (R3 × ℝ) => Ψ₂.eta q.1 / 2 :=
  (Ψ₂.eta_continuous'.comp continuous_fst).div_const 2

/-- The map inside. -/
def innerMap (q : P × (R3 × ℝ)) : E4 := (D₂.ball none).toFun (Ψ₁.toFun (G.pull q))

/-- The point is over the inner surface. -/
def OnInner (q : P × (R3 × ℝ)) : Prop :=
  G.pull q ∈ Ψ₁.dom ∧ Ψ₁.toFun (G.pull q) ∈ D₁.surface.carrier

/-- The point is over the outer surface. -/
def OnOuter (_G : GlueSize Ψ₂ Ψ₁) (q : P × (R3 × ℝ)) : Prop :=
  q ∈ Ψ₂.dom ∧ Ψ₂.toFun q ∈ D₂.surface.carrier

/-- Where both maps are defined and agree. -/
def agreeSet : Set (P × (R3 × ℝ)) :=
  {q | G.pull q ∈ Ψ₁.dom ∧ q ∈ Ψ₂.dom ∧ G.innerMap q = Ψ₂.toFun q}

/-- Where the glued map is defined. -/
def domain : Set (P × (R3 × ℝ)) :=
  {q | G.pull q ∈ Ψ₁.dom ∧ G.fromCentre q < Ψ₂.eta q.1 / 2} ∪
    {q | q ∈ Ψ₂.dom ∧ Ψ₂.eta q.1 / 2 < G.fromCentre q} ∪ interior G.agreeSet

/-- The glued map. -/
def map (q : P × (R3 × ℝ)) : E4 :=
  if G.fromCentre q < Ψ₂.eta q.1 / 2 then G.innerMap q else Ψ₂.toFun q

theorem map_of_lt {q : P × (R3 × ℝ)} (h : G.fromCentre q < Ψ₂.eta q.1 / 2) :
    G.map q = G.innerMap q := if_pos h

theorem map_of_le {q : P × (R3 × ℝ)} (h : Ψ₂.eta q.1 / 2 ≤ G.fromCentre q) :
    G.map q = Ψ₂.toFun q := if_neg (not_lt.2 h)

theorem isOpen_lt_half : IsOpen {q | G.fromCentre q < Ψ₂.eta q.1 / 2} :=
  isOpen_lt G.continuous_fromCentre G.continuous_half

theorem isOpen_gt_half : IsOpen {q | Ψ₂.eta q.1 / 2 < G.fromCentre q} :=
  isOpen_lt G.continuous_half G.continuous_fromCentre

theorem isOpen_domain : IsOpen G.domain :=
  (((Ψ₁.isOpen_dom'.preimage G.contDiff_pull.continuous).inter G.isOpen_lt_half).union
    (Ψ₂.isOpen_dom'.inter G.isOpen_gt_half)).union isOpen_interior

theorem map_eventuallyEq_of_lt {q : P × (R3 × ℝ)} (h : G.fromCentre q < Ψ₂.eta q.1 / 2) :
    G.map =ᶠ[𝓝 q] G.innerMap :=
  eventually_of_mem (G.isOpen_lt_half.mem_nhds h) fun _ h' => G.map_of_lt h'

theorem map_eventuallyEq_of_gt {q : P × (R3 × ℝ)} (h : Ψ₂.eta q.1 / 2 < G.fromCentre q) :
    G.map =ᶠ[𝓝 q] Ψ₂.toFun :=
  eventually_of_mem (G.isOpen_gt_half.mem_nhds h) fun _ h' => G.map_of_le (le_of_lt h')

theorem map_eq_of_mem_agreeSet {q : P × (R3 × ℝ)} (h : q ∈ G.agreeSet) :
    G.map q = G.innerMap q ∧ G.map q = Ψ₂.toFun q := by
  by_cases hlt : G.fromCentre q < Ψ₂.eta q.1 / 2
  · exact ⟨G.map_of_lt hlt, (G.map_of_lt hlt).trans h.2.2⟩
  · exact ⟨(G.map_of_le (not_lt.1 hlt)).trans h.2.2.symm, G.map_of_le (not_lt.1 hlt)⟩

theorem contDiffAt_innerMap {q : P × (R3 × ℝ)} (hq : G.pull q ∈ Ψ₁.dom) :
    ContDiffAt ℝ ∞ G.innerMap q := by
  obtain ⟨U, hU, hUc, hb, -, -⟩ := det_fderiv_ball_pos (D₂.ball none)
  exact (hb.contDiffAt (hU.mem_nhds (hUc (Ψ₁.mem_region' _ hq).1))).comp q
    ((Ψ₁.contDiffOn'.contDiffAt (Ψ₁.isOpen_dom'.mem_nhds hq)).comp q G.contDiff_pull.contDiffAt)

theorem contDiffOn_map : ContDiffOn ℝ ∞ G.map G.domain := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hq with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h
  · exact (G.contDiffAt_innerMap h1).congr_of_eventuallyEq (G.map_eventuallyEq_of_lt h2)
  · exact (Ψ₂.contDiffOn'.contDiffAt (Ψ₂.isOpen_dom'.mem_nhds h1)).congr_of_eventuallyEq
      (G.map_eventuallyEq_of_gt h2)
  · exact (G.contDiffAt_innerMap (interior_subset h).1).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_interior.mem_nhds h) fun _ h' =>
        (G.map_eq_of_mem_agreeSet (interior_subset h')).1)

/-- Where the outer surface is not deep in the ball it is over heights above `1`. -/
theorem one_lt_of_onOuter {q : P × (R3 × ℝ)} (hq : G.OnOuter q)
    (hge : Ψ₂.eta q.1 / 4 ≤ G.fromCentre q) (hlt : G.fromCentre q < Ψ₂.eta q.1) :
    1 < (G.pull q).2.2 := by
  refine (lt_glueInv_snd (G.size_pos' _) (G.ratio_pos' _).1).2 ?_
  have h1 : Ψ₂.tilt q.1 * G.fromCentre q ≤ q.2.2 - (Ψ₂.centre none q.1).2 :=
    Ψ₂.above' q.1 none q.2 hq.1 hq.2 hlt
  have hτ := Ψ₂.tilt_pos' q.1
  have hη := Ψ₂.eta_pos' q.1
  have h2 : 8 * Ψ₂.toConed.capOf q.1 ≤ Ψ₂.eta q.1 * Ψ₂.tilt q.1 := (Ψ₂.toConed.capOf_le q.1).2
  rw [mul_one]
  nlinarith [G.size_lt' q.1, mul_le_mul_of_nonneg_left hge hτ.le, mul_pos hτ hη]

/-- Where the inner surface is not deep in the ball it is over heights above `1`. -/
theorem one_lt_of_onInner {q : P × (R3 × ℝ)} (hq : G.OnInner q)
    (hge : Ψ₂.eta q.1 / 4 ≤ G.fromCentre q) : 1 < (G.pull q).2.2 := by
  by_contra h
  refine (not_lt.2 hge) ?_
  have := G.surface_near' q.1 (G.pull q).2 hq.1 hq.2 (not_lt.1 h)
  rwa [show glueMap (Ψ₂.centre none q.1) (G.size q.1) (G.ratio q.1) (G.pull q).2 = q.2 from
    congrArg Prod.snd (G.push_pull q)] at this

variable (hio : ∀ p, Ψ₁.output p = Ψ₂.input none p)

theorem slope_pull {q : P × (R3 × ℝ)} (ht : 3 / 4 ≤ (G.pull q).2.2) :
    slopeFrom (Ψ₂.centre none q.1) q.2 = (G.pull q).2.1 := by
  have := slopeFrom_glueMap (c := Ψ₂.centre none q.1) (G.size_pos' q.1) (G.ratio_pos' q.1).1 ht
  rwa [show glueMap (Ψ₂.centre none q.1) (G.size q.1) (G.ratio q.1) (G.pull q).2 = q.2 from
    congrArg Prod.snd (G.push_pull q)] at this

include hio in
/-- Above height `3/4` in the ball the two surfaces are the cone on the middle link. -/
theorem onInner_iff_onOuter {q : P × (R3 × ℝ)} (hlt : G.fromCentre q < Ψ₂.eta q.1)
    (ht : 3 / 4 < (G.pull q).2.2) : G.OnInner q ↔ G.OnOuter q := by
  have hc : (Ψ₂.centre none q.1).2 < q.2.2 := by
    have h1 := (lt_glueInv_snd (G.size_pos' q.1) (G.ratio_pos' q.1).1).1 ht
    nlinarith [G.size_pos' q.1, mul_pos (G.size_pos' q.1) (G.ratio_pos' q.1).1]
  refine (Ψ₁.mem_top' q.1 (G.pull q).2 (by linarith)).trans
    (Iff.symm ((Ψ₂.mem_germ' q.1 none q.2 hlt).trans ?_))
  rw [and_iff_right hc, G.slope_pull ht.le, hio]
  rfl

include hio in
/-- There the two maps agree near the surface. -/
theorem mem_interior_agreeSet {q : P × (R3 × ℝ)} (hlt : G.fromCentre q < Ψ₂.eta q.1)
    (ht : 3 / 4 < (G.pull q).2.2) (hq : G.OnOuter q) : q ∈ interior G.agreeSet := by
  have hi := (G.onInner_iff_onOuter hio hlt ht).2 hq
  have hc := G.contDiff_pull.continuous.continuousAt (x := q)
  have h1 := hc.eventually (Ψ₁.top' q.1 (G.pull q).2 (by linarith) hi.1 hi.2)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h1, Ψ₂.germ' q.1 none q.2 hlt hq.1 hq.2,
    hc.eventually (Ψ₁.isOpen_dom'.mem_nhds hi.1), Ψ₂.isOpen_dom'.mem_nhds hq.1,
    (continuous_snd.comp (continuous_snd.comp G.contDiff_pull.continuous)).continuousAt.eventually
      (Ioi_mem_nhds ht)] with x hx1 hx2 hx3 hx4 hx5
  refine ⟨hx3, hx4, ?_⟩
  rw [innerMap, hx1, hx2, G.slope_pull (le_of_lt hx5), show (G.pull x).1 = x.1 from rfl, hio]
  rfl

include hio in
theorem eventually_outer {q : P × (R3 × ℝ)} (hq : G.OnOuter q)
    (hge : Ψ₂.eta q.1 / 2 ≤ G.fromCentre q) : q ∈ G.domain ∧ G.map =ᶠ[𝓝 q] Ψ₂.toFun := by
  rcases hge.lt_or_eq with h | h
  · exact ⟨Or.inl (Or.inr ⟨hq.1, h⟩), G.map_eventuallyEq_of_gt h⟩
  · have hη := Ψ₂.eta_pos' q.1
    have hlt : G.fromCentre q < Ψ₂.eta q.1 := by linarith
    have ha := G.mem_interior_agreeSet hio hlt
      (by linarith [G.one_lt_of_onOuter hq (by linarith) hlt]) hq
    exact ⟨Or.inr ha, eventually_of_mem (isOpen_interior.mem_nhds ha) fun _ h' =>
      (G.map_eq_of_mem_agreeSet (interior_subset h')).2⟩

variable (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)

include h hio in
/-- The glued surface. -/
theorem mem_glue_iff (q : P × (R3 × ℝ)) :
    q ∈ G.domain ∧ G.map q ∈ D.surface.carrier ↔
      (G.fromCentre q < Ψ₂.eta q.1 / 2 ∧ G.OnInner q) ∨
        (Ψ₂.eta q.1 / 2 ≤ G.fromCentre q ∧ G.OnOuter q) := by
  constructor
  · rintro ⟨hd, hm⟩
    by_cases hlt : G.fromCentre q < Ψ₂.eta q.1 / 2
    · have h1 : G.pull q ∈ Ψ₁.dom := by
        rcases hd with (hd | hd) | hd
        exacts [hd.1, absurd hd.2 (not_lt.2 hlt.le), (interior_subset hd).1]
      rw [G.map_of_lt hlt] at hm
      exact Or.inl ⟨hlt, h1, (mem_insertion_iff h (Ψ₁.mem_region' _ h1).1).1 hm⟩
    · have h2 : q ∈ Ψ₂.dom := by
        rcases hd with (hd | hd) | hd
        exacts [absurd hd.2 hlt, hd.1, (interior_subset hd).2.1]
      rw [G.map_of_le (not_lt.1 hlt)] at hm
      exact Or.inr ⟨not_lt.1 hlt, h2,
        (mem_insertion_iff_of_mem_region h (Ψ₂.mem_region' _ h2)).1 hm⟩
  · rintro (⟨hlt, h1, hS⟩ | ⟨hge, hq⟩)
    · refine ⟨Or.inl (Or.inl ⟨h1, hlt⟩), ?_⟩
      rw [G.map_of_lt hlt]
      exact (mem_insertion_iff h (Ψ₁.mem_region' _ h1).1).2 hS
    · refine ⟨(G.eventually_outer hio hq hge).1, ?_⟩
      rw [G.map_of_le hge]
      exact (mem_insertion_iff_of_mem_region h (Ψ₂.mem_region' _ hq.1)).2 hq.2

include h in
theorem map_mem_region {q : P × (R3 × ℝ)} (hq : q ∈ G.domain) :
    G.map q ∈ diagramRegion D := by
  by_cases hlt : G.fromCentre q < Ψ₂.eta q.1 / 2
  · rw [G.map_of_lt hlt]
    rcases hq with (hq | hq) | hq
    exacts [mem_region_inner h (Ψ₁.mem_region' _ hq.1), absurd hq.2 (not_lt.2 hlt.le),
      mem_region_inner h (Ψ₁.mem_region' _ (interior_subset hq).1)]
  · rw [G.map_of_le (not_lt.1 hlt)]
    rcases hq with (hq | hq) | hq
    exacts [absurd hq.2 hlt, region_subset_insertion h (Ψ₂.mem_region' _ hq.1),
      region_subset_insertion h (Ψ₂.mem_region' _ (interior_subset hq).2.1)]

/-- The differential of the inverse gluing map in space-time is surjective. -/
theorem exists_fderiv_pull (q : P × (R3 × ℝ)) (v : R3 × ℝ) :
    ∃ u : R3 × ℝ, fderiv ℝ G.pull q (0, u) = (0, v) := by
  have hp := G.contDiff_push.differentiable (by simp) (G.pull q)
  have hl := G.contDiff_pull.differentiable (by simp) q
  refine ⟨(fderiv ℝ G.push (G.pull q) (0, v)).2, ?_⟩
  have h0 : (fderiv ℝ G.push (G.pull q) (0, v)).1 = 0 := by
    have h1 : HasFDerivAt (fun x => (G.push x).1) ((ContinuousLinearMap.fst ℝ P (R3 × ℝ)).comp
        (fderiv ℝ G.push (G.pull q))) (G.pull q) :=
      hasFDerivAt_fst.comp (G.pull q) hp.hasFDerivAt
    exact congrArg (fun L : P × (R3 × ℝ) →L[ℝ] P => L (0, v))
      (h1.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := P) (F := R3 × ℝ) (p := G.pull q)))
  have hc := fderiv_comp (G.pull q) (g := G.pull)
    (show DifferentiableAt ℝ G.pull (G.push (G.pull q)) by rw [G.push_pull]; exact hl) hp
  rw [show G.pull ∘ G.push = id from funext G.pull_push, fderiv_id, G.push_pull] at hc
  have := congrArg (fun L : P × (R3 × ℝ) →L[ℝ] P × (R3 × ℝ) => L (0, v)) hc
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at this
  rwa [show ((0 : P), (fderiv ℝ G.push (G.pull q) (0, v)).2) =
    fderiv ℝ G.push (G.pull q) (0, v) from Prod.ext h0.symm rfl, eq_comm]

include h hio in
theorem transversal {q : P × (R3 × ℝ)} (hq : q ∈ G.domain) (hS : G.map q ∈ D.surface.carrier)
    {U : Set E4} {g : E4 → ℝ × ℝ} (hg : IsSurfaceEquation D.surface (diagramRegion D) U g)
    (hU : G.map q ∈ U) :
    Surjective fun v : R3 × ℝ => fderiv ℝ g (G.map q) (fderiv ℝ G.map q (0, v)) := by
  intro y
  rcases (G.mem_glue_iff hio h q).1 ⟨hq, hS⟩ with ⟨hlt, h1, hS1⟩ | ⟨hge, ho⟩
  · obtain ⟨U₀, hU₀, hU₀c, hs, -, hdet⟩ := det_fderiv_ball_pos (D₂.ball none)
    have hy : Ψ₁.toFun (G.pull q) ∈ U₀ := hU₀c (Ψ₁.mem_region' _ h1).1
    rw [G.map_of_lt hlt] at hU ⊢
    obtain ⟨v, hv⟩ :=
      Ψ₁.transversal' _ h1 hS1 _ _ (equation_inner h hg hU₀ hs hdet) ⟨hy, hU⟩ y
    obtain ⟨u, hu⟩ := G.exists_fderiv_pull q v
    refine ⟨u, ?_⟩
    have hφ := (hs.contDiffAt (hU₀.mem_nhds hy)).differentiableAt (n := ∞) (by simp)
    have hΨ := (Ψ₁.contDiffOn'.contDiffAt (Ψ₁.isOpen_dom'.mem_nhds h1)).differentiableAt
      (n := ∞) (by simp)
    have e : HasFDerivAt G.map ((fderiv ℝ (D₂.ball none).toFun (Ψ₁.toFun (G.pull q))).comp
        ((fderiv ℝ Ψ₁.toFun (G.pull q)).comp (fderiv ℝ G.pull q))) q :=
      (hφ.hasFDerivAt.comp q (hΨ.hasFDerivAt.comp q
        (G.contDiff_pull.differentiable (by simp) q).hasFDerivAt)).congr_of_eventuallyEq
        (G.map_eventuallyEq_of_lt hlt)
    show fderiv ℝ g (G.innerMap q) (fderiv ℝ G.map q (0, u)) = y
    rw [e.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hu]
    simp only at hv
    have hgU : (D₂.ball none).toFun (Ψ₁.toFun (G.pull q)) ∈ U := hU
    rw [fderiv_comp _ ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hgU)).differentiableAt
      (n := ∞) (by simp)) hφ] at hv
    exact hv
  · rw [G.map_of_le hge] at hU ⊢
    obtain ⟨v, hv⟩ := Ψ₂.transversal' _ ho.1 ho.2 _ _ (equation_outer h hg) hU y
    exact ⟨v, by rw [(G.eventually_outer hio ho hge).2.fderiv_eq]; exact hv⟩

/-- The cone points. -/
def centre : ι₁ ⊕ ι₂ → P → R3 × ℝ :=
  Sum.elim (fun j p => glueMap (Ψ₂.centre none p) (G.size p) (G.ratio p) (Ψ₁.centre j p))
    fun i => Ψ₂.centre (some i)

/-- The radius of the new balls. -/
def eta (p : P) : ℝ := min (G.size p * G.ratio p * Ψ₁.eta p) (Ψ₂.eta p / 4)

theorem centre_inr_far (p : P) (i : ι₂) :
    Ψ₂.eta p ≤ dist (G.centre (.inr i) p) (Ψ₂.centre none p) :=
  Ψ₂.separated' p (some i) none (Option.some_ne_none i)

/-- A point in the ball of an inner cone point comes from the ball of that point. -/
theorem inner_point {p : P} {j : ι₁} {z : R3 × ℝ} (hz : dist z (G.centre (.inl j) p) < G.eta p) :
    G.fromCentre (p, z) < Ψ₂.eta p / 2 ∧ (G.pull (p, z)).2.2 < 0 ∧
      dist (G.pull (p, z)).2 (Ψ₁.centre j p) < Ψ₁.eta p ∧
      z - G.centre (.inl j) p =
        (G.size p * G.ratio p) • ((G.pull (p, z)).2 - Ψ₁.centre j p) := by
  set a := G.size p * G.ratio p
  have ha : 0 < a := mul_pos (G.size_pos' p) (G.ratio_pos' p).1
  set w := Ψ₁.centre j p + a⁻¹ • (z - G.centre (.inl j) p)
  have hd : dist w (Ψ₁.centre j p) < Ψ₁.eta p := by
    rw [dist_self_add_left, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha,
      ← dist_eq_norm]
    exact hz.trans_le (min_le_left _ _)
  have hw : w.2 < 0 := by
    have h1 : dist w.2 (Ψ₁.centre j p).2 < Ψ₁.eta p := (le_max_right _ _).trans_lt hd
    rw [Real.dist_eq, abs_lt] at h1
    linarith [Ψ₁.centre_add_neg' p j]
  have hs : glueMap (Ψ₂.centre none p) (G.size p) (G.ratio p) w - G.centre (.inl j) p =
      z - G.centre (.inl j) p := by
    show _ - glueMap _ _ _ _ = _
    rw [glueMap_sub _ _ _ (by linarith)
      (by linarith [Ψ₁.centre_add_neg' p j, Ψ₁.eta_pos' p]), add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ ha.ne', one_smul]
  have e : (G.pull (p, z)).2 = w := by
    rw [← sub_left_injective hs]
    exact glueInv_glueMap (G.size_pos' p) (G.ratio_pos' p).1 (G.ratio_pos' p).2 w
  refine ⟨?_, e ▸ hw, e ▸ hd, ?_⟩
  · have h2 := dist_triangle z (G.centre (.inl j) p) (Ψ₂.centre none p)
    have h3 : dist z (G.centre (.inl j) p) < Ψ₂.eta p / 4 := hz.trans_le (min_le_right _ _)
    have h4 : dist (G.centre (.inl j) p) (Ψ₂.centre none p) < Ψ₂.eta p / 4 := G.centre_near' p j
    show dist z _ < _
    linarith
  · rw [e, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

/-- A point in the ball of an outer cone point is outside the half ball. -/
theorem outer_point {p : P} {i : ι₂} {z : R3 × ℝ} (hz : dist z (G.centre (.inr i) p) < G.eta p) :
    Ψ₂.eta p / 2 < G.fromCentre (p, z) ∧ dist z (Ψ₂.centre (some i) p) < Ψ₂.eta p := by
  have h3 : dist z (G.centre (.inr i) p) < Ψ₂.eta p / 4 := hz.trans_le (min_le_right _ _)
  have hη := Ψ₂.eta_pos' p
  refine ⟨?_, h3.trans (by linarith)⟩
  have h2 := dist_triangle (G.centre (.inr i) p) z (Ψ₂.centre none p)
  rw [dist_comm (G.centre (.inr i) p) z] at h2
  show _ < dist z _
  linarith [G.centre_inr_far p i]

theorem far_of_nonneg {p : P} {z : R3 × ℝ} (hz : 0 ≤ z.2) :
    Ψ₂.eta p < G.fromCentre (p, z) := by
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  show _ < |z.2 - (Ψ₂.centre none p).2|
  exact lt_of_lt_of_le (by linarith [Ψ₂.centre_add_neg' p none]) (le_abs_self _)

include h hio in
theorem isClosed_glue : IsClosed ({q | q ∈ G.domain ∧ G.map q ∈ D.surface.carrier} ∪
    {q | ∃ i, q.2 = G.centre i q.1}) := by
  have hA : IsClosed ({q | G.fromCentre q ≤ Ψ₂.eta q.1 / 2} ∩ G.pull ⁻¹'
      ({q | q ∈ Ψ₁.dom ∧ Ψ₁.toFun q ∈ D₁.surface.carrier} ∪
        {q | ∃ j, q.2 = Ψ₁.centre j q.1})) :=
    (isClosed_le G.continuous_fromCentre G.continuous_half).inter
      (Ψ₁.isClosed'.preimage G.contDiff_pull.continuous)
  have hB : IsClosed ({q | Ψ₂.eta q.1 / 2 ≤ G.fromCentre q} ∩
      ({q | q ∈ Ψ₂.dom ∧ Ψ₂.toFun q ∈ D₂.surface.carrier} ∪
        {q | ∃ i, q.2 = Ψ₂.centre i q.1})) :=
    (isClosed_le G.continuous_half G.continuous_fromCentre).inter Ψ₂.isClosed'
  convert hA.union hB using 1
  ext q
  have hη := Ψ₂.eta_pos' q.1
  constructor
  · rintro (hq | ⟨j | i, hq⟩)
    · rcases (G.mem_glue_iff hio h q).1 hq with ⟨hlt, hi⟩ | ⟨hge, ho⟩
      exacts [Or.inl ⟨hlt.le, Or.inl hi⟩, Or.inr ⟨hge, Or.inl ho⟩]
    · refine Or.inl ⟨?_, Or.inr ⟨j, ?_⟩⟩
      · show dist q.2 _ ≤ _
        rw [hq]
        exact (G.centre_near' q.1 j).le.trans (by linarith)
      · show (G.pull q).2 = _
        rw [show q = G.push (q.1, Ψ₁.centre j q.1) from Prod.ext rfl hq, G.pull_push]
    · refine Or.inr ⟨?_, Or.inr ⟨some i, hq⟩⟩
      show _ ≤ dist q.2 _
      rw [hq]
      linarith [G.centre_inr_far q.1 i]
  · rintro (⟨hle, hi | ⟨j, hj⟩⟩ | ⟨hge, ho | ⟨i, hi⟩⟩)
    · refine Or.inl ((G.mem_glue_iff hio h q).2 ?_)
      rcases (show G.fromCentre q ≤ _ from hle).lt_or_eq with hlt | he
      · exact Or.inl ⟨hlt, hi⟩
      · refine Or.inr ⟨he.ge, (G.onInner_iff_onOuter hio (by linarith) ?_).1 hi⟩
        linarith [G.one_lt_of_onInner hi (by linarith)]
    · refine Or.inr ⟨.inl j, ?_⟩
      have e := congrArg Prod.snd (G.push_pull q)
      change glueMap _ _ _ (G.pull q).2 = q.2 at e
      rw [show (G.pull q).2 = Ψ₁.centre j q.1 from hj] at e
      exact e.symm
    · exact Or.inl ((G.mem_glue_iff hio h q).2 (Or.inr ⟨hge, ho⟩))
    · cases i with
      | none =>
        refine absurd (show _ ≤ G.fromCentre q from hge) (not_le.2 ?_)
        show dist q.2 _ < _
        rw [hi, dist_self]
        linarith
      | some i => exact Or.inr ⟨.inr i, hi⟩

include h hio in
theorem bounded_glue (p₀ : P) : ∃ U ∈ 𝓝 p₀,
    (∃ t₀, ∀ p ∈ U, ∀ t ≤ t₀, ∀ x, (p, (x, t)) ∈ G.domain →
      G.map (p, (x, t)) ∉ D.surface.carrier) ∧
    ∀ R', ∃ R, ∀ p ∈ U, ∀ t ≤ R', ∀ x, (p, (x, t)) ∈ G.domain →
      G.map (p, (x, t)) ∈ D.surface.carrier → ‖x‖ ≤ R := by
  obtain ⟨U, hU, ⟨t₀, ht₀⟩, hR⟩ := Ψ₂.bounded' p₀
  set c₀ := Ψ₂.centre none p₀
  have hV : ∀ᶠ p in 𝓝 p₀, dist (Ψ₂.centre none p) c₀ < 1 ∧ Ψ₂.eta p < Ψ₂.eta p₀ + 1 :=
    (((Ψ₂.centre_contDiff' none).continuous.dist continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp [c₀])).and
      (Ψ₂.eta_continuous'.continuousAt.eventually_lt continuousAt_const (by simp))
  have hball : ∀ p x t, dist (Ψ₂.centre none p) c₀ < 1 ∧ Ψ₂.eta p < Ψ₂.eta p₀ + 1 →
      G.fromCentre (p, (x, t)) < Ψ₂.eta p / 2 → ‖x‖ ≤ ‖c₀.1‖ + Ψ₂.eta p₀ + 2 ∧
        c₀.2 - Ψ₂.eta p₀ - 2 < t := fun p x t hp hlt => by
    have h1 : dist (x, t) c₀ < Ψ₂.eta p₀ + 2 := by
      have h2 := dist_triangle (x, t) (Ψ₂.centre none p) c₀
      change dist (x, t) (Ψ₂.centre none p) < _ at hlt
      linarith [Ψ₂.eta_pos' p]
    have h3 : dist x c₀.1 < Ψ₂.eta p₀ + 2 := (le_max_left _ _).trans_lt h1
    have h4 : dist t c₀.2 < Ψ₂.eta p₀ + 2 := (le_max_right _ _).trans_lt h1
    rw [Real.dist_eq, abs_lt] at h4
    rw [dist_eq_norm] at h3
    exact ⟨by linarith [norm_le_norm_add_norm_sub' x c₀.1], by linarith⟩
  refine ⟨_, Filter.inter_mem hU hV,
    ⟨min t₀ (c₀.2 - Ψ₂.eta p₀ - 2), fun p hp t ht x hx hS => ?_⟩, fun R' => ?_⟩
  · rcases (G.mem_glue_iff hio h _).1 ⟨hx, hS⟩ with ⟨hlt, -⟩ | ⟨-, ho⟩
    · linarith [(hball p x t hp.2 hlt).2, ht.trans (min_le_right _ _)]
    · exact ht₀ p hp.1 t (ht.trans (min_le_left _ _)) x ho.1 ho.2
  · obtain ⟨R, hR⟩ := hR R'
    refine ⟨max R (‖c₀.1‖ + Ψ₂.eta p₀ + 2), fun p hp t ht x hx hS => ?_⟩
    rcases (G.mem_glue_iff hio h _).1 ⟨hx, hS⟩ with ⟨hlt, -⟩ | ⟨-, ho⟩
    · exact (hball p x t hp.2 hlt).1.trans (le_max_right _ _)
    · exact (hR p hp.1 t ht x ho.1 ho.2).trans (le_max_left _ _)

/-- The least slope of the new cones. -/
def tilt (_G : GlueSize Ψ₂ Ψ₁) (p : P) : ℝ :=
  Ψ₁.tilt p * Ψ₂.tilt p / (Ψ₁.tilt p + Ψ₂.tilt p)

theorem tilt_pos (p : P) : 0 < G.tilt p :=
  div_pos (mul_pos (Ψ₁.tilt_pos' p) (Ψ₂.tilt_pos' p))
    (add_pos (Ψ₁.tilt_pos' p) (Ψ₂.tilt_pos' p))

theorem tilt_le (p : P) : G.tilt p ≤ Ψ₁.tilt p ∧ G.tilt p ≤ Ψ₂.tilt p := by
  have h1 := Ψ₁.tilt_pos' p
  have h2 := Ψ₂.tilt_pos' p
  constructor <;> rw [tilt, div_le_iff₀ (add_pos h1 h2)] <;> nlinarith

/-- The input diffeomorphisms. -/
def input (_G : GlueSize Ψ₂ Ψ₁) : ι₁ ⊕ ι₂ → P → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  Sum.elim Ψ₁.input fun i => Ψ₂.input (some i)

theorem slope_inner {q : P × (R3 × ℝ)} (j : ι₁) (ht : (G.pull q).2.2 ≤ 1 / 4) :
    slopeFrom (G.centre (.inl j) q.1) q.2 = slopeFrom (Ψ₁.centre j q.1) (G.pull q).2 := by
  have := slopeFrom_glueMap_of_le (c := Ψ₂.centre none q.1) (G.size_pos' q.1) (G.ratio_pos' q.1).1
    ht (show (Ψ₁.centre j q.1).2 ≤ 1 / 4 by
      linarith [Ψ₁.centre_add_neg' q.1 j, Ψ₁.eta_pos' q.1])
  rwa [show glueMap (Ψ₂.centre none q.1) (G.size q.1) (G.ratio q.1) (G.pull q).2 = q.2 from
    congrArg Prod.snd (G.push_pull q)] at this

/-- **The glued reading.** -/
def glue : Reading P D where
  dom := G.domain
  isOpen_dom' := G.isOpen_domain
  toFun := G.map
  contDiffOn' := G.contDiffOn_map
  mem_region' _ hq := G.map_mem_region h hq
  transversal' _ hq hS _ _ hg hU := G.transversal hio h hq hS hg hU
  centre := G.centre
  centre_contDiff' := by
    rintro (j | i)
    · exact contDiff_glueMap (Ψ₂.centre_contDiff' none) G.size_contDiff' G.ratio_contDiff'
        (fun p => (G.ratio_pos' p).1.ne') (Ψ₁.centre_contDiff' j)
    · exact Ψ₂.centre_contDiff' (some i)
  eta := G.eta
  eta_continuous' := ((G.size_contDiff'.continuous.mul G.ratio_contDiff'.continuous).mul
    Ψ₁.eta_continuous').min (Ψ₂.eta_continuous'.div_const 4)
  eta_pos' p := lt_min (mul_pos (mul_pos (G.size_pos' p) (G.ratio_pos' p).1) (Ψ₁.eta_pos' p))
    (div_pos (Ψ₂.eta_pos' p) four_pos)
  separated' := by
    have hη : ∀ p, G.eta p ≤ Ψ₂.eta p / 4 := fun p => min_le_right _ _
    have hmix : ∀ p j i, G.eta p ≤ dist (G.centre (.inl j) p) (G.centre (.inr i) p) :=
      fun p j i => by
        have h1 := dist_triangle (G.centre (.inr i) p) (G.centre (.inl j) p) (Ψ₂.centre none p)
        have h4 : dist (G.centre (.inl j) p) (Ψ₂.centre none p) < Ψ₂.eta p / 4 :=
          G.centre_near' p j
        rw [dist_comm (G.centre (.inr i) p) (G.centre (.inl j) p)] at h1
        linarith [G.centre_inr_far p i, hη p, Ψ₂.eta_pos' p]
    rintro p (j | i) (j' | i') hne
    · refine (min_le_left _ _).trans ?_
      show _ ≤ dist (glueMap _ _ _ _) (glueMap _ _ _ _)
      rw [dist_glueMap (G.size_pos' p) (G.ratio_pos' p).1
        (by linarith [Ψ₁.centre_add_neg' p j, Ψ₁.eta_pos' p])
        (by linarith [Ψ₁.centre_add_neg' p j', Ψ₁.eta_pos' p])]
      exact mul_le_mul_of_nonneg_left (Ψ₁.separated' p j j' fun e => hne (congrArg Sum.inl e))
        (mul_pos (G.size_pos' p) (G.ratio_pos' p).1).le
    · exact hmix p j i'
    · exact (hmix p j' i).trans_eq (dist_comm _ _)
    · have h5 : Ψ₂.eta p ≤ dist (G.centre (.inr i) p) (G.centre (.inr i') p) :=
        Ψ₂.separated' p (some i) (some i') fun e => hne (congrArg Sum.inr (Option.some.inj e))
      linarith [hη p, Ψ₂.eta_pos' p]
  centre_add_neg' := by
    rintro p (j | i)
    · have h4 : dist (G.centre (.inl j) p).2 (Ψ₂.centre none p).2 < Ψ₂.eta p / 4 :=
        (le_max_right _ _).trans_lt (G.centre_near' p j)
      rw [Real.dist_eq, abs_lt] at h4
      linarith [Ψ₂.centre_add_neg' p none, Ψ₂.eta_pos' p,
        show G.eta p ≤ Ψ₂.eta p / 4 from min_le_right _ _]
    · show (Ψ₂.centre (some i) p).2 + _ < 0
      linarith [Ψ₂.centre_add_neg' p (some i), Ψ₂.eta_pos' p,
        show G.eta p ≤ Ψ₂.eta p / 4 from min_le_right _ _]
  tilt := G.tilt
  tilt_contDiff' := (Ψ₁.tilt_contDiff'.mul Ψ₂.tilt_contDiff').div
    (Ψ₁.tilt_contDiff'.add Ψ₂.tilt_contDiff') fun p =>
      (add_pos (Ψ₁.tilt_pos' p) (Ψ₂.tilt_pos' p)).ne'
  tilt_pos' := G.tilt_pos
  ne_centre' := by
    rintro ⟨p, z⟩ hq hS (j | i) he <;> change z = G.centre _ p at he <;> subst he
    · rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨-, h1, hS1⟩ | ⟨hge, -⟩
      · refine Ψ₁.ne_centre' _ h1 hS1 j ?_
        exact congrArg Prod.snd (G.pull_push (p, Ψ₁.centre j p))
      · have h4 : dist (G.centre (.inl j) p) (Ψ₂.centre none p) < Ψ₂.eta p / 4 :=
          G.centre_near' p j
        change _ ≤ dist (G.centre (.inl j) p) _ at hge
        linarith [Ψ₂.eta_pos' p]
    · rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨hlt, -⟩ | ⟨-, h2, hS2⟩
      · change dist (G.centre (.inr i) p) _ < _ at hlt
        linarith [G.centre_inr_far p i, Ψ₂.eta_pos' p]
      · exact Ψ₂.ne_centre' _ h2 hS2 (some i) rfl
  isClosed' := G.isClosed_glue hio h
  bounded' := G.bounded_glue hio h
  above' := by
    rintro p (j | i) z hq hS hz
    · obtain ⟨hlt, -, hd, he⟩ := G.inner_point hz
      rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨-, h1, hS1⟩ | ⟨hge, -⟩
      · have h2 := Ψ₁.above' p j (G.pull (p, z)).2 h1 hS1 hd
        have ha := (mul_pos (G.size_pos' p) (G.ratio_pos' p).1).le
        rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm]
        have e2 := congrArg Prod.snd he
        simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at e2
        rw [e2]
        calc G.tilt p * (G.size p * G.ratio p * dist (G.pull (p, z)).2 (Ψ₁.centre j p))
            = G.size p * G.ratio p * (G.tilt p * dist (G.pull (p, z)).2 (Ψ₁.centre j p)) := by
              ring
          _ ≤ G.size p * G.ratio p * ((G.pull (p, z)).2.2 - (Ψ₁.centre j p).2) :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right (G.tilt_le p).1 dist_nonneg).trans h2) ha
      · exact absurd hlt (not_lt.2 hge)
    · obtain ⟨hgt, hd⟩ := G.outer_point hz
      rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨hlt, -⟩ | ⟨-, h2, hS2⟩
      · exact absurd hlt (not_lt.2 hgt.le)
      · exact (mul_le_mul_of_nonneg_right (G.tilt_le p).2 dist_nonneg).trans
          (Ψ₂.above' p (some i) z h2 hS2 hd)
  input := G.input
  input_preserves' := by
    rintro (j | i) p
    exacts [Ψ₁.input_preserves' j p, Ψ₂.input_preserves' (some i) p]
  input_contMDiff' := by
    rintro (j | i)
    exacts [Ψ₁.input_contMDiff' j, Ψ₂.input_contMDiff' (some i)]
  input_symm_contMDiff' := by
    rintro (j | i)
    exacts [Ψ₁.input_symm_contMDiff' j, Ψ₂.input_symm_contMDiff' (some i)]
  mem_germ' := by
    rintro p (j | i) z hz <;> rw [G.mem_glue_iff hio h]
    · obtain ⟨hlt, ht, hd, he⟩ := G.inner_point hz
      rw [or_iff_left fun hh => (not_lt.2 hh.1) hlt, and_iff_right hlt]
      refine (Ψ₁.mem_germ' p j (G.pull (p, z)).2 hd).trans ?_
      show _ ↔ _ ∧ Ψ₁.input j p _ ∈ (L₁ j).carrier
      rw [G.slope_inner (q := (p, z)) j (by linarith)]
      refine and_congr_left' ?_
      have e2 := congrArg Prod.snd he
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at e2
      have ha := mul_pos (G.size_pos' p) (G.ratio_pos' p).1
      exact ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩
    · obtain ⟨hgt, hd⟩ := G.outer_point hz
      rw [or_iff_right fun hh => (not_lt.2 hgt.le) hh.1, and_iff_right hgt.le]
      exact Ψ₂.mem_germ' p (some i) z hd
  germ' := by
    rintro p (j | i) z hz hq hS
    · obtain ⟨hlt, ht, hd, -⟩ := G.inner_point hz
      rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨-, h1, hS1⟩ | ⟨hge, -⟩
      · filter_upwards [G.map_eventuallyEq_of_lt (q := (p, z)) hlt,
          G.contDiff_pull.continuous.continuousAt.eventually
            (Ψ₁.germ' p j (G.pull (p, z)).2 hd h1 hS1),
          (continuous_snd.comp
            (continuous_snd.comp G.contDiff_pull.continuous)).continuousAt.eventually
            (Iio_mem_nhds (show (G.pull (p, z)).2.2 < 1 / 4 by linarith))] with x e1 e2 e3
        rw [e1, innerMap, e2, G.slope_inner j (le_of_lt e3)]
        exact (h.1 j _ (sphere_subset_closedBall
          (Ψ₁.input j x.1 (skyPoint (slopeFrom (Ψ₁.centre j x.1) (G.pull x).2))).2)).symm
      · exact absurd hlt (not_lt.2 hge)
    · obtain ⟨hgt, hd⟩ := G.outer_point hz
      rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨hlt, -⟩ | ⟨-, h2, hS2⟩
      · exact absurd hlt (not_lt.2 hgt.le)
      · filter_upwards [G.map_eventuallyEq_of_gt (q := (p, z)) hgt,
          Ψ₂.germ' p (some i) z hd h2 hS2] with x e1 e2
        rw [e1, e2]
        exact (h.2.1 i _ (sphere_subset_closedBall
          (Ψ₂.input (some i) x.1 (skyPoint (slopeFrom (Ψ₂.centre (some i) x.1) x.2))).2)).symm
  output := Ψ₂.output
  output_preserves' := Ψ₂.output_preserves'
  output_contMDiff' := Ψ₂.output_contMDiff'
  output_symm_contMDiff' := Ψ₂.output_symm_contMDiff'
  mem_top' p z hz := by
    have hf := G.far_of_nonneg (p := p) hz
    have hη := Ψ₂.eta_pos' p
    rw [G.mem_glue_iff hio h, or_iff_right fun hh => by linarith [hh.1],
      and_iff_right (by linarith)]
    exact Ψ₂.mem_top' p z hz
  top' p z hz hq hS := by
    have hf := G.far_of_nonneg (p := p) hz.le
    have hη := Ψ₂.eta_pos' p
    have hgt : Ψ₂.eta p / 2 < G.fromCentre (p, z) := by linarith
    rcases (G.mem_glue_iff hio h _).1 ⟨hq, hS⟩ with ⟨hlt, -⟩ | ⟨-, h2, hS2⟩
    · exact absurd hlt (not_lt.2 hgt.le)
    · filter_upwards [G.map_eventuallyEq_of_gt (q := (p, z)) hgt, Ψ₂.top' p z hz h2 hS2]
        with x e1 e2
      rw [e1, e2]

end GlueSize

end Lasagna.GlTwo

end
