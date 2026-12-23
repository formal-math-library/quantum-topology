/-
Surfaces which near the cocores of a handle chart are graphs over the core discs.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Manifold.GraphShear

/-!
# Sheets over the core discs

Near the cocores a surface transverse to them consists of sheets: graphs `w ↦ (w, z a w)` over a
small disc, one for each strand `a`, with the orientation of the strand, and with a field `ν a`
along it.  Diffeomorphisms of `W` which in the charts keep the thin tubes carry sheets to sheets
as long as they carry these graphs to graphs, and sheets off the balls make a filling transverse.

## Main definitions

* `Lasagna.HandleChart.IsSheets`: the sheets of a surface over the discs of radius `ε`.

## Main results

* `Lasagna.HandleChart.IsSheets.isTransverse`: sheets are transverse to the cocores.
* `Lasagna.HandleChart.IsSheets.map`: sheets of a moved surface.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The tube of radius `ε` around a cocore, in the coordinates of the chart. -/
def handleTube (ε : ℝ) : Set (ℂ × ℂ) := ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) 1

/-- Thin tubes lie in the domain of the chart. -/
theorem handleTube_subset {ε : ℝ} (hε : ε ≤ 1) : handleTube ε ⊆ handleDomain :=
  prod_mono (ball_subset_ball (hε.trans one_le_two)) Subset.rfl

/-- Two vectors of the plane with nonzero determinant span it. -/
theorem exists_smul_add_smul_eq {u v : ℂ} (h : u.re * v.im - u.im * v.re ≠ 0) (x : ℂ) :
    ∃ α β : ℝ, α • u + β • v = x := by
  refine ⟨(x.re * v.im - x.im * v.re) / (u.re * v.im - u.im * v.re),
    (u.re * x.im - u.im * x.re) / (u.re * v.im - u.im * v.re), ?_⟩
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    simp only [zero_mul, sub_zero, add_zero] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

namespace HandleChart

variable [T2Space W] (H : HandleChart o g η T)

/-- Over the discs of radius `ε` the surface `S` consists in the charts of the graphs of the
`z a`, one for each strand of `k`, oriented like the strands, with the field `ν a` along them. -/
structure IsSheets {k : (Fin m → ℕ) × (Fin m → ℕ)} (ε : ℝ) (S : Surface (𝓡∂ 4) W)
    (z : Strand k → ℂ → ℂ) (ν : Strand k → ℂ → ℂ × ℂ) : Prop where
  /-- The discs are not empty. -/
  pos : 0 < ε
  /-- They lie in the unit disc. -/
  le_one : ε ≤ 1
  /-- The sheets are smooth. -/
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (z a) (ball 0 ε)
  /-- The fields are smooth. -/
  contDiffOn_field : ∀ a, ContDiffOn ℝ ∞ (ν a) (ball 0 ε)
  /-- The sheets lie in the tubes. -/
  norm_lt : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, ‖z a w‖ < 1
  /-- The sheets over one component are disjoint. -/
  injective : ∀ a b, ∀ w ∈ ball (0 : ℂ) ε, a.1 = b.1 → z a w = z b w → a = b
  /-- The fields are nowhere tangent. -/
  field_ne : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, Manifold.graphNormalPart (z a) w (ν a w) ≠ 0
  /-- In the tubes the surface consists of the graphs. -/
  carrier_iff : ∀ i, ∀ w ∈ ball (0 : ℂ) ε, ∀ x : ℂ, ‖x‖ < 1 →
    (H i (w, x) ∈ S.carrier ↔ ∃ a : Strand k, a.1 = i ∧ z a w = x)
  /-- Its positive bases are those of the strands: (out, along the strand) is positive. -/
  frames_iff : ∀ a, ∀ w ∈ ball (0 : ℂ) ε,
    ∀ q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W, q.1.proj = H a.1 (w, z a w) →
      (q ∈ S.frames ↔ ∃ u v : ℂ, a.direction * (u.re * v.im - u.im * v.re) < 0 ∧
        q = (H.push a.1 (w, z a w) (u, fderiv ℝ (z a) w u),
          H.push a.1 (w, z a w) (v, fderiv ℝ (z a) w v)))
  /-- Its field is `ν`. -/
  normal_iff : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, ∀ x : TangentBundle (𝓡∂ 4) W,
    x.proj = H a.1 (w, z a w) → (x ∈ S.normal ↔ x = H.push a.1 (w, z a w) (ν a w))

variable {H} {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ} {S S' : Surface (𝓡∂ 4) W}
  {z z' : Strand k → ℂ → ℂ} {ν : Strand k → ℂ → ℂ × ℂ}

/-- The points of a sheet lie in the tube. -/
theorem IsSheets.mem_tube (h : H.IsSheets ε S z ν) (a : Strand k) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) ε) : (w, z a w) ∈ handleTube ε :=
  ⟨hw, mem_ball_zero_iff.2 (h.norm_lt a w hw)⟩

/-- Sheets may be restricted to smaller discs. -/
theorem IsSheets.mono (h : H.IsSheets ε S z ν) {ε' : ℝ} (h0 : 0 < ε') (hle : ε' ≤ ε) :
    H.IsSheets ε' S z ν := by
  have hs : ball (0 : ℂ) ε' ⊆ ball 0 ε := ball_subset_ball hle
  exact ⟨h0, hle.trans h.le_one, fun a => (h.contDiffOn a).mono hs,
    fun a => (h.contDiffOn_field a).mono hs, fun a w hw => h.norm_lt a w (hs hw),
    fun a b w hw => h.injective a b w (hs hw), fun a w hw => h.field_ne a w (hs hw),
    fun i w hw => h.carrier_iff i w (hs hw), fun a w hw => h.frames_iff a w (hs hw),
    fun a w hw => h.normal_iff a w (hs hw)⟩

/-- **Sheets are transverse to the cocores.**  A surface with sheets and balls off the tubes are
transverse. -/
theorem IsSheets.isTransverse (h : H.IsSheets ε S z ν) {ι : Type} {B : ι → Set W}
    (hB : ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ B j) : H.IsTransverse B S.frames := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self h.pos
  refine ⟨fun j => disjoint_right.2 ?_, fun p hp i x hx hpx => ?_⟩
  · intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    exact hB j i _ ⟨h0, hx⟩
  obtain ⟨a, rfl, rfl⟩ := (h.carrier_iff i 0 h0 x hx).1
    (hpx ▸ (S.proj_mem_carrier_of_mem_frames hp).1)
  obtain ⟨u, v, hd, rfl⟩ := (h.frames_iff a 0 h0 p hpx).1 hp
  let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H a.1) (0, z a 0)
  have hD : Surjective D := by
    have hl := H.isLocalDiffeomorphAt' a.1 _ (handleTube_subset h.le_one (h.mem_tube a h0))
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨⟨b, c⟩, rfl⟩ := hD y
  obtain ⟨α, β, hb⟩ := exists_smul_add_smul_eq (right_ne_zero_of_mul hd.ne) b
  refine Submodule.mem_sup.2 ⟨α • D (u, fderiv ℝ (z a) 0 u) + β • D (v, fderiv ℝ (z a) 0 v),
    Submodule.mem_span_pair.2 ⟨α, β, rfl⟩,
    D ((0 : ℂ), c - fderiv ℝ (z a) 0 b), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
  rw [← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  simp only [Prod.smul_mk, Prod.mk_add_mk, ← map_smul, ← map_add, hb, add_zero,
    add_sub_cancel]

/-- **Sheets of a moved surface.**  A diffeomorphism of `W` which in every chart keeps the tube
and carries the graphs of `z` to those of `z'` carries sheets to sheets, the fields by the
differential. -/
theorem IsSheets.map (h : H.IsSheets ε S z ν) {φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    {Θ : Fin m → ℂ × ℂ → ℂ × ℂ} (hΘ : ∀ i, ContDiff ℝ ∞ (Θ i))
    (hinj : ∀ i q, Injective (fderiv ℝ (Θ i) q))
    (hmaps : ∀ i, MapsTo (Θ i) (handleTube ε) (handleTube ε))
    (hsurj : ∀ i, SurjOn (Θ i) (handleTube ε) (handleTube ε))
    (hφ : ∀ i, ∀ q ∈ handleTube ε, φ (H i q) = H i (Θ i q))
    (hdφ : ∀ i, ∀ q ∈ handleTube ε, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i q v) =
      H.push i (Θ i q) (fderiv ℝ (Θ i) q v))
    (hz : ∀ a : Strand k, ∀ w ∈ ball (0 : ℂ) ε, Θ a.1 (w, z a w) = (w, z' a w))
    (hc : φ '' S.carrier = S'.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' S.frames =
      S'.frames)
    (hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' S.normal = S'.normal) :
    H.IsSheets ε S' z' fun a w => fderiv ℝ (Θ a.1) (w, z a w) (ν a w) := by
  have hdom := handleTube_subset h.le_one
  have hzd : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (z a) w := fun a w hw =>
    ((h.contDiffOn a).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  -- the differential along the graphs
  have hd : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, DifferentiableAt ℝ (z' a) w ∧ ∀ u,
      fderiv ℝ (Θ a.1) (w, z a w) (u, fderiv ℝ (z a) w u) = (u, fderiv ℝ (z' a) w u) :=
    fun a w hw => by
    have he : (fun y => (y, z' a y)) =ᶠ[nhds w] fun y => Θ a.1 (y, z a y) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy => (hz a y hy).symm
    have h1 : HasFDerivAt (fun y => Θ a.1 (y, z a y)) _ w :=
      (((hΘ a.1).differentiable (by simp)) (w, z a w)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).prodMk (hzd a w hw).hasFDerivAt)
    have h2 := (h1.congr_of_eventuallyEq he).snd
    refine ⟨h2.differentiableAt, fun u => ?_⟩
    have h3 := congrArg (fun A => A u)
      ((h1.congr_of_eventuallyEq he).unique ((hasFDerivAt_id w).prodMk h2.differentiableAt.hasFDerivAt))
    simpa using h3
  have hpre : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, ∀ x, φ x = H a.1 (w, z' a w) → x = H a.1 (w, z a w) :=
    fun a w hw x hx => EquivLike.injective φ (by rw [hx, hφ _ _ (h.mem_tube a hw), hz a w hw])
  have hgraph : ∀ a, ContDiffOn ℝ ∞ (fun w => (w, z a w)) (ball 0 ε) := fun a =>
    contDiff_id.contDiffOn.prodMk (h.contDiffOn a)
  refine ⟨h.pos, h.le_one, fun a => ?_, fun a => ?_, fun a w hw => ?_, fun a b w hw hab e => ?_,
    fun a w hw => ?_, fun i w hw x hx => ?_, fun a w hw q hq => ?_, fun a w hw y hy => ?_⟩
  · exact (((hΘ a.1).comp_contDiffOn (hgraph a)).snd).congr fun w hw =>
      congrArg Prod.snd (hz a w hw).symm
  · exact (((hΘ a.1).fderiv_right le_rfl).comp_contDiffOn (hgraph a)).clm_apply
      (h.contDiffOn_field a)
  · have h1 := hmaps a.1 (h.mem_tube a hw)
    rw [hz a w hw] at h1
    exact mem_ball_zero_iff.1 h1.2
  · have h1 := hφ a.1 _ (h.mem_tube a hw)
    have h2 := hφ b.1 _ (h.mem_tube b hw)
    rw [hz a w hw] at h1
    rw [hz b w hw, ← hab, ← e, ← h1] at h2
    exact h.injective a b w hw hab (congrArg Prod.snd (H.injective' a.1 a.1 _
      (hdom (h.mem_tube a hw)) _ (hdom (h.mem_tube b hw)) (EquivLike.injective φ h2).symm).2)
  · intro h0
    obtain ⟨u, hu⟩ := (Manifold.graphNormalPart_eq_zero_iff _ _ _).1 h0
    rw [← (hd a w hw).2 u] at hu
    exact h.field_ne a w hw
      ((Manifold.graphNormalPart_eq_zero_iff _ _ _).2 ⟨u, hinj _ _ hu⟩)
  · constructor
    · intro hy
      obtain ⟨⟨w', x'⟩, hq, hqe⟩ := hsurj i (show (w, x) ∈ handleTube ε from
        ⟨hw, mem_ball_zero_iff.2 hx⟩)
      rw [← hqe, ← hφ i _ hq, ← hc, (EquivLike.injective φ).mem_set_image] at hy
      obtain ⟨a, rfl, ha⟩ := (h.carrier_iff i w' hq.1 x' (mem_ball_zero_iff.1 hq.2)).1 hy
      rw [← ha, hz a w' hq.1, Prod.mk.injEq] at hqe
      obtain ⟨rfl, h2⟩ := hqe
      exact ⟨a, rfl, h2⟩
    · rintro ⟨a, rfl, rfl⟩
      rw [← hz a w hw, ← hφ _ _ (h.mem_tube a hw), ← hc]
      exact mem_image_of_mem _ ((h.carrier_iff a.1 w hw _ (h.norm_lt a w hw)).2 ⟨a, rfl, rfl⟩)
  · constructor
    · intro hqm
      rw [← hf] at hqm
      obtain ⟨q₀, hq₀, rfl⟩ := hqm
      obtain ⟨u, v, huv, rfl⟩ := (h.frames_iff a w hw q₀ (hpre a w hw _ hq)).1 hq₀
      refine ⟨u, v, huv, ?_⟩
      rw [Prod.map_apply, hdφ _ _ (h.mem_tube a hw), hdφ _ _ (h.mem_tube a hw), (hd a w hw).2,
        (hd a w hw).2, hz a w hw]
    · rintro ⟨u, v, huv, rfl⟩
      rw [← hf]
      refine ⟨(H.push a.1 (w, z a w) (u, fderiv ℝ (z a) w u),
          H.push a.1 (w, z a w) (v, fderiv ℝ (z a) w v)),
        (h.frames_iff a w hw _ rfl).2 ⟨u, v, huv, rfl⟩, ?_⟩
      rw [Prod.map_apply, hdφ _ _ (h.mem_tube a hw), hdφ _ _ (h.mem_tube a hw), (hd a w hw).2,
        (hd a w hw).2, hz a w hw]
  · rw [← hn]
    constructor
    · rintro ⟨x₀, hx₀, rfl⟩
      rw [(h.normal_iff a w hw x₀ (hpre a w hw _ hy)).1 hx₀, hdφ _ _ (h.mem_tube a hw),
        hz a w hw]
    · intro he
      refine ⟨H.push a.1 (w, z a w) (ν a w), (h.normal_iff a w hw _ rfl).2 rfl, ?_⟩
      rw [he, hdφ _ _ (h.mem_tube a hw), hz a w hw]

end HandleChart

end Lasagna

end
