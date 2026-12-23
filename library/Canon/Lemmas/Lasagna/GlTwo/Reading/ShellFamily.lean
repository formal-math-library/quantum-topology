/-
Families of readings of a shell.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Shell

/-!
# Families of readings of a shell

A shell over a cobordism is read through a moving time and a moving place in space, defined on an
open set above a moving cone point on the time axis that holds the cones of one width over it, once
each point that they send into the cobordism lies in these cones and is regular: either the
cobordism is a product near its time and the place moves freely at one height, or time and place
together move freely.

## Main definitions and results

* `Lasagna.GlTwo.productTimes S`: the times near which a cobordism is a product.
* `Lasagna.GlTwo.ShellMaps`: the data.
* `ShellMaps.reading`: the reading, with `ShellMaps.mem_surface_iff`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The times near which a cobordism is a product. -/
def productTimes {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) : Set ℝ :=
  {τ | ∃ δ > 0, ∀ s, |s - τ| < δ → ∀ x, (x, s) ∈ S.carrier ↔ (x, τ) ∈ S.carrier}

theorem isOpen_productTimes {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) :
    IsOpen (productTimes S) := by
  refine Metric.isOpen_iff.2 fun τ ⟨δ, hδ, h⟩ => ⟨δ / 2, half_pos hδ, fun τ' hτ' => ?_⟩
  rw [mem_ball, Real.dist_eq] at hτ'
  refine ⟨δ / 2, half_pos hδ, fun s hs x => ?_⟩
  rw [h s (by linarith [abs_sub_le s τ' τ]) x, h τ' (by linarith) x]

theorem zero_mem_productTimes {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) :
    (0 : ℝ) ∈ productTimes S := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact ⟨ε, hε, fun s hs x => ((h s (by linarith [le_abs_self (s - 0)])).1 x).trans
    ((h 0 hε).1 x).symm⟩

theorem one_mem_productTimes {L M : SpaceLink} (S : Knot.LinkCobordism L.2 M.2) :
    (1 : ℝ) ∈ productTimes S := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact ⟨ε, hε, fun s hs x => ((h s (by linarith [neg_abs_le (s - 1)])).1 x).trans
    ((h 1 (by linarith)).1 x).symm⟩

/-- The point of a shell of inner radius `r` over a place and a time. -/
def shellSpot (r : ℝ) (q : R3 × ℝ) : E4 := ((1 - q.2) * r + q.2) • (skyPoint q.1 : E4)

theorem contDiff_shellSpot (r : ℝ) : ContDiff ℝ ∞ (shellSpot r) :=
  (((contDiff_const.sub contDiff_snd).mul contDiff_const).add contDiff_snd).smul
    (contDiff_coe_skyPoint.comp contDiff_fst)

theorem fderiv_shellSpot (r : ℝ) (q v : R3 × ℝ) :
    fderiv ℝ (shellSpot r) q v = ((1 - r) * v.2) • (skyPoint q.1 : E4) +
      ((1 - q.2) * r + q.2) • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) q.1 v.1 := by
  have h1 : HasFDerivAt (fun q : R3 × ℝ => (1 - q.2) * r + q.2)
      ((1 - r) • ContinuousLinearMap.snd ℝ R3 ℝ) q :=
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_sub 1).mul_const r).add
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).congr_fderiv (by ext <;> simp; ring)
  have h : HasFDerivAt (shellSpot r) _ q := h1.smul
    ((contDiff_coe_skyPoint.differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
  rw [h.fderiv]
  simp [add_comm]

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2}

/-- Moving times and places that read a shell, above a moving cone point. -/
structure ShellMaps (h : IsShellOver E r S) where
  /-- The height of the cone point. -/
  depth : ℝ → ℝ
  /-- It moves smoothly. -/
  depth_contDiff' : ContDiff ℝ ∞ depth
  /-- The width of the cones. -/
  width : ℝ
  /-- It is positive. -/
  width_pos' : 0 < width
  /-- Where time and place are defined. -/
  dom : Set (ℝ × (R3 × ℝ))
  /-- An open set. -/
  isOpen_dom' : IsOpen dom
  /-- It is above the cone point. -/
  depth_lt' : ∀ q ∈ dom, depth q.1 < q.2.2
  /-- It holds the cones. -/
  mem_dom' : ∀ q : ℝ × (R3 × ℝ), depth q.1 < q.2.2 →
    ‖q.2.1‖ ≤ width * min (q.2.2 - depth q.1) 1 → q ∈ dom
  /-- The time. -/
  time : ℝ × (R3 × ℝ) → ℝ
  /-- The place. -/
  spot : ℝ × (R3 × ℝ) → R3
  /-- The time is smooth. -/
  time_contDiff' : ContDiffOn ℝ ∞ time dom
  /-- So is the place. -/
  spot_contDiff' : ContDiffOn ℝ ∞ spot dom
  /-- Times lie in the unit interval. -/
  time_mem' : ∀ q ∈ dom, time q ∈ Icc (0 : ℝ) 1
  /-- Only points of the cones go to the cobordism. -/
  mem_cone' : ∀ q ∈ dom, (spot q, time q) ∈ S.carrier →
    ‖q.2.1‖ ≤ width * min (q.2.2 - depth q.1) 1
  /-- These points are regular. -/
  regular' : ∀ q ∈ dom, (spot q, time q) ∈ S.carrier →
    (time q ∈ productTimes S ∧ Surjective fun a : R3 => fderiv ℝ spot q (0, (a, 0))) ∨
      Surjective fun v : R3 × ℝ => (fderiv ℝ spot q (0, v), fderiv ℝ time q (0, v))
  /-- The radius of the ball round the cone point. -/
  radius : ℝ → ℝ
  /-- It varies continuously. -/
  radius_continuous' : Continuous radius
  /-- It is positive. -/
  radius_pos' : ∀ u, 0 < radius u
  /-- It is at most `1`. -/
  radius_le' : ∀ u, radius u ≤ 1
  /-- The ball is at negative heights. -/
  depth_add_neg' : ∀ u, depth u + radius u < 0
  /-- How the inner sphere is seen from the cone point. -/
  input : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- These diffeomorphisms keep the orientation. -/
  input_preserves' : ∀ u,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (input u)
  /-- They move smoothly. -/
  input_contMDiff' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => input q.1 q.2
  /-- So do their inverses. -/
  input_symm_contMDiff' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : ℝ × S3 => (input q.1).symm q.2
  /-- Round the cone point the time rests and the place is seen in the direction from the point. -/
  germ' : ∀ q ∈ dom, dist q.2 ((0 : R3), depth q.1) < radius q.1 → time q = 0 ∧
    skyPoint (spot q) = input q.1 (skyPoint (slopeFrom (0, depth q.1) q.2))
  /-- The inner link is seen within the cones. -/
  input_mem' : ∀ u s, input u (skyPoint s) ∈ K.carrier → ‖s‖ ≤ width
  /-- How the outer sphere is seen from space. -/
  output : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3
  /-- These diffeomorphisms keep the orientation. -/
  output_preserves' : ∀ u,
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (output u)
  /-- They move smoothly. -/
  output_contMDiff' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => output q.1 q.2
  /-- So do their inverses. -/
  output_symm_contMDiff' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : ℝ × S3 => (output q.1).symm q.2
  /-- At nonnegative heights the time is over and the place is seen as the outer sphere. -/
  top' : ∀ q ∈ dom, 0 ≤ q.2.2 → time q = 1 ∧ skyPoint (spot q) = output q.1 (skyPoint q.2.1)
  /-- The outer link is seen within the cones. -/
  output_mem' : ∀ u x, output u (skyPoint x) ∈ T.carrier → ‖x‖ ≤ width * min (-depth u) 1

namespace ShellMaps

variable {h : IsShellOver E r S} (G : ShellMaps h)

/-- The map into the shell. -/
def toFun (q : ℝ × (R3 × ℝ)) : E4 := shellSpot r (G.spot q, G.time q)

theorem contDiffOn_toFun : ContDiffOn ℝ ∞ G.toFun G.dom :=
  (contDiff_shellSpot r).comp_contDiffOn (G.spot_contDiff'.prodMk G.time_contDiff')

/-- Its points on the surface are those that go to the cobordism. -/
theorem mem_surface_iff {q : ℝ × (R3 × ℝ)} (hq : q ∈ G.dom) :
    G.toFun q ∈ E.surface.carrier ↔ (G.spot q, G.time q) ∈ S.carrier :=
  h.smul_skyPoint_mem_iff (G.time_mem' q hq) _

omit G in
include h in
theorem shellSpot_mem_region {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : R3) :
    shellSpot r (x, τ) ∈ diagramRegion E := by
  have hn : ‖shellSpot r (x, τ)‖ = (1 - τ) * r + τ := by
    rw [shellSpot, norm_smul, Real.norm_of_nonneg (h.weight_pos hτ).le,
      mem_sphere_zero_iff_norm.1 (skyPoint _).2, mul_one]
  refine ⟨?_, fun hm => ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    nlinarith [h.radius_lt, hτ.2]
  · obtain ⟨⟨⟩, p, hp, hpe⟩ := mem_iUnion.1 hm
    rw [h.ball_eq p (ball_subset_closedBall hp)] at hpe
    rw [mem_ball_zero_iff] at hp
    rw [← hpe, norm_smul, Real.norm_of_nonneg h.radius_pos.le] at hn
    nlinarith [h.radius_pos, h.radius_lt, hτ.1]

omit G in
include h in
/-- At an inner time near which the cobordism is a product the equations vanish along the rays. -/
theorem fderiv_rest {x : R3} {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hp : τ ∈ productTimes S)
    {U : Set E4} {g : E4 → ℝ × ℝ} (hg : IsSurfaceEquation E.surface (diagramRegion E) U g)
    (hU : shellSpot r (x, τ) ∈ U) (hs : shellSpot r (x, τ) ∈ E.surface.carrier) :
    fderiv ℝ g (shellSpot r (x, τ)) ((1 - r) • (skyPoint x : E4)) = 0 := by
  obtain ⟨δ, hδ, hδc⟩ := hp
  have hc : ∀ᶠ s in 𝓝 τ, g (shellSpot r (x, s)) = 0 := by
    have hcont : Continuous fun s : ℝ => shellSpot r (x, s) :=
      (contDiff_shellSpot r).continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [Ioo_mem_nhds h0 h1, ball_mem_nhds τ hδ,
      hcont.continuousAt.preimage_mem_nhds (hg.isOpen.mem_nhds hU)] with s hs' hd hsU
    refine (hg.mem_iff _ ⟨hsU, shellSpot_mem_region (h := h) (Ioo_subset_Icc_self hs') x⟩).1 ?_
    rw [mem_ball, Real.dist_eq] at hd
    exact (h.smul_skyPoint_mem_iff (Ioo_subset_Icc_self hs') x).2
      ((hδc s hd x).2 ((h.smul_skyPoint_mem_iff ⟨h0.le, h1.le⟩ x).1 hs))
  have hd1 : HasFDerivAt g (fderiv ℝ g (shellSpot r (x, τ))) (shellSpot r (x, τ)) :=
    ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
  have hd2 : HasDerivAt (fun s : ℝ => shellSpot r (x, s))
      (fderiv ℝ (shellSpot r) (x, τ) (0, 1)) τ :=
    ((contDiff_shellSpot r).differentiable (by simp) (x, τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
  have := (hd1.comp_hasDerivAt τ hd2).unique ((hasDerivAt_const τ
    (0 : ℝ × ℝ)).congr_of_eventuallyEq hc)
  simpa [fderiv_shellSpot] using this

omit G in
include h in
/-- At a time near which the cobordism is a product the equations are onto on vectors along the
sphere. -/
theorem surjective_along {x : R3} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hp : τ ∈ productTimes S)
    {U : Set E4} {g : E4 → ℝ × ℝ} (hg : IsSurfaceEquation E.surface (diagramRegion E) U g)
    (hU : shellSpot r (x, τ) ∈ U) (hs : shellSpot r (x, τ) ∈ E.surface.carrier) :
    Surjective fun a : R3 => fderiv ℝ g (shellSpot r (x, τ))
      (fderiv ℝ (shellSpot r) (x, τ) (a, 0)) := by
  have key : ∀ a : R3, fderiv ℝ (shellSpot r) (x, τ) (a, 0) =
      ((1 - τ) * r + τ) • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a := fun a => by
    rw [fderiv_shellSpot]
    simp
  simp only [key]
  have hrest : ∀ {t : ℝ}, -1 < t → (t ≤ -21 / 32 ∨ -3 / 32 ≤ t) → shellScale t = 1 →
      shellTime t = τ → Surjective fun a : R3 => fderiv ℝ g (shellSpot r (x, τ))
        (((1 - τ) * r + τ) • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a) :=
    fun {t} ht hr hσ ht' => by
    have e : shellMap r (x, t) = shellSpot r (x, τ) := by simp [shellMap, shellSpot, hσ, ht']
    have h' := h.surjective_horizontal (z := (x, t)) ht hg (e ▸ hU) (e ▸ hs) hr
    simpa only [fderiv_shellMap_horizontal r (z := (x, t)) ht, hσ, ht', inv_one, one_smul, e]
      using h'
  rcases hτ.1.eq_or_lt with e | h0
  · exact hrest (t := -3 / 4) (by norm_num) (Or.inl (by norm_num)) (shellScale_of_ge le_rfl)
      ((shellTime_of_le (by norm_num)).trans e)
  rcases hτ.2.eq_or_lt with e | h1
  · exact hrest (t := 0) (by norm_num) (Or.inr (by norm_num)) (shellScale_of_ge (by norm_num))
      ((shellTime_of_ge (by norm_num)).trans e.symm)
  have hN := fderiv_rest (h := h) h0 h1 hp hg hU hs
  intro y
  obtain ⟨b, hb⟩ := hg.surjective _ hU hs y
  set N : E4 := (skyPoint x : E4)
  set W := (1 - τ) * r + τ
  have hW : W ≠ 0 := (h.weight_pos hτ).ne'
  have hNn : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint _).2
  obtain ⟨a, ha⟩ := exists_fderiv_skyPoint_eq x (v := W⁻¹ • (b - ⟪N, b⟫ • N)) (by
    simp [inner_sub_right, inner_smul_right, hNn, N])
  refine ⟨a, ?_⟩
  have hN' : fderiv ℝ g (shellSpot r (x, τ)) N = 0 := by
    rw [map_smul] at hN
    exact (smul_eq_zero.1 hN).resolve_left (sub_pos.2 h.radius_lt).ne'
  show fderiv ℝ g _ (W • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a) = y
  rw [ha, smul_inv_smul₀ hW, map_sub, map_smul, hN', smul_zero, sub_zero, hb]

/-- Time and place are transversal to the surface. -/
theorem surjective_fderiv_toFun {q : ℝ × (R3 × ℝ)} (hq : q ∈ G.dom)
    (hs : G.toFun q ∈ E.surface.carrier) {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation E.surface (diagramRegion E) U g) (hU : G.toFun q ∈ U) :
    Surjective fun v : R3 × ℝ => fderiv ℝ g (G.toFun q) (fderiv ℝ G.toFun q (0, v)) := by
  have hd : HasFDerivAt G.toFun ((fderiv ℝ (shellSpot r) (G.spot q, G.time q)).comp
      ((fderiv ℝ G.spot q).prod (fderiv ℝ G.time q))) q :=
    ((contDiff_shellSpot r).differentiable (by simp) _).hasFDerivAt.comp q
      (((G.spot_contDiff'.contDiffAt (G.isOpen_dom'.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt.prodMk
      ((G.time_contDiff'.contDiffAt (G.isOpen_dom'.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt)
  simp only [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  intro y
  rcases G.regular' q hq ((G.mem_surface_iff hq).1 hs) with ⟨hp, hsur⟩ | hsur
  · obtain ⟨a, ha⟩ := surjective_along (h := h) (G.time_mem' q hq) hp hg hU hs y
    -- at one height the time is invisible
    have hz0 : ∀ v : ℝ × (R3 × ℝ), fderiv ℝ g (G.toFun q) (fderiv ℝ (shellSpot r)
        (G.spot q, G.time q) (0, fderiv ℝ G.time q v)) = 0 := fun v => by
      rcases eq_or_lt_of_le (G.time_mem' q hq).1 with e | h0
      · have hmin : IsLocalMin G.time q := eventually_of_mem (G.isOpen_dom'.mem_nhds hq)
          fun w hw => e.symm.le.trans (G.time_mem' w hw).1
        simp [hmin.fderiv_eq_zero, ← Prod.zero_eq_mk]
      rcases eq_or_lt_of_le (G.time_mem' q hq).2 with e | h1
      · have hmax : IsLocalMax G.time q := eventually_of_mem (G.isOpen_dom'.mem_nhds hq)
          fun w hw => (G.time_mem' w hw).2.trans e.symm.le
        simp [hmax.fderiv_eq_zero, ← Prod.zero_eq_mk]
      rw [fderiv_shellSpot]
      simp only [map_zero, smul_zero, add_zero]
      rw [mul_comm, ← smul_smul, map_smul,
        show fderiv ℝ g (G.toFun q) _ = 0 from fderiv_rest (h := h) h0 h1 hp hg hU hs, smul_zero]
    obtain ⟨b, hb⟩ := hsur a
    refine ⟨(b, 0), ?_⟩
    simp only at hb
    show fderiv ℝ g (G.toFun q) (fderiv ℝ (shellSpot r) (G.spot q, G.time q)
      (fderiv ℝ G.spot q (0, (b, 0)), fderiv ℝ G.time q (0, (b, 0)))) = y
    rw [hb, show ((a, fderiv ℝ G.time q (0, (b, 0))) : R3 × ℝ) =
      (a, 0) + (0, fderiv ℝ G.time q (0, (b, 0))) by simp, map_add, map_add, hz0, add_zero]
    exact ha
  · obtain ⟨b, hb⟩ := hg.surjective _ hU hs y
    set x := G.spot q
    set N : E4 := (skyPoint x : E4)
    set W := (1 - G.time q) * r + G.time q
    have hW : W ≠ 0 := (h.weight_pos (G.time_mem' q hq)).ne'
    have hN : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint _).2
    obtain ⟨a, ha⟩ := exists_fderiv_skyPoint_eq x (v := W⁻¹ • (b - ⟪N, b⟫ • N)) (by
      simp [inner_sub_right, inner_smul_right, hN, N])
    obtain ⟨v, hv⟩ := hsur (a, ⟪N, b⟫ / (1 - r))
    refine ⟨v, ?_⟩
    show fderiv ℝ g (G.toFun q) (fderiv ℝ (shellSpot r) (x, G.time q) _) = y
    simp only at hv
    rw [hv, fderiv_shellSpot, ha, smul_inv_smul₀ hW,
      mul_div_cancel₀ _ (sub_pos.2 h.radius_lt).ne', add_sub_cancel, hb]

theorem norm_spot_le {q : ℝ × (R3 × ℝ)} (hq : q ∈ G.dom) (hs : G.toFun q ∈ E.surface.carrier) :
    ‖q.2.1‖ ≤ G.width * min (q.2.2 - G.depth q.1) 1 :=
  G.mem_cone' q hq ((G.mem_surface_iff hq).1 hs)

/-- With the cone points the preimage of the surface is closed. -/
theorem isClosed_preimage : IsClosed ({q | q ∈ G.dom ∧ G.toFun q ∈ E.surface.carrier} ∪
    {q | q.2 = ((0 : R3), G.depth q.1)}) := by
  have hd : Continuous fun q : ℝ × (R3 × ℝ) => G.depth q.1 :=
    G.depth_contDiff'.continuous.comp continuous_fst
  have hF : IsClosed {q : ℝ × (R3 × ℝ) |
      G.depth q.1 ≤ q.2.2 ∧ ‖q.2.1‖ ≤ G.width * min (q.2.2 - G.depth q.1) 1} :=
    (isClosed_le hd continuous_snd.snd).inter (isClosed_le continuous_snd.fst.norm
      (continuous_const.mul ((continuous_snd.snd.sub hd).min continuous_const)))
  refine isClosed_of_closure_subset ?_
  rw [closure_union, (isClosed_eq continuous_snd (continuous_const.prodMk hd)).closure_eq]
  refine union_subset (fun q hq => ?_) subset_union_right
  obtain ⟨h1, h2⟩ := closure_minimal (fun q hq => show q ∈ {q : ℝ × (R3 × ℝ) |
    G.depth q.1 ≤ q.2.2 ∧ ‖q.2.1‖ ≤ G.width * min (q.2.2 - G.depth q.1) 1} from
      ⟨(G.depth_lt' q hq.1).le, G.norm_spot_le hq.1 hq.2⟩) hF hq
  rcases h1.eq_or_lt with e | hlt
  · rw [← e, sub_self, min_eq_left zero_le_one, mul_zero] at h2
    exact Or.inr (Prod.ext (norm_le_zero_iff.1 h2) e.symm)
  · have hm := G.mem_dom' q hlt h2
    refine Or.inl ⟨hm, h.isClosed_carrier.closure_subset_iff.2 ?_ (mem_closure_image
      (G.contDiffOn_toFun.continuousOn.continuousAt (G.isOpen_dom'.mem_nhds hm)) hq)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2

/-- **The reading of the shell through moving times and places.** -/
def reading : Reading ℝ E where
  dom := G.dom
  isOpen_dom' := G.isOpen_dom'
  toFun := G.toFun
  contDiffOn' := G.contDiffOn_toFun
  mem_region' q hq := shellSpot_mem_region (h := h) (G.time_mem' q hq) _
  transversal' _ hq hs _ _ hg hU := G.surjective_fderiv_toFun hq hs hg hU
  centre _ u := (0, G.depth u)
  centre_contDiff' _ := contDiff_const.prodMk G.depth_contDiff'
  eta := G.radius
  eta_continuous' := G.radius_continuous'
  eta_pos' := G.radius_pos'
  separated' _ i j hij := absurd (Subsingleton.elim i j) hij
  centre_add_neg' u _ := G.depth_add_neg' u
  tilt _ := (1 + G.width)⁻¹
  tilt_contDiff' := contDiff_const
  tilt_pos' _ := inv_pos.2 (by linarith [G.width_pos'])
  ne_centre' q hq _ _ e := (G.depth_lt' q hq).ne' (congrArg Prod.snd e)
  isClosed' := by
    convert G.isClosed_preimage using 2
    exact Set.ext fun q => ⟨fun ⟨_, e⟩ => e, fun e => ⟨(), e⟩⟩
  bounded' u₀ := by
    refine ⟨{u | G.depth u₀ - 1 < G.depth u}, (isOpen_lt continuous_const
      G.depth_contDiff'.continuous).mem_nhds (by simp),
        ⟨G.depth u₀ - 1, fun u hu t ht x hx _ => ?_⟩,
        fun _ => ⟨G.width, fun u _ t _ x hx hs => ?_⟩⟩
    · linarith [G.depth_lt' _ hx, show G.depth u₀ - 1 < G.depth u from hu]
    · exact (G.norm_spot_le hx hs).trans
        (mul_le_of_le_one_right G.width_pos'.le (min_le_right _ _))
  above' u _ z hz hs _ := by
    have hδ : 0 < z.2 - G.depth u := sub_pos.2 (G.depth_lt' _ hz)
    rw [inv_mul_le_iff₀ (by linarith [G.width_pos']), Prod.dist_eq, dist_zero_right, Real.dist_eq,
      abs_of_pos hδ]
    refine max_le ((G.norm_spot_le hz hs).trans ?_) ?_
    · show G.width * min (z.2 - G.depth u) 1 ≤ _
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left (z.2 - G.depth u) 1) G.width_pos'.le]
    · nlinarith [G.width_pos']
  input _ := G.input
  input_preserves' _ := G.input_preserves'
  input_contMDiff' _ := G.input_contMDiff'
  input_symm_contMDiff' _ := G.input_symm_contMDiff'
  mem_germ' u _ z hd := by
    constructor
    · rintro ⟨hz, hs⟩
      obtain ⟨ht, hsky⟩ := G.germ' (u, z) hz hd
      refine ⟨G.depth_lt' _ hz, hsky ▸ (h.skyPoint_mem_inner_iff _).2 ?_⟩
      obtain ⟨ε, hε, hb⟩ := S.bottom'
      have hm := (G.mem_surface_iff hz).1 hs
      rwa [ht, (hb 0 hε).1] at hm
    · rintro ⟨ht, hK⟩
      have hw := G.input_mem' u _ hK
      have hδ : z.2 - G.depth u ≤ 1 := by
        have := (le_max_right _ _).trans_lt (show max _ (dist z.2 (G.depth u)) < _ from hd)
        rw [Real.dist_eq] at this
        linarith [le_abs_self (z.2 - G.depth u), G.radius_le' u]
      have hm : (u, z) ∈ G.dom := G.mem_dom' _ ht (by
        simp only [slopeFrom, sub_zero, norm_smul, norm_inv] at hw
        rw [Real.norm_of_nonneg (sub_pos.2 ht).le, inv_mul_le_iff₀ (sub_pos.2 ht)] at hw
        rw [min_eq_left hδ]
        linarith)
      obtain ⟨h0, hsky⟩ := G.germ' (u, z) hm hd
      refine ⟨hm, (G.mem_surface_iff hm).2 ?_⟩
      obtain ⟨ε, hε, hb⟩ := S.bottom'
      rw [h0, (hb 0 hε).1]
      exact (h.skyPoint_mem_inner_iff _).1 (hsky ▸ hK)
  germ' u _ z hd hz _ := by
    have h1 : ∀ᶠ q : ℝ × (R3 × ℝ) in 𝓝 (u, z), dist q.2 ((0 : R3), G.depth q.1) < G.radius q.1 :=
      (continuous_snd.dist (continuous_const.prodMk (G.depth_contDiff'.continuous.comp
        continuous_fst))).continuousAt.eventually_lt
          (G.radius_continuous'.comp continuous_fst).continuousAt hd
    filter_upwards [G.isOpen_dom'.mem_nhds hz, h1] with q hq hq'
    obtain ⟨h0, hsky⟩ := G.germ' q hq hq'
    show shellSpot r (G.spot q, G.time q) = _
    rw [shellSpot, h0, hsky, show (E.ball ()).sphereMap _ = r • _ from
      h.ball_eq _ (sphere_subset_closedBall (Subtype.prop _))]
    ring_nf
  output := G.output
  output_preserves' := G.output_preserves'
  output_contMDiff' := G.output_contMDiff'
  output_symm_contMDiff' := G.output_symm_contMDiff'
  mem_top' u z hz := by
    constructor
    · rintro ⟨hm, hs⟩
      obtain ⟨h1, hsky⟩ := G.top' (u, z) hm hz
      refine hsky ▸ (h.skyPoint_mem_outer_iff _).2 ?_
      obtain ⟨ε, hε, hb⟩ := S.top'
      have := (G.mem_surface_iff hm).1 hs
      rwa [h1, (hb 1 (by linarith)).1] at this
    · intro hT
      have hc : G.depth u < 0 := by linarith [G.depth_add_neg' u, G.radius_pos' u]
      have hm : (u, z) ∈ G.dom := G.mem_dom' _ (show G.depth u < z.2 by linarith)
        ((G.output_mem' u z.1 hT).trans (mul_le_mul_of_nonneg_left
          (min_le_min (show -G.depth u ≤ z.2 - G.depth u by linarith) le_rfl) G.width_pos'.le))
      obtain ⟨h1, hsky⟩ := G.top' (u, z) hm hz
      refine ⟨hm, (G.mem_surface_iff hm).2 ?_⟩
      obtain ⟨ε, hε, hb⟩ := S.top'
      rw [h1, (hb 1 (by linarith)).1]
      exact (h.skyPoint_mem_outer_iff _).1 (hsky ▸ hT)
  top' u z hz hm _ := by
    filter_upwards [G.isOpen_dom'.mem_nhds hm,
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds
        (show (u, z) ∈ {q : ℝ × (R3 × ℝ) | 0 < q.2.2} from hz)] with q hq hq'
    obtain ⟨h1, hsky⟩ := G.top' q hq (le_of_lt hq')
    show shellSpot r (G.spot q, G.time q) = _
    rw [shellSpot, h1, hsky]
    simp [Ball.standard, Ball.sphereMap]

end ShellMaps

end Lasagna.GlTwo

end
