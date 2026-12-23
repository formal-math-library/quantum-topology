/-
Births and deaths of circles in link cobordisms give births and deaths in plane diagrams.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.Cobordism.SweptIsotopy
import Canon.Published.LinkMovie.PlaneMovie
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Births of circles in link cobordisms and in plane diagrams

Let `E` be a link cobordism between two frames of a movie.  If `E` is the birth of a circle, then
the plane diagram of the last frame is the plane diagram of the first one after the birth of a
circle.  The orientation of `E` makes the strands outside the disc of the birth run in the same
directions in both diagrams.

## Main results

* `Published.Links.LinkMovie.isBirthIn_of_isBirthStep`: births of link cobordisms.
* `Published.Links.LinkMovie.isBirthIn_of_isDeathStep`: deaths of link cobordisms.
-/

open Diagram Knot
open scoped Manifold ContDiff Topology

namespace Published.Links.LinkMovie

section Cobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- If a link cobordism contains the whole cylinder over a component of its first link, then its
last link runs along this component in the direction of the first link. -/
theorem sameRay_deriv_of_forall_mem (E : LinkCobordism L₀ L₁) {i : Fin n₀} {j : Fin n₁} {s u : ℝ}
    (hmem : ∀ x t, (L₀ i x, t) ∈ E.carrier) (hu : L₁ j u = L₀ i s) :
    SameRay ℝ (deriv (L₁ j) u) (deriv (L₀ i) s) := by
  have hg := L₀.contDiff_cylinderMap i
  have hg' := L₁.contDiff_cylinderMap j
  have hi : ∀ q, Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (L₀ i q.1, q.2)) q) := by
    intro q
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [(L₀.hasFDerivAt_cylinderMap i q).fderiv] at hv
    have h1 : v.1 • deriv (L₀ i) q.1 = 0 := congrArg Prod.fst hv
    have h2 : v.2 = 0 := congrArg Prod.snd hv
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right (L₀.deriv_ne_zero i _)) h2
  -- the sign along the cylinder
  have hsign := decide_eq_decide.1 ((E.isLocallyConstant_sign hg (fun q => hmem q.1 q.2)
    hi).apply_eq_of_preconnectedSpace (s, 0) (s, 1))
  simp only [L₀.fderiv_cylinderMap_fst, L₀.fderiv_cylinderMap_snd] at hsign
  have hpos := hsign.1 (E.wedge_bottom_pos i s)
  have hpos' := E.wedge_top_pos j u
  rw [hu] at hpos'
  -- compare both cylinders with a parametrization of the surface
  obtain ⟨W, ξ, hξ, r, hr, hqr⟩ := E.exists_chart' (L₀ i s, 1) (hmem s 1)
  obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hg.differentiable (by simp) (s, 1))
    (Filter.Eventually.of_forall fun q => hmem q.1 q.2) hr hqr.symm
  obtain ⟨ε, hε, htop⟩ := E.top'
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, 1), (L₁ j q.1, q.2) ∈ E.carrier := by
    filter_upwards [continuous_snd.continuousAt.eventually_const_lt
      (show 1 - ε < ((u, 1) : ℝ × ℝ).2 by simpa using hε)] with q hq
    exact ((htop q.2 hq).1 _).2 (Set.mem_iUnion.2 ⟨j, q.1, rfl⟩)
  obtain ⟨m', hm'⟩ := hξ.exists_wedge_eq_mul (hg'.differentiable (by simp) (u, 1)) hev hr
    (by rw [hqr, ← hu])
  simp only [L₀.fderiv_cylinderMap_fst, L₀.fderiv_cylinderMap_snd] at hm
  simp only [L₁.fderiv_cylinderMap_fst, L₁.fderiv_cylinderMap_snd] at hm'
  have hP := hξ.wedge_pos hr
  rw [hqr] at hP
  rw [hm, mul_pos_iff_of_pos_right hP] at hpos
  rw [hm', mul_pos_iff_of_pos_right hP] at hpos'
  refine Or.inr (Or.inr ⟨m, m', hpos, hpos', ?_⟩)
  refine ext_inner_left ℝ fun v => ?_
  have key : ∀ a, wedge (collarCoframe v) (a, 0) (0, 1) = inner ℝ v a := fun a => by
    simp [wedge, collarCoframe]
  have h1 := hm (collarCoframe v)
  have h2 := hm' (collarCoframe v)
  rw [key] at h1 h2
  rw [inner_smul_right, inner_smul_right, h1, h2]
  ring

end Cobordism

/-- A horizontal circle of `ℝ³` is connected. -/
theorem isConnected_horizontalCircle (c : EuclideanSpace ℝ (Fin 2)) (h : ℝ) {a : ℝ} (ha : 0 < a) :
    IsConnected {x : EuclideanSpace ℝ (Fin 3) | x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = a} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, v 1, h] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hproj : ∀ v : EuclideanSpace ℝ (Fin 2), vertProj !₂[v 0, v 1, h] = v := fun v => by
    ext k
    fin_cases k <;> simp [vertProj]
  convert (isConnected_sphere hrank c (Real.sqrt_nonneg a)).image _ hcont.continuousOn
  ext x
  rw [Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨vertProj x, ?_, eq_of_vertProj_eq_of_apply_two_eq (hproj _) h1.symm⟩
    rw [mem_sphere_iff_norm, ← h2, Real.sqrt_sq (norm_nonneg _)]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [hproj, mem_sphere_iff_norm.1 hv, Real.sq_sqrt ha.le]

section Diagram

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A branch of the diagram of a link is an overcrossing exactly when a lower point of the link
has the same vertical projection. -/
theorem isOver_iff_exists_lt (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    D.IsOver i t ↔ ∃ x ∈ L.carrier, vertProj x = vertProj (L i t) ∧ x 2 < L i t 2 := by
  constructor
  · intro h
    obtain ⟨j, s, h1, h2⟩ := D.isOver_crossing h
    refine ⟨L j s, Set.mem_iUnion.2 ⟨j, s, rfl⟩, ?_, (hD.2 i j t s h1 h2).1 h⟩
    rw [← hD.1, ← hD.1, h1]
  · rintro ⟨x, hx, h1, h2⟩
    obtain ⟨j, s, rfl⟩ := Set.mem_iUnion.1 hx
    refine (hD.2 i j t s (by rw [hD.1, hD.1, h1]) ?_).2 h2
    rintro ⟨rfl, k, hk⟩
    rw [show t = s + k * (2 * Real.pi) by linarith, (L.periodic i).int_mul k s] at h2
    exact h2.false

/-- The velocity of a curve of the diagram of a link is the projection of the velocity of the
link. -/
theorem deriv_eq_vertProj (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    deriv (D i) t = vertProj (deriv (L i) t) := by
  rw [← deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
  exact congrArg (fun f => deriv f t) (funext (hD.1 i))

/-- If a link runs inside the vertical cylinder over a closed disc along a horizontal circle, then
its diagram has exactly one curve in the open disc, and this curve has no crossings. -/
theorem exists_circle_of_mem_iff (hD : D.IsProjectionOf L) {c : EuclideanSpace ℝ (Fin 2)}
    {r h a : ℝ} (hr : 0 < r) (ha : 0 < a) (har : a < r ^ 2)
    (hL : ∀ x ∈ vertCylinder (Metric.closedBall c r),
      (x ∈ L.carrier ↔ x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = a)) :
    ∃ k, (∀ j u, D j u ∈ Metric.ball c r ↔ j = k) ∧ ∀ u, D k u ∉ D.crossings := by
  have hcyl : ∀ i t, D i t ∈ Metric.closedBall c r → L i t 2 = h ∧ ‖D i t - c‖ ^ 2 = a := by
    intro i t hit
    rw [hD.1] at hit ⊢
    exact (hL (L i t) hit).1 (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  have hlt : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = a → ‖v‖ < r := fun v hv =>
    lt_of_pow_lt_pow_left₀ 2 hr.le (hv.trans_lt har)
  have hcirc := isConnected_horizontalCircle c h ha
  -- the circle is one component of the link
  have hsub : {x | x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = a} ⊆ L.carrier := fun x hx => by
    have hx' : vertProj x ∈ Metric.closedBall c r := mem_closedBall_iff_norm.2 (hlt _ hx.2).le
    exact (hL x hx').2 hx
  obtain ⟨k, hk⟩ := FinitePieces.exists_subset (C := fun i => Set.range (L i))
    (fun i => (L.isCompact_range i).isClosed) L.pairwise_disjoint_range hcirc hsub
  obtain ⟨x, hx⟩ := hcirc.nonempty
  obtain ⟨u₀, rfl⟩ := hk hx
  have hkin : ∀ u, D k u ∈ Metric.ball c r := by
    intro u
    by_contra hcon
    have hcont : Continuous fun t => ‖D k t - c‖ :=
      ((D.contDiff k).continuous.sub continuous_const).norm
    have h0 : ‖D k u₀ - c‖ ≤ r := by
      rw [hD.1]
      exact (hlt _ hx.2).le
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨u₀, h0⟩
      ⟨u, not_lt.1 fun h' => hcon (mem_ball_iff_norm.2 h')⟩
    exact (hlt _ (hcyl k v (mem_closedBall_iff_norm.2 hv.le)).2).ne hv
  refine ⟨k, fun j u => ⟨fun hj => ?_, ?_⟩, fun u => ?_⟩
  · have h1 := hcyl j u (Metric.ball_subset_closedBall hj)
    rw [hD.1] at h1
    obtain ⟨v, hv⟩ := hk h1
    exact (L.injective hv.symm).1
  · rintro rfl
    exact hkin u
  · rintro ⟨i, j, s, t, hs, ht, hst⟩
    have h1 := Metric.ball_subset_closedBall (hkin u)
    refine hst (L.injective (eq_of_vertProj_eq_of_apply_two_eq ?_ ?_))
    · rw [← hD.1, ← hD.1, hs, ht]
    · rw [(hcyl i s (hs ▸ h1)).1, (hcyl j t (ht ▸ h1)).1]

end Diagram

section Step

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- Let a link cobordism between two frames contain the whole cylinder over a component of the
first link, and let the two links have the same points over a point of this component.  Then the
two diagrams have the same point there, with the same direction, and a branch that passes over in
one of them passes over in the other. -/
theorem strand_eq_of_forall_mem {i : Fin F.n} {j : Fin G.n} {t u : ℝ}
    (hmem : ∀ x t, (F.link i x, t) ∈ E.carrier) (hu : G.link j u = F.link i t)
    (hover : ∀ x, vertProj x = vertProj (F.link i t) →
      (x ∈ G.link.carrier ↔ x ∈ F.link.carrier)) :
    G.diagram j u = F.diagram i t ∧
      SameRay ℝ (deriv (G.diagram j) u) (deriv (F.diagram i) t) ∧
        (G.diagram.IsOver j u ↔ F.diagram.IsOver i t) := by
  refine ⟨by rw [G.isProjectionOf.1, F.isProjectionOf.1, hu], ?_, ?_⟩
  · rw [deriv_eq_vertProj G.isProjectionOf, deriv_eq_vertProj F.isProjectionOf]
    exact (sameRay_deriv_of_forall_mem E hmem hu).map vertProjL.toLinearMap
  · rw [isOver_iff_exists_lt G.isProjectionOf, isOver_iff_exists_lt F.isProjectionOf, hu]
    exact exists_congr fun x => and_congr_left fun hx => hover x hx.1

/-- **Births of link cobordisms are births of plane diagrams.**  If a link cobordism between two
frames of a movie is the birth of a circle, `Knot.IsBirthStep`, then the diagram of the last frame
is the diagram of the first one after the birth of a circle in a disc,
`Published.LinkMovie.IsBirthIn`. -/
theorem isBirthIn_of_isBirthStep (hs : IsBirthStep F G E s) :
    ∃ c r, Published.LinkMovie.IsBirthIn c r F.diagram G.diagram := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hprof, -⟩ := hs
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρ := (hprof 1 h1).2 hτ1
  have hFmem : ∀ i t, F.link i t ∈ F.link.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  -- the first link does not meet the cylinder
  have hFout : ∀ i t, F.link i t ∉ vertCylinder (Metric.closedBall c r) := by
    intro i t hit
    have h2 := ((hin 0 h0 _ hit).1 ((E.mem_carrier_zero _).2 (hFmem i t))).2
    have h3 := (hprof 0 h0).1 hτ0
    rw [← h2] at h3
    exact (sq_nonneg _).not_gt h3
  -- outside the cylinder the last link has the same points
  have hGout : ∀ x, x ∉ vertCylinder (Metric.closedBall c r) →
      (x ∈ G.link.carrier ↔ x ∈ F.link.carrier) := fun x hx => by
    rw [← E.mem_carrier_one, hout 1 h1 x hx]
  have hGin : ∀ x ∈ vertCylinder (Metric.closedBall c r),
      (x ∈ G.link.carrier ↔ x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = ρ 1) := fun x hx => by
    rw [← E.mem_carrier_one, hin 1 h1 x hx]
  have hmem : ∀ i x t, (F.link i x, t) ∈ E.carrier := by
    intro i x t
    rcases lt_or_ge t 0 with ht | ht
    · obtain ⟨ε, hε, hbot⟩ := E.bottom'
      exact ((hbot t (ht.trans hε)).1 _).2 (hFmem i x)
    rcases le_or_gt t 1 with ht' | ht'
    · exact (hout t ⟨ht, ht'⟩ _ (hFout i x)).2 (hFmem i x)
    · obtain ⟨ε, hε, htop⟩ := E.top'
      exact ((htop t (by linarith)).1 _).2 ((hGout _ (hFout i x)).2 (hFmem i x))
  have hstrand := fun (i : Fin F.n) (t : ℝ) (j : Fin G.n) (u : ℝ) (hu : G.link j u = F.link i t) =>
    strand_eq_of_forall_mem (hmem i) hu fun x hx => hGout x fun hxc => hFout i t
      (show vertProj (F.link i t) ∈ Metric.closedBall c r from hx ▸ hxc)
  refine ⟨c, r, fun i t hit => hFout i t ?_,
    exists_circle_of_mem_iff G.isProjectionOf hr hρ.1 hρ.2 hGin, fun i t _ => ?_, fun j u hj => ?_⟩
  · show vertProj (F.link i t) ∈ Metric.closedBall c r
    rw [← F.isProjectionOf.1]
    exact hit
  · obtain ⟨j, u, hu⟩ := Set.mem_iUnion.1 ((hGout _ (hFout i t)).2 (hFmem i t))
    exact ⟨j, u, hstrand i t j u hu⟩
  · have hGmem : G.link j u ∈ G.link.carrier := Set.mem_iUnion.2 ⟨j, u, rfl⟩
    have hout' : G.link j u ∉ vertCylinder (Metric.closedBall c r) := fun h' => hj (by
      rw [G.isProjectionOf.1, mem_ball_iff_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hr.le (((hGin _ h').1 hGmem).2.trans_lt hρ.2))
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 ((hGout _ hout').1 hGmem)
    obtain ⟨h2, h3, h4⟩ := hstrand i t j u ht.symm
    exact ⟨i, t, h2.symm, h3.symm, h4.symm⟩

/-- **Deaths of link cobordisms are deaths of plane diagrams.**  If a link cobordism between two
frames of a movie is the death of a circle, `Knot.IsDeathStep`, then the diagram of the first
frame is the diagram of the last one after the birth of a circle in a disc,
`Published.LinkMovie.IsBirthIn`; read forwards, this circle dies. -/
theorem isBirthIn_of_isDeathStep (hs : IsDeathStep F G E s) :
    ∃ c r, Published.LinkMovie.IsBirthIn c r G.diagram F.diagram :=
  isBirthIn_of_isBirthStep hs.reverse

end Step

end Published.Links.LinkMovie
