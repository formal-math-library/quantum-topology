/-
Lasagna diagrams put in the shell by a chart of the ball.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.Collar
import Canon.Lemmas.FurtherTheory.TreeChart.Moved
import Canon.Lemmas.FurtherTheory.TreeChart.Squeezed
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Radial diagrams

A chart that makes `ℝ³ × [0, 1]` of what is left of a lasagna diagram outside a tree is
straightened to the shell `1/2 ≤ ‖v‖ ≤ 1`.  So the value of the diagram is that of one whose
surface is a cobordism put in this shell and whose balls lie inside, each touching a smaller sphere
from inside along a cap; segments join the links in these caps to the shell.

## Main results

* `FurtherTheory.TreeChart.exists_radialDiagram`: the straightened diagram.
-/

open Set Function Filter Metric Knot FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

/-! ### Changes of heights -/

/-- A smooth change of heights takes a height below `0` to `0` and fixes those from `ε` on. -/
private theorem exists_heights {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (χ : ℝ → ℝ), 0 < δ ∧ δ < 1 / 2 ∧ ContDiff ℝ ∞ χ ∧ (∀ t, 0 < deriv χ t) ∧
      χ (-δ) = 0 ∧ ∀ t, ε ≤ t → χ t = t := by
  let g : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hg : ContDiff ℝ ∞ g := g.contDiff
  obtain ⟨C, hC⟩ := g.hasCompactSupport.deriv.exists_bound_of_continuous
    (hg.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨δ, hδ, h1, h2, h3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ δ ≤ ε / 2 ∧ δ * C < 1 := by
    refine ⟨min (min (1 / 4) (ε / 2)) (1 / (C + 1)), by positivity, ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hC0).trans_lt ?_
      rw [one_div, inv_mul_lt_iff₀ (by linarith)]
      linarith
  refine ⟨δ, fun t => t + δ * g t, hδ, h1, contDiff_id.add (contDiff_const.mul hg), fun t => ?_, ?_,
    fun t ht => ?_⟩
  · have hd : HasDerivAt (fun t => t + δ * g t) (1 + δ * deriv g t) t :=
      (hasDerivAt_id t).add ((hg.differentiable (by simp) t).hasDerivAt.const_mul δ)
    rw [hd.deriv]
    have := (abs_le.1 (hC t)).1
    nlinarith
  · have : g (-δ) = 1 := g.one_of_mem_closedBall (by
      rwa [mem_closedBall_zero_iff, norm_neg, Real.norm_of_nonneg hδ.le])
    simp [this]
  · have : g t = 0 := g.zero_of_le_dist (by
      rwa [dist_zero_right, Real.norm_of_nonneg (hε.le.trans ht)])
    simp [this]

/-- The derivative of a change of heights. -/
private theorem hasFDerivAt_heights {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (q : R3 × ℝ) :
    HasFDerivAt (fun q : R3 × ℝ => (q.1, χ q.2)) ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
      (deriv χ q.2 • ContinuousLinearMap.snd ℝ R3 ℝ)) q :=
  hasFDerivAt_fst.prodMk
    ((hχ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)

/-- A chart of the heights from `c` to `1`, seen at the heights from `0` to `1`. -/
private theorem isCollarChart_heights {Q : Set R3} (hQ : IsCompact Q) {Φ : R3 × ℝ → R4}
    (hΦ : ContDiff ℝ ∞ Φ) {c : ℝ} (hi : InjOn Φ {q | c ≤ q.2 ∧ q.2 ≤ 1})
    (hb : ∀ q, c ≤ q.2 → q.2 ≤ 1 → Injective (fderiv ℝ Φ q)) (h1 : ∀ x, ‖Φ (x, 1)‖ = 1)
    (hlt : ∀ q, c ≤ q.2 → q.2 < 1 → ‖Φ q‖ < 1) {δ : ℝ} (hδ : 0 < δ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, 0 < deriv χ t) (hχ0 : χ (-δ) = c) (hχ1 : χ 1 = 1) :
    IsCollarChart Q univ fun q => Φ (q.1, χ ((1 + δ) * q.2 - δ)) := by
  set ρ : ℝ → ℝ := fun t => χ ((1 + δ) * t - δ)
  have hρ : ContDiff ℝ ∞ ρ := hχ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hρ' : ∀ t, 0 < deriv ρ t := fun t => by
    have h : HasDerivAt ρ _ t := (hχ.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul (1 + δ)).sub_const δ)
    rw [h.deriv]
    exact mul_pos (hχ' _) (by linarith)
  have hm : StrictMono ρ := strictMono_of_deriv_pos hρ'
  have hρ0 : ρ 0 = c := by simp [ρ, hχ0]
  have hρ1 : ρ 1 = 1 := by simp [ρ, hχ1]
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ρ t ∧ ρ t ≤ 1 := fun t ht =>
    ⟨hρ0 ▸ hm.monotone ht.1, hρ1 ▸ hm.monotone ht.2⟩
  refine ⟨hQ, isOpen_univ, subset_univ _,
    (hΦ.comp (contDiff_fst.prodMk (hρ.comp contDiff_snd))).contDiffOn, fun q hq q' hq' h => ?_,
    fun q hq => ?_, fun x _ => ?_, fun x _ t ht => ?_⟩
  · have e := Prod.ext_iff.1 (hi (hI q.2 hq.2) (hI q'.2 hq'.2) h)
    exact Prod.ext e.1 (hm.injective e.2)
  · have hd : HasFDerivAt (fun q : R3 × ℝ => Φ (q.1, ρ q.2)) _ q :=
      (hΦ.differentiable (by simp) _).hasFDerivAt.comp q (hasFDerivAt_heights hρ q)
    rw [hd.fderiv]
    have hinj : Injective ((fderiv ℝ Φ (q.1, ρ q.2)).comp ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
        (deriv ρ q.2 • ContinuousLinearMap.snd ℝ R3 ℝ))) := fun v w e => by
      have e' := Prod.ext_iff.1 (hb _ (hI q.2 hq.2).1 (hI q.2 hq.2).2 e)
      exact Prod.ext e'.1 (mul_left_cancel₀ (hρ' q.2).ne' e'.2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  · simpa [hχ1] using h1 x
  · exact hlt _ (hI t ⟨ht.1, ht.2.le⟩).1 ((hm ht.2).trans_eq hρ1)

/-- A chart of the ball is straightened to the shell, on a longer interval of heights. -/
private theorem exists_straightened {Q : Set R3} (hQ : IsCompact Q) {Φ : R3 × ℝ → R4}
    (hΦ : ContDiff ℝ ∞ Φ) (hi : InjOn Φ {q | 0 ≤ q.2 ∧ q.2 ≤ 1})
    (hb : ∀ q, 0 ≤ q.2 → q.2 ≤ 1 → Bijective (fderiv ℝ Φ q)) (h1 : ∀ x, Φ (x, 1) = stereoInv x)
    (hlt : ∀ q, 0 ≤ q.2 → q.2 < 1 → Φ q ∈ ball 0 1) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : ∀ t, 0 < deriv χ t) (hχ0 : χ (-δ) = 0)
    (hχ1 : χ 1 = 1) :
    ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily univ Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
      ∀ x ∈ Q, ∀ t ∈ Icc (-δ) 1, ∀ᶠ q in 𝓝 (x, t), Θ 1 (Φ (q.1, χ q.2)) = radialPoint q := by
  have hrad : IsCollarChart Q univ fun q => radialPoint (q.1, (1 + δ) * q.2 - δ) :=
    isCollarChart_heights hQ contDiff_radialPoint (c := -δ)
      (fun q hq q' hq' => injOn_radialPoint (show -1 < q.2 by linarith [hq.1])
        (show -1 < q'.2 by linarith [hq'.1]))
      (fun q h _ => injective_fderiv_radialPoint (by linarith)) (fun x => by simp [radialPoint])
      (fun q h h' => by rw [norm_radialPoint] <;> linarith) hδ contDiff_id (fun t => by simp) rfl
      rfl
  obtain ⟨Θ, hΘ, hfix, hag⟩ := (isCollarChart_heights hQ hΦ hi (fun q h h' => (hb q h h').1)
    (fun x => by simp [h1]) (fun q h h' => mem_ball_zero_iff.1 (hlt q h h')) hδ hχ hχ' hχ0
    hχ1).exists_supportedFamily hrad (Eventually.of_forall fun x => by simp [hχ1, h1, radialPoint])
  refine ⟨Θ, hΘ, hfix, fun x hx t ht => ?_⟩
  have hδ1 : 0 < 1 + δ := by linarith
  have hc : Continuous fun q : R3 × ℝ => (q.1, (q.2 + δ) / (1 + δ)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hag
    (x, (t + δ) / (1 + δ)) ⟨hx, div_nonneg (by linarith [ht.1]) hδ1.le,
      (div_le_one hδ1).2 (by linarith [ht.2])⟩)] with q hq
  rwa [mul_div_cancel₀ _ hδ1.ne', add_sub_cancel_right] at hq

/-- A compact part of a convex open set lies in a compact convex part. -/
private theorem exists_convex {C U : Set Space} (hC : IsCompact C) (hU : IsOpen U)
    (hv : Convex ℝ U) (hn : U.Nonempty) (hCU : C ⊆ U) :
    ∃ K ⊆ U, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ C ⊆ K := by
  obtain ⟨z, hz⟩ := hn
  choose! F hF hFU using fun x (hx : x ∈ U) =>
    Convex.exists_subset_interior_convexHull_finset_of_isCompact (convex_singleton x)
      isCompact_singleton (hU.mem_nhdsSet.2 (singleton_subset_iff.2 hx))
  obtain ⟨t, ht, hCt⟩ := (hC.insert z).elim_nhds_subcover (fun x => convexHull ℝ (F x : Set Space))
    fun x hx => mem_interior_iff_mem_nhds.1 (hF x (insert_subset hz hCU hx) rfl)
  have hK : insert z C ⊆ convexHull ℝ (⋃ x ∈ t, (F x : Set Space)) := hCt.trans
    (iUnion₂_subset fun x hx => convexHull_mono (subset_iUnion₂_of_subset x hx subset_rfl))
  exact ⟨_, convexHull_min (iUnion₂_subset fun x hx => (subset_convexHull ℝ _).trans
      (hFU x (insert_subset hz hCU (ht x hx)))) hv,
    (t.finite_toSet.biUnion fun x _ => (F x).finite_toSet).isCompact_convexHull ℝ,
    convex_convexHull ℝ _, ⟨z, hK (mem_insert _ _)⟩, (subset_insert _ _).trans hK⟩

/-! ### The cylinder below a cobordism -/

variable {m m' : ℕ} {M : Link (𝓡 3) Space m} {M' : Link (𝓡 3) Space m'} {S : LinkCobordism M M'}

/-- A cobordism is a cylinder at low heights, so changes of these heights keep it, with its
orientation. -/
private theorem exists_heights_cobordism (S : LinkCobordism M M') :
    ∃ (δ : ℝ) (χ : ℝ → ℝ), 0 < δ ∧ δ < 1 / 2 ∧ ContDiff ℝ ∞ χ ∧ (∀ t, 0 < deriv χ t) ∧
      χ (-δ) = 0 ∧ χ 1 = 1 ∧ (∀ x t, (x, χ t) ∈ S.carrier ↔ (x, t) ∈ S.carrier) ∧
      ∀ q ∈ S.carrier, ∀ u v : Space × ℝ,
        0 < Knot.wedge (S.coframe (q.1, χ q.2)) (u.1, deriv χ q.2 * u.2) (v.1, deriv χ q.2 * v.2) →
          0 < Knot.wedge (S.coframe q) u v := by
  obtain ⟨ε, hε, hS⟩ := S.bottom'
  obtain ⟨δ, χ, hδ, hδ', hχ, hχ', h0, hid⟩ := exists_heights (ε := min (ε / 2) 1) (by positivity)
  have hhigh : ∀ t, ε ≤ t → χ t = t := fun t ht => hid t ((min_le_left _ _).trans (by linarith))
  have hlow : ∀ t < ε, χ t < ε := fun t ht =>
    (strictMono_of_deriv_pos hχ' ht).trans_eq (hhigh ε le_rfl)
  refine ⟨δ, χ, hδ, hδ', hχ, hχ', h0, hid 1 (min_le_right _ _), fun x t => ?_, fun q hq u v h => ?_⟩
  · rcases lt_or_ge t ε with ht | ht
    · rw [(hS t ht).1, (hS _ (hlow t ht)).1]
    · rw [hhigh t ht]
  · rcases lt_or_ge q.2 ε with ht | ht
    · obtain ⟨i, s, e⟩ := Link.mem_carrier.1 (((hS _ ht).1 q.1).1 hq)
      have h1 := (hS _ ht).2 i s
      have h2 := (hS _ (hlow _ ht)).2 i s
      rw [e] at h1 h2
      rw [h2] at h
      rw [show S.coframe q = _ from h1]
      simp only [Knot.wedge, collarCoframe, ContinuousLinearMap.coprod_apply,
        zero_apply, add_zero, zero_add, ContinuousLinearMap.id_apply] at h ⊢
      have := hχ' q.2
      by_contra hle
      nlinarith
    · have hd : χ =ᶠ[𝓝 q.2] id := by
        filter_upwards [lt_mem_nhds (show min (ε / 2) 1 < q.2 from
          (min_le_left _ _).trans_lt (by linarith))] with t ht using hid t ht.le
      rwa [hhigh _ ht, hd.deriv_eq, deriv_id, one_mul, one_mul] at h

/-- A surface that a chart makes of a cobordism keeps its orientation in the shell. -/
private theorem orientsShell_image {F : Set (TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4)}
    {Φ : Space × ℝ → R4} (hΦ : ContDiff ℝ ∞ Φ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {θ : R4 → R4}
    (hθ : ContDiff ℝ ∞ θ) (hθi : Injective θ) (hθ' : ∀ x, Injective (fderiv ℝ θ x))
    (hrad : ∀ q ∈ S.surface, ∀ᶠ p in 𝓝 q, θ (Φ (p.1, χ p.2)) = radialPoint p)
    (hF : ∀ q ∈ S.surface, ∀ u v : Space × ℝ,
      ((⟨Φ (q.1, χ q.2), fderiv ℝ Φ (q.1, χ q.2) (u.1, deriv χ q.2 * u.2)⟩,
        ⟨Φ (q.1, χ q.2), fderiv ℝ Φ (q.1, χ q.2) (v.1, deriv χ q.2 * v.2)⟩) :
          TangentBundle (𝓡 4) R4 × TangentBundle (𝓡 4) R4) ∈ F → 0 < Knot.wedge (S.coframe q) v u) :
    OrientsShell (Prod.map (tangentMap (𝓡 4) (𝓡 4) θ) (tangentMap (𝓡 4) (𝓡 4) θ) '' F) S := by
  rintro q hq u v ⟨⟨P, P'⟩, hP, e⟩
  have hd : HasFDerivAt radialPoint ((fderiv ℝ θ (Φ (q.1, χ q.2))).comp
      ((fderiv ℝ Φ (q.1, χ q.2)).comp ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
        (deriv χ q.2 • ContinuousLinearMap.snd ℝ R3 ℝ)))) q :=
    ((hθ.differentiable (by simp) _).hasFDerivAt.comp q ((hΦ.differentiable (by simp)
      _).hasFDerivAt.comp q (hasFDerivAt_heights hχ q))).congr_of_eventuallyEq
      ((hrad q hq).mono fun _ h => h.symm)
  have hT : ∀ (w : Space × ℝ) (P : TangentBundle (𝓡 4) R4), tangentMap (𝓡 4) (𝓡 4) θ P =
      ⟨radialPoint q, fderiv ℝ radialPoint q w⟩ →
        P = ⟨Φ (q.1, χ q.2), fderiv ℝ Φ (q.1, χ q.2) (w.1, deriv χ q.2 * w.2)⟩ := by
    rintro w ⟨y, z⟩ e
    have e1 := congrArg (fun P : TangentBundle (𝓡 4) R4 => (P.1 : R4)) e
    have e2 := congrArg (fun P : TangentBundle (𝓡 4) R4 => (P.2 : R4)) e
    obtain rfl : y = Φ (q.1, χ q.2) := hθi (e1.trans (hrad q hq).self_of_nhds.symm)
    simp only [tangentMap, mfderiv_eq_fderiv, hd.fderiv] at e2
    exact congrArg _ (hθ' _ e2)
  rw [Prod.map_apply, Prod.mk.injEq] at e
  rw [hT u P e.1, hT v P' e.2] at hP
  exact hF q hq u v hP

/-! ### The straightened diagram -/

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Diagrams are made radial.**  When a chart makes a cobordism of a diagram cut open along a
tree, the diagram has the value of one whose surface is this cobordism put in the shell, together
with the segments from its balls to the shell; the balls lie in the half ball and touch a smaller
sphere along caps around their links. -/
theorem exists_radialDiagram (A : Theory.{0} k N) {n : ℕ} {L : Fin n → SphereLink}
    {T : SphereLink} (D : Lasagna.Diagram L T) {X : Fin n → DrawnLink}
    (hX : ∀ i, IsVerticalLink (L i) (X i).link) {Φ : Space × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : IsTreeChart D X (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞) Φ)
    (hM : M.carrier = ⋃ i, (X i).link.carrier) (hS : IsCobordismIn D Φ S) :
    ∃ (D' : Lasagna.Diagram L T) (K : Fin n → Set Space) (a : ℝ), 1 / 4 < a ∧ a < 1 / 2 ∧
      (∀ i, IsCompact (K i) ∧ Convex ℝ (K i) ∧ (K i).Nonempty ∧ (X i).link.carrier ⊆ K i) ∧
      (∀ i j, i < j → ∀ x ∈ K i, ∀ y ∈ K j, x 0 < y 0) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (K i),
        (D'.ball i).sphereMap (stereoInv x) = a • (stereoInv x : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ i, (D'.ball i).image ⊆ ball 0 (1 / 2)) ∧
      D'.surface.carrier = radialPoint '' S.surface ∪
        {y | ∃ i, ∃ p ∈ (L i).carrier, ∃ t ∈ Icc a (1 / 2),
          y = t • (p : EuclideanSpace ℝ (Fin 4))} ∧
      OrientsShell D'.surface.frames S ∧
      ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain ⟨δ, χ, hδ, hδ', hχ, hχ', hχ0, hχ1, hχS, hχw⟩ := exists_heights_cobordism S
  obtain ⟨hΦs, hΦi, hΦb, hΦ1, hΦlt, -, U, hU, hUlt⟩ := hΦ
  have hm : StrictMono χ := strictMono_of_deriv_pos hχ'
  have hL : ∀ i, (L i).carrier = stereoInv '' (X i).link.carrier := fun i =>
    KhovanovStudies.LasagnaOne.carrier_eq_image (hX i)
  choose K hKU hKc hKv hKn hLK using fun i => exists_convex (X i).link.isCompact_carrier
    (hU i).1 (hU i).2.1 (hU i).2.2.1 (hU i).2.2.2.1
  have hmem : ∀ x, ∀ t ∈ Icc (-δ) 1, (x, t) ∈ S.carrier → (x, χ t) ∈ S.surface := fun x t ht h =>
    ⟨(hχS x t).2 h, hχ0 ▸ hm.monotone ht.1, hχ1 ▸ hm.monotone ht.2⟩
  -- the chart is straightened
  set Q : Set Space := Prod.fst '' S.surface ∪ ⋃ i, K i
  have hKQ : ∀ i, K i ⊆ Q := fun i => (subset_iUnion K i).trans subset_union_right
  have hSQ : ∀ q ∈ S.surface, q.1 ∈ Q := fun q hq => Or.inl (mem_image_of_mem _ hq)
  obtain ⟨Θ, hΘ, hfix, hΘΦ⟩ := exists_straightened (Q := Q)
    ((S.isCompact'.image continuous_fst).union (isCompact_iUnion hKc)) hΦs hΦi hΦb hΦ1 hΦlt hδ hδ'
    hχ hχ' hχ0 hχ1
  have hpt : ∀ x ∈ Q, ∀ t ∈ Icc (-δ) 1, Θ 1 (Φ (x, χ t)) = radialPoint (x, t) := fun x hx t ht =>
    (hΘΦ x hx t ht).self_of_nhds
  obtain ⟨D₁, hD₁, -, hv₁⟩ := exists_moved A D hΘ hfix
  have hcap : ∀ i, ∀ᶠ x in 𝓝ˢ (K i), (D₁.ball i).sphereMap (stereoInv x) =
      ((1 - δ) / 2) • (stereoInv x : R4) := fun i => by
    rw [eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [(Continuous.prodMk_left (-δ)).continuousAt.eventually
      (hΘΦ x (hKQ i hx) (-δ) ⟨le_rfl, by linarith⟩), (hU i).1.mem_nhds (hKU i hx)] with y hy hyU
    rw [hχ0, (hU i).2.2.2.2 y hyU] at hy
    exact (hD₁.1 i _ (sphere_subset_closedBall (stereoInv y).2)).trans hy
  -- and the balls are squeezed
  obtain ⟨D₂, hS₂, hi₂, hW₂, hv₂⟩ := exists_squeezed A D₁ hKc hKv hKn (O := fun _ => ball 0 (1 / 2))
    (fun i p hp => by
      rw [hL i] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, hLK i hx, rfl⟩) (fun _ => isOpen_ball) fun i x hx => by
      rw [(eventually_nhdsSet_iff_forall.1 (hcap i) x hx).self_of_nhds, mem_ball_zero_iff,
        norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg (by linarith)]
      linarith
  refine ⟨D₂, K, (1 - δ) / 2, by linarith, by linarith, fun i => ⟨hKc i, hKv i, hKn i, hLK i⟩,
    fun i j hij x hx y hy => hUlt i j hij x (hKU i hx) y (hKU j hy), fun i => ?_,
    fun i => (hi₂ i).trans inter_subset_right, ?_, ?_, fun d v => (hv₂ d v).trans (hv₁ d v)⟩
  · obtain ⟨W, hW, hKW, hWe⟩ := hW₂ i
    have h1 : ∀ᶠ x in 𝓝ˢ (K i), (stereoInv x : R4) ∈ W :=
      (hW.preimage (continuous_subtype_val.comp continuous_stereoInv)).mem_nhdsSet.2 hKW
    filter_upwards [hcap i, h1] with x hx hxW
    exact (hWe ⟨hxW, sphere_subset_closedBall (stereoInv x).2⟩).trans hx
  · obtain ⟨ε, hε, hSε⟩ := S.bottom'
    have hlow : ∀ x, ∀ t ≤ 0, (x, t) ∈ S.carrier ↔ ∃ i, x ∈ (X i).link.carrier := fun x t ht => by
      rw [(hSε t (ht.trans_lt hε)).1, hM, mem_iUnion]
    rw [hS₂, ← hD₁.2.1, hS.1]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨_, ⟨⟨x, s⟩, hq, rfl⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (show -δ ≤ 1 by linarith)
        hχ.continuous.continuousOn (show s ∈ Icc (χ (-δ)) (χ 1) by
          rw [hχ0, hχ1]
          exact hq.2)
      rw [hpt x (hSQ _ hq) t ht]
      have hq' : (x, t) ∈ S.carrier := (hχS x t).1 hq.1
      rcases le_or_gt 0 t with h0 | h0
      · exact .inl ⟨_, ⟨hq', h0, ht.2⟩, rfl⟩
      · obtain ⟨i, hi⟩ := (hlow x t h0.le).1 hq'
        exact .inr ⟨i, stereoInv x, hL i ▸ mem_image_of_mem _ hi, (1 + t) / 2,
          ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, hq, rfl⟩
      have ht : t ∈ Icc (-δ) 1 := ⟨by linarith [hq.2.1], hq.2.2⟩
      exact ⟨_, ⟨_, hmem x t ht hq.1, rfl⟩, hpt x (hSQ _ hq) t ht⟩
    · rintro _ ⟨i, p, hp, s, hs, rfl⟩
      rw [hL i] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have ht : 2 * s - 1 ∈ Icc (-δ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨_, ⟨_, hmem x _ ht ((hlow x _ (by linarith [hs.2])).2 ⟨i, hx⟩), rfl⟩, ?_⟩
      rw [hpt x (hKQ i (hLK i hx)) _ ht]
      simp [radialPoint]
  · have ht : ∀ q ∈ S.surface, q.2 ∈ Icc (-δ) 1 := fun q hq => ⟨by linarith [hq.2.1], hq.2.2⟩
    rw [hS₂, ← hD₁.2.2.1]
    exact orientsShell_image hΦs hχ (hΘ.contDiff 1) (hΘ.bijective 1).1
      (fun x => (hΘ.bijective_fderiv 1 x).1) (fun q hq => hΘΦ q.1 (hSQ q hq) q.2 (ht q hq))
      fun q hq u v h => hχw q hq.1 v u (hS.2 _ (hmem q.1 q.2 (ht q hq) hq.1) _ _ h)

end FurtherTheory.TreeChart

end
