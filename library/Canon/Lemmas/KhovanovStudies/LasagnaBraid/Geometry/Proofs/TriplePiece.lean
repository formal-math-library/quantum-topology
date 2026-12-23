/-
Twin pieces at a triple point of two families with one shadow.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.Hybrid
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinRun

/-!
# Twin pieces at a triple point

Two families of links with one shadow, twins with a marked pair near a time at which the moving
mark of the pair passes a third branch that is above or below both its branches, make a twin
piece: near that time the two motions are isotopic to a passage through a triangle, during which
both rest outside it, followed by a regular run.

## Main result

* `KhovanovStudies.LasagnaBraid.isTwinPiece_of_tripleTime`: **the piece of a triple point.**
-/

noncomputable section

open Set Filter Metric GlFoam FoamCat FoamCat.DrawingCode
open Diagram (PlaneDiagram vertProj SameParam IsBumpAt IsTripleTime planeDet freeze)
open FloerLinks FloerLinks.MoveStep
open FloerLinks.Picture (toPlane)
open Knot (Link)
open FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- A meeting of two arcs near the middles of their boxes is the meeting of the triangle. -/
theorem eq_pairPoint_of_meet {D : Fin 2 → PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {κ : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}
    (h : IsShadowTriangle D c r κ lo hi pt) {τ₀ : Fin 3 → ℝ} {w : ℝ}
    (hbox : ∀ v, Icc (lo v) (hi v) ⊆ Icc (τ₀ v - w) (τ₀ v + w))
    (hsame : ∀ v v', v ≠ v' → ∀ a b, |a - τ₀ v| ≤ w → |b - τ₀ v'| ≤ w →
      ¬ SameParam (κ v) (κ v') a b)
    {e : Fin 2} {a b : ℝ} (ha : |a - τ₀ 0| ≤ w) (hb : |b - τ₀ 1| ≤ w)
    (heq : D e (κ 0) a = D e (κ 1) b) (hin : D e (κ 0) a ∈ closedBall c r) :
    D e (κ 0) a = D e (κ 0) (pt e 0 1) := by
  have place : ∀ {v : Fin 3} {z : ℝ}, |z - τ₀ v| ≤ w → D e (κ v) z ∈ closedBall c r →
      ∃ z' ∈ Icc (lo v) (hi v), SameParam (κ v) (κ v) z z' := fun {v z} hz hm => by
    obtain ⟨v', hv'⟩ := ((h.meets e).1 _ _).1 hm
    obtain ⟨z', hz', es⟩ := hv'.exists_sameParam
    obtain rfl : v = v' := by
      by_contra hne
      have := hbox v' hz'
      exact hsame v v' hne z z' hz (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩) es
    exact ⟨z', hz', es⟩
  obtain ⟨a', ha', ea⟩ := place ha hin
  obtain ⟨b', hb', eb⟩ := place hb (heq ▸ hin)
  have hm : (a', b') ∈ (D e).arcMeet (κ 0) (lo 0) (hi 0) (κ 1) (lo 1) (hi 1) :=
    ⟨ha', hb', by rw [← (D e).apply_eq_of_sameParam ea, ← (D e).apply_eq_of_sameParam eb, heq]⟩
  rw [h.meet e 0 1 zero_ne_one, mem_singleton_iff] at hm
  rw [(D e).apply_eq_of_sameParam ea, (Prod.mk.inj hm).1]

/-- The two arcs other than the last meet at the one point. -/
theorem pairPoint_reindex {D : Fin 2 → PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {κ : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}
    (h : IsShadowTriangle D c r κ lo hi pt) (σ : Equiv.Perm (Fin 3)) (e : Fin 2) :
    pairPoint D (κ ∘ σ) (fun e v v' => pt e (σ v) (σ v')) e (σ.symm 2) =
      D e (κ 0) (pt e 0 1) := by
  have h₁ : σ (σ.symm 2 + 1) ≠ 2 := fun he =>
    absurd ((σ.eq_symm_apply).2 he) (by simp)
  have h₂ : σ (σ.symm 2 + 2) ≠ 2 := fun he =>
    absurd ((σ.eq_symm_apply).2 he) (by simp)
  have h₃ : σ (σ.symm 2 + 1) ≠ σ (σ.symm 2 + 2) := σ.injective.ne (by simp)
  have hm := (h.mem_meet e (show (1 : Fin 3) ≠ 0 by decide)).2.2
  simp only [pairPoint, Function.comp_apply]
  revert h₁ h₂ h₃
  generalize σ (σ.symm 2 + 1) = v, σ (σ.symm 2 + 2) = v'
  intro h₁ h₂ h₃
  fin_cases v <;> fin_cases v' <;> first
    | exact absurd rfl h₁
    | exact absurd rfl h₂
    | exact absurd rfl h₃
    | rfl
    | exact hm

/-- Near two heights in a given order the order holds. -/
theorem exists_heightOrder {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {u : ℝ} (κ : Fin 3 → Fin n)
    (τ₀ : Fin 3 → ℝ) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ v v', F u (κ v') (τ₀ v') 2 < F u (κ v) (τ₀ v) 2 →
      ∀ t t' a b, |t - u| < d → |t' - u| < d → |a - τ₀ v| ≤ d → |b - τ₀ v'| ≤ d →
        F t' (κ v') b 2 < F t (κ v) a 2 := by
  refine eventually_all.2 fun v => eventually_all.2 fun v' => ?_
  by_cases h : F u (κ v') (τ₀ v') 2 < F u (κ v) (τ₀ v) 2
  · obtain ⟨d, hd, T⟩ := exists_pos_forall_height_lt hF h
    filter_upwards [Ioo_mem_nhdsGT hd] with x hx _ t t' a b ht ht' ha hb
    exact T t t' a b (ht.trans hx.2) (ht'.trans hx.2) (ha.trans_lt hx.2) (hb.trans_lt hx.2)
  · exact Eventually.of_forall fun _ h' => absurd h' h

set_option maxHeartbeats 1000000 in
-- the two frozen families and the triangle are put together
/-- **The piece of a triple point.**  `p` and `q` are the parameters of the pair of crossings on
its two branches, which are the first two branches of the triple point at the time `u`, the third
being above or below both in the first family; the first two cross the third in one sense. -/
theorem isTwinPiece_of_tripleTime (hN : 2 ≤ N)
    {Φ Ψ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hΦ : Link.IsLinkFamily Φ)
    (hΨ : Link.IsLinkFamily Ψ) (hsh : ∀ t i θ, planeProj (Ψ t i θ) = planeProj (Φ t i θ))
    {u : ℝ} {κ : Fin 3 → Fin n} {τ₀ : Fin 3 → ℝ}
    (he : IsTripleTime (fun u i t => vertProj (Φ u i t)) u (κ 0) (κ 1) (κ 2)
      (τ₀ 0) (τ₀ 1) (τ₀ 2))
    (hκ : κ 0 ≠ κ 1)
    (hturn : 0 < planeDet (deriv (fun θ => vertProj (Φ u (κ 0) θ)) (τ₀ 0))
        (deriv (fun θ => vertProj (Φ u (κ 2) θ)) (τ₀ 2)) *
      planeDet (deriv (fun θ => vertProj (Φ u (κ 1) θ)) (τ₀ 1))
        (deriv (fun θ => vertProj (Φ u (κ 2) θ)) (τ₀ 2)))
    (hext : (∀ v, v ≠ 2 → Φ u (κ v) (τ₀ v) 2 < Φ u (κ 2) (τ₀ 2) 2) ∨
      ∀ v, v ≠ 2 → Φ u (κ 2) (τ₀ 2) 2 < Φ u (κ v) (τ₀ v) 2)
    {p q : Fin 2 → ℝ → ℝ} (hp : ∀ e, Continuous (p e)) (hq : ∀ e, Continuous (q e))
    (hp₀ : p 0 u = τ₀ 0) (hq₀ : q 0 u = τ₀ 1)
    (hfar : vertProj (Φ u (κ 0) (p 1 u)) ≠ vertProj (Φ u (κ 0) (τ₀ 0)))
    (hpair : ∀ᶠ t in 𝓝 u, ∀ e, vertProj (Φ t (κ 0) (p e t)) = vertProj (Φ t (κ 1) (q e t)))
    (hreg : ∀ᶠ t in 𝓝[≠] u, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t))
    (htwin : ∀ᶠ t in 𝓝[≠] u, IsTwinAt (Φ t) (Ψ t) fun e => (κ 0, p e t)) :
    ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
      IsTwinPiece N k (Link.Isotopy.alongTo hΦ (rfl : Φ s = Φ s) (rfl : Φ t = Φ t))
        (Link.Isotopy.alongTo hΨ (rfl : Ψ s = Ψ s) (rfl : Ψ t = Ψ t))
        (fun e => (κ 0, p e s)) fun e => (κ 0, p e t) := by
  classical
  have hsm : ∀ {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}, Link.IsLinkFamily F →
      ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => F z.1 i z.2 := fun {F} hF i => by
    have := hF i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
  have hF := hsm hΦ
  have hG := hsm hΨ
  have hv : ∀ t i θ, vertProj (Ψ t i θ) = vertProj (Φ t i θ) := fun t i θ =>
    Sweep.vertProj_eq_iff.2 (hsh t i θ)
  set x := vertProj (Φ u (κ 0) (τ₀ 0)) with hx
  have hall : ∀ v, vertProj (Φ u (κ v) (τ₀ v)) = x := fun v => by
    fin_cases v
    exacts [rfl, he.eq₁₂.symm, (he.eq₁₂.trans he.eq₂₃).symm]
  have hns : ∀ v v' : Fin 3, v ≠ v' → ¬ SameParam (κ v) (κ v') (τ₀ v) (τ₀ v') := fun v v' hne => by
    have n₁ := he.not_sameParam₁₂
    have n₂ := he.not_sameParam₁₃
    have n₃ := he.not_sameParam₂₃
    fin_cases v <;> fin_cases v' <;> first
      | exact absurd rfl hne
      | assumption
      | exact fun h => n₁ h.symm
      | exact fun h => n₂ h.symm
      | exact fun h => n₃ h.symm
  -- the two orders of the heights at the triple point
  set g : Fin 3 → ℝ := fun v => Φ u (κ v) (τ₀ v) 2 with hg
  have hplane : ∀ v, planeProj (Φ u (κ v) (τ₀ v)) = toPlane x := fun v => by
    rw [← hall v, toPlane_vertProj]
  have hinj : Function.Injective g := fun v v' e => by_contra fun hne =>
    height_ne (Φ u) ((hplane v).trans (hplane v').symm) (hns v v' hne) e
  have hinj' : Function.Injective fun v => Ψ u (κ v) (τ₀ v) 2 := fun v v' e => by_contra fun hne =>
    height_ne (Ψ u) ((hsh _ _ _).trans (((hplane v).trans (hplane v').symm).trans (hsh _ _ _).symm))
      (hns v v' hne) e
  obtain ⟨rkb, hrkb, hrkg⟩ := exists_rank hinj
  obtain ⟨rkb', hrkb', hrkg'⟩ := exists_rank hinj'
  -- the boxes of the branches
  have hsep : ∀ᶠ w in 𝓝[>] (0 : ℝ), (∀ v v', v ≠ v' → ∀ a b, |a - τ₀ v| ≤ w → |b - τ₀ v'| ≤ w →
      ¬ SameParam (κ v) (κ v') a b) ∧
      ∀ v a b, |a - p 1 u| ≤ w → |b - τ₀ v| ≤ w → ¬ SameParam (κ 0) (κ v) a b := by
    refine (eventually_all.2 fun v => eventually_all.2 fun v' => ?_).and
      (eventually_all.2 fun v => ?_)
    · by_cases hne : v = v'
      · exact Eventually.of_forall fun _ h => absurd hne h
      obtain ⟨d, hd, P⟩ := Diagram.exists_pos_forall_not_sameParam (hns v v' hne)
      filter_upwards [Ioo_mem_nhdsGT hd] with w hw _ a b ha hb using
        P a b (ha.trans hw.2.le) (hb.trans hw.2.le)
    · obtain ⟨d, hd, P⟩ := Diagram.exists_pos_forall_not_sameParam
        (i := κ 0) (j := κ v) (s₀ := p 1 u) (t₀ := τ₀ v) fun hs => hfar <|
          (congrArg vertProj (apply_eq_of_apply_eq (Φ u) hs)).trans (hall v)
      filter_upwards [Ioo_mem_nhdsGT hd] with w hw a b ha hb using
        P a b (ha.trans hw.2.le) (hb.trans hw.2.le)
  obtain ⟨w, ⟨hsame, hwait⟩, hordΦ, hordΨ, hw⟩ := (hsep.and ((exists_heightOrder hF (u := u) κ
    τ₀).and ((exists_heightOrder hG (u := u) κ τ₀).and eventually_mem_nhdsWithin))).exists
  rw [mem_Ioi] at hw
  -- the bump and its times
  obtain ⟨ρ₁, hρ₁, htri⟩ := exists_shadowTriangle hF he (fun _ => rfl) hinj hw
  have hevΦ : Diagram.IsEventTimeAt (fun u i t => vertProj (Φ u i t)) u x :=
    .inr (.inr ⟨_, _, _, _, _, _, he, rfl⟩)
  have hevΨ : Diagram.IsEventTimeAt (fun u i t => vertProj (Ψ u i t)) u x := by
    simpa only [hv] using hevΦ
  obtain ⟨ρ₂, hρ₂, hsegΦ⟩ := exists_frozenSegment hΦ hevΦ
  obtain ⟨ρ₃, hρ₃, hsegΨ⟩ := exists_frozenSegment hΨ hevΨ
  have hD₁ : 0 < dist (vertProj (Φ u (κ 0) (p 1 u))) x := dist_pos.2 hfar
  obtain ⟨ρ, hρ, hρle₁, hρle₂, hρle₃, hρfar⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ ∧
      ρ < dist (vertProj (Φ u (κ 0) (p 1 u))) x :=
    ⟨min (min ρ₁ ρ₂) (min ρ₃ (dist (vertProj (Φ u (κ 0) (p 1 u))) x / 2)),
      lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ (half_pos hD₁)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hD₁)⟩
  let f : ContDiffBump x := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩
  have hχ : IsBumpAt f x ρ := ⟨f.contDiff, fun y => ⟨f.nonneg, f.le_one⟩,
    fun y hy => f.one_of_mem_closedBall hy, fun y hy => f.zero_of_le_dist (by
      rw [mem_ball, not_lt] at hy
      show 3 * ρ / 4 ≤ dist y x
      linarith)⟩
  obtain ⟨δ₁, hδ₁, htri⟩ := htri ρ hρ hρle₁ f hχ
  obtain ⟨δ₂, hδ₂, hsegΦ⟩ := hsegΦ ρ hρ hρle₂ f hχ
  obtain ⟨δ₃, hδ₃, hsegΨ⟩ := hsegΨ ρ hρ hρle₃ f hχ
  have hclose : ∀ᶠ t in 𝓝 u, ∀ l θ,
      dist (vertProj (Φ t l θ)) (vertProj (Φ u l θ)) < ρ / 16 :=
    eventually_all.2 fun l => Reidemeister.eventually_forall_dist_lt Real.two_pi_pos
      (h := fun z : ℝ × ℝ => vertProj (Φ z.1 l z.2))
      ((Diagram.vertProjL.contDiff.comp (hF l)).continuous)
      (fun t θ => congrArg vertProj ((Φ t).periodic l θ)) u (by positivity)
  -- the marks near the time
  let γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun i θ => vertProj (Φ u i θ)
  have hγ : ∀ i, Continuous (γ i) := fun i =>
    (Diagram.contDiff_vertProj.comp ((hF i).comp (contDiff_prodMk_right u))).continuous
  have hmov : ∀ᶠ t in 𝓝 u, |p 0 t - τ₀ 0| < w ∧ |q 0 t - τ₀ 1| < w ∧
      dist (γ (κ 0) (p 0 t)) x < ρ / 4 ∧ dist (γ (κ 1) (q 0 t)) x < ρ / 4 := by
    have h₀ : ∀ {f : ℝ → ℝ}, Continuous f → f u = 0 → ∀ ε > 0, ∀ᶠ t in 𝓝 u, f t < ε :=
      fun {f} hf hfu ε hε => hf.continuousAt.eventually_lt continuousAt_const (hfu.trans_lt hε)
    refine (h₀ (f := fun t => |p 0 t - τ₀ 0|) (by fun_prop) (by simp [hp₀]) w hw).and
      ((h₀ (f := fun t => |q 0 t - τ₀ 1|) (by fun_prop) (by simp [hq₀]) w hw).and
      ((h₀ (f := fun t => dist (γ (κ 0) (p 0 t)) x) (by fun_prop) (by simp [hp₀, γ, hx]) _
        (by positivity)).and
      (h₀ (f := fun t => dist (γ (κ 1) (q 0 t)) x) (by fun_prop) (by simp [hq₀, γ, hall 1]) _
        (by positivity))))
  have hwt : ∀ᶠ t in 𝓝 u, |p 1 t - p 1 u| < w ∧ ρ < dist (γ (κ 0) (p 1 t)) x ∧
      ρ < dist (γ (κ 1) (q 1 t)) x := by
    have hlt : ∀ {f : ℝ → ℝ} {b : ℝ}, Continuous f → b < f u → ∀ᶠ t in 𝓝 u, b < f t :=
      fun {f b} hf hfu => continuousAt_const.eventually_lt hf.continuousAt hfu
    have hq₁ : γ (κ 1) (q 1 u) = γ (κ 0) (p 1 u) := (hpair.self_of_nhds 1).symm
    refine ((show ∀ᶠ t in 𝓝 u, |p 1 t - p 1 u| < w from
      (((hp 1).sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const
        (by simpa using hw))).and
      ((hlt (f := fun t => dist (γ (κ 0) (p 1 t)) x) (by fun_prop) hρfar).and
      (hlt (f := fun t => dist (γ (κ 1) (q 1 t)) x) (by fun_prop) (by rw [hq₁]; exact hρfar)))
  obtain ⟨δ₄, hδ₄, hall₄⟩ := Metric.eventually_nhds_iff.1 ((hclose.and hmov).and
    ((hwt.and hpair).and
      ((eventually_nhdsWithin_iff.1 hreg).and (eventually_nhdsWithin_iff.1 htwin))))
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃, hd₄, hdw⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ ∧ δ ≤ w :=
    ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ w))), by positivity, by simp⟩
  refine ⟨δ, hδ, fun s t hs hse het ht => ?_⟩
  have near : ∀ {z}, z ∈ Icc s t → |z - u| < δ := fun hz =>
    abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have at₄ := fun {z : ℝ} (hz : z ∈ Icc s t) => hall₄ (y := z)
    ((Real.dist_eq z u).trans_lt ((near hz).trans_le hd₄))
  have hsI : s ∈ Icc s t := ⟨le_rfl, by linarith⟩
  have htI : t ∈ Icc s t := ⟨by linarith, le_rfl⟩
  have hgenΦ : ∀ z ∈ Icc s t, z ≠ u → ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ z) :=
    fun z hz hne => (at₄ hz).2.2.1 hne
  have hgenΨ : ∀ z ∈ Icc s t, z ≠ u → ∃ D : PlaneDiagram n, D.IsProjectionOf (Ψ z) :=
    fun z hz hne => (hgenΦ z hz hne).elim fun D hD =>
      exists_isProjectionOf_of_shadow hD (hsh z)
  obtain ⟨K, hK, h₀, h₁, hval, hregK, hhyb, -, hiso⟩ :=
    hsegΦ s t (by linarith) hse het (by linarith) hgenΦ
  obtain ⟨K', hK', h₀', h₁', hval', -, -, -, hiso'⟩ :=
    hsegΨ s t (by linarith) hse het (by linarith) hgenΨ
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hts : s + (t - s) * 1 = t := by ring
  -- the times at which the frozen families are read
  let T : ℝ → ℝ → Fin n → ℝ → ℝ := fun a v l θ =>
    s + (t - s) * a * (f (γ l θ) + v * (1 - f (γ l θ)))
  have hKv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v l θ,
      K (a, v) l θ = Φ (T a (Real.smoothTransition v) l θ) l θ := fun a ha v l θ => by
    rw [hval a ha]
    simp [freeze, T, γ]
  have hK'v : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v l θ,
      K' (a, v) l θ = Ψ (T a (Real.smoothTransition v) l θ) l θ := fun a ha v l θ => by
    rw [hval' a ha]
    simp [freeze, T, γ, hv]
  have hTI : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ l θ, T a v l θ ∈ Icc s t :=
    fun a ha v hv l θ => by
      obtain ⟨c₀, c₁⟩ := hχ.mem_Icc (γ l θ)
      have hm : f (γ l θ) + v * (1 - f (γ l θ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
      have h₀ : 0 ≤ (t - s) * a := mul_nonneg (by linarith) ha.1
      have h₁ : (t - s) * a ≤ t - s := mul_le_of_le_one_right (by linarith) ha.2
      constructor <;> simp only [T] <;> nlinarith [hm.1, hm.2]
  -- the triangle
  obtain ⟨D, hD⟩ := hgenΦ s hsI hse.ne
  obtain ⟨H, hH, hover⟩ := hhyb D hD
  obtain ⟨R, lo, hi, pt, hR, h, hbox, htr, hsgn⟩ := htri s t (by linarith) hse het (by linarith)
    (K (1, 0)) D H (fun l θ => by rw [hKv 1 h11, Real.smoothTransition.zero]; simp [T, γ]) hD hH
    hover
  have hKsh : ∀ a ∈ Icc (0 : ℝ) 1, ∀ v l θ,
      planeProj (K' (a, v) l θ) = planeProj (K (a, v) l θ) := fun a ha v l θ => by
    rw [hKv a ha, hK'v a ha, hsh]
  -- rest outside the triangle
  have hstill : ∀ {Θ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      {J : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
      (∀ z l θ, vertProj (Θ z l θ) = vertProj (Φ z l θ)) → J (0, 0) = Θ s →
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ v l θ,
        J (a, v) l θ = Θ (T a (Real.smoothTransition v) l θ) l θ) →
      IsStillOutside (fun a => J (a, 0)) 0 1 x R := fun {Θ J} hΘ hJ₀ hJ a ha l θ ho => by
    rw [uIcc_of_le zero_le_one] at ha
    have hfar' : 3 * ρ / 4 < dist (γ l θ) x := by
      by_contra hnot
      have hin : ∀ z ∈ Icc s t, vertProj (Θ z l θ) ∈ ball x R := fun z hz => by
        rw [mem_ball, hΘ]
        have := (at₄ hz).1.1 l θ
        linarith [dist_triangle (vertProj (Φ z l θ)) (γ l θ) x, not_lt.1 hnot]
      rcases ho with ho | ho
      · refine ho ?_
        show vertProj (J (a, 0) l θ) ∈ _
        rw [hJ a ha]
        exact hin _ (hTI a ha _ (by rw [Real.smoothTransition.zero]; exact h01) l θ)
      · refine ho ?_
        show vertProj (J (0, 0) l θ) ∈ _
        rw [hJ₀]
        exact hin s hsI
    filter_upwards [continuousAt_const.eventually_lt
      (((hγ l).dist continuous_const).continuousAt) hfar'] with θ' hθ'
    show J (a, 0) l θ' = J (0, 0) l θ'
    rw [hJ a ha, hJ₀, Real.smoothTransition.zero]
    simp [T, f.zero_of_le_dist (show f.rOut ≤ dist (γ l θ') x from hθ'.le)]
  -- the marks: the moving one stands at its place at `t`, the waiting one follows the time
  let ζ : Fin 2 → ℝ → ℝ := ![fun _ => t, fun v => s + (t - s) * Real.smoothTransition v]
  let μ : Fin 2 → ℝ → ℝ := fun e v => p e (ζ e v)
  have hST : ∀ e v, ζ e v ∈ Icc s t := Fin.forall_fin_two.2 ⟨fun _ => htI, fun v => by
    have := Real.smoothTransition.nonneg v
    have := Real.smoothTransition.le_one v
    constructor <;> simp only [ζ, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> nlinarith⟩
  have hone : ∀ v l θ, dist (γ l θ) x < ρ / 4 → K (1, v) l θ = Φ t l θ := fun v l θ hd => by
    rw [hKv 1 h11]
    simp [T, f.one_of_mem_closedBall (mem_closedBall.2 (show dist (γ l θ) x ≤ f.rIn by
      show _ ≤ ρ / 2
      linarith))]
  have hzero : ∀ v l θ, ρ < dist (γ l θ) x →
      K (1, v) l θ = Φ (s + (t - s) * Real.smoothTransition v) l θ := fun v l θ hd => by
    rw [hKv 1 h11]
    simp [T, f.zero_of_le_dist (show f.rOut ≤ dist (γ l θ) x by
      show 3 * ρ / 4 ≤ _
      linarith)]
  have hread : ∀ e v, K (1, v) (κ 0) (μ e v) = Φ (ζ e v) (κ 0) (μ e v) ∧
      K (1, v) (κ 1) (q e (ζ e v)) = Φ (ζ e v) (κ 1) (q e (ζ e v)) := Fin.forall_fin_two.2
    ⟨fun v => ⟨hone v _ _ (at₄ htI).1.2.2.2.1, hone v _ _ (at₄ htI).1.2.2.2.2⟩,
      fun v => ⟨hzero v _ _ (at₄ (hST 1 v)).2.1.1.2.1, hzero v _ _ (at₄ (hST 1 v)).2.1.1.2.2⟩⟩
  have hμp : ∀ e, μ e 1 = p e t := Fin.forall_fin_two.2 ⟨rfl, by
    simp [μ, ζ, Real.smoothTransition.one]⟩
  -- the two families along the passage and after it
  let Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun a => K (a, 0)
  let Q' : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun a => K' (a, 0)
  have hQ : Link.IsLinkFamily Q :=
    Link.IsLinkFamily.comp hK (contDiff_id.prodMk contDiff_const)
  have hQ' : Link.IsLinkFamily Q' :=
    Link.IsLinkFamily.comp hK' (contDiff_id.prodMk contDiff_const)
  have hE : Link.IsLinkFamily fun v => K (1, v) :=
    Link.IsLinkFamily.comp hK (contDiff_const.prodMk contDiff_id)
  have hE' : Link.IsLinkFamily fun v => K' (1, v) :=
    Link.IsLinkFamily.comp hK' (contDiff_const.prodMk contDiff_id)
  have hregE : ∀ v, ∃ P : PlaneDiagram n, P.IsProjectionOf (K (1, v)) := fun v =>
    hregK 1 h11 (by rw [hts]; exact het.ne') v
  have hμc : ∀ e, Continuous (μ e) := fun e => (hp e).comp (by
    fin_cases e
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul Real.smoothTransition.continuous))
  have htwinE : ∀ v ∈ Icc (0 : ℝ) 1, IsTwinAt (K (1, v)) (K' (1, v)) fun e => (κ 0, μ e v) := by
    refine fun v hv => isTwinAt_of_regular hE hE' (fun v _ => hregE v)
      (fun v _ => hKsh 1 h11 v) (A := fun _ => κ 0) (fun e => (hμc e).continuousOn)
      (fun v _ i => ?_) h11 ?_ hv
    · obtain ⟨e₁, e₂⟩ := hread i v
      refine ⟨mem_iUnion.2 ⟨κ 0, μ i v, rfl⟩, _, mem_iUnion.2 ⟨κ 1, q i (ζ i v), rfl⟩,
        fun heq => hκ ((K (1, v)).injective heq.symm).1, ?_⟩
      rw [← toPlane_vertProj, ← toPlane_vertProj, e₁, e₂, (at₄ (hST i v)).2.1.2 i]
    · show IsTwinAt (K (1, 1)) (K' (1, 1)) fun e => (κ 0, μ e 1)
      rw [h₁, h₁']
      simp only [hμp]
      exact (at₄ htI).2.2.2 het.ne'
  -- the positive numbering
  set d : Fin 3 → Fin 3 → ℝ := fun v v' =>
    planeDet (deriv (D (κ v)) (pt 0 v v')) (deriv (D (κ v')) (pt 0 v' v)) with hd
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : Equiv.Perm (Fin 3), σ.symm 2 ≠ 1 ∧
      ∀ v v', v < v' → 0 < d (σ v) (σ v') := by
    refine exists_positive_order (fun v v' => planeDet_swap _ _)
      (fun v v' hne => h.planeDet_ne_zero 0 hne) ?_
    have a₀ := hsgn 0 2 (by decide)
    have a₁ := hsgn 1 2 (by decide)
    have n₀ := h.planeDet_ne_zero 0 (show (0 : Fin 3) ≠ 2 by decide)
    have n₁ := h.planeDet_ne_zero 0 (show (1 : Fin 3) ≠ 2 by decide)
    show 0 < d 2 0 * d 2 1
    rw [show d 2 0 = -d 0 2 from planeDet_swap _ _, show d 2 1 = -d 1 2 from planeDet_swap _ _,
      neg_mul_neg]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hturn with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_pos (a₀.1 ha) (a₁.1 hb)
    · exact mul_pos_of_neg_of_neg (n₀.lt_or_gt.resolve_right fun e => ha.not_gt (a₀.2 e))
        (n₁.lt_or_gt.resolve_right fun e => hb.not_gt (a₁.2 e))
  -- the orders at the two ends
  have hproj : ∀ e : Fin 2, (![D, H] e).IsProjectionOf (Q (![(0 : ℝ), 1] e)) :=
    Fin.forall_fin_two.2 ⟨show D.IsProjectionOf (K (0, 0)) from h₀.symm ▸ hD, hH⟩
  have hbox' : ∀ {v v' : Fin 3} (i : Fin 2), v ≠ v' → |pt i v v' - τ₀ v| ≤ w :=
    fun {v v'} i hne => by
      have := hbox v (h.mem_meet i hne).1
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hranks : ∀ {Θ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      {J : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {rk : Fin 3 → ℕ},
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ v l θ,
        J (a, v) l θ = Θ (T a (Real.smoothTransition v) l θ) l θ) →
      (∀ v v', Θ u (κ v') (τ₀ v') 2 < Θ u (κ v) (τ₀ v) 2 →
        ∀ z z' a b, |z - u| < w → |z' - u| < w → |a - τ₀ v| ≤ w → |b - τ₀ v'| ≤ w →
          Θ z' (κ v') b 2 < Θ z (κ v) a 2) →
      (∀ v v', rk v' < rk v ↔ Θ u (κ v') (τ₀ v') 2 < Θ u (κ v) (τ₀ v) 2) →
      ∀ (i : Fin 2) (v v' : Fin 3), v ≠ v' → rk (σ v') < rk (σ v) →
        J (![(0 : ℝ), 1] i, 0) (κ (σ v')) (pt i (σ v') (σ v)) 2 <
          J (![(0 : ℝ), 1] i, 0) (κ (σ v)) (pt i (σ v) (σ v')) 2 :=
    fun {Θ J rk} hJ hord hrk i v v' hne hlt => by
      have hi : (![(0 : ℝ), 1] i) ∈ Icc (0 : ℝ) 1 := by fin_cases i <;> simp
      have hmem : ∀ l θ, |T (![(0 : ℝ), 1] i) (Real.smoothTransition 0) l θ - u| < w :=
        fun l θ => (near (hTI _ hi _ (by rw [Real.smoothTransition.zero]; exact h01) l θ)).trans_le
          hdw
      rw [hJ _ hi, hJ _ hi]
      exact hord _ _ ((hrk _ _).1 hlt) _ _ _ _ (hmem _ _) (hmem _ _)
        (hbox' i (σ.injective.ne hne)) (hbox' i (σ.injective.ne hne.symm))
  -- the moving mark is the meeting of the pair
  have hmark : ∀ (i : Fin 2) (z : ℝ), z ∈ Icc s t →
      ![D, H] i (κ 0) (p 0 z) = vertProj (Φ z (κ 0) (p 0 z)) →
      ![D, H] i (κ 1) (q 0 z) = vertProj (Φ z (κ 1) (q 0 z)) →
      vertProj (Φ z (κ 0) (p 0 z)) = ![D, H] i (κ 0) (pt i 0 1) := fun i z hz e₀ e₁ => by
    rw [← e₀]
    obtain ⟨hwp, hwq, hdp, -⟩ := (at₄ hz).1.2
    refine eq_pairPoint_of_meet h hbox hsame hwp.le hwq.le
      (by rw [e₀, e₁]; exact (at₄ hz).2.1.2 0) ?_
    rw [e₀, mem_closedBall]
    linarith [dist_triangle (vertProj (Φ z (κ 0) (p 0 z))) (γ (κ 0) (p 0 z)) x,
      (at₄ hz).1.1 (κ 0) (p 0 z)]
  have hM : vertProj (Q 0 (κ 0) (p 0 s)) = ![D, H] 0 (κ 0) (pt 0 0 1) := by
    show vertProj (K (0, 0) (κ 0) (p 0 s)) = _
    rw [h₀]
    exact hmark 0 s hsI (hD.1 _ _) (hD.1 _ _)
  have hM' : vertProj (Q 1 (κ 0) (μ 0 0)) = ![D, H] 1 (κ 0) (pt 1 0 1) := by
    show vertProj (K (1, 0) (κ 0) (p 0 t)) = _
    obtain ⟨e₁, e₂⟩ : K (1, 0) (κ 0) (p 0 t) = Φ t (κ 0) (p 0 t) ∧
        K (1, 0) (κ 1) (q 0 t) = Φ t (κ 1) (q 0 t) := hread 0 0
    rw [e₁]
    exact hmark 1 t htI ((hH.1 _ _).trans (congrArg vertProj e₁))
      ((hH.1 _ _).trans (congrArg vertProj e₂))
  have hout : vertProj (Q 0 (κ 0) (p 1 s)) ∉ closedBall x R := fun hin => by
    obtain ⟨v, hv'⟩ := ((h.meets 0).1 (κ 0) (p 1 s)).1 (by
      show D _ _ ∈ _
      rw [hD.1, ← h₀]
      exact hin)
    obtain ⟨z, hz, es⟩ := hv'.exists_sameParam
    have := hbox v hz
    exact hwait v _ _ (at₄ hsI).2.1.1.1.le
      (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩) es
  have htwin₀ : IsTwinAt (Q 0) (Q' 0) fun e => (κ 0, p e s) := by
    show IsTwinAt (K (0, 0)) (K' (0, 0)) _
    rw [h₀, h₀']
    exact (at₄ hsI).2.2.2 hse.ne
  have hzlo : ∀ v, v ≠ σ.symm 2 → σ v ≠ 2 := fun v hv he => hv ((σ.eq_symm_apply).2 he)
  have hμ0 : (fun e => (κ 0, μ e 0)) 1 = (κ 0, p 1 s) := by simp [μ, ζ, Real.smoothTransition.zero]
  have hfirst := isTwinPiece_of_triangle (k := k) hN hQ hQ' (h.reindex σ) hproj
    (fun i v => htr i (σ v)) hpos (hstill (fun z l θ => rfl) h₀ hKv) (hstill hv h₀' hK'v)
    (rk := rkb ∘ σ) (rk' := rkb' ∘ σ) (hrkb.comp σ.injective) (hrkb'.comp σ.injective)
    (hranks hKv hordΦ hrkg) (hranks hK'v hordΨ hrkg') (z := σ.symm 2) hσ
    (hext.imp (fun h v hv => (hrkg _ _).2 (by simpa [hg] using h (σ v) (hzlo v hv)))
      fun h v hv => (hrkg _ _).2 (by simpa [hg] using h (σ v) (hzlo v hv)))
    (M := fun e => (κ 0, p e s)) (M' := fun e => (κ 0, μ e 0)) htwin₀ (htwinE 0 h01)
    (hM.trans (pairPoint_reindex h σ 0).symm) (hM'.trans (pairPoint_reindex h σ 1).symm) hout hμ0
  have hsecond := isTwinPiece_of_regular (k := k) hN hE hE' zero_le_one
    (fun v _ => hregE v) (A := fun _ => κ 0) (fun e => (hμc e).continuousOn) htwinE
  have step₁ := isTwinPiece_of_line hK hK' hQ hQ' (x := ((0 : ℝ), (0 : ℝ))) (y := ((1 : ℝ), (0 : ℝ)))
    (fun r => by simp [Q]) (fun r => by simp [Q']) h₀ rfl h₀' rfl hfirst
  have step₂ := isTwinPiece_of_line hK hK' hE hE' (x := ((1 : ℝ), (0 : ℝ))) (y := ((1 : ℝ), (1 : ℝ)))
    (fun r => by simp) (fun r => by simp) rfl h₁ rfl h₁' hsecond
  simp only [hμp] at step₂
  exact (step₁.alongTo_trans hK hK' (hregE 0) (htwinE 0 h01) step₂).of_isIsotopic hiso hiso'

end KhovanovStudies.LasagnaBraid

end
