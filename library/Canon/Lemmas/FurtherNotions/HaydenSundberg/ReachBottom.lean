/-
Components of the surfaces of movies without births reach the time zero.
-/
import Canon.Lemmas.FurtherNotions.HaydenSundberg.MovieInduction
import Canon.Lemmas.FurtherNotions.HaydenSundberg.WindowMaps

/-!
# Surfaces without a component above the time zero

In the surface of an isotopy, of a death and of a saddle every point is joined to a point at the
time zero; stacks and isotopies relative to the boundary keep this.  So it holds for the surface
presented by a saddle along a band followed by a movie of isotopies and deaths.

## Main definitions

* `FurtherNotions.HaydenSundberg.ReachesBottom`.

## Main results

* `FurtherNotions.HaydenSundberg.ReachesBottom.isPathConnected`;
* `FurtherNotions.HaydenSundberg.reachesBottom_of_isShownBy`;
* `FurtherNotions.HaydenSundberg.reachesBottom_of_bandMovie`.
-/

noncomputable section

open Diagram Knot Knot.HaydenSundberg Set
open Knot.SeifertAlgorithm (lift vertProj_lift lift_apply_two lift_vertProj)
open scoped Manifold ContDiff Topology

namespace FurtherNotions.HaydenSundberg

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- Every point of the surface is joined inside the surface to a point at the time zero. -/
def ReachesBottom (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ p ∈ S.surface, ∃ q, q.2 = 0 ∧ JoinedIn S.surface p q

/-- Two points of a curve in a set are joined inside it. -/
theorem joinedIn_of_continuousOn {Z : Type*} [TopologicalSpace Z] {A : Set Z} {f : ℝ → Z}
    {s : Set ℝ} (hs : Convex ℝ s) (hf : ContinuousOn f s) (hA : ∀ t ∈ s, f t ∈ A) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : JoinedIn A (f a) (f b) :=
  (((hs.isPathConnected ⟨a, ha⟩).image' hf).joinedIn _ (mem_image_of_mem f ha) _
    (mem_image_of_mem f hb)).mono (image_subset_iff.2 hA)

/-- An isotopy relative to the boundary keeps the property. -/
theorem ReachesBottom.of_isotopicB {S T : LinkCobordism L₀ L₁} (hT : ReachesBottom T)
    (h : S.IsotopicB T) : ReachesBottom S := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h
  have hfix' : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, q.2 ≤ 0 ∨ 1 ≤ q.2 → (ψ 1).symm q = q :=
    fun q hq => (ψ 1).injective
      ((Diffeomorph.apply_symm_apply _ _).trans (hfix 1 q hq).symm)
  have hslab : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ,
      (0 ≤ (ψ 1 q).2 ∧ (ψ 1 q).2 ≤ 1) ↔ 0 ≤ q.2 ∧ q.2 ≤ 1 := fun q => by
    by_cases hq : q.2 ≤ 0 ∨ 1 ≤ q.2
    · rw [hfix 1 q hq]
    · have hq' : ¬((ψ 1 q).2 ≤ 0 ∨ 1 ≤ (ψ 1 q).2) := fun hq' =>
        hq (by rwa [(ψ 1).injective (hfix 1 (ψ 1 q) hq')] at hq')
      push Not at hq hq'
      exact iff_of_true ⟨hq'.1.le, hq'.2.le⟩ ⟨hq.1.le, hq.2.le⟩
  rintro p ⟨hp, hp'⟩
  obtain ⟨q, hq, hj⟩ := hT (ψ 1 p) ⟨him ▸ mem_image_of_mem _ hp, (hslab p).2 hp'⟩
  refine ⟨q, hq, ?_⟩
  have := hj.map (ψ 1).symm.continuous
  rw [Diffeomorph.symm_apply_apply, hfix' q (.inl hq.le)] at this
  refine this.mono ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨r', hr', rfl⟩ := him.symm.subset hr.1
  rw [Diffeomorph.symm_apply_apply]
  exact ⟨hr', (hslab r').1 hr.2⟩

/-- A stack keeps the property. -/
theorem ReachesBottom.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    (hS : ReachesBottom S) (hS' : ReachesBottom S') : ReachesBottom (S.stack S') := by
  have hj : (fun a : EuclideanSpace ℝ (Fin 3) × ℝ => (a.1, a.2 / 2)) '' S.surface ⊆
      (S.stack S').surface := by
    rintro _ ⟨a, ⟨ha, h0, h1⟩, rfl⟩
    refine ⟨.inl ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
    · linarith
    · rwa [mul_div_cancel₀ _ two_ne_zero]
    · linarith
    · linarith
  have hk : (fun b : EuclideanSpace ℝ (Fin 3) × ℝ => (b.1, (b.2 + 1) / 2)) '' S'.surface ⊆
      (S.stack S').surface := by
    rintro _ ⟨b, ⟨hb, h0, h1⟩, rfl⟩
    refine ⟨.inr ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
    · linarith
    · rwa [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]
    · linarith
    · linarith
  have low : ∀ a ∈ S.surface, ∃ q, q.2 = 0 ∧ JoinedIn (S.stack S').surface (a.1, a.2 / 2) q := by
    intro a ha
    obtain ⟨q, hq, hj'⟩ := hS a ha
    exact ⟨(q.1, q.2 / 2), by simp [hq], (hj'.map (by fun_prop)).mono hj⟩
  rintro ⟨x, t⟩ ⟨⟨ht, hx⟩ | ⟨ht, hx⟩, h0, h1⟩
  · simpa using low (x, 2 * t) ⟨hx, by simp only at h0 ⊢; linarith, by simp only at ht ⊢; linarith⟩
  · obtain ⟨q, hq, hj'⟩ := hS' (x, 2 * t - 1)
      ⟨hx, by simp only at ht ⊢; linarith, by simp only at h1 ⊢; linarith⟩
    have hq' : (q.1, (1 : ℝ)) ∈ S.surface := by
      obtain ⟨ε, hε, hb⟩ := S'.bottom'
      obtain ⟨ε', hε', ht'⟩ := S.top'
      have hm := hj'.target_mem.1
      rw [show q = (q.1, 0) from Prod.ext rfl hq, (hb 0 hε).1] at hm
      exact ⟨((ht' 1 (by linarith)).1 _).2 hm, zero_le_one, le_rfl⟩
    obtain ⟨r, hr, hjr⟩ := low _ hq'
    refine ⟨r, hr, JoinedIn.trans ?_ hjr⟩
    have := (hj'.map (f := fun b : EuclideanSpace ℝ (Fin 3) × ℝ => (b.1, (b.2 + 1) / 2))
      (by fun_prop)).mono hk
    simpa [hq] using this

/-- **The surface is connected** if its bottom is a knot. -/
theorem ReachesBottom.isPathConnected
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {S : LinkCobordism L L₁} (h : ReachesBottom S) : IsPathConnected S.surface := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  have hL : ∀ θ, (L 0 θ, (0 : ℝ)) ∈ S.surface := fun θ =>
    ⟨((hb 0 hε).1 _).2 (mem_iUnion.2 ⟨0, θ, rfl⟩), le_rfl, zero_le_one⟩
  refine ⟨(L 0 0, 0), hL 0, fun {p} hp => ?_⟩
  obtain ⟨q, hq, hj⟩ := h p hp
  obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (((hb 0 hε).1 q.1).1 (by
    rw [← hq]
    exact hj.target_mem.1))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine JoinedIn.trans ?_ hj.symm
  rw [show q = (L 0 θ, 0) from Prod.ext hθ.symm hq]
  exact joinedIn_of_continuousOn (A := S.surface) (f := fun θ => (L 0 θ, (0 : ℝ))) convex_univ
    ((L.contDiff 0).continuous.prodMk continuous_const).continuousOn (fun θ _ => hL θ)
    (mem_univ _) (mem_univ _)

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The trace of a family of links has the property. -/
theorem reachesBottom_of_isTrace
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) : ReachesBottom E := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 ((h.2.2.2 t ht x).1 hx)
  exact ⟨(Φ 0 i θ, 0), rfl, joinedIn_of_continuousOn (A := E.surface) (f := fun s => (Φ s i θ, s))
    (convex_Icc (0 : ℝ) 1)
    (((h.1 i).continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_id).continuousOn
    (fun s hs => ⟨(h.2.2.2 s hs _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩), hs⟩) ht
    (left_mem_Icc.2 zero_le_one)⟩

/-- A point at which the surface stands still is joined to the time zero. -/
theorem exists_joinedIn_of_rests {S : LinkCobordism L₀ L₁} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ S.carrier) :
    ∃ q : EuclideanSpace ℝ (Fin 3) × ℝ, q.2 = 0 ∧ JoinedIn S.surface (x, t) q :=
  ⟨(x, 0), rfl, joinedIn_of_continuousOn (A := S.surface) (f := fun s => (x, s))
    (convex_Icc (0 : ℝ) 1)
    (by fun_prop) (fun s hs => ⟨h s hs, hs⟩) ht (left_mem_Icc.2 zero_le_one)⟩

/-- A death has the property: a point of a dying circle runs back in time along the circles. -/
theorem reachesBottom_of_isDeathStep (hs : IsDeathStep F G E s) : ReachesBottom E := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  by_cases hc : x ∈ vertCylinder (Metric.closedBall c r)
  swap
  · exact exists_joinedIn_of_rests ht fun s hs => (hout s hs x hc).2 ((hout t ht x hc).1 hx)
  obtain ⟨hh, hxt⟩ := (hin t ht x hc).1 hx
  obtain ⟨v, hv, hxv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
      vertProj x = c + Real.sqrt (ρ t) • v := by
    rw [← hxt, Real.sqrt_sq (norm_nonneg _)]
    rcases eq_or_ne (vertProj x - c) 0 with h0 | h0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by rw [h0, norm_zero, zero_smul, add_zero,
        ← sub_eq_zero, h0]⟩
    · exact ⟨‖vertProj x - c‖⁻¹ • (vertProj x - c), norm_smul_inv_norm h0,
        by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0), add_sub_cancel]⟩
  have hρ' : ∀ s ∈ Icc 0 t, 0 ≤ ρ s ∧ ρ s ≤ r ^ 2 := fun s hs => by
    rcases hs.2.eq_or_lt with rfl | hst
    · rw [← hxt]
      have : ‖vertProj x - c‖ ≤ r := by simpa [vertCylinder, dist_eq_norm] using hc
      exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) this 2⟩
    · have htτ : t ≤ τ := not_lt.1 fun h' => by
        linarith [(hρ t ht).2 h', sq_nonneg ‖vertProj x - c‖]
      have := (hρ s ⟨hs.1, hs.2.trans ht.2⟩).1 (hst.trans_le htτ)
      exact ⟨this.1.le, this.2.le⟩
  have hmem : ∀ s ∈ Icc 0 t, (lift (c + Real.sqrt (ρ s) • v) h, s) ∈ E.surface ∩
      {p | vertProj p.1 ∈ Metric.closedBall c r} := fun s hs => by
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    have hb : vertProj (lift (c + Real.sqrt (ρ s) • v) h) ∈ Metric.closedBall c r := by
      rw [vertProj_lift, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_iff.2 ⟨hr.le, (hρ' s hs).2⟩
    refine ⟨⟨(hin s hs1 _ hb).2 ⟨lift_apply_two _ _, ?_⟩, hs1⟩, hb⟩
    rw [vertProj_lift, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hρ' s hs).1]
  have hcont : ContinuousOn ρ (Icc 0 t) := by
    refine (continuousOn_image_of_isCompact (E.isCompact'.inter_right
      (Metric.isClosed_closedBall.preimage (continuous_vertProj.comp continuous_fst)))
      continuous_snd (v := fun p => ‖vertProj p.1 - c‖ ^ 2)
      (((continuous_vertProj.comp continuous_fst).sub continuous_const).norm.pow 2)
      fun p hp => ((hin p.2 hp.1.2 p.1 hp.2).1 hp.1.1).2.symm).mono
      fun s hs => ⟨_, hmem s hs, rfl⟩
  refine ⟨(lift (c + Real.sqrt (ρ 0) • v) h, 0), rfl, ?_⟩
  have := joinedIn_of_continuousOn (A := E.surface)
    (f := fun s => (lift (c + Real.sqrt (ρ s) • v) h, s)) (convex_Icc 0 t)
    (((continuous_lift h).comp_continuousOn (continuousOn_const.add
      ((Real.continuous_sqrt.comp_continuousOn hcont).smul continuousOn_const))).prodMk
        continuousOn_id) (fun s hs => (hmem s hs).1) (right_mem_Icc.2 ht.1) (left_mem_Icc.2 ht.1)
  simp only [← hxv] at this
  rwa [show lift (vertProj x) h = x by rw [← hh, lift_vertProj]] at this

/-- A saddle has the property: inside its level a point over the square runs along the curve to
the lower or to the upper side of the square, and then back in time along that side. -/
theorem reachesBottom_of_isSaddleStep (hs : IsSaddleStep F G E s) : ReachesBottom E := by
  obtain ⟨e, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hprof, -⟩ := hs
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  by_cases hc : x ∈ vertCylinder (e '' unitSquare)
  swap
  · exact exists_joinedIn_of_rests ht fun s hs => (hout s hs x hc).2 ((hout t ht x hc).1 hx)
  have he : Continuous e := e.toAffineMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toAffineMap.continuous_of_finiteDimensional
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ unitSquare ↔
      z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1 := fun z => and_congr abs_le abs_le
  let A : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := E.surface ∩ {p | vertProj p.1 ∈ e '' unitSquare}
  let D : Set (ℝ × ℝ) := {y | y.1 ∈ Icc (-1 : ℝ) 1 ∧ y.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ γ y.1 y.2}
  let g : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun ε y =>
    (lift (e !₂[ε * Real.sqrt (γ y.1 y.2), y.1]) h, y.2)
  have hA : IsCompact A := by
    have hu : IsClosed unitSquare := by
      rw [show unitSquare = {z | |z 0| ≤ 1} ∩ {z | |z 1| ≤ 1} from rfl]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const)
    refine E.isCompact'.inter_right ?_
    have : {p : EuclideanSpace ℝ (Fin 3) × ℝ | vertProj p.1 ∈ e '' unitSquare} =
        (fun p => e.symm (vertProj p.1)) ⁻¹' unitSquare := by
      ext p
      exact ⟨fun ⟨z, hz, hp⟩ => by rw [mem_preimage, ← hp, e.symm_apply_apply]; exact hz,
        fun hp => ⟨_, hp, e.apply_symm_apply _⟩⟩
    rw [this]
    exact hu.preimage (he'.comp (continuous_vertProj.comp continuous_fst))
  -- the points over the square
  have hgA : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ y ∈ D, g ε y ∈ A := by
    rintro ε hε ⟨q, s⟩ ⟨hq, hs, h0⟩
    simp only at hq hs h0
    have hz : (!₂[ε * Real.sqrt (γ q s), q] : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := by
      refine (hsq _).2 ⟨?_, hq⟩
      show ε * Real.sqrt (γ q s) ∈ _
      rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one, mul_pow, hε, one_mul, Real.sq_sqrt h0]
      exact (hlt s hs q hq).le
    have hv : vertProj (g ε (q, s)).1 ∈ e '' unitSquare := by
      rw [vertProj_lift]
      exact mem_image_of_mem e hz
    refine ⟨⟨(hin s hs _ hv).2 ⟨lift_apply_two _ _, _, (vertProj_lift _ _).symm, ?_⟩, hs⟩, hv⟩
    show (ε * Real.sqrt (γ q s)) ^ 2 = γ q s
    rw [mul_pow, hε, one_mul, Real.sq_sqrt h0]
  have hAD : ∀ p ∈ A, ((e.symm (vertProj p.1)) 1, p.2) ∈ D ∧
      γ ((e.symm (vertProj p.1)) 1) p.2 = (e.symm (vertProj p.1)) 0 ^ 2 := by
    rintro p ⟨⟨hp, hp'⟩, z, hz, hzp⟩
    obtain ⟨-, z', hz', h0⟩ := (hin p.2 hp' p.1 ⟨z, hz, hzp⟩).1 hp
    obtain rfl : z = z' := e.injective (hzp.trans hz'.symm)
    rw [← hzp, e.symm_apply_apply]
    exact ⟨⟨((hsq z).1 hz).2, hp', h0 ▸ sq_nonneg _⟩, h0.symm⟩
  let u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ × ℝ := fun p => ((e.symm (vertProj p.1)) 1, p.2)
  have hu : Continuous u := by
    have := he'.comp (continuous_vertProj.comp (continuous_fst (X := EuclideanSpace ℝ (Fin 3))
      (Y := ℝ)))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp this).prodMk continuous_snd
  have hv : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (e.symm (vertProj p.1)) 0 ^ 2 := by
    have := he'.comp (continuous_vertProj.comp (continuous_fst (X := EuclideanSpace ℝ (Fin 3))
      (Y := ℝ)))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp this).pow 2
  have hD : u '' A = D := Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact (hAD p hp).1)
    fun y hy => ⟨g 1 y, hgA 1 (one_pow 2) y hy, by simp [u, g, vertProj_lift]⟩
  have hγ : ContinuousOn (fun y : ℝ × ℝ => γ y.1 y.2) D :=
    hD ▸ continuousOn_image_of_isCompact hA hu hv fun p hp => (hAD p hp).2
  have hDc : IsClosed D := hD ▸ (hA.image hu).isClosed
  have hg : ∀ ε, ContinuousOn (g ε) D := fun ε => by
    refine ((continuous_lift h).comp_continuousOn (he.comp_continuousOn ?_)).prodMk
      continuousOn_snd
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hγ)
    · exact continuousOn_fst
  -- the curve runs through the square at the time of the saddle
  have hτ : ∀ q ∈ Icc (-1 : ℝ) 1, (q, τ) ∈ D := fun q hq => by
    have hcl : IsClosed {s | (q, s) ∈ D} :=
      hDc.preimage (continuous_const.prodMk continuous_id)
    rcases hprof with hp | hp
    · have h1 : Ico 0 τ ⊆ {s | (q, s) ∈ D} := fun s hs =>
        ⟨hq, ⟨hs.1, hs.2.le.trans hτ1.le⟩, ((hp s ⟨hs.1, hs.2.le.trans hτ1.le⟩).1 hs.2 q hq).le⟩
      exact hcl.closure_subset_iff.2 h1 (by rw [closure_Ico hτ0.ne]; exact ⟨hτ0.le, le_rfl⟩)
    · have h1 : Ioc τ 1 ⊆ {s | (q, s) ∈ D} := fun s hs =>
        ⟨hq, ⟨hτ0.le.trans hs.1.le, hs.2⟩, ((hp s ⟨hτ0.le.trans hs.1.le, hs.2⟩).2 hs.1 q hq).le⟩
      exact hcl.closure_subset_iff.2 h1 (by rw [closure_Ioc hτ1.ne]; exact ⟨le_rfl, hτ1.le⟩)
  have hpro : ∀ s ∈ Icc (0 : ℝ) 1, (∀ q ∈ Icc (-1 : ℝ) 1, (q, s) ∈ D) ∨
      IsCutProfile fun q => γ q s := fun s hs => by
    rcases lt_trichotomy s τ with h' | rfl | h' <;> rcases hprof with hp | hp
    · exact .inl fun q hq => ⟨hq, hs, ((hp s hs).1 h' q hq).le⟩
    · exact .inr ((hp s hs).1 h')
    · exact .inl hτ
    · exact .inl hτ
    · exact .inr ((hp s hs).2 h')
    · exact .inl fun q hq => ⟨hq, hs, ((hp s hs).2 h' q hq).le⟩
  have hcut : ∀ {s q : ℝ}, s ∈ Icc (0 : ℝ) 1 → IsCutProfile (fun q => γ q s) →
      q ∈ Icc (-1 : ℝ) 1 → 0 ≤ γ q s →
        (∀ w ∈ Icc (-1 : ℝ) q, (w, s) ∈ D) ∨ ∀ w ∈ Icc q 1, (w, s) ∈ D := by
    rintro s q hs ⟨q₁, q₂, -, h12, -, hq'⟩ hq h0
    rcases le_or_gt q q₁ with h1 | h1
    · exact .inl fun w hw => ⟨⟨hw.1, hw.2.trans hq.2⟩, hs, not_lt.1 fun h' =>
        ((((hq' w ⟨hw.1, hw.2.trans hq.2⟩).1.1 h').1.trans_le hw.2).not_ge h1)⟩
    · have h2 : q₂ ≤ q := not_lt.1 fun h2 => ((hq' q hq).1.2 ⟨h1, h2⟩).not_ge h0
      exact .inr fun w hw => ⟨⟨hq.1.trans hw.1, hw.2⟩, hs, not_lt.1 fun h' =>
        ((((hq' w ⟨hq.1.trans hw.1, hw.2⟩).1.1 h').2.trans_le h2).not_ge hw.1)⟩
  have hside : ∀ δ : ℝ, δ = 1 ∨ δ = -1 → ∀ s ∈ Icc (0 : ℝ) 1, (δ, s) ∈ D := by
    intro δ hδ s hs
    have hδ' : δ ∈ Icc (-1 : ℝ) 1 := by rcases hδ with rfl | rfl <;> norm_num
    refine (hpro s hs).elim (fun h' => h' δ hδ') ?_
    rintro ⟨q₁, q₂, h1, -, h2, hq'⟩
    refine ⟨hδ', hs, not_lt.1 fun h' => ?_⟩
    have := (hq' δ hδ').1.1 h'
    rcases hδ with rfl | rfl <;> linarith [this.1, this.2]
  obtain ⟨z, hz, hzx⟩ := hc
  obtain ⟨hh, z', hz', h0⟩ := (hin t ht x ⟨z, hz, hzx⟩).1 hx
  obtain rfl : z = z' := e.injective (hzx.trans hz'.symm)
  have hz1 := ((hsq z).1 hz).2
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ ∀ w ∈ uIcc (z 1) δ, (w, t) ∈ D := by
    rcases hpro t ht with h' | h'
    · exact ⟨1, .inl rfl, fun w hw => h' w (by
        rw [uIcc_of_le hz1.2] at hw
        exact ⟨hz1.1.trans hw.1, hw.2⟩)⟩
    · rcases hcut ht h' hz1 (h0 ▸ sq_nonneg _) with h' | h'
      · exact ⟨-1, .inr rfl, fun w hw => h' w (by rwa [uIcc_of_ge hz1.1] at hw)⟩
      · exact ⟨1, .inl rfl, fun w hw => h' w (by rwa [uIcc_of_le hz1.2] at hw)⟩
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * Real.sqrt (γ (z 1) t) = z 0 := by
    rw [← h0, Real.sqrt_sq_eq_abs]
    rcases abs_choice (z 0) with h' | h'
    · exact ⟨1, one_pow 2, by rw [h', one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h']; ring⟩
  have hgx : g ε (z 1, t) = (x, t) := by
    refine Prod.ext ?_ rfl
    show lift (e !₂[ε * Real.sqrt (γ (z 1) t), z 1]) h = x
    rw [hεz, show (!₂[z 0, z 1] : EuclideanSpace ℝ (Fin 2)) = z by ext i; fin_cases i <;> rfl,
      hzx, ← hh, lift_vertProj]
  refine ⟨g ε (δ, 0), rfl, JoinedIn.trans (y := g ε (δ, t)) ?_ ?_⟩
  · rw [← hgx]
    exact joinedIn_of_continuousOn (A := E.surface) (f := fun w => g ε (w, t))
      (convex_uIcc (z 1) δ) ((hg ε).comp (by fun_prop) hδD) (fun w hw => (hgA ε hε _ (hδD w hw)).1)
      left_mem_uIcc right_mem_uIcc
  · exact joinedIn_of_continuousOn (A := E.surface) (f := fun s => g ε (δ, s))
      (convex_Icc 0 1) ((hg ε).comp (by fun_prop) (hside δ hδ))
      (fun s hs => (hgA ε hε _ (hside δ hδ s hs)).1) ht (left_mem_Icc.2 zero_le_one)

/-- An elementary cobordism has the property, unless it is a birth. -/
theorem reachesBottom_of_isRealizedBy (hs : s.kind ≠ .birth) (h : s.IsRealizedBy F G E) :
    ReachesBottom E := by
  unfold MovieStep.IsRealizedBy at h
  split at h
  · obtain ⟨Φ, e, hΦ, -⟩ := h
    exact reachesBottom_of_isTrace hΦ
  · obtain ⟨Φ, e, -, -, -, -, hΦ, -⟩ := h
    exact reachesBottom_of_isTrace hΦ
  · exact absurd ‹_› hs
  · exact reachesBottom_of_isDeathStep h
  · exact reachesBottom_of_isSaddleStep h

/-- A cobordism that shows a step has the property, unless the step is a birth. -/
theorem reachesBottom_of_isShownBy (hs : s.kind ≠ .birth) (h : s.IsShownBy F G E) :
    ReachesBottom E := by
  obtain ⟨F', G', I, E', I', ⟨Φ, e, hI, -⟩, hE, ⟨Φ', e', hI', -⟩, hiso⟩ := h
  exact (((reachesBottom_of_isTrace hI).stack (reachesBottom_of_isRealizedBy hs hE)).stack
    (reachesBottom_of_isTrace hI')).of_isotopicB hiso

/-- **The surface of a band disc has no component away from the knot.** -/
theorem reachesBottom_of_bandMovie {i : Fin 2} {F : Frame knotCode} {Z : Frame emptyCode}
    {J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y)} {m : Knot.Movie (bandCode i) emptyCode}
    {S : LinkCobordism F.link Z.link} (hm : IsCappingMovie m)
    (h : (bandMovie i m).Represents F J Z S) : ReachesBottom S :=
  represents_comp_induction (P := fun _ S => ReachesBottom S) (fun hiso hT => hT.of_isotopicB hiso)
    (fun hs hE hS => hS.stack (reachesBottom_of_isRealizedBy
      (by rcases hs with h | h | h <;> simp [h]) hE))
    (fun J G S hS => reachesBottom_of_isShownBy (by simp [bandStep, MovieStep.kind])
      ((Movie.represents_single _ F J G S).1 hS).2) hm h

end FurtherNotions.HaydenSundberg

end
