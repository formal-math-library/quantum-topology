import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Hole
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.PolarAngle
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Ray
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Turn
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.UnionProduct

/-!
# Arcs at a marked point of the interior

Let a homotopy connect two simple arcs which leave a marked point of the interior on rays, the
second above the first axis. After a turn of the first arc about the point all arcs of the homotopy
leave the point above the first axis. So they are arcs of the surface with a hole below the axis.

## Main statements

* `Published.Links.IntegerLamination.exists_turn`: the turn.
* `Published.Links.IntegerLamination.isIsotopic_of_ray`: the two arcs are isotopic if homotopic arcs
  are isotopic in the surface with the hole.
-/

open Set Topology Real
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram

variable {M : Canon.MarkedSurface} {Q : PunctureChart M} {D D' : CurveDiagram M}
  {i : Fin D.numCurves} {i' : Fin D'.numCurves} {γ γ' : ℝ → M.carrier} {H : ℝ × ℝ → M.carrier}

/-- What holds near an end of the interval holds on short intervals. -/
theorem eventually_forall_Icc {p : ℝ → Prop} (hp : ∀ᶠ u in 𝓝[≥] (0 : ℝ), p u) {σ : ℝ}
    (hσ : 0 < σ) : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc 0 (R / σ), p u := by
  obtain ⟨ε, hε, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset (a := (0 : ℝ))).1 hp
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hε hσ)] with R hR u hu
  exact hsub ⟨hu.1, hu.2.trans_lt ((div_lt_iff₀ hσ).2 hR.2)⟩

/-- Near its ends at the marked point a homotopy stays in the chart. -/
theorem IsInnerHomotopy.eventually_mem_range (h : IsInnerHomotopy γ γ' H) {b : Bool}
    (hb : γ (endParam b) = Q.toFun 0) :
    ∀ᶠ u in 𝓝[≥] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, H (s, orient (!b) u) ∈ range Q.toFun := by
  let p : ℝ → ℝ := fun t ↦ projIcc 0 1 zero_le_one t
  have hpc : Continuous p := by fun_prop
  have hp : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t ↦ Subtype.coe_prop _
  have hp' : ∀ t ∈ Icc (0 : ℝ) 1, p t = t := fun t ht ↦
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hG : Continuous fun q : ℝ × ℝ ↦ H (p q.2, orient (!b) (p q.1)) :=
    h.continuousOn.comp_continuous ((hpc.comp continuous_snd).prodMk
      ((contDiff_orient _).continuous.comp (hpc.comp continuous_fst)))
      fun q ↦ ⟨hp _, orient_mem_Icc _ (hp _)⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      H (p s, orient (!b) (p u)) ∈ range Q.toFun := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦ ?_
    refine hG.continuousAt.eventually (Q.isOpenMap.isOpen_range.mem_nhds ⟨0, ?_⟩)
    beta_reduce
    rw [hp' 0 (left_mem_Icc.2 zero_le_one), orient_zero, Bool.not_not, h.fixed _ (hp s), hb]
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, Icc_mem_nhdsGE one_pos] with u hu hu1 s hs
  simpa only [hp' s hs, hp' u hu1] using hu s hs

/-- If an arc with both ends at the marked point stays simple during a homotopy, then the two ends
can be turned from their first directions to their last ones without meeting. Here `w b` are the
coordinates of the points near the end `b`, and `a b` is the angle at the end of this piece. -/
theorem IsInnerHomotopy.turn_ne (h : IsInnerHomotopy γ γ' H)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t ↦ H (s, t)) (Ioo 0 1)) {l : Bool → ℝ}
    (hl : ∀ b, l b ∈ Ioo (0 : ℝ) (1 / 2)) {w : Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ b, ContinuousOn (w b) (Icc 0 1 ×ˢ Icc 0 (l b)))
    (hQ : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b), Q.toFun (w b (s, u)) = H (s, orient (!b) u))
    (hend : ∀ b, γ (endParam b) = Q.toFun 0)
    (hlin : ∀ b, ∀ s ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc 0 (l b),
      w b (s, u) = (u / l b) • w b (s, l b))
    {a : Bool → ℝ → ℝ} (ha : ∀ b, Continuous (a b))
    (haw : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, w b (s, l b) = polarPlane ‖w b (s, l b)‖ (a b s))
    {b b' : Bool} (hb : b ≠ b') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : ℤ) :
    a b' 0 + t * (a b' 1 - a b' 0) ≠ a b 0 + t * (a b 1 - a b 0) + k * (2 * π) := by
  intro hk
  have hf := hl false
  have ht' := hl true
  have hw0 : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b), w b (s, u) = 0 ↔ u = 0 := by
    refine fun b s hs u hu ↦ ⟨fun h' ↦ by_contra fun hu0 ↦ ?_, ?_⟩
    · refine (h.free s hs (orient (!b) u) ?_).2 (hQ b s hs u hu ▸ h' ▸ Q.zero_mem_marked)
      have := (hl b).2
      have := hu.1.lt_of_ne' hu0
      cases b <;> simp <;> constructor <;> linarith [hu.2]
    · rintro rfl
      refine Q.injective ?_
      rw [hQ b s hs 0 hu, orient_zero, Bool.not_not, h.fixed s hs b, hend]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ s ∈ ({0, 1} : Set ℝ), a true s - a false s ∈
      Ioo (m * (2 * π)) ((m + 1) * (2 * π)) := by
    refine exists_int_sub_mem_Ioo hf.1 ht'.1 (hw false) (hw true)
      (fun s hs ↦ (hw0 false s hs 0 (left_mem_Icc.2 hf.1.le)).2 rfl)
      (fun s hs ↦ (hw0 true s hs 0 (left_mem_Icc.2 ht'.1.le)).2 rfl) (fun s hs u hu v hv e ↦ ?_)
      (hlin false) (hlin true) (ha false).continuousOn (ha true).continuousOn (haw false) (haw true)
    have huv : u = 0 ↔ v = 0 := by rw [← hw0 false s hs u hu, e, hw0 true s hs v hv]
    by_contra hn
    have hu0 : u ≠ 0 := fun h' ↦ hn ⟨h', huv.1 h'⟩
    have hv0 : v ≠ 0 := fun h' ↦ hn ⟨huv.2 h', h'⟩
    have e' : H (s, u) = H (s, 1 - v) := by
      have := congrArg Q.toFun e
      rwa [hQ false s hs u hu, hQ true s hs v hv] at this
    have := hinj s hs ⟨hu.1.lt_of_ne' hu0, by linarith [hu.2, hf.2]⟩
      ⟨by linarith [hv.2, ht'.2], by linarith [hv.1.lt_of_ne' hv0]⟩ e'
    linarith [hu.2, hv.2, hf.2, ht'.2]
  have hx := convex_Ioo _ _ (hm 0 (by simp)) (hm 1 (by simp)) (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul] at hx
  have hno : ∀ n : ℤ, (n : ℝ) * (2 * π) ∉ Ioo (m * (2 * π)) ((m + 1) * (2 * π)) := fun n hn ↦ by
    have e1 : m < n := by exact_mod_cast lt_of_mul_lt_mul_right hn.1 two_pi_pos.le
    have e2 : n < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hn.2 two_pi_pos.le
    omega
  cases b <;> cases b'
  · exact hb rfl
  · refine hno k ?_
    convert hx using 1
    linarith
  · refine hno (-k) ?_
    convert hx using 1
    push_cast
    linarith
  · exact hb rfl

/-- **Turning an arc.** The first arc can be turned about the marked point, and the homotopy can be
changed, so that all arcs leave the point on a ray above the first axis. -/
theorem exists_turn (hD : IsSingleArc D i) (h : IsInnerHomotopy (D.curve i) γ' H)
    (hray : ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ * u) θ)
    (hray' : ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), γ' (orient (!b) u) = Q.polar (σ * u) θ)
    (hinj : D.curve i 0 = Q.toFun 0 → D.curve i 1 = Q.toFun 0 →
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t ↦ H (s, t)) (Ioo 0 1)) :
    ∃ (G : CurveDiagram M) (k : Fin G.numCurves) (K : ℝ × ℝ → M.carrier), D.IsIsotopic G ∧
      IsSingleArc G k ∧ IsInnerHomotopy (G.curve k) γ' K ∧ ∃ l : Bool → ℝ, (∀ b, 0 < l b) ∧
      ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ θ ∈ Ioo 0 π, ∀ s ∈ Icc (0 : ℝ) 1, ∃ ρ > 0,
        ∀ u ∈ Icc 0 (l b), K (s, orient (!b) u) = Q.polar (ρ * u) θ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let B : Bool → Prop := fun b ↦ D.curve i (endParam b) = Q.toFun 0
  -- the rays
  have key : ∀ b, ∃ σ > 0, ∃ θ, ∃ σ' > 0, ∃ θ', B b → θ' ∈ Ioo 0 π ∧
      (∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ * u) θ) ∧
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), γ' (orient (!b) u) = Q.polar (σ' * u) θ' := fun b ↦ by
    by_cases hb : B b
    · obtain ⟨σ, hσ, θ, h1⟩ := hray b hb
      obtain ⟨σ', hσ', θ', hθ', h2⟩ := hray' b hb
      exact ⟨σ, hσ, θ, σ', hσ', θ', fun _ ↦ ⟨hθ', h1, h2⟩⟩
    · exact ⟨1, one_pos, 0, 1, one_pos, 0, fun h ↦ absurd h hb⟩
  choose σ hσ θ σ' hσ' θ' hθ using key
  -- short pieces
  obtain ⟨R, hst, hR, hlR, hpc⟩ : ∃ R, D.IsStraight Q R (fun e ↦ R / σ e.1.1.2)
      (fun e ↦ σ e.1.1.2) (fun e ↦ θ e.1.1.2) ∧ 0 < R ∧ (∀ b, R / σ b < 1 / 2) ∧
      ∀ b, B b → ∀ u ∈ Icc 0 (R / σ b), D.curve i (orient (!b) u) = Q.polar (σ b * u) (θ b) ∧
        γ' (orient (!b) u) = Q.polar (σ' b * u) (θ' b) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, H (s, orient (!b) u) ∈ range Q.toFun := by
    have h3 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ b, R / σ b < 1 / 2 := Filter.eventually_all.2 fun b ↦ by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (hσ b))] with R hR
      rw [div_lt_iff₀ (hσ b)]
      linarith [hR.2]
    have h4 : ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ b, B b → ∀ u ∈ Icc 0 (R / σ b),
        D.curve i (orient (!b) u) = Q.polar (σ b * u) (θ b) ∧
        γ' (orient (!b) u) = Q.polar (σ' b * u) (θ' b) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, H (s, orient (!b) u) ∈ range Q.toFun :=
      Filter.eventually_all.2 fun b ↦ Filter.eventually_imp_distrib_left.2 fun hb ↦
        eventually_forall_Icc ((hθ b hb).2.1.and ((hθ b hb).2.2.and (h.eventually_mem_range hb)))
          (hσ b)
    exact ((eventually_isStraight hD.eq hσ fun b hb ↦ (hθ b hb).2.1).and
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (h3.and h4))).exists
  set l : Bool → ℝ := fun b ↦ R / σ b
  have hl : ∀ b, l b ∈ Ioo (0 : ℝ) (1 / 2) := fun b ↦ ⟨div_pos hR (hσ b), hlR b⟩
  have hσl : ∀ b, σ b * l b = R := fun b ↦ mul_div_cancel₀ _ (hσ b).ne'
  have hr : ∀ b, l b ∈ Icc 0 (l b) := fun b ↦ right_mem_Icc.2 (hl b).1.le
  have hlI : ∀ b, ∀ u ∈ Icc 0 (l b), orient (!b) u ∈ Icc (0 : ℝ) 1 := fun b u hu ↦
    orient_mem_Icc _ ⟨hu.1, hu.2.trans (by linarith [(hl b).2])⟩
  have hfree : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc 0 (l b),
      H (s, orient (!b) u) ∈ M.freePoints := fun b s hs u hu ↦ h.free s hs _ <| by
    have := (hl b).2
    cases b <;> simp <;> constructor <;> linarith [hu.1, hu.2]
  -- the paths near the marked point in the plane, and their angles
  let w : Bool → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun b q ↦ Q.coords (H (q.1, orient (!b) q.2))
  have hQw : ∀ b, B b → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b),
      Q.toFun (w b (s, u)) = H (s, orient (!b) u) := fun b hb s hs u hu ↦
    Q.coords.left_inv ((hpc b hb u hu).2.2 s hs)
  have hwc : ∀ b, B b → ContinuousOn (w b) (Icc 0 1 ×ˢ Icc 0 (l b)) := fun b hb ↦
    Q.coords.contMDiffOn_toFun.continuousOn.comp (h.continuousOn.comp
      (continuousOn_fst.prodMk ((contDiff_orient _).continuous.comp continuous_snd).continuousOn)
      fun q hq ↦ ⟨hq.1, hlI b _ hq.2⟩) fun q hq ↦ (hpc b hb _ hq.2).2.2 _ hq.1
  have hw0 : ∀ b, B b → ∀ s ∈ Icc (0 : ℝ) 1, w b (s, l b) ≠ 0 := fun b hb s hs h' ↦
    (hfree b s hs _ ⟨(hl b).1, le_rfl⟩).2 (hQw b hb s hs _ (hr b) ▸ h' ▸ Q.zero_mem_marked)
  have hws : ∀ b, B b → ∀ u ∈ Icc 0 (l b), w b (0, u) = polarPlane (σ b * u) (θ b) ∧
      w b (1, u) = polarPlane (σ' b * u) (θ' b) := fun b hb u hu ↦ by
    constructor <;> refine Q.injective ?_
    · rw [hQw b hb 0 h0 u hu, h.zero _ (hlI b u hu), (hpc b hb u hu).1]
      rfl
    · rw [hQw b hb 1 h1 u hu, h.one _ (hlI b u hu), (hpc b hb u hu).2.1]
      rfl
  have hang : ∀ b, ∃ a : ℝ → ℝ, Continuous a ∧ (B b → a 0 = θ b ∧
      ∀ s ∈ Icc (0 : ℝ) 1, w b (s, l b) = polarPlane ‖w b (s, l b)‖ (a s)) := fun b ↦ by
    by_cases hb : B b
    · obtain ⟨a, ha, ha0, h'⟩ := exists_polarPlane_eq (w := fun s ↦ w b (s, l b)) (θ := θ b)
        ((hwc b hb).comp (by fun_prop) fun s hs ↦ ⟨hs, hr b⟩) (hw0 b hb) (by
          rw [(hws b hb _ (hr b)).1, norm_polarPlane, hσl, abs_of_pos hR])
      exact ⟨a, ha, fun _ ↦ ⟨ha0, h'⟩⟩
    · exact ⟨0, continuous_const, fun h ↦ absurd h hb⟩
  choose a hac ha using hang
  -- the first arc after the turn
  have he : ∀ e : D.EndsAt (Q.toFun 0), B e.1.1.2 := fun e ↦ by
    have h' : D.curve e.1.1.1 (endParam e.1.1.2) = Q.toFun 0 := e.2
    rwa [hD.eq e.1.1.1] at h'
  have hmove := isEndMove_turn hst hR (θ' := fun e ↦ a e.1.1.2 1) fun e e' hne t ht k ↦ by
    have hbb : e.1.1.2 ≠ e'.1.1.2 := fun hb ↦
      hne (endsAt_ext (Prod.ext ((hD.eq _).trans (hD.eq _).symm) hb))
    have hB : ∀ b, B b := fun b ↦ by
      rcases Bool.eq_or_eq_not b e.1.1.2 with rfl | rfl
      · exact he e
      · rw [← Bool.eq_not.2 hbb.symm]
        exact he e'
    beta_reduce
    rw [← (ha _ (he e)).1, ← (ha _ (he e')).1]
    refine h.turn_ne (hinj (hB false) (hB true)) hl (fun b ↦ hwc b (hB b)) (fun b ↦ hQw b (hB b)) hB
      (fun b s hs u hu ↦ ?_) hac (fun b ↦ (ha b (hB b)).2) hbb ht k
    rcases hs with rfl | rfl
    · rw [(hws b (hB b) u hu).1, (hws b (hB b) _ (hr b)).1, smul_polarPlane]
      congr 1
      field_simp [(hl b).1.ne']
    · rw [(hws b (hB b) u hu).2, (hws b (hB b) _ (hr b)).2, smul_polarPlane]
      congr 1
      field_simp [(hl b).1.ne']
  let G := movedDiagram hst.toHasEndPieces hmove hD.isIrreducible.1 1
  have hDG : D.IsIsotopic G := isIsotopic_movedDiagram _ _ _
  -- the homotopy after the turn
  let κ : Bool → ℝ → ℝ := fun b u ↦ smoothTransition (2 - 3 * (σ b * u) / R)
  have hκc : ∀ b, Continuous (κ b) := fun b ↦ smoothTransition.continuous.comp (by fun_prop)
  have hκl : ∀ b, κ b (l b) = 0 := fun b ↦ smoothTransition.zero_of_nonpos <| by
    rw [hσl, mul_div_assoc, div_self hR.ne']
    norm_num
  let z : Bool → ℝ × ℝ → M.carrier := fun b q ↦
    Q.polar (‖w b (q.1, l b)‖ / l b * q.2) ((1 - κ b q.2) * a b q.1 + κ b q.2 * a b 1)
  have hz0 : ∀ b s, z b (s, 0) = Q.toFun 0 := fun b s ↦ by simp [z]
  classical
  obtain ⟨K, hK, hKm, hKh⟩ : ∃ K : ℝ × ℝ → M.carrier,
      (∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b), K (s, orient (!b) u) =
        if B b then z b (s, u) else H (s, orient (!b) u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (∀ b, l b ≤ orient (!b) t) → K (s, t) = H (s, t)) ∧
      IsInnerHomotopy (fun t ↦ K (0, t)) (fun t ↦ K (1, t)) K := by
    refine h.exists_replace (l := l)
      (z := fun b q ↦ if B b then z b q else H (q.1, orient (!b) q.2)) hl (fun b ↦ ?_)
      (fun b s hs ↦ ?_) (fun b s hs ↦ ?_) fun b s hs u hu ↦ ?_
    · by_cases hb : B b
      · simp only [if_pos hb]
        have hc : Continuous fun q : ℝ × ℝ ↦ Q.polar q.1 q.2 :=
          Q.contMDiff.continuous.comp (contDiff_polarPlane contDiff_fst contDiff_snd).continuous
        have hn : ContinuousOn (fun q : ℝ × ℝ ↦ ‖w b (q.1, l b)‖) (Icc 0 1 ×ˢ Icc 0 (l b)) :=
          ((hwc b hb).comp (by fun_prop) fun q hq ↦ ⟨hq.1, hr b⟩).norm
        have := hκc b
        have := hac b
        exact hc.comp_continuousOn (((hn.div_const _).mul continuousOn_snd).prodMk (by fun_prop))
      · simp only [if_neg hb]
        exact h.continuousOn.comp (continuousOn_fst.prodMk
          ((contDiff_orient _).continuous.comp continuous_snd).continuousOn)
          fun q hq ↦ ⟨hq.1, hlI b _ hq.2⟩
    · split_ifs with hb
      · exact (hz0 b s).trans hb.symm
      · rw [orient_zero, Bool.not_not, h.fixed s hs]
    · split_ifs with hb
      · simp only [z, hκl, div_mul_cancel₀ _ (hl b).1.ne', one_mul, sub_zero, zero_mul, add_zero]
        rw [PunctureChart.polar, ← (ha b hb).2 s hs, hQw b hb s hs _ (hr b)]
      · rfl
    · split_ifs with hb
      · exact ⟨Q.isInteriorPoint _, Q.polar_notMem_marked
          (mul_pos (div_pos (norm_pos_iff.2 (hw0 b hb s hs)) (hl b).1) hu.1).ne' _⟩
      · exact hfree b s hs u hu
  -- it starts with the turned arc and ends with the second one
  have hcase : ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, l b ≤ orient (!b) t) ∨
      ∃ b, ∃ u ∈ Icc 0 (l b), u < l b ∧ t = orient (!b) u := fun t ht ↦ by
    refine or_iff_not_imp_left.2 fun hn ↦ ?_
    push Not at hn
    obtain ⟨b, hb⟩ := hn
    exact ⟨b, _, ⟨(orient_mem_Icc _ ht).1, hb.le⟩, hb, (orient_orient _ _).symm⟩
  have hK0 : EqOn (G.curve i) (fun t ↦ K (0, t)) (Icc 0 1) := fun t ht ↦ by
    rcases movedCurve_cases hst.toHasEndPieces hmove i 1 (by rwa [hD.isArc]) with
      ⟨hold, hv, -⟩ | ⟨e, -, u, hu, rfl, hv, -⟩ <;> refine hv.trans ?_
    · rcases hcase t ht with h' | ⟨b, u, hu, hu', rfl⟩
      · exact ((hKm 0 h0 t h').trans (h.zero t ht)).symm
      · have hb : ¬B b := fun hb ↦ by
          have := hold ⟨⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hD.isArc⟩⟩, hb⟩ rfl
          rw [orient_orient] at this
          exact hu'.not_ge this
        simp only [hK b 0 h0 u hu, if_neg hb, h.zero _ ht]
    · have hb := he e
      simp only [hK _ 0 h0 u (Ico_subset_Icc_self hu), if_pos hb, z, PunctureChart.polar]
      rw [(hws _ hb _ (hr _)).1, norm_polarPlane, hσl, abs_of_pos hR, (ha _ hb).1,
        smoothTransition.one, div_div_cancel₀ hR.ne']
      congr 2
      ring
  have ha1 : ∀ b, B b → ‖w b (1, l b)‖ = σ' b * l b ∧ ∃ k : ℤ, a b 1 = θ' b + k * (2 * π) :=
    fun b hb ↦ by
      have h' := (polarPlane_eq_iff (mul_pos (hσ' b) (hl b).1) (norm_nonneg _)).1
        ((hws b hb _ (hr b)).2.symm.trans ((ha b hb).2 1 h1))
      exact ⟨h'.1.symm, h'.2⟩
  have hK1 : EqOn γ' (fun t ↦ K (1, t)) (Icc 0 1) := fun t ht ↦ by
    rcases hcase t ht with h' | ⟨b, u, hu, -, rfl⟩
    · exact (h.one t ht).symm.trans (hKm 1 h1 t h').symm
    · simp only [hK b 1 h1 u hu]
      split_ifs with hb
      · obtain ⟨e1, k, e2⟩ := ha1 b hb
        simp only [z, PunctureChart.polar, (hpc b hb u hu).2.1, e1, mul_div_cancel_right₀ _
          (hl b).1.ne', e2, ← add_mul, sub_add_cancel, one_mul, polarPlane_add_int_mul]
      · exact (h.one _ ht).symm
  refine ⟨G, i, K, hDG, ⟨hD.eq, hD.isArc, hD.isIrreducible.of_isIsotopic hDG⟩, hKh.congr hK0 hK1,
    fun b ↦ l b / 3, fun b ↦ div_pos (hl b).1 three_pos, fun b hb ↦
      ⟨θ' b, (hθ b hb).1, fun s hs ↦ ⟨_, div_pos (norm_pos_iff.2 (hw0 b hb s hs)) (hl b).1, ?_⟩⟩⟩
  intro u hu
  obtain ⟨-, k, hk⟩ := ha1 b hb
  have hκ1 : κ b u = 1 := smoothTransition.one_of_one_le <| by
    have := mul_le_mul_of_nonneg_left hu.2 (hσ b).le
    rw [le_sub_comm, div_le_iff₀ hR, ← hσl b]
    linarith
  rw [hK b s hs u ⟨hu.1, by linarith [hu.2, (hl b).1]⟩, if_pos hb]
  simp only [z, hκ1, sub_self, zero_mul, zero_add, one_mul, hk, PunctureChart.polar,
    polarPlane_add_int_mul]

/-- **Arcs at a marked point of the interior.** Two simple arcs which leave the point on rays, the
second above the first axis, are isotopic when a homotopy connects them, if this is so for surfaces
with fewer marked points in the interior. The homotopy has to keep the arc simple if both ends are
at the point. -/
theorem isIsotopic_of_ray (hD : IsSingleArc D i) (hD' : IsSingleArc D' i')
    (h : IsInnerHomotopy (D.curve i) (D'.curve i') H)
    (hray : ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D.curve i (orient (!b) u) = Q.polar (σ * u) θ)
    (hray' : ∀ b, D.curve i (endParam b) = Q.toFun 0 → ∃ σ > 0, ∃ θ ∈ Ioo 0 π,
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), D'.curve i' (orient (!b) u) = Q.polar (σ * u) θ)
    (hinj : D.curve i 0 = Q.toFun 0 → D.curve i 1 = Q.toFun 0 →
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t ↦ H (s, t)) (Ioo 0 1))
    (hends : D.curve i 0 = D.curve i 1 → D.curve i 0 ∈ M.boundary ∨ D.curve i 0 = Q.toFun 0)
    (ih : ∀ F : Canon.MarkedSurface, ((F.marked : Set F.carrier) \ F.boundary).ncard <
      ((M.marked : Set M.carrier) \ M.boundary).ncard → HomotopicArcsIsotopic F) :
    D.IsIsotopic D' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨G, k, K, hDG, hG, hK, l, hl, hKr⟩ := exists_turn hD h hray hray' hinj
  have hE : ∀ b, G.curve k (endParam b) = D.curve i (endParam b) := fun b ↦
    (hK.apply_endParam b).symm.trans (h.apply_endParam b)
  -- away from the ends there the arcs do not come near the marked point
  obtain ⟨r, hr, hup⟩ : ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ b, D.curve i (endParam b) = Q.toFun 0 → l b ≤ orient (!b) t) →
      K (s, t) ∉ Q.toFun '' Metric.ball 0 r := by
    let C : Set ℝ := Icc 0 1 ∩
      ⋂ b, {t | D.curve i (endParam b) = Q.toFun 0 → l b ≤ orient (!b) t}
    have hC : IsCompact C := isCompact_Icc.inter_right <| isClosed_iInter fun b ↦ by
      by_cases hb : D.curve i (endParam b) = Q.toFun 0
      · simpa [hb] using isClosed_le continuous_const (contDiff_orient (!b)).continuous
      · simp [hb]
    have hcl := ((isCompact_Icc.prod hC).image_of_continuousOn
      (hK.continuousOn.mono (prod_mono_right inter_subset_left))).isClosed.isOpen_compl
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hcl.preimage Q.contMDiff.continuous) 0 <| by
      rintro ⟨⟨s, t⟩, ⟨hs, ht, htC⟩, e⟩
      have hend : ∀ b, t ≠ endParam b := by
        rintro b rfl
        have h' := mem_iInter.1 htC b ((hE b).symm.trans ((hK.fixed s hs b).symm.trans e))
        rw [← Bool.not_not b, ← orient_zero, Bool.not_not, orient_orient] at h'
        exact (hl b).not_ge h'
      exact (hK.free s hs t ⟨ht.1.lt_of_ne' (hend false), ht.2.lt_of_ne (hend true)⟩).2
        (e ▸ Q.zero_mem_marked)
    exact ⟨r, hr, fun s hs t ht h' ⟨y, hy, e⟩ ↦ hsub hy ⟨(s, t), ⟨hs, ht, mem_iInter.2 h'⟩, e.symm⟩⟩
  refine hDG.trans _ _ _ (isIsotopic_of_hole (Q := Q) hG hD' hK hr (fun s hs t ht hst ↦ ?_)
    (fun b hb ↦ ?_) (fun b hb ↦ hray' b ((h.apply_endParam b).symm.trans hb)) ?_ ih)
  · by_contra hn
    refine hup s hs t (Ioo_subset_Icc_self ht) (fun b hb ↦ le_of_not_gt fun hlt ↦ hn ?_) hst
    obtain ⟨θ, hθ, h'⟩ := hKr b hb
    obtain ⟨ρ, hρ, h''⟩ := h' s hs
    have e := h'' (orient (!b) t) ⟨(orient_mem_Icc _ (Ioo_subset_Icc_self ht)).1, hlt.le⟩
    rw [orient_orient] at e
    refine ⟨_, mul_pos hρ ?_, θ, hθ, e⟩
    cases b <;> simp [ht.1, ht.2]
  · obtain ⟨θ, hθ, h'⟩ := hKr b ((hE b).symm.trans hb)
    obtain ⟨ρ, hρ, h''⟩ := h' 0 h0
    refine ⟨ρ, hρ, θ, hθ, ?_⟩
    filter_upwards [Icc_mem_nhdsGE (hl b), Icc_mem_nhdsGE one_pos] with u hu hu1
    exact (hK.zero _ (orient_mem_Icc _ hu1)).symm.trans (h'' u hu)
  · have e0 : G.curve k 0 = D.curve i 0 := hE false
    have e1 : G.curve k 1 = D.curve i 1 := hE true
    rwa [e0, e1]

end Published.Links.IntegerLamination
