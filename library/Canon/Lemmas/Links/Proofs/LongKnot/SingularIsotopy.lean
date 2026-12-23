/-
Isotopy of singular long knots, by families in space and by families of projections and heights.
-/
import Canon.Lemmas.Links.Proofs.LongKnot.DoublePointTurn

/-!
# Isotopy of singular long knots with given signs

Singular long knots are isotopic when a smooth family of singular long knots joins them. If the
double points of both knots have given signs in the projection to a plane, then they are also joined
by a chain of families all of whose members have these signs. Indeed, where a double point has the
wrong sign on the way, all members of the family are turned about it. The normal of the plane of the
two velocities is turned to a direction on the correct side to which it is never opposite, so it
does not leave this side at the two ends of the family.

* `Published.Links.SingularIsotopy.exists_turned`: one double point is corrected.
* `Published.Links.SingularIsotopy.isotopic_iff`: isotopy by families of projections and heights
  with given signs is isotopy of singular long knots.
-/

open Knot Published.Links.DoublePointTurn Published.Links.SingularCurve Published.LongKnot Set
  Submodule

open scoped ContDiff Matrix Topology

namespace Published.Links.SingularIsotopy

variable {k : ℕ} {ε : Fin k → ℝ} {F : ℝ → SingularLongKnot k}

/-- The oriented area of the projected velocities, in coordinates. -/
theorem area_eq (K : SingularLongKnot k) (i : Fin k) : area K i =
    deriv K.toFun (K.branch i true) 0 * deriv K.toFun (K.branch i false) 1 -
      deriv K.toFun (K.branch i true) 1 * deriv K.toFun (K.branch i false) 0 := by
  simp only [area, deriv_proj, Descending.det2]

/-- In a bounded family of singular long knots the `i`-th double point is gradually given the sign
of `ε i`. The correct signs of double points stay correct meanwhile. -/
theorem exists_turned (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2)
    (hR : ∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) {i : Fin k} (hε : ε i ≠ 0)
    (hr : ∃ r > 0, ∀ u j, j ≠ i →
      r < ‖(F u).toFun ((F u).branch j true) - (F u).toFun ((F u).branch i true)‖)
    (hC : ∃ C, ∀ u, ‖(F u).toFun ((F u).branch i true)‖ ≤ C) :
    ∃ G : ℝ → ℝ → SingularLongKnot k,
      (ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (G q.1 q.2.1).toFun q.2.2) ∧
      (∃ R : ℝ, ∀ s u t, R ≤ |t| → (G s u).toFun t = LongKnot.line t) ∧ (∀ u, G 0 u = F u) ∧
      (∀ s u j, 0 < ε j * area (F u) j → 0 < ε j * area (G s u) j) ∧
      ∀ u, 0 < ε i * area (G 1 u) i := by
  obtain ⟨R, hR'⟩ := hR
  obtain ⟨r, hr, hsep⟩ := hr
  obtain ⟨C, hC⟩ := hC
  let p (u : ℝ) : EuclideanSpace ℝ (Fin 3) := (F u).toFun ((F u).branch i true)
  let v (b : Bool) (u : ℝ) : EuclideanSpace ℝ (Fin 3) := deriv (F u).toFun ((F u).branch i b)
  have hβ (b : Bool) := contDiff_branch hF ⟨R, hR'⟩ i b
  have hp : ContDiff ℝ ∞ p := hF.comp (contDiff_id.prodMk (hβ true))
  have hv (b : Bool) : ContDiff ℝ ∞ (v b) := by
    simp only [v, deriv_eq_fderiv hF]
    exact ((hF.fderiv_right (m := ∞) le_rfl).comp (contDiff_id.prodMk (hβ b))).clm_apply
      contDiff_const
  -- the normal of the plane of the two velocities
  obtain ⟨n, hn⟩ : ∃ n : ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ u, n u = WithLp.toLp 2 ((v true u).ofLp ⨯₃ (v false u).ofLp) := ⟨_, fun _ => rfl⟩
  have hns : ContDiff ℝ ∞ n := funext hn ▸ contDiff_cross (hv true) (hv false)
  have hn0 (u : ℝ) : n u ≠ 0 := hn u ▸ cross_ne_zero ((F u).transversal' i)
  obtain ⟨e, he, he2, hwe⟩ := exists_direction hns hε
  let w (u : ℝ) : EuclideanSpace ℝ (Fin 3) := ‖n u‖⁻¹ • n u
  have hw : ContDiff ℝ ∞ w := ((hns.norm ℝ hn0).inv fun u => norm_ne_zero_iff.2 (hn0 u)).smul hns
  have hw1 (u : ℝ) : ‖w u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hn0 u)
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 (s : ℝ) : 0 ≤ σ s := Real.smoothTransition.nonneg s
  have hline (u t : ℝ) (ht : max R (C + r) ≤ |t|) (s : ℝ) :
      turn r e (p u) (w u) (σ s) ((F u).toFun t) = LongKnot.line t := by
    have h1 : ‖LongKnot.line t‖ = |t| := by
      simp [EuclideanSpace.norm_eq, LongKnot.line, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    rw [hR' u t (le_of_max_le_left ht), turn_of_le hr]
    have h2 := norm_sub_norm_le (LongKnot.line t) (p u)
    have h3 := le_of_max_le_right ht
    have h4 := hC u
    rw [h1] at h2
    dsimp only [p] at h2 ⊢
    linarith
  have hT (s u : ℝ) := contDiff_turn (r := r) (p := fun _ => p u) (v := fun _ => w u)
    (σ := fun _ => σ s) he contDiff_const contDiff_const contDiff_const contDiff_id
    (fun _ => hw1 u) (fun _ => hwe u) fun _ => hσ0 s
  choose G hG hGb using fun s u => exists_image (F u) (hT s u).1 (hT s u).2
    (unturn_turn r e (p u) (w u) (σ s)) ⟨_, fun t ht => hline u t ht s⟩
  -- away from the `i`-th double point nothing has changed
  have hout (s u : ℝ) (j : Fin k) (hj : j ≠ i) : area (G s u) j = area (F u) j := by
    have h (b : Bool) : (G s u).toFun =ᶠ[𝓝 ((F u).branch j b)] (F u).toFun := by
      have h1 : r < ‖(F u).toFun ((F u).branch j b) - p u‖ := by
        cases b
        · exact apply_branch (F u) j ▸ hsep u j hj
        · exact hsep u j hj
      filter_upwards [((F u).contDiff'.continuous.sub continuous_const).norm.continuousAt.eventually
        (lt_mem_nhds h1)] with t ht
      exact (hG s u t).trans (turn_of_le hr ht.le)
    rw [area_eq, area_eq, hGb, (h true).deriv_eq, (h false).deriv_eq]
  -- at the `i`-th double point the velocities are turned
  have hvel (s u : ℝ) (b : Bool) : deriv (G s u).toFun ((F u).branch i b) =
      -(ℝ ∙ (w u + σ s • e)).reflection (v b u) := by
    have h0 : (F u).toFun ((F u).branch i b) = p u := by
      cases b
      · exact (apply_branch (F u) i).symm
      · rfl
    have h1 : (G s u).toFun = fun t => turn r e (p u) (w u) (σ s) ((F u).toFun t) :=
      funext (hG s u)
    have h2 : v b u ∈ (ℝ ∙ w u)ᗮ := by
      rw [mem_orthogonal_singleton_iff_inner_right, real_inner_smul_left, hn]
      cases b
      · rw [(inner_cross _ _).2, mul_zero]
      · rw [(inner_cross _ _).1, mul_zero]
    rw [h1, ← h0, deriv_turn ((F u).contDiff'.differentiable (by simp) _),
      reflection_mem_subspace_orthogonalComplement_eq_neg h2, map_neg]
  have harea (u : ℝ) : area (F u) i = ‖n u‖ * w u 2 := by
    have h : n u 2 = ‖n u‖ * w u 2 := by
      simp only [w, PiLp.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (hn0 u))]
    rw [← h, hn, area_eq]
    rfl
  have hturned (s u : ℝ) :
      area (G s u) i = ‖n u‖ * (ℝ ∙ (w u + σ s • e)).reflection (w u) 2 := by
    have h : n u = ‖n u‖ • w u := (smul_inv_smul₀ (norm_ne_zero_iff.2 (hn0 u)) _).symm
    have h' := congrArg (fun x => (ℝ ∙ (w u + σ s • e)).reflection x 2) h
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul] at h'
    rw [← h', hn, ← reflection_cross (add_smul_ne_zero (hw1 u) he (hwe u) (hσ0 s)), area_eq, hGb,
      hvel, hvel]
    simp only [PiLp.neg_apply, neg_mul_neg]
  have hpos (s u : ℝ) (h : σ s = 1 ∨ 0 < ε i * area (F u) i) : 0 < ε i * area (G s u) i := by
    have hN := norm_pos_iff.2 (hn0 u)
    rw [hturned, mul_left_comm]
    refine mul_pos hN (reflection_pos (hw1 u) he (hwe u) (hσ0 s) (Real.smoothTransition.le_one s)
      he2 (h.imp_right fun h => ?_))
    rw [harea, mul_left_comm] at h
    exact pos_of_mul_pos_right h hN.le
  refine ⟨G, ?_, ⟨_, fun s u t ht => (hG s u t).trans (hline u t ht s)⟩,
    fun u => SingularLongKnot.ext_toFun (funext fun t => (hG 0 u t).trans ?_), fun s u j h => ?_,
    fun u => hpos 1 u (Or.inl Real.smoothTransition.one)⟩
  · simp only [hG]
    exact (contDiff_turn he (hp.comp (contDiff_fst.comp contDiff_snd))
      (hw.comp (contDiff_fst.comp contDiff_snd)) (hσ.comp contDiff_fst) (hF.comp contDiff_snd)
      (fun q => hw1 q.2.1) (fun q => hwe q.2.1) fun q => hσ0 q.1).1
  · rw [show σ 0 = 0 from Real.smoothTransition.zero]
    exact turn_zero _ _ _ _ _
  · by_cases hj : j = i
    · subst hj
      exact hpos s u (Or.inr h)
    · rwa [hout s u j hj]

/-- A smooth family of singular long knots with the signs `ε` gives a smooth family of projections
and heights. -/
theorem isotopic_of_hasSigns (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2)
    (hR : ∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t)
    (h : ∀ u, HasSigns ε (F u)) : Descending.Isotopic ε (curve (F 0)) (curve (F 1)) := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hF' : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F (σ p.1)).toFun p.2 :=
    hF.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨B, hB⟩ := exists_abs_branch_le hF hR (1 / 2)
  obtain ⟨R, hR⟩ := hR
  have hb (l : Fin k) (b : Bool) := contDiff_branch hF' ⟨R, fun u => hR (σ u)⟩ l b
  refine Relation.EqvGen.rel _ _ ⟨max R (|B| + 1), fun u => curve (F (σ u)), ⟨?_, ?_,
    fun i => hb i true, fun i => hb i false, fun u => isSingularLong_curve (h _) (fun j b => ?_)
      (lt_max_of_lt_right (by positivity)) fun t ht => hR _ t (le_of_max_le_left ht)⟩, ?_, ?_⟩
  · exact ((contDiff_euclidean (𝕜 := ℝ)).1 hF' 0).prodMk ((contDiff_euclidean (𝕜 := ℝ)).1 hF' 1)
  · exact (contDiff_euclidean (𝕜 := ℝ)).1 hF' 2
  · have h1 := hB (σ u) ⟨by linarith [Real.smoothTransition.nonneg u],
      by linarith [Real.smoothTransition.le_one u]⟩ j b
    exact lt_max_of_lt_right ((h1.trans (le_abs_self B)).trans_lt (lt_add_one _))
  · simp [σ]
  · simp [σ]

/-- Isotopic singular long knots with the signs `ε` are joined by families with these signs, also if
the signs of the double points in `S` are at first different in between. -/
theorem isotopic_of_family (S : Finset (Fin k)) :
    ∀ F : ℝ → SingularLongKnot k, (ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).toFun p.2) →
      (∃ R : ℝ, ∀ u t, R ≤ |t| → (F u).toFun t = LongKnot.line t) → HasSigns ε (F 0) →
      HasSigns ε (F 1) → (∀ i ∉ S, ∀ u, 0 < ε i * area (F u) i) →
      Descending.Isotopic ε (curve (F 0)) (curve (F 1)) := by
  induction S using Finset.induction_on with
  | empty => exact fun F hF hR _ _ h => isotopic_of_hasSigns hF hR fun u i => h i (by simp) u
  | insert i S _ ih =>
    intro F hF hR h0 h1 h
    let σ := Real.smoothTransition
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have hσ01 (u : ℝ) : σ u ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have hp (j : Fin k) : Continuous fun u => (F u).toFun ((F u).branch j true) :=
      hF.continuous.comp (continuous_id.prodMk (continuous_branch hF hR j true))
    have hr (j : Fin k) : ∀ᶠ r in 𝓝[>] (0 : ℝ), j ≠ i → ∀ u ∈ Icc (0 : ℝ) 1,
        r < ‖(F u).toFun ((F u).branch j true) - (F u).toFun ((F u).branch i true)‖ := by
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun r h => absurd hj h
      have hne (u : ℝ) :
          (F u).toFun ((F u).branch j true) ≠ (F u).toFun ((F u).branch i true) := fun e => by
        rcases ((F u).eq_iff' _ _).1 e with e | ⟨l, b, e, e'⟩
        · exact hj ((F u).branch_injective' _ _ _ _ e).1
        · exact hj (((F u).branch_injective' _ _ _ _ e).1.trans
            ((F u).branch_injective' _ _ _ _ e').1.symm)
      obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_forall_le'
        (((hp j).sub (hp i)).norm.continuousOn (s := Icc 0 1)) (a := 0) fun u _ =>
          norm_pos_iff.2 (sub_ne_zero.2 (hne u))
      filter_upwards [Ioo_mem_nhdsGT hr] with r' h' _ u hu
      exact h'.2.trans_le (hr' u hu)
    obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 hr).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hp i).continuousOn (s := Icc 0 1))
    obtain ⟨G, hG, ⟨R, hR'⟩, hG0, hGS, hGi⟩ := exists_turned (ε := ε) (F := fun u => F (σ u))
      (hF.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)) (hR.imp fun R h u => h (σ u))
      (left_ne_zero_of_mul (h0 i).ne') ⟨r, hr0, fun u j hj => hr j hj (σ u) (hσ01 u)⟩
      ⟨C, fun u => hC (σ u) (hσ01 u)⟩
    have h2 := isotopic_of_hasSigns (F := fun s => G s 0)
      (hG.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) ⟨R, fun s => hR' s 0⟩
      fun s j => hGS s 0 j (by simpa [σ] using h0 j)
    have h3 := isotopic_of_hasSigns (F := fun s => G s 1)
      (hG.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) ⟨R, fun s => hR' s 1⟩
      fun s j => hGS s 1 j (by simpa [σ] using h1 j)
    have h4 := ih (G 1) (hG.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
      ⟨R, hR' 1⟩ (fun j => hGS 1 0 j (by simpa [σ] using h0 j))
      (fun j => hGS 1 1 j (by simpa [σ] using h1 j)) fun j hj u => ?_
    · simp only [hG0, σ, Real.smoothTransition.zero, Real.smoothTransition.one] at h2 h3
      exact (h2.trans _ _ _ h4).trans _ _ _ (h3.symm _ _)
    · by_cases hji : j = i
      · exact hji ▸ hGi u
      · exact hGS 1 u j (h j (by simp [hji, hj]) (σ u))

/-- Singular long knots with the signs `ε` are isotopic exactly when their projections and heights
are joined by families with the signs `ε`. -/
theorem isotopic_curve_iff {K K' : SingularLongKnot k} (hK : HasSigns ε K) (hK' : HasSigns ε K') :
    Descending.Isotopic ε (curve K) (curve K') ↔ SingularIsotopic K K' := by
  constructor
  · intro h
    obtain h | ⟨L, L', -, -, h1, h2, h⟩ := singularIsotopic_of_isotopic h
    · exact curve_injective h ▸
        ⟨fun _ => K, K.contDiff'.comp contDiff_snd, K.eq_line'.imp fun _ h _ => h, rfl, rfl⟩
    · rwa [← curve_injective h1, ← curve_injective h2]
  · rintro ⟨F, hF, hR, rfl, rfl⟩
    exact isotopic_of_family Finset.univ F hF hR hK hK' fun i hi => absurd (Finset.mem_univ i) hi

/-- `Descending.Isotopic` is the relation `Published.LongKnot.SingularIsotopic` on the singular long
knots whose double points have the signs `ε` in the projection: two plane curves with heights are
isotopic for `ε` exactly when they are equal or are the projections and heights of isotopic singular
long knots with these signs. The members of an isotopy between them may have other signs. -/
theorem isotopic_iff {γ γ' : Descending.LongCurve k} : Descending.Isotopic ε γ γ' ↔
    γ = γ' ∨ ∃ K K' : SingularLongKnot k, HasSigns ε K ∧ HasSigns ε K' ∧ curve K = γ ∧
      curve K' = γ' ∧ SingularIsotopic K K' := by
  refine ⟨singularIsotopic_of_isotopic, ?_⟩
  rintro (rfl | ⟨K, K', hK, hK', rfl, rfl, h⟩)
  · exact Relation.EqvGen.refl _
  · exact (isotopic_curve_iff hK hK').2 h

end Published.Links.SingularIsotopy
