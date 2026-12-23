/-
Drawings of the part of a link outside a disc, fitted to a given chart of the rim.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.ChartCorrection

/-!
# Fitted outer drawings

The part of a link outside a round disc is drawn outside any given round disc, the chart agreeing
on the rim with a given chart, and so that a second round disc is that of a given one apart from
the first.  The link is turned near the rim, away from the second disc, and scaled; a drawing of
the new link across both rims is then corrected along the first rim, away from its segments.

## Main results

* `FloerLinks.Adapted.exists_planeIsotopy_scale`: scalings end isotopies.
* `FloerLinks.Adapted.exists_fittedOutside`: the outer drawing.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

/-- A scaling by a positive factor followed by a translation ends an isotopy of the plane. -/
theorem exists_planeIsotopy_scale {k : ℝ} (hk : 0 < k) (v : ℝ × ℝ) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k • x + v := by
  let s : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hs : Continuous s := continuous_subtype_val.comp continuous_projIcc
  have hpos : ∀ t, 0 < 1 + s t * (k - 1) := fun t => by
    have h : s t ∈ Icc (0 : ℝ) 1 := Subtype.prop _
    nlinarith [mul_nonneg h.1 hk.le, h.2]
  let F : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    (Homeomorph.smulOfNeZero _ (hpos t).ne').trans (Homeomorph.addRight (s t • v))
  have hF : ∀ t x, F t x = (1 + s t * (k - 1)) • x + s t • v := fun t x => by simp [F]
  have hc : Continuous fun p : ℝ × (ℝ × ℝ) => F p.1 p.2 := by
    simp only [hF]
    fun_prop
  refine ⟨⟨F, hc, fun x => ?_⟩, fun x => ?_⟩
  · rw [hF]
    simp [s]
  · show F 1 x = _
    rw [hF]
    simp [s]

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c c' : ℝ × ℝ} {ρ r r' : ℝ}

/-- **Fitted outer drawings.**  The part of a link outside a round disc is drawn outside a given
round disc with a chart that agrees on the rim with a given one, and a round disc apart from it
is taken to a given disc apart. -/
theorem exists_fittedOutside {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) (hρ : 0 < ρ)
    (hL : CrossesRim L c r) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) (hL' : CrossesRim L c' r')
    (hdisj : Disjoint (roundDisc c r) (roundDisc c' r')) :
    ∃ (D : DrawnDiagram) (H₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (o' : ℝ × ℝ) (ρ' : ℝ)
      (co : Fin D.numEdges → Fin n) (uo : Fin D.numEdges → ℝ → ℝ),
      D.IsUncoloured ∧ CrossingsApart D ∧ (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H₁ x) ∧
      H₁ '' roundDisc o ρ = roundDisc c r ∧ EqOn H₁ H (frontier (roundDisc o ρ)) ∧
      RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H₁ (interior (roundDisc c r))ᶜ co uo ∧
      (∀ e, InDisc D (roundDisc o ρ) e ∨
        segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o ρ) = ∅) ∧
      (∀ x, convexHull ℝ (corners D x) ⊆ interior (roundDisc o ρ) ∨
        Disjoint (convexHull ℝ (corners D x)) (roundDisc o ρ)) ∧
      0 < ρ' ∧ Disjoint (roundDisc o ρ) (roundDisc o' ρ') ∧
      H₁ '' roundDisc o' ρ' = roundDisc c' r' ∧
      (∀ e, InDisc D (roundDisc o' ρ') e ∨
        segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc o' ρ') = ∅) ∧
      ∀ x, convexHull ℝ (corners D x) ⊆ interior (roundDisc o' ρ') ∨
        Disjoint (convexHull ℝ (corners D x)) (roundDisc o' ρ') := by
  classical
  have hr := hL.radius_pos
  have hr' := hL'.radius_pos
  -- the second disc is well outside
  obtain ⟨b, hb, hfar⟩ : ∃ b > r ^ 2, ∀ z ∈ roundDisc c' r',
      b < (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 := by
    obtain ⟨w, hw, hmin⟩ := (isCompact_roundDisc c' r').exists_isMinOn
      ⟨c', show (c'.1 - c'.1) ^ 2 + (c'.2 - c'.2) ^ 2 ≤ r' ^ 2 by
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        positivity⟩ (f := fun z : ℝ × ℝ => (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) (by fun_prop)
    have hlt : r ^ 2 < (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2 :=
      not_le.1 fun h => disjoint_left.1 hdisj h hw
    obtain ⟨b, h1, h2⟩ := exists_between hlt
    exact ⟨b, h1, fun z hz => h2.trans_le (hmin hz)⟩
  -- the twist that puts the rim points in place
  obtain ⟨φ, hφc, hφm, hφt, hHφ⟩ := exists_rimLift hH hρ hr hHU
  obtain ⟨ψ, hψm, hψt, hφψ⟩ := exists_angleInverse hφc hφm hφt
  let X := {x | ∃ i t, planeProj (L i t) = x ∧ discFun c r x = 0}
  have : Finite X := hL.finite_rimPoints.to_subtype
  choose θ hθ using fun x : X =>
    exists_angle hr (show discFun c r x.1 = 0 by obtain ⟨-, -, -, h⟩ := x.2; exact h)
  obtain ⟨T, τ, hT, hτ⟩ := exists_twist hr (sub_lt_self (r ^ 2) (half_pos (pow_pos hr 2))) hb θ
    hψm hψt
  -- scaling onto the given disc
  set k : ℝ := ρ / r with hk
  have hk0 : 0 < k := div_pos hρ hr
  let Sc : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := ((Homeomorph.addRight (-c)).trans
    (Homeomorph.smulOfNeZero k hk0.ne')).trans (Homeomorph.addLeft o)
  have hSc : ∀ z, Sc z = o + k • (z - c) := fun z => by simp [Sc, sub_eq_add_neg]
  let M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := T.trans Sc
  have hscale : ∀ (e : ℝ × ℝ) (R : ℝ) z,
      discFun (Sc e) (k * R) (M z) = k ^ 2 * discFun e R (T z) := fun e R z => by
    simp only [M, Homeomorph.trans_apply, hSc, discFun, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
    ring
  have hScc : Sc c = o := by simp [hSc]
  have hkr : k * r = ρ := by rw [hk, div_mul_cancel₀ _ hr.ne']
  have hrim : ∀ t, M (circlePlanePoint c r t) = circlePlanePoint o ρ (τ t) := fun t => by
    rw [show M (circlePlanePoint c r t) = Sc (T (circlePlanePoint c r t)) from rfl, hT.rim, hSc,
      ← hkr]
    ext <;> simp [circlePlanePoint] <;> ring
  have hMouter : ∀ z, discFun o ρ (M z) = k ^ 2 * discFun c r z := fun z => by
    rw [← hScc, ← hkr, hscale]
    simp only [discFun, hT.sqDist_eq]
  have hfixT : ∀ z, b ≤ (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 → T z = z := fun z hz =>
    hT.apply_of_notMem z fun h => h.2.not_ge hz
  have hsmall : ∀ z, discFun (Sc c') (k * r') (M z) ≤ 0 ∨ discFun c' r' z ≤ 0 → T z = z := by
    rintro z (h | h)
    · rw [hscale] at h
      have hmem : T z ∈ roundDisc c' r' :=
        mem_roundDisc_iff_discFun.2 (nonpos_of_mul_nonpos_right h (by positivity))
      refine hfixT z ?_
      rw [← hT.sqDist_eq]
      exact (hfar _ hmem).le
    · exact hfixT z (hfar z (mem_roundDisc_iff_discFun.2 h)).le
  have hMfun : ⇑M = (fun w => o + k • (w - c)) ∘ ⇑T := funext fun w => by simp [M, hSc]
  obtain ⟨L₂, P₂, hP₂, hrel⟩ := exists_shiftedLink hP (T := M)
    (by rw [hMfun]; exact ContDiff.comp (by fun_prop) hT.contDiff) fun z => by
    have h1 : HasFDerivAt (fun w => o + k • (w - c))
        (k • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (T z) :=
      (((hasFDerivAt_id (T z)).sub_const c).const_smul k).const_add o
    rw [hMfun, (h1.comp z (hT.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact fun v w h => hT.regular z (smul_right_injective (ℝ × ℝ) hk0.ne' (by simpa using h))
  have hLo : CrossesRim L₂ o ρ := hL.shifted hρ hrel (pow_ne_zero 2 hk0.ne') fun z hz =>
    ⟨(mul_eq_zero.1 ((hMouter z).symm.trans hz)).resolve_left (pow_ne_zero 2 hk0.ne'),
      Eventually.of_forall hMouter⟩
  have hLi : CrossesRim L₂ (Sc c') (k * r') :=
    hL'.shifted (mul_pos hk0 hr') hrel (pow_ne_zero 2 hk0.ne') fun z hz => by
      have hfix := hsmall z (.inl hz.le)
      rw [hscale, hfix] at hz
      have hz0 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 2 hk0.ne')
      have hopen : IsOpen {w : ℝ × ℝ | b < (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      refine ⟨hz0, (hopen.eventually_mem (hfar z (mem_roundDisc_iff_discFun.2 hz0.le))).mono
        fun w hw => ?_⟩
      rw [hscale, hfixT w (le_of_lt hw)]
  -- both discs after the move
  set U := roundDisc o ρ with hU
  set W := roundDisc (Sc c') (k * r') with hW
  have hWout : ∀ z ∈ W, k ^ 2 * b ≤ (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 := fun z hz => by
    obtain ⟨w, rfl⟩ := M.surjective z
    rw [hW, mem_roundDisc_iff_discFun] at hz
    have hfix := hsmall w (.inl hz)
    rw [hscale, hfix] at hz
    have hw := hfar w (mem_roundDisc_iff_discFun.2
      (nonpos_of_mul_nonpos_right hz (by positivity)))
    have he := hMouter w
    simp only [discFun] at he
    nlinarith [mul_le_mul_of_nonneg_left hw.le (sq_nonneg k), hkr]
  have hkb : ρ ^ 2 < k ^ 2 * b := by
    rw [← hkr, mul_pow]
    exact mul_lt_mul_of_pos_left hb (by positivity)
  have hUW : Disjoint U W := disjoint_left.2 fun z hz hz' =>
    (hz.trans_lt (hkb.trans_le (hWout z hz'))).false
  -- the drawing of the moved link
  let cc : Bool → ℝ × ℝ := fun l => bif l then o else Sc c'
  let rr : Bool → ℝ := fun l => bif l then ρ else k * r'
  have hcc : ∀ l, CrossesRim L₂ (cc l) (rr l) := fun l => by cases l <;> simp [cc, rr, hLo, hLi]
  have hfr : Disjoint (frontier U) (frontier W) := hUW.mono
    (isCompact_roundDisc _ _).isClosed.frontier_subset
    (isCompact_roundDisc _ _).isClosed.frontier_subset
  obtain ⟨D, h, hD, hDA, hdraw, hl⟩ := exists_draws_fitsRims hP₂ (c := cc) (r := rr)
    (fun l => (hcc l).radius_pos) (fun l l' hne => by
      cases l <;> cases l'
      exacts [absurd rfl hne, hfr.symm, hfr, absurd rfl hne])
    (fun l => (hcc l).transverse) fun l => (hcc l).injective
  obtain ⟨hid, himg, -, hseg, hhull⟩ := hl true
  obtain ⟨-, himg', -, hseg', hhull'⟩ := hl false
  change EqOn h id (frontier U) at hid
  change h '' U = U at himg
  change h '' W = W at himg'
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc hdraw hLo himg
  -- the chart over the given link
  have hMimg : ∀ e R, (∀ w, discFun (Sc e) (k * R) (M w) ≤ 0 ↔ discFun e R w ≤ 0) →
      M.symm '' roundDisc (Sc e) (k * R) = roundDisc e R := fun e R he => by
    ext z
    rw [M.image_symm, mem_preimage, mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, he]
  have hMU : M.symm '' U = roundDisc c r := by
    have := hMimg c r fun w => by
      rw [hScc, hkr, hMouter, mul_nonpos_iff_pos_imp_nonpos]
      exact ⟨fun h => h.1 (by positivity), fun h => ⟨fun _ => h, fun _ => by positivity⟩⟩
    rwa [hScc, hkr] at this
  have hMW : M.symm '' W = roundDisc c' r' := hMimg c' r' fun w => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have hfix := hsmall w (.inl h')
      rw [hscale, hfix] at h'
      exact nonpos_of_mul_nonpos_right h' (by positivity)
    · rw [hscale, hsmall w (.inr h')]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h'
  set hh := h.trans M.symm with hhdef
  have hhU : hh '' U = roundDisc c r := by
    rw [show ⇑hh = ⇑M.symm ∘ ⇑h from rfl, image_comp, himg, hMU]
  have hhiso : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = hh x := by
    refine exists_planeIsotopy_trans hdraw.1 (g := M.symm) ?_
    obtain ⟨χ, hχ⟩ := exists_planeIsotopy_scale (inv_pos.2 hk0) (c - k⁻¹ • o)
    obtain ⟨χ', hχ'⟩ : ∃ χ' : PlaneIsotopy, ∀ x, χ'.toFun 1 x = T.symm x := by
      refine exists_planeIsotopy_of_fixed T.symm (r := |c.1| + |c.2| + 2 * (b + 1)) fun p hp =>
        T.symm_apply_eq.2 (hfixT p (not_lt.1 fun hlt => hp ?_)).symm
      have hb' : 0 ≤ b + 1 := by nlinarith [sq_nonneg r]
      have h₁ : |p.1 - c.1| ≤ b + 1 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (p.2 - c.2), sq_nonneg r]) hb'
      have h₂ : |p.2 - c.2| ≤ b + 1 := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (p.1 - c.1), sq_nonneg r]) hb'
      have h₃ := abs_sub_abs_le_abs_sub p.1 c.1
      have h₄ := abs_sub_abs_le_abs_sub p.2 c.2
      have h₅ : (|p.1| + |p.2|) ^ 2 ≤ (|c.1| + |c.2| + 2 * (b + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      show (p.1 - 0) ^ 2 + (p.2 - 0) ^ 2 ≤ _
      nlinarith [sq_abs p.1, sq_abs p.2, mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]
    obtain ⟨χ'', hχ''⟩ := exists_planeIsotopy_trans
      (h := (Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk0.ne')).trans
        (Homeomorph.addRight (c - k⁻¹ • o))) ⟨χ, hχ⟩ ⟨χ', hχ'⟩
    refine ⟨χ'', fun x => (hχ'' x).trans ?_⟩
    refine congrArg T.symm (Eq.symm ?_)
    refine Sc.symm_apply_eq.2 ?_
    rw [hSc]
    simp [smul_smul, hk0.ne', smul_add, smul_sub]
    abel
  -- the correction along the rim
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound (κ := {f // ¬InDisc D U f}) hρ (fun f => D.tail f.1)
    (fun f => D.head f.1) (fun f => D.tail_ne_head f.1) fun f t ht h0 => by
      rcases hrun.end_of_rim hLo (σ := 1) (fun e he s hs => by
          rw [one_mul]
          exact (discFun_map hρ.ne' himg _).2 fun hx => eq_empty_iff_forall_notMem.1
            ((hseg e).resolve_left he) _
            ⟨segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs, hx⟩)
        one_ne_zero f.2 (Ioo_subset_Icc_self ht) (by
          rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0)]
          exact h0) with ⟨h1, -⟩ | ⟨h1, -⟩
      exacts [ht.2.ne h1, ht.1.ne' h1]
  have hrimpt : ∀ (f : {f // ¬InDisc D U f}), ∀ w ∈ ({D.tail f.1, D.head f.1} : Set (ℝ × ℝ)),
      discFun o ρ w = 0 → ∃ x : X, w = circlePlanePoint o ρ (ψ (θ x)) := by
    intro f w hw h0
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w = lineMap (D.tail f.1) (D.head f.1) s := by
      rcases hw with rfl | rfl
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    have e1 := (hrun.1 f.1 f.2).2.2 s hs
    rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0), id, (hrel _ _).1] at e1
    have hz : discFun c r (planeProj (L (co f.1) (uo f.1 s))) = 0 := by
      have := hMouter (planeProj (L (co f.1) (uo f.1 s)))
      rw [e1, h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hk0.ne')
    obtain ⟨x, hx⟩ : ∃ x : X, x.1 = planeProj (L (co f.1) (uo f.1 s)) :=
      ⟨⟨_, _, _, rfl, hz⟩, rfl⟩
    exact ⟨x, by rw [← e1, ← hτ x, ← hx, ← hrim, hθ x]⟩
  obtain ⟨δ, hδ, hWgap⟩ : ∃ δ > 0, ∀ z ∈ W,
      δ ≤ |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)| := by
    refine ⟨√(k ^ 2 * b) - ρ, sub_pos.2 ((Real.lt_sqrt hρ.le).2 hkb), fun z hz => ?_⟩
    rw [abs_sub_comm]
    exact (sub_le_sub_right (Real.sqrt_le_sqrt (hWout z hz)) _).trans (le_abs_self _)
  obtain ⟨K, hKiso, hKH, hKS, hKU⟩ := exists_chartCorrection hhiso hH hρ hr hhU hHU
    (fun x : X => ψ (θ x)) (fun x => by
      rw [hHφ, hφψ, hhdef, Homeomorph.trans_apply,
        hid ((mem_frontier_iff_discFun hρ.ne').2
          (sub_eq_zero.2 (Canon.sqDist_circlePlanePoint _ _ _))),
        id, Homeomorph.symm_apply_eq, hrim, hτ])
    (S := (⋃ f : {f // ¬InDisc D U f}, segment ℝ (D.tail f.1) (D.head f.1)) ∪ W)
    (lt_min hε hδ) fun z hz => by
      rcases hz with hz | hz
      · obtain ⟨f, hf⟩ := mem_iUnion.1 hz
        rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
        · exact .inl ((min_le_left _ _).trans h')
        · obtain ⟨x, rfl⟩ := hrimpt f w hw h0
          exact .inr ⟨x, (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans h'⟩
      · exact .inl ((min_le_right _ _).trans (hWgap z hz))
  refine ⟨D, K.trans hh, Sc c', k * r', co, uo, hD, hDA, exists_planeIsotopy_trans hKiso hhiso,
    ?_, hKH, ⟨fun e he => ⟨(hrun.1 e he).1, (hrun.1 e he).2.1, fun s hs => ?_⟩,
      fun e e' he he' het => ?_, fun i t ht => ?_, fun x hxo hxu s hs s' hs' heq => ?_⟩,
    hseg, hhull, mul_pos hk0 hr', hUW, ?_, hseg', hhull'⟩
  · rw [show ⇑(K.trans hh) = ⇑hh ∘ ⇑K from rfl, image_comp, hKU, hhU]
  · show _ = M.symm (h (K _))
    rw [hKS _ (.inl (mem_iUnion.2 ⟨⟨e, he⟩,
      segment_eq_image_lineMap ℝ (D.tail e) (D.head e) ▸ mem_image_of_mem _ hs⟩)),
      ← (hrun.1 e he).2.2 s hs, (hrel _ _).1, Homeomorph.symm_apply_apply]
  · have h' := hrun.2.1 e e' he he' het
    refine eq_of_planeProj_eq (M.injective ?_) ?_
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · have hmem : planeProj (L₂ i t) ∈ (interior U)ᶜ := fun hin => ht (by
      rw [(hrel i t).1, hU, mem_interior_iff_discFun hρ.ne', hMouter] at hin
      exact (mem_interior_iff_discFun hr.ne').2 (neg_of_mul_neg_right hin (sq_nonneg k)))
    obtain ⟨e, he, s, hs, h'⟩ := hrun.2.2.1 i t hmem
    refine ⟨e, he, s, hs, eq_of_planeProj_eq (M.injective ?_) ?_⟩
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · rw [← (hrel _ _).2, ← (hrel _ _).2]
    exact hrun.2.2.2 x hxo hxu s hs s' hs' heq
  · rw [show ⇑(K.trans hh) = ⇑hh ∘ ⇑K from rfl, image_comp,
      EqOn.image_eq_self (fun z hz => hKS z (.inr hz)), show ⇑hh = ⇑M.symm ∘ ⇑h from rfl,
      image_comp, himg', hMW]

end FloerLinks.Adapted

end
