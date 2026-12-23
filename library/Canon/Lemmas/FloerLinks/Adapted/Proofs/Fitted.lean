/-
Drawings of the part of a link in a disc, fitted to a given chart of the rim.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.CircleTwist
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimCorrection
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimPoints
import Canon.Lemmas.FloerLinks.Adapted.RunsSides
import Canon.Lemmas.FloerLinks.Adapted.ShiftedLink
import Canon.Lemmas.FloerLinks.MorseFlat.DiscDrawing

/-!
# Fitted inner drawings

The part of a link over a round disc is drawn in any given round disc, the chart agreeing on the
rim with a given chart.  The link is first turned near the rim and scaled, so that its points over
the rim are where the given chart takes them; a drawing of the new link is then corrected along
the rim, away from its segments.  Smaller discs whose rims the link crosses keep their place.

## Main results

* `FloerLinks.Adapted.exists_fitted`: the inner drawing.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open Canon (circlePlanePoint)
open FloerLinks.MorseFlat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

variable {n : ℕ} {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {o c : ℝ × ℝ} {ρ r : ℝ}

/-- A point of space is determined by its shadow and its height. -/
theorem eq_of_planeProj_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : planeProj x = planeProj y)
    (h' : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h, h']

/-- An increasing angle that goes round with the turns has an inverse of the same kind. -/
theorem exists_angleInverse {φ : ℝ → ℝ} (hc : Continuous φ) (hm : StrictMono φ)
    (ht : ∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) :
    ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ (∀ x, ψ (x + 2 * Real.pi) = ψ x + 2 * Real.pi) ∧
      ∀ x, φ (ψ x) = x := by
  have hπ := Real.two_pi_pos
  have hp : Function.Periodic (fun x => φ x - x) (2 * Real.pi) := fun x => by
    simp only [ht]
    ring
  have hs : Function.Surjective φ := fun y => by
    have h0 : ∀ k : ℤ, φ (k * (2 * Real.pi)) = φ 0 + k * (2 * Real.pi) := fun k => by
      have := hp.int_mul k 0
      simp only [zero_add] at this
      linarith
    set k := ⌊(y - φ 0) / (2 * Real.pi)⌋
    have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((y - φ 0) / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((y - φ 0) / (2 * Real.pi)))
    have e1 := h0 k
    have e2 := h0 (k + 1)
    push_cast at e2
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show (k : ℝ) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) by nlinarith) hc.continuousOn
      (show y ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    exact ⟨x, hx⟩
  choose ψ hψ using hs
  refine ⟨ψ, fun x y h => hm.lt_iff_lt.1 (by rwa [hψ, hψ]), fun x => hm.injective ?_, hψ⟩
  rw [ht, hψ, hψ]

/-- The angle of a twist is continuous. -/
theorem IsTwist.continuous_angle {a b : ℝ} {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {τ : ℝ → ℝ}
    (hT : IsTwist c r a b T τ) (hr : 0 < r) : Continuous τ := by
  refine (hT.strictMono.monotone).continuous_of_surjective fun y => ?_
  have h := hT.sqDist_eq (T.symm (circlePlanePoint c r y))
  rw [T.apply_symm_apply, Canon.sqDist_circlePlanePoint] at h
  obtain ⟨x, hx⟩ := exists_angle hr (sub_eq_zero.2 h.symm)
  obtain ⟨k, hk⟩ := exists_turns hr.ne'
    (show circlePlanePoint c r y = circlePlanePoint c r (τ x) by
      rw [← hT.rim, hx, T.apply_symm_apply])
  have hp : Function.Periodic (fun x => τ x - x) (2 * Real.pi) := fun x => by
    simp only [hT.turn]
    ring
  refine ⟨x + k * (2 * Real.pi), ?_⟩
  have h' : τ (x + k * (2 * Real.pi)) - (x + k * (2 * Real.pi)) = τ x - x := hp.int_mul k x
  linarith

/-- A link moved parallel to the plane crosses the rims that go to rims. -/
theorem CrossesRim.shifted (hL : CrossesRim L c r) (hρ : 0 < ρ) {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hrel : ∀ i t, planeProj (L' i t) = T (planeProj (L i t)) ∧ L' i t 2 = L i t 2) {s : ℝ}
    (hs : s ≠ 0) (hT : ∀ z, discFun o ρ (T z) = 0 →
      discFun c r z = 0 ∧ ∀ᶠ w in 𝓝 z, discFun o ρ (T w) = s * discFun c r w) :
    CrossesRim L' o ρ := by
  refine ⟨hρ, fun i θ h0 => ?_, fun i j a b he hf => ?_⟩
  · have h0' : discFun o ρ (T (planeProj (L i θ))) = 0 := by
      rw [← (hrel i θ).1]
      exact sub_eq_zero.2 h0
    obtain ⟨hz, hev⟩ := hT _ h0'
    have hc : Continuous fun t => planeProj (L i t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (L.contDiff i).continuous).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (L.contDiff i).continuous)
    have he : rimFun L' o ρ i =ᶠ[𝓝 θ] fun t => s * rimFun L c r i t :=
      (hc.continuousAt.eventually hev).mono fun t ht => by
        simp only [rimFun, (hrel i t).1]
        exact ht
    rw [← deriv_sub_const (ρ ^ 2)]
    show deriv (rimFun L' o ρ i) θ ≠ 0
    rw [he.deriv_eq, deriv_const_mul _ (differentiable_rimFun i θ)]
    exact mul_ne_zero hs (hL.deriv_ne hz)
  · have hf' : discFun o ρ (T (planeProj (L i a))) = 0 := by
      rw [← (hrel i a).1]
      exact (mem_frontier_iff_discFun hρ.ne').1 hf
    have he' := he
    rw [(hrel i a).1, (hrel j b).1] at he'
    refine eq_of_planeProj_eq he ?_
    rw [(hrel i a).2, (hrel j b).2, hL.injective i j a b (T.injective he')
      ((mem_frontier_iff_discFun hL.radius_pos.ne').2 (hT _ hf').1)]

/-- **Fitted inner drawings.**  The part of a link over a round disc is drawn in a given round
disc with a chart that agrees on the rim with a given one; a smaller disc keeps its place. -/
theorem exists_fitted {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) (hρ : 0 < ρ)
    (hL : CrossesRim L c r) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) {ι : Type} [Subsingleton ι] [Finite ι]
    (c' : ι → ℝ × ℝ) (r' : ι → ℝ) (hL' : ∀ l, CrossesRim L (c' l) (r' l))
    (hsub : ∀ l, roundDisc (c' l) (r' l) ⊆ interior (roundDisc c r)) :
    ∃ (E : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (o' : ι → ℝ × ℝ) (ρ' : ι → ℝ)
      (ci : Fin E.numEdges → Fin n) (ui : Fin E.numEdges → ℝ → ℝ),
      CrossingsApart E ∧ g '' roundDisc o ρ = roundDisc c r ∧
      EqOn g H (frontier (roundDisc o ρ)) ∧
      RunsAlong E (InDisc E (roundDisc o ρ)) L g (roundDisc c r) ci ui ∧
      (∀ f, InDisc E (roundDisc o ρ) f ∨
        segment ℝ (E.tail f) (E.head f) ∩ interior (roundDisc o ρ) = ∅) ∧
      (∀ x, convexHull ℝ (corners E x) ⊆ interior (roundDisc o ρ) ∨
        Disjoint (convexHull ℝ (corners E x)) (roundDisc o ρ)) ∧
      ∀ l, 0 < ρ' l ∧ roundDisc (o' l) (ρ' l) ⊆ interior (roundDisc o ρ) ∧
        g '' roundDisc (o' l) (ρ' l) = roundDisc (c' l) (r' l) ∧
        (∀ f, InDisc E (roundDisc (o' l) (ρ' l)) f ∨
          segment ℝ (E.tail f) (E.head f) ∩ interior (roundDisc (o' l) (ρ' l)) = ∅) ∧
        ∀ x, convexHull ℝ (corners E x) ⊆ interior (roundDisc (o' l) (ρ' l)) ∨
          Disjoint (convexHull ℝ (corners E x)) (roundDisc (o' l) (ρ' l)) := by
  classical
  have hr := hL.radius_pos
  -- the small disc is well inside
  obtain ⟨a, ha, hsmall⟩ : ∃ a < r ^ 2, ∀ l, ∀ z ∈ roundDisc (c' l) (r' l),
      (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < a := by
    have hcomp : IsCompact (⋃ l, roundDisc (c' l) (r' l)) :=
      isCompact_iUnion fun l => isCompact_roundDisc _ _
    obtain ⟨a, ha, h⟩ : ∃ a < r ^ 2, ∀ z ∈ ⋃ l, roundDisc (c' l) (r' l),
        (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < a := by
      rcases (⋃ l, roundDisc (c' l) (r' l)).eq_empty_or_nonempty with h | h
      · exact ⟨r ^ 2 - 1, by linarith, fun z hz => absurd (h ▸ hz) (notMem_empty z)⟩
      obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn h
        (f := fun z : ℝ × ℝ => (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2) (by fun_prop)
      obtain ⟨l, hl⟩ := mem_iUnion.1 hw
      have hlt : (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2 < r ^ 2 :=
        sub_neg.1 ((mem_interior_iff_discFun hr.ne').1 (hsub l hl))
      obtain ⟨a, h1, h2⟩ := exists_between hlt
      exact ⟨a, h2, fun z hz => (hmax hz).trans_lt h1⟩
    exact ⟨a, ha, fun l z hz => h z (mem_iUnion.2 ⟨l, hz⟩)⟩
  -- the twist that puts the rim points in place
  obtain ⟨φ, hφc, hφm, hφt, hHφ⟩ := exists_rimLift hH hρ hr hHU
  obtain ⟨ψ, hψm, hψt, hφψ⟩ := exists_angleInverse hφc hφm hφt
  let X := {x | ∃ i t, planeProj (L i t) = x ∧ discFun c r x = 0}
  have : Finite X := hL.finite_rimPoints.to_subtype
  choose θ hθ using fun x : X =>
    exists_angle hr (show discFun c r x.1 = 0 by obtain ⟨-, -, -, h⟩ := x.2; exact h)
  obtain ⟨T, τ, hT, hτ⟩ := exists_twist hr ha (lt_add_one (r ^ 2)) θ hψm hψt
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
  have hfixT : ∀ z, (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ a → T z = z := fun z hz =>
    hT.apply_of_notMem z fun h => h.1.not_ge hz
  have hinner : ∀ l z, discFun (Sc (c' l)) (k * r' l) (M z) ≤ 0 ∨
      discFun (c' l) (r' l) z ≤ 0 → T z = z := by
    rintro l z (h | h)
    · rw [hscale] at h
      have hmem : T z ∈ roundDisc (c' l) (r' l) :=
        mem_roundDisc_iff_discFun.2 (nonpos_of_mul_nonpos_right h (by positivity))
      refine hfixT z ?_
      rw [← hT.sqDist_eq]
      exact (hsmall l _ hmem).le
    · exact hfixT z (hsmall l z (mem_roundDisc_iff_discFun.2 h)).le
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
  have hLi : ∀ l, CrossesRim L₂ (Sc (c' l)) (k * r' l) := fun l =>
    (hL' l).shifted (mul_pos hk0 (hL' l).radius_pos) hrel (pow_ne_zero 2 hk0.ne') fun z hz => by
      have hfix := hinner l z (.inl hz.le)
      rw [hscale, hfix] at hz
      have hz0 := (mul_eq_zero.1 hz).resolve_left (pow_ne_zero 2 hk0.ne')
      have hopen : IsOpen {w : ℝ × ℝ | (w.1 - c.1) ^ 2 + (w.2 - c.2) ^ 2 < a} :=
        isOpen_lt (by fun_prop) continuous_const
      refine ⟨hz0, (hopen.eventually_mem (hsmall l z (mem_roundDisc_iff_discFun.2 hz0.le))).mono
        fun w hw => ?_⟩
      rw [hscale, hfixT w (show _ ≤ a from le_of_lt hw)]
  have hin' : ∀ l, ∀ z ∈ roundDisc (Sc (c' l)) (k * r' l),
      (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 ≤ k ^ 2 * a := fun l z hz => by
    obtain ⟨w, rfl⟩ := M.surjective z
    rw [mem_roundDisc_iff_discFun] at hz
    have hfix := hinner l w (.inl hz)
    rw [hscale, hfix] at hz
    have hw := hsmall l w (mem_roundDisc_iff_discFun.2
      (nonpos_of_mul_nonpos_right hz (by positivity)))
    have he := hMouter w
    simp only [discFun] at he
    nlinarith [mul_le_mul_of_nonneg_left hw.le (sq_nonneg k), hkr]
  have hka : k ^ 2 * a < ρ ^ 2 := by
    rw [← hkr, mul_pow]
    exact mul_lt_mul_of_pos_left ha (by positivity)
  have hin : ∀ l, roundDisc (Sc (c' l)) (k * r' l) ⊆ interior (roundDisc o ρ) := fun l z hz =>
    lt_mem_interior ((hin' l z hz).trans_lt hka)
  -- the drawing of the moved link
  let cc : Option ι → ℝ × ℝ := fun l => l.elim o fun l => Sc (c' l)
  let rr : Option ι → ℝ := fun l => l.elim ρ fun l => k * r' l
  have hcc : ∀ l, CrossesRim L₂ (cc l) (rr l) := fun l => by cases l <;> simp [cc, rr, hLo, hLi]
  have hdisj : ∀ l l', l ≠ l' →
      Disjoint (frontier (roundDisc (cc l) (rr l))) (frontier (roundDisc (cc l') (rr l'))) := by
    refine fun l l' hne => disjoint_left.2 fun z hz hz' => ?_
    rcases l with _ | l <;> rcases l' with _ | l'
    · exact hne rfl
    · exact hz.2 (hin l' ((isCompact_roundDisc _ _).isClosed.frontier_subset hz'))
    · exact hz'.2 (hin l ((isCompact_roundDisc _ _).isClosed.frontier_subset hz))
    · exact hne (congrArg some (Subsingleton.elim l l'))
  obtain ⟨E, h, -, hEA, hdraw, hl⟩ := exists_draws_fitsRims hP₂ (c := cc) (r := rr)
    (fun l => (hcc l).radius_pos) hdisj (fun l => (hcc l).transverse) fun l => (hcc l).injective
  obtain ⟨hid, himg, -, hseg, hhull⟩ := hl none
  change EqOn h id (frontier (roundDisc o ρ)) at hid
  change h '' roundDisc o ρ = roundDisc o ρ at himg
  obtain ⟨ci, ui, hrun⟩ := exists_runsAlong_inDisc hdraw hLo himg hseg
  -- the correction along the rim
  set U := roundDisc o ρ with hU
  obtain ⟨ε, hε, hbound⟩ := exists_rimBound (κ := {f // InDisc E U f}) hρ (fun f => E.tail f.1)
    (fun f => E.head f.1) (fun f => E.tail_ne_head f.1) fun f t ht h0 =>
      ((mem_interior_iff_discFun hρ.ne').1 ((strictConvex_roundDisc o ρ).openSegment_subset f.2.1
        f.2.2 (E.tail_ne_head f.1) (lineMap_mem_openSegment ℝ _ _ ht))).ne h0
  have hrimpt : ∀ (f : {f // InDisc E U f}), ∀ w ∈ ({E.tail f.1, E.head f.1} : Set (ℝ × ℝ)),
      discFun o ρ w = 0 → ∃ x : X, w = circlePlanePoint o ρ (ψ (θ x)) := by
    intro f w hw h0
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, w = lineMap (E.tail f.1) (E.head f.1) s := by
      rcases hw with rfl | rfl
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    have e1 := (hrun.1 f.1 f.2).2.2 s hs
    rw [hid ((mem_frontier_iff_discFun hρ.ne').2 h0), id, (hrel _ _).1] at e1
    have hz : discFun c r (planeProj (L (ci f.1) (ui f.1 s))) = 0 := by
      have := hMouter (planeProj (L (ci f.1) (ui f.1 s)))
      rw [e1, h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hk0.ne')
    obtain ⟨x, hx⟩ : ∃ x : X, x.1 = planeProj (L (ci f.1) (ui f.1 s)) :=
      ⟨⟨_, _, _, rfl, hz⟩, rfl⟩
    exact ⟨x, by rw [← e1, ← hτ x, ← hx, ← hrim, hθ x]⟩
  have hτc := hT.continuous_angle hr
  obtain ⟨K, hKrim, hKS, hKκ, hKU⟩ := exists_rimCorrection hρ (fun x : X => ψ (θ x))
    (η := τ ∘ φ) (hτc.comp hφc) (hT.strictMono.comp hφm)
    (fun x => by simp [hφt, hT.turn]) (fun x => by simp [hφψ, hτ])
    (S := ⋃ f : {f // InDisc E U f}, segment ℝ (E.tail f.1) (E.head f.1)) hka hε fun z hz => by
      obtain ⟨f, hf⟩ := mem_iUnion.1 hz
      rcases hbound f z hf with h' | ⟨w, hw, h0, h'⟩
      · exact .inl h'
      · obtain ⟨x, rfl⟩ := hrimpt f w hw h0
        exact .inr ⟨x, h'⟩
  have hg : ∀ z, (K.trans (h.trans M.symm)) z = M.symm (h (K z)) := fun z => rfl
  have hMimg : M.symm '' U = roundDisc c r := by
    ext z
    rw [M.image_symm, mem_preimage, hU,
      mem_roundDisc_iff_discFun, mem_roundDisc_iff_discFun, hMouter,
      mul_nonpos_iff_pos_imp_nonpos]
    exact ⟨fun h => h.1 (by positivity), fun h => ⟨fun _ => h, fun _ => by positivity⟩⟩
  refine ⟨E, K.trans (h.trans M.symm), fun l => Sc (c' l), fun l => k * r' l, ci, ui, hEA, ?_,
    fun z hz => ?_, ⟨fun e he => ⟨(hrun.1 e he).1, (hrun.1 e he).2.1, fun s hs => ?_⟩,
      fun e e' he he' het => ?_, fun i t ht => ?_, fun x hxo hxu s hs s' hs' heq => ?_⟩,
    hseg, hhull, fun l => ?_⟩
  · rw [show ⇑(K.trans (h.trans M.symm)) = ⇑M.symm ∘ ⇑h ∘ ⇑K from rfl, image_comp, image_comp,
      hKU, himg, hMimg]
  · obtain ⟨x, rfl⟩ := exists_angle hρ ((mem_frontier_iff_discFun hρ.ne').1 hz)
    rw [hg, hKrim, hid ((mem_frontier_iff_discFun hρ.ne').2
      (sub_eq_zero.2 (Canon.sqDist_circlePlanePoint _ _ _))), id, hHφ, Homeomorph.symm_apply_eq]
    rw [hrim]
    rfl
  · rw [hg, hKS _ (mem_iUnion.2 ⟨⟨e, he⟩,
      segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem _ hs⟩),
      ← (hrun.1 e he).2.2 s hs, (hrel _ _).1, Homeomorph.symm_apply_apply]
  · have h' := hrun.2.1 e e' he he' het
    refine eq_of_planeProj_eq (M.injective ?_) ?_
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · have hmem : planeProj (L₂ i t) ∈ U := by
      rw [(hrel i t).1, mem_roundDisc_iff_discFun, hMouter]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (mem_roundDisc_iff_discFun.1 ht)
    obtain ⟨e, he, s, hs, h'⟩ := hrun.2.2.1 i t hmem
    refine ⟨e, he, s, hs, eq_of_planeProj_eq (M.injective ?_) ?_⟩
    · rw [← (hrel _ _).1, ← (hrel _ _).1, h']
    · rw [← (hrel _ _).2, ← (hrel _ _).2, h']
  · rw [← (hrel _ _).2, ← (hrel _ _).2]
    exact hrun.2.2.2 x hxo hxu s hs s' hs' heq
  · obtain ⟨-, himg', -, hseg', hhull'⟩ := hl (some l)
    refine ⟨mul_pos hk0 (hL' l).radius_pos, hin l, ?_, hseg', hhull'⟩
    change h '' roundDisc (Sc (c' l)) (k * r' l) = roundDisc (Sc (c' l)) (k * r' l) at himg'
    rw [show ⇑(K.trans (h.trans M.symm)) = ⇑M.symm ∘ ⇑h ∘ ⇑K from rfl, image_comp, image_comp,
      EqOn.image_eq_self (fun z hz => hKκ z (hin' l z hz)), himg']
    ext z
    rw [M.image_symm, mem_preimage, mem_roundDisc_iff_discFun,
      mem_roundDisc_iff_discFun, hscale]
    constructor
    · intro h'
      have hfix := hinner l z (.inl (by rw [hscale]; exact h'))
      rw [hfix] at h'
      exact nonpos_of_mul_nonpos_right h' (by positivity)
    · intro h'
      rw [hinner l z (.inr h')]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h'

end FloerLinks.Adapted

end
