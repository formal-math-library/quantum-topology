/-
Isotopic framed tangles have ribbons that are carried to each other by isotopies of the front face.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.RibbonExtension
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Isotopies of ribbons

Two framed tangles in one box that are isotopic with fixed end points, and in normal form near their
ends, have thin ribbons that are carried to each other by an isotopy of space.  This isotopy rests
outside a compact subset of the open box.

## Main definitions

* `FurtherNotions.RelativeHandlebody.boxMotion`: a motion of the box, as a motion of space.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_supportedFamily_of_isInnerIsotopic`: the ribbons are carried
  to each other inside the box.
* `FurtherNotions.RelativeHandlebody.exists_isFaceIsotopy_ribbon`: they are carried to each other by an
  isotopy of the front face.
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {a c : ℕ} {S S' : FramedTangleB a c}

/-- **Isotopy extension for the ribbons of framed tangles.**  When a framed tangle is carried to
another one inside a smaller box, a family of diffeomorphisms supported in the open box carries the
oriented curves, the framing vectors and the short segments along the framing vectors of the first
to those of the second. -/
theorem exists_supportedFamily_of_isInnerIsotopic (h : S.IsInnerIsotopic S') :
    ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε₀ : ℝ),
      Manifold.IsSupportedFamily (openBox S.width S.height) Θ ∧ 0 < ε₀ ∧
      pushPair (Θ 1) '' S.orientedCarrier = S'.orientedCarrier ∧
      pushPair (Θ 1) '' S.framing = S'.framing ∧ ∀ q ∈ S.framing, ∀ r, |r| ≤ ε₀ →
        Θ 1 (q.1 + r • q.2) = (pushPair (Θ 1) q).1 + r • (pushPair (Θ 1) q).2 := by
  obtain ⟨-, -, H, V, ρ, hρ, hH, hV, off, img, nt, hz, fin⟩ := h
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox S.width S.height) H := by
    refine hH.of_fixed_off (fun u x hx => (off u x hx).1) ?_
    rw [interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- first the tangle moves, then the framing
  let A : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let B : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hA : ContDiff ℝ ∞ A := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hB' : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp (by fun_prop)
  let δ : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := Sum.elim S.arc S.circle
  let n : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := Sum.elim S.arcFrame S.circleFrame
  have hδ : ∀ i, ContDiff ℝ ∞ (δ i) := by
    rintro (i | j)
    exacts [S.arc_contDiff i, S.circle_contDiff j]
  have hn : ∀ i, ContDiff ℝ ∞ (n i) := by
    rintro (i | j)
    exacts [S.arcFrame_contDiff i, S.circleFrame_contDiff j]
  have hfr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (δ i t, n i t) ∈ S.framing := by
    rintro (i | j) t ht
    exacts [S.mem_framing_arc i ht, S.mem_framing_circle j t]
  have hoc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (δ i t, deriv (δ i) t) ∈ S.orientedCarrier := by
    rintro (i | j) t ht
    · have := S.toTangleB.mem_orientedCarrier_arc i ht one_pos
      rwa [one_smul] at this
    · have := S.toTangleB.mem_orientedCarrier_circle j t one_pos
      rwa [one_smul] at this
  have hnt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, n i t ≠ r • deriv (δ i) t := by
    rintro (i | j) t ht r
    exacts [S.arcFrame_not_tangent i t ht r, S.circleFrame_not_tangent j t r]
  have hd0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (δ i) t ≠ 0 := by
    rintro (i | j) t ht
    exacts [S.arc_deriv_ne_zero i t ht, S.circle_deriv_ne_zero j t]
  let γ : ℝ → Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := fun u i t => H (A u) (δ i t)
  let ν : ℝ → Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ := fun u i t =>
    fderiv ℝ (H (A u)) (δ i t) (n i t) + (V (B u, γ u i t) - V (0, γ u i t))
  have hγ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2 := fun i =>
    hH.1.comp ((hA.comp contDiff_fst).prodMk ((hδ i).comp contDiff_snd))
  have hν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ν p.1 i p.2 := fun i =>
    (FramedTangleB.contDiff_fderiv_stage hH.1 (hA.comp contDiff_fst) ((hδ i).comp contDiff_snd)
      ((hn i).comp contDiff_snd)).add ((hV.comp ((hB'.comp contDiff_fst).prodMk (hγ i))).sub
        (hV.comp (contDiff_const.prodMk (hγ i))))
  have hinj : ∀ u, Injective (H u) := fun u => (hH.2.2 u).1.choose_spec.2.1.injective
  have hdγ : ∀ u i t, deriv (γ u i) t = fderiv ℝ (H (A u)) (δ i t) (deriv (δ i) t) :=
    fun u i t => ((((contDiff_stage_of_isAmbientIsotopyRel hH (A u)).differentiable
      (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        ((hδ i).differentiable (by simp) t).hasDerivAt).deriv
  have hfix : ∀ u i t, (δ i t).2.2 < ρ ∨ S.height - ρ < (δ i t).2.2 →
      γ u i t = γ 0 i t ∧ ν u i t = ν 0 i t := by
    intro u i t ht
    have h1 : ∀ s, H s (δ i t) = δ i t ∧ V (s, δ i t) = 0 := fun s => off s _ (by
      rintro ⟨-, -, h5, h6⟩
      rcases ht with h | h <;> linarith)
    have h2 : ∀ s, fderiv ℝ (H s) (δ i t) (n i t) = n i t := fun s =>
      congrArg Prod.snd (pushPair_eq_self_of_off hH (fun u x hx => (off u x hx).1) s
        (q := (δ i t, n i t)) (by rwa [(h1 s).1]))
    simp only [γ, ν, (h1 _).1, (h1 _).2, h2, and_self]
  obtain ⟨Θ, hΘ, ε₀, hε₀, hΘ'⟩ := exists_supportedFamily_of_ribbons hγ hν
    (P := Sum.elim (fun _ => 0) fun _ => 1)
    (by
      rintro u (i | j)
      · exact ⟨fun t => by simp, fun t => by simp⟩
      · have h1 : ∀ t, δ (.inr j) (t + 1) = δ (.inr j) t := S.circle_periodic j
        have h2 : ∀ t, n (.inr j) (t + 1) = n (.inr j) t := S.circleFrame_periodic j
        exact ⟨fun t => by simp only [γ, Sum.elim_inr, h1],
          fun t => by simp only [ν, γ, Sum.elim_inr, h1, h2]⟩)
    (by
      rintro u - (i | j) (i' | j') t ht t' ht' h
      · obtain ⟨rfl, rfl⟩ := S.arc_injective i i' t ht t' ht' (hinj _ h)
        exact ⟨rfl, 0, by simp⟩
      · exact absurd (hinj _ h) (S.arc_ne_circle i j' t ht t')
      · exact absurd (hinj _ h).symm (S.arc_ne_circle i' j t' ht' t)
      · obtain ⟨rfl, k, hk⟩ := S.toTangleB.circle_eq_imp (hinj _ h)
        exact ⟨rfl, -k, by
          push_cast
          simp only [Sum.elim_inr]
          linarith⟩)
    (by
      intro u hu i t ht
      rw [LinearIndependent.pair_iff' (by
        rw [hdγ]
        exact fun h => hd0 i t ht (fderiv_stage_injective_of_isAmbientIsotopyRel hH _ _ _ h))]
      intro r hr
      rw [hdγ] at hr
      rcases le_total u (2 / 3) with hu' | hu'
      · have h1 : B u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        simp only [ν, h1, sub_self, add_zero] at hr
        rw [← map_smul, ← sub_eq_zero, ← map_sub] at hr
        exact hnt i t ht r (sub_eq_zero.1
          (fderiv_stage_injective_of_isAmbientIsotopyRel hH _ _ _ hr)).symm
      · have h1 : A u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h2 := hz _ (mem_image_of_mem _ (hfr i t ht))
        have h4 : pushPair (H 1) (δ i t, deriv (δ i) t) ∈ S'.orientedCarrier :=
          img ▸ mem_image_of_mem _ (hoc i t ht)
        have h3 := nt (B u) _ h4 _ (mem_image_of_mem _ (hfr i t ht)) rfl r
        simp only [pushPair] at h2 h3
        simp only [ν, γ, h1, h2, sub_zero] at hr
        exact h3 hr.symm)
    (O := openBox S.width S.height) (interior_closedBox S.width S.height ▸ isOpen_interior)
    (by
      rintro (i | j) t ht
      · by_cases h01 : t = 0 ∨ t = 1
        · have hz' : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := by fun_prop
          have hN : IsOpen {x : ℝ × ℝ × ℝ | x.2.2 < ρ ∨ S.height - ρ < x.2.2} :=
            (isOpen_lt hz' continuous_const).union (isOpen_lt continuous_const hz')
          have h1 : δ (.inl i) t ∈ {x : ℝ × ℝ × ℝ | x.2.2 < ρ ∨ S.height - ρ < x.2.2} := by
            rcases S.toTangleB.arc_end_snd_snd i h01 with h | h
            · exact Or.inl (h.trans_lt hρ)
            · exact Or.inr ((sub_lt_self _ hρ).trans_eq h.symm)
          refine Or.inr ?_
          filter_upwards [(hδ (.inl i)).continuous.continuousAt (hN.mem_nhds h1)] with t' ht' u
          exact hfix u _ _ ht'
        · rw [not_or] at h01
          exact Or.inl fun u _ => (S.toTangleB.stageImage H hB (A u)).arc_mem_openBox i t
            ⟨lt_of_le_of_ne ht.1 (Ne.symm h01.1), lt_of_le_of_ne ht.2 h01.2⟩
      · exact Or.inl fun u _ => (S.toTangleB.stageImage H hB (A u)).circle_mem_openBox j t)
  have hA0 : A 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hB0 : B 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hA1 : A 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hB1 : B 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hH0 : H 0 = id := funext hH.2.1
  have key : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ ε₀ → Θ 1 (δ i t + r • n i t) =
      H 1 (δ i t) + r • (fderiv ℝ (H 1) (δ i t) (n i t) + V (1, H 1 (δ i t))) := by
    intro i t ht r hr
    have h2 : V (0, H 1 (δ i t)) = 0 := hz _ (mem_image_of_mem _ (hfr i t ht))
    have h3 := hΘ' i t ht r hr
    simpa only [γ, ν, hA0, hB0, hA1, hB1, hH0, h2, id_eq, fderiv_id, ContinuousLinearMap.id_apply,
      sub_self, add_zero, sub_zero] using h3
  have hΘd : Differentiable ℝ (Θ 1) := (hΘ.contDiff 1).differentiable (by simp)
  have hHd : Differentiable ℝ (H 1) :=
    (contDiff_stage_of_isAmbientIsotopyRel hH 1).differentiable (by simp)
  have hfract : ∀ j t, S.circle j (Int.fract t) = S.circle j t ∧
      S.circleFrame j (Int.fract t) = S.circleFrame j t ∧
      deriv (S.circle j) (Int.fract t) = deriv (S.circle j) t := fun j t =>
    ⟨by simpa using (S.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋,
      by simpa using (S.circleFrame_periodic j).sub_int_mul_eq (x := t) ⌊t⌋,
      by simpa using (S.toTangleB.deriv_circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋⟩
  have hfract' : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  -- the motion along the curves
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℝ,
      pushPair (Θ 1) (δ i t, k • deriv (δ i) t) = pushPair (H 1) (δ i t, k • deriv (δ i) t) := by
    intro i t ht k
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, Θ 1 (δ i t) = H 1 (δ i t) := fun t ht => by
      simpa using key i t ht 0 (by simpa using hε₀.le)
    have h2 := ((hδ i).differentiable (by simp) t).hasDerivAt
    have h3 := (hΘd (δ i t)).hasFDerivAt.comp_hasDerivAt t h2
    have h4 := (hHd (δ i t)).hasFDerivAt.comp_hasDerivAt t h2
    refine Prod.ext (h1 t ht) ?_
    simp only [pushPair, map_smul]
    exact congrArg (k • ·) ((uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h3.hasDerivWithinAt
      (h4.hasDerivWithinAt.congr h1 (h1 t ht)))
  -- the motion along the framing vectors
  have hseg : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε₀ → Θ 1 (q.1 + r • q.2) =
      (pushPair (H 1) q).1 + r • ((pushPair (H 1) q).2 + V (1, (pushPair (H 1) q).1)) := by
    rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩) r hr
    · exact key (.inl i) t ht r hr
    · simpa only [δ, n, Sum.elim_inr, hfract, pushPair] using key (.inr j) _ (hfract' t) r hr
  have hpush : ∀ q ∈ S.framing, pushPair (Θ 1) q =
      ((pushPair (H 1) q).1, (pushPair (H 1) q).2 + V (1, (pushPair (H 1) q).1)) := by
    intro q hq
    refine Prod.ext (by simpa [pushPair] using hseg q hq 0 (by simpa using hε₀.le)) ?_
    have h1 : HasDerivAt (fun r : ℝ => (pushPair (H 1) q).1 +
        r • ((pushPair (H 1) q).2 + V (1, (pushPair (H 1) q).1)))
        ((1 : ℝ) • ((pushPair (H 1) q).2 + V (1, (pushPair (H 1) q).1))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
    rw [one_smul] at h1
    refine HasDerivAt.unique ((hΘd q.1).hasFDerivAt.hasLineDerivAt q.2)
      (h1.congr_of_eventuallyEq ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε₀] with r hr
    exact hseg q hq r (by simpa using hr)
  refine ⟨Θ, ε₀, hΘ, hε₀, ?_, ?_, fun q hq r hr => ?_⟩
  · refine (image_congr ?_).trans img
    rintro q (⟨i, t, ht, k, -, rfl⟩ | ⟨j, t, k, -, rfl⟩)
    · exact hcurve (.inl i) t ht k
    · simpa only [δ, Sum.elim_inr, hfract] using hcurve (.inr j) _ (hfract' t) k
  · rw [image_congr hpush, ← fin, image_image]
  · rw [hpush q hq]
    exact hseg q hq r hr

/-- A motion of the box of a framed tangle, as a motion of space: the box stands at the height
`1`. -/
def boxMotion (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) (p : Space) : Space :=
  raise 1 (spaceEquiv (Θ u (spaceEquiv.symm (raise (-1) p))))

/-- A smooth motion of the box is smooth as a motion of space. -/
theorem contDiff_boxMotion {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ (uncurry Θ)) :
    ContDiff ℝ ∞ fun q : ℝ × Space => boxMotion Θ q.1 q.2 :=
  (contDiff_raise 1).comp (spaceEquiv.contDiff.comp (h.comp (contDiff_fst.prodMk
    (spaceEquiv.symm.contDiff.comp ((contDiff_raise (-1)).comp contDiff_snd)))))

/-- At the height `1` the points of the box move as in the box. -/
theorem boxMotion_raise (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) (x : ℝ × ℝ × ℝ) :
    boxMotion Θ u (raise 1 (spaceEquiv x)) = raise 1 (spaceEquiv (Θ u x)) := by
  simp [boxMotion, raise_raise, raise_zero]

/-- A point of space comes back when it is lowered by `1`, read in the box and raised by `1`. -/
theorem raise_spaceEquiv_symm (p : Space) :
    raise 1 (spaceEquiv (spaceEquiv.symm (raise (-1) p))) = p := by
  simp [raise_raise, raise_zero]

/-- The points below the box and those above it rest. -/
theorem boxMotion_eq_self {w h : ℝ} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily (openBox w h) Θ) (u : ℝ) {p : Space}
    (hp : p 2 ≤ 1 ∨ h + 1 ≤ p 2) : boxMotion Θ u p = p := by
  rw [boxMotion, hΘ.eq_of_notMem, raise_spaceEquiv_symm]
  rintro ⟨-, -, -, -, h1, h2⟩
  have h3 : (spaceEquiv.symm (raise (-1) p)).2.2 = p 2 + -1 := raise_apply_two _ _
  rw [h3] at h1 h2
  rcases hp with hp | hp <;> linarith

/-- **Motions of the box are isotopies of the front face.** -/
theorem isFaceIsotopy_boxMotion {w h : ℝ} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily (openBox w h) Θ) (s t : ℕ) :
    Handlebody.IsFaceIsotopy s t (h + 2) (h + 2) (boxMotion Θ) where
  contDiff := contDiff_boxMotion hΘ.1
  zero := funext fun p => by rw [boxMotion, hΘ.2.1, raise_spaceEquiv_symm, id]
  exists_inverse u := by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨boxMotion Θ' u, (contDiff_boxMotion hΘ'.1).comp (contDiff_const.prodMk contDiff_id),
      fun p => ?_, fun p => ?_⟩
    · rw [boxMotion.eq_1 Θ, boxMotion_raise, (hinv u _).1, raise_spaceEquiv_symm]
    · rw [boxMotion.eq_1 Θ', boxMotion_raise, (hinv u _).2, raise_spaceEquiv_symm]
  floor u p hp := by
    refine boxMotion_eq_self hΘ u (Or.inl ?_)
    obtain hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩ := hp
    · exact le_trans hp zero_le_one
    · rw [standardFoot_apply_two]
      linarith [abs_le.1 (abs_apply_two_le hv)]
  ceiling := by
    refine ⟨fun _ => 0, (sub_self _).symm, fun u p hp => ?_⟩
    rw [raise_zero]
    refine boxMotion_eq_self hΘ u (Or.inr ?_)
    obtain hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩ := hp
    · change h + 2 ≤ p 2 at hp
      linarith
    · rw [standardFoot_apply_two]
      linarith [abs_le.1 (abs_apply_two_le hv)]

/-- **Isotopic framed tangles have isotopic ribbons.**  When a framed tangle is carried to another
one inside a smaller box, an isotopy of the front face that moves only points of the box carries
each thin ribbon of the first, put at the height `1`, to the ribbon of the same width of the
second. -/
theorem exists_isFaceIsotopy_ribbon (h : S.IsInnerIsotopic S') (s t : ℕ) :
    ∃ ε₀ > 0, ∃ F, Handlebody.IsFaceIsotopy s t (S.height + 2) (S.height + 2) F ∧
      (∀ u p, p 2 ≤ 1 ∨ S.height + 1 ≤ p 2 → F u p = p) ∧
      ∀ ε ≤ ε₀, F 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S' := by
  obtain ⟨Θ, ε₀, hΘ, hε₀, -, hf, key⟩ := exists_supportedFamily_of_isInnerIsotopic h
  refine ⟨ε₀, hε₀, boxMotion Θ, isFaceIsotopy_boxMotion hΘ s t,
    fun u p hp => boxMotion_eq_self hΘ u hp, fun ε hε => ?_⟩
  have mem : ∀ (T : FramedTangleB a c) (p : Space), p ∈ ribbon ε T ↔
      ∃ q ∈ T.framing, ∃ r, |r| ≤ ε ∧ spaceEquiv (q.1 + r • q.2) = p := fun T p =>
    exists_congr fun q => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
      (spaceEquiv.symm_apply_eq (x := p)).trans eq_comm
  ext p
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨q, hq, r, hr, rfl⟩ := (mem S p).1 hp
    rw [boxMotion_raise, key q hq r (hr.trans hε)]
    exact mem_image_of_mem _ ((mem S' _).2 ⟨_, hf ▸ mem_image_of_mem _ hq, r, hr, rfl⟩)
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q', hq', r, hr, rfl⟩ := (mem S' p).1 hp
    rw [← hf] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    refine ⟨_, mem_image_of_mem _ ((mem S _).2 ⟨q, hq, r, hr, rfl⟩), ?_⟩
    rw [boxMotion_raise, key q hq r (hr.trans hε)]

end FurtherNotions.RelativeHandlebody

end
