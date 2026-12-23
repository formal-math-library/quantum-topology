/-
Resolutions of singular links with arcs: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Lemmas.Links2.Proofs.Clasper.PeriodicFamily
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLinkType
import Canon.Lemmas.Links2.Proofs.Clasper.SingularProperLink
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Germ
import Canon.Published2.FiniteType.Resolution

/-!
# Resolutions of singular links with arcs

A resolving family opens the double points of a singular link to crossings of prescribed signs, and
a resolution is a link to which such a family leads.  A family `Φ`, `Ψ` of the proofs is restricted
at the times in `[0, 1]` only, and an official family `F` consists of links at all positive times
and of closed curves and arcs at all times.  So a family in both forms is an official resolving
family exactly when it is one of the proofs and meets these further conditions; every family of the
proofs gives an official one after a change of time; and the resolutions are the same.

## Main results

* `Published2.Links.SingularProperLink.isResolvingFamily_iff`: resolving families.
* `Published2.Links.SingularProperLink.exists_isResolvingFamily`: every resolving family of the
  proofs gives an official one.
* `Published2.Links.SingularProperLink.isResolution_iff`: resolutions.
-/

open Set Filter Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SingularProperLink

/-- The period is not zero. -/
private theorem two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

variable {a c : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {P : Fin a × Bool → M} {F : ℝ → CurveParam a c → M}
  {Φ : Fin c → ℝ × ℝ → M} {Ψ : Fin a → ℝ × ℝ → M}

/-- The velocities with which a family moves a point agree. -/
theorem shift_param (hF : ∀ u, Agree (F u) (fun j t => Φ j (u, t)) fun i t => Ψ i (u, t))
    (x : CurveParam a c) : (param x).shift J Φ Ψ = Knot.velocity J (fun s => F s x) 0 := by
  have e : (fun u => Sum.elim Φ Ψ (param x).1 (u, (param x).2)) = fun u => F u x := by
    funext u
    rw [← (hF u).point_param x]
    rcases x with x | x <;> rfl
  rw [Canon.ComponentParam.shift, e]
  rfl

/-- After the change of time `bend` a point of a family moves twice as fast at the time `0`. -/
private theorem curveVelocity_bend {f g : ℝ → M} (hf : MDifferentiableAt 𝓘(ℝ) J f 0)
    (hg : MDifferentiableAt 𝓘(ℝ) J g 0) (hfg : ∀ s, 0 ≤ s → g s = f (bend s)) :
    (Canon.curveVelocity J g 0 : E) = (2 : ℝ) • (Canon.curveVelocity J f 0 : E) := by
  have hf' : MDifferentiableAt 𝓘(ℝ) J f (bend 0) := by rwa [bend_zero]
  have hc := Canon.curveVelocity_comp (I := J) hf' (h := bend) hasDerivAt_bend_zero.differentiableAt
  rw [hasDerivAt_bend_zero.deriv, bend_zero] at hc
  rw [← hc, Canon.curveVelocity, Canon.curveVelocity]
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) 0 :=
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).uniqueMDiffWithinAt
  rw [← mfderivWithin_eq_mfderiv hu hg, ← mfderivWithin_eq_mfderiv hu (hf'.comp (0 : ℝ)
    hasDerivAt_bend_zero.differentiableAt.mdifferentiableAt)]
  exact congrArg (fun A : ℝ →L[ℝ] E => A 1) (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := J)
    (f := f ∘ bend) (f₁ := g) (fun s hs => hfg s hs) (hfg 0 le_rfl))

variable [IsManifold J ∞ M] {o : Manifold.Orientation J M} {γ : SingularLink J M P c}
  {S : Canon.SingularProperLink J M c a}

/-- Three vectors form a positive frame officially exactly when they do in the proofs. -/
theorem isPositiveFrame_iff {p : M} {v : Fin 3 → E} : IsPositiveFrame o p v ↔
    ∃ h : Module.finrank ℝ E = 3, Canon.IsPositiveFrame (o.toFun p) (v ∘ Fin.cast h) := by
  constructor
  · rintro ⟨h, b, hb, hbo⟩
    refine ⟨h, ?_⟩
    have := (Canon.isPositiveFrame_basis_iff (o.toFun p) b).2 hbo.symm
    rwa [show (b : _ → E) = v ∘ Fin.cast h from funext hb] at this
  · rintro ⟨h, f, hf, ho, hfv⟩
    have hne : Nonempty (Fin (Module.finrank ℝ E)) := ⟨Fin.cast h.symm 0⟩
    have hli : LinearIndependent ℝ (v ∘ Fin.cast h) := by
      by_contra hn
      exact hfv.ne' (f.map_linearDependent _ hn)
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb : ⇑b = v ∘ Fin.cast h := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    exact ⟨h, b, fun i => congrFun hb i, ((Canon.isPositiveFrame_basis_iff (o.toFun p) b).1
      (hb ▸ ⟨f, hf, ho, hfv⟩)).symm⟩

/-- The conditions on the sign of a crossing agree, also when the three vectors are multiplied by
positive numbers. -/
theorem isPositiveFrame_sign_iff {p : M} {v : Fin 3 → E} (ε : ℤˣ) {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 < r i) : IsPositiveFrame o p ![v 0, v 1, ε • v 2] ↔
      ∃ h : Module.finrank ℝ E = 3, Canon.IsPositiveFrame (if ε = 1 then o.toFun p else -o.toFun p)
        ((fun i => r i • v i) ∘ Fin.cast h) := by
  rw [isPositiveFrame_iff]
  refine exists_congr fun h => ?_
  generalize o.toFun p = q
  induction q using Module.Ray.ind with | h f hf => ?_
  have key : ∀ s : Fin 3 → ℝ, f ((fun i => s i • v i) ∘ Fin.cast h) =
      s 0 * s 1 * s 2 * f (v ∘ Fin.cast h) := fun s => by
    have := (f.domDomCongr (finCongr h)).toMultilinearMap.map_smul_univ s v
    rw [Fin.prod_univ_three] at this
    exact this
  have h3 : 0 < r 0 * r 1 * r 2 := mul_pos (mul_pos (hr 0) (hr 1)) (hr 2)
  have hv : ![v 0, v 1, ε • v 2] = fun i => (![1, 1, ((ε : ℤ) : ℝ)] i) • v i := by
    funext i
    fin_cases i
    · simp
    · simp
    · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [hv, Canon.isPositiveFrame_rayOfNeZero, key]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [if_pos rfl, Canon.isPositiveFrame_rayOfNeZero, key, mul_pos_iff_of_pos_left h3]
    simp
  · rw [if_neg (by decide), Canon.isPositiveFrame_neg_rayOfNeZero, key]
    simp [mul_neg_iff, h3, h3.not_gt]

variable [FiniteDimensional ℝ E]

/-- The conditions on the sign of the crossing to which a family opens a double point agree. -/
theorem isPositiveFrame_param_iff (h : IsSame γ S)
    (hF : ∀ u, Agree (F u) (fun j t => Φ j (u, t)) fun i t => Ψ i (u, t)) (x y : CurveParam a c)
    (z : M) (σ : ℤˣ) : IsPositiveFrame o z ![velocity J γ.curves x, velocity J γ.curves y,
        σ • (Knot.velocity J (fun s => F s x) 0 - Knot.velocity J (fun s => F s y) 0)] ↔
      ∃ h : Module.finrank ℝ E = 3, Canon.IsPositiveFrame
        (if σ = 1 then o.toOther.orient z else -o.toOther.orient z)
          (![(param x).velocity J S.circle S.arc, (param y).velocity J S.circle S.arc,
            (param x).shift J Φ Ψ - (param y).shift J Φ Ψ] ∘ Fin.cast h) := by
  have hr : ∀ x, ∃ r > (0 : ℝ), (param x).velocity J S.circle S.arc = r • velocity J γ.curves x :=
    fun x => ⟨_, by rcases x with x | x <;> simp [Real.pi_pos],
      h.velocity_param γ.circle_contMDiff x⟩
  obtain ⟨r, hr0, hr1⟩ := hr x
  obtain ⟨r', hr0', hr1'⟩ := hr y
  rw [shift_param hF, shift_param hF, hr1, hr1']
  refine (isPositiveFrame_sign_iff (v := ![velocity J γ.curves x, velocity J γ.curves y,
    Knot.velocity J (fun s => F s x) 0 - Knot.velocity J (fun s => F s y) 0]) σ (r := ![r, r', 1])
    fun i => ?_).trans (exists_congr fun h3 =>
      iff_of_eq (congrArg _ (congrArg (· ∘ Fin.cast h3) (funext fun i => ?_))))
  · fin_cases i
    exacts [hr0, hr0', one_pos]
  · fin_cases i
    exacts [rfl, rfl, one_smul _ _]

variable [T2Space M]

/-- A system of curves that is an official link is a link of the proofs. -/
theorem Agree.isProperLinkFamily {L : Link J M P c} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : Agree L.curves circle arc) : Canon.IsProperLinkFamily J circle arc := by
  refine Canon.isProperLinkFamily_of_forall_isSame (h.isProperImmersionFamily
    (fun _ _ => L.curves_eq_iff.2) L.arc_contMDiff L.toLink.contMDiff L.velocity_curves_ne_zero
    L.isProper_curves) fun p q hp hq e => ?_
  obtain ⟨x, rfl⟩ := exists_param_eq hp
  obtain ⟨y, rfl⟩ := exists_param_eq hq
  rw [h.point_param, h.point_param] at e
  exact isSame_param_iff.2 (L.curves_eq_iff.1 e)

/-- A system of curves that is a link of the proofs, with the ends of a pattern that has links, is
an official link. -/
theorem Agree.exists_link {C : CurveParam a c → M} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (h : Agree C circle arc) (hl : Canon.IsProperLinkFamily J circle arc) (γ : Link J M P c)
    (hP : ∀ i, arc i 0 = P (i, false) ∧ arc i 1 = P (i, true)) :
    ∃ L : Link J M P c, L.curves = C := by
  refine ⟨γ.ofProperLink ⟨circle, arc, hl⟩ fun i b => ?_, funext fun x => ?_⟩
  · cases b
    · simpa [fromEnd] using (hP i).1
    · simpa [fromEnd] using (hP i).2
  · rcases x with ⟨i, t⟩ | ⟨j, s⟩
    · exact h.arc i t
    · exact (h.circle j _).trans (by rw [mul_inv_cancel_left₀ two_pi_ne_zero])

variable {ε : γ.doublePoints → ℤˣ} {ε' : S.doublePoints → ℤˣ}

/-- **The two notions of a resolving family.**  Let a family of systems of curves be given in the
official form `F` and in the form `Φ`, `Ψ` of the proofs.  It is an official resolving family
exactly when it is one of the proofs, which only restrict the times in `[0, 1]`, and moreover
consists of closed curves and arcs at all times and of links of the pattern at the times after
`1`. -/
theorem isResolvingFamily_iff (h : IsSame γ S)
    (hε : ∀ x (hx : x ∈ γ.doublePoints) (hx' : x ∈ S.doublePoints), ε' ⟨x, hx'⟩ = ε ⟨x, hx⟩)
    (hF : ∀ u, Agree (F u) (fun j t => Φ j (u, t)) fun i t => Ψ i (u, t)) :
    FiniteType.IsResolvingFamily o γ ε F ↔ S.IsResolvingFamily o.toOther ε' Φ Ψ ∧
      (∀ s x y, SameParam x y → F s x = F s y) ∧
        ∀ s, 1 < s → ∃ L : Link J M P c, L.curves = F s := by
  have hΦ : ∀ j p, Φ j p = F p.1 (Sum.inr (j, 2 * Real.pi * p.2)) := fun j p =>
    (hF p.1).circle j p.2
  have hΨ : ∀ i (p : ℝ × Icc (0 : ℝ) 1), Ψ i (p.1, p.2) = F p.1 (Sum.inl (i, p.2)) := fun i p =>
    (hF p.1).arc i p.2
  constructor
  · rintro ⟨ha, hc, hs, h0, hl, hsign⟩
    have hend : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, F u (Sum.inl (i, 0)) = P (i, false) ∧
        F u (Sum.inl (i, 1)) = P (i, true) := fun i u hu => by
      rcases hu.1.eq_or_lt with rfl | hu
      · rw [h0]
        exact ⟨γ.arc_zero i, γ.arc_one i⟩
      · obtain ⟨L, hL⟩ := hl u hu
        rw [← hL]
        exact ⟨L.arc_zero i, L.arc_one i⟩
    refine ⟨⟨fun j => ?_, fun i => ?_, fun j t => ?_, fun i t ht => ?_, fun i u hu => ?_,
      fun u hu => ?_, ?_⟩, hs, fun s hs => hl s (one_pos.trans hs)⟩
    · rw [funext (hΦ j)]
      have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun p : ℝ × ℝ => F p.1 (Sum.inr (j, p.2)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hc j
      exact h1.comp (f := fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2))
        (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
    · refine ((ha i).comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, projIcc 0 1 zero_le_one p.2))
        (contDiff_fst.contMDiff.contMDiffOn.prodMk (contMDiffOn_projIcc.comp
          contDiff_snd.contMDiff.contMDiffOn fun p (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) => hp.2))).congr
        fun p hp => ?_
      simpa [projIcc_of_mem _ hp.2] using hΨ i (p.1, ⟨p.2, hp.2⟩)
    · rw [hΦ, h0]
      exact (h.circle j t).symm
    · rw [hΨ i (0, ⟨t, ht⟩), h0]
      exact (h.arc i ⟨t, ht⟩).symm
    · have h1 := hΨ i (u, 0)
      have h2 := hΨ i (u, 1)
      simp only [Icc.coe_zero, Icc.coe_one] at h1 h2
      rw [h1, h2, (hend i u hu).1, (hend i u hu).2, ← γ.arc_zero, ← γ.arc_one]
      exact ⟨(h.arc i 0).symm, (h.arc i 1).symm⟩
    · obtain ⟨L, hL⟩ := hl u hu.1
      exact (hL ▸ hF u).isProperLinkFamily
    · rintro x p q hp hq ep eq hpq
      obtain ⟨p, rfl⟩ := exists_param_eq hp
      obtain ⟨q, rfl⟩ := exists_param_eq hq
      rw [h.point_param] at ep eq
      have hx : (x : M) ∈ γ.doublePoints := h.doublePoints_eq ▸ x.2
      rw [show ε' x = _ from hε x hx x.2]
      exact (isPositiveFrame_param_iff h hF p q _ _).1
        (hsign ⟨x, hx⟩ p q (fun e => hpq (isSame_param_iff.2 e)) ep eq)
  · rintro ⟨⟨hc, ha, hc0, ha0, hend, hl, hsign⟩, hs, h1⟩
    refine ⟨fun i => ?_, fun j => ?_, hs, funext fun x => ?_, fun s hs0 => ?_, ?_⟩
    · refine ((ha i).comp_contMDiff (f := fun p : ℝ × Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)))
        (contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
        fun p => ⟨trivial, p.2.2⟩).congr fun p => (hΨ i p).symm
    · have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun p : ℝ × ℝ => F p.1 (Sum.inr (j, p.2)) :=
        ((hc j).comp (f := fun p : ℝ × ℝ => (p.1, (2 * Real.pi)⁻¹ * p.2))
          (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff).congr fun p => by
            rw [Function.comp_apply, hΦ, mul_inv_cancel_left₀ two_pi_ne_zero]
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    · rcases x with ⟨i, t⟩ | ⟨j, s⟩
      · exact (hΨ i (0, t)).symm.trans ((ha0 i t t.2).trans (h.arc i t))
      · have := (hΦ j (0, (2 * Real.pi)⁻¹ * s)).symm.trans ((hc0 j _).trans (h.circle j _))
        rwa [mul_inv_cancel_left₀ two_pi_ne_zero] at this
    · rcases le_or_gt s 1 with hs1 | hs1
      · obtain ⟨L, -⟩ := h1 2 one_lt_two
        refine (hF s).exists_link (hl s ⟨hs0, hs1⟩) L fun i => ?_
        rw [← γ.arc_zero, ← γ.arc_one, (hend i s ⟨hs0.le, hs1⟩).1, (hend i s ⟨hs0.le, hs1⟩).2]
        exact ⟨h.arc i 0, h.arc i 1⟩
      · exact h1 s hs1
    · intro p x y hxy hx hy
      have hp : (p : M) ∈ S.doublePoints := by
        rw [h.doublePoints_eq]
        exact p.2
      rw [isPositiveFrame_param_iff h hF, ← hε p p.2 hp]
      exact hsign ⟨p, hp⟩ _ _ (isValid_param x) (isValid_param y) ((h.point_param x).trans hx)
        ((h.point_param y).trans hy) fun e => hxy (isSame_param_iff.1 e)

/-- **Every resolving family of the proofs gives an official one**, which runs through its members
at the times `bend s`, in `[0, 1]`, for `s` not negative. -/
theorem exists_isResolvingFamily (h : IsSame γ S)
    (hε : ∀ x (hx : x ∈ γ.doublePoints) (hx' : x ∈ S.doublePoints), ε' ⟨x, hx'⟩ = ε ⟨x, hx⟩)
    (hS : S.IsResolvingFamily o.toOther ε' Φ Ψ) (L₀ : Link J M P c) :
    ∃ F, FiniteType.IsResolvingFamily o γ ε F ∧
      ∀ s, 0 ≤ s → Agree (F s) (fun j t => Φ j (bend s, t)) fun i t => Ψ i (bend s, t) := by
  obtain ⟨hc, ha, hc0, ha0, hend, hl, hsign⟩ := hS
  have hb : ∀ s, 0 ≤ s → bend s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by unfold bend; positivity, bend_le_one s⟩
  have hper : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Φ j (u, t + 1) = Φ j (u, t) := fun j u hu t => by
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [hc0, hc0, S.isProperImmersionFamily.circle_periodic j]
    · exact (hl u ⟨hu0, hu.2⟩).circle_periodic j t
  choose G hG hGper hGb using fun j => exists_periodic_family (hc j) (hper j) (by
    rw [hc0]
    exact S.isProperImmersionFamily.circle_interior j 0)
  let Θ : Fin a → ℝ × ℝ → M := fun i p => Ψ i (bend p.1, p.2)
  let F : ℝ → CurveParam a c → M := fun s =>
    Sum.elim (fun p => Θ p.1 (s, p.2)) fun p => G p.1 (s, (2 * Real.pi)⁻¹ * p.2)
  have hF : ∀ s, Agree (F s) (fun j t => G j (s, t)) fun i t => Θ i (s, t) := fun s =>
    ⟨fun j t => congrArg (fun t => G j (s, t)) (inv_mul_cancel_left₀ two_pi_ne_zero t).symm,
      fun _ _ => rfl⟩
  have hFb : ∀ s, 0 ≤ s → Agree (F s) (fun j t => Φ j (bend s, t)) fun i t => Ψ i (bend s, t) :=
    fun s hs => ⟨fun j t => (hGb j s hs t).symm.trans ((hF s).circle j t), fun _ _ => rfl⟩
  have hl' : ∀ s, 0 < s → Canon.IsProperLinkFamily J (fun j t => G j (s, t))
      fun i t => Θ i (s, t) := fun s hs => by
    simp only [hGb _ s hs.le]
    exact hl (bend s) ⟨bend_pos hs, bend_le_one s⟩
  have hΨ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ContMDiff 𝓘(ℝ) J ∞ fun u => Ψ i (u, t) := fun i t ht =>
    (ha i).comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff fun u => ⟨trivial, ht⟩
  have hshift : ∀ p : Canon.ComponentParam c a, p.IsValid →
      p.shift J G Θ = (2 : ℝ) • p.shift J Φ Ψ := by
    rintro ⟨j | i, t⟩ hp
    · exact curveVelocity_bend (f := fun u => Φ j (u, t)) (g := fun u => G j (u, t))
        (((hc j).comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt (by simp))
        (((hG j).comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt (by simp))
        fun s hs => hGb j s hs t
    · exact curveVelocity_bend (f := fun u => Ψ i (u, t)) (g := fun u => Ψ i (bend u, t))
        ((hΨ i t hp).mdifferentiableAt (by simp))
        (((hΨ i t hp).comp contDiff_bend.contMDiff).mdifferentiableAt (by simp)) fun _ _ => rfl
  refine ⟨F, (isResolvingFamily_iff h hε hF).2 ⟨⟨hG, fun i => ?_, fun j t => ?_, fun i t ht => ?_,
    fun i u hu => hend i _ (hb u hu.1), fun u hu => hl' u hu.1, fun x p q hp hq ep eq hpq => ?_⟩,
    fun s x y hxy => ?_, fun s hs => ?_⟩, hFb⟩
  · exact (ha i).comp (f := fun p : ℝ × ℝ => (bend p.1, p.2))
      ((contDiff_bend.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun p hp => ⟨trivial, hp.2⟩
  · rw [hGb j 0 le_rfl, bend_zero, hc0]
  · simp only [Θ, bend_zero, ha0 i t ht]
  · obtain ⟨h3, hpf⟩ := hsign x p q hp hq ep eq hpq
    rw [hshift p hp, hshift q hq, ← smul_sub]
    exact ⟨h3, hpf.smul_third two_pos⟩
  · rcases x with x | ⟨j, t⟩ <;> rcases y with y | ⟨j', t'⟩
    · rw [sameParam_inl_inl.1 hxy]
    · exact absurd hxy not_sameParam_inl_inr
    · exact absurd hxy not_sameParam_inr_inl
    · obtain ⟨rfl, n, hn⟩ := sameParam_inr_inr.1 hxy
      have hp : Function.Periodic (fun t => G j (s, t)) 1 := hGper j s
      have e : (2 * Real.pi)⁻¹ * t = (2 * Real.pi)⁻¹ * t' + n * 1 := by
        simp only at hn
        field_simp
        linarith
      show G j (s, _) = G j (s, _)
      rw [e]
      exact hp.int_mul n _
  · refine (hF s).exists_link (hl' s (one_pos.trans hs)) L₀ fun i => ?_
    rw [← γ.arc_zero, ← γ.arc_one]
    have := hend i _ (hb s (by linarith))
    exact ⟨this.1.trans (h.arc i 0), this.2.trans (h.arc i 1)⟩

/-- **The two notions of a resolution.**  Let an official singular link be a singular link of the
proofs, with corresponding signs at the double points, and an official link of the same pattern a
link of the proofs.  Then the link is an official resolution exactly when its class is a resolution
in the sense of the proofs. -/
theorem isResolution_iff (h : IsSame γ S)
    (hε : ∀ x (hx : x ∈ γ.doublePoints) (hx' : x ∈ S.doublePoints), ε' ⟨x, hx'⟩ = ε ⟨x, hx⟩)
    {L : Link J M P c} {K : Canon.ProperLink J M c a} (hL : ProperLink.IsSame L K) :
    FiniteType.IsResolution o γ ε L ↔ S.IsResolution o.toOther ε' K.type := by
  constructor
  · rintro ⟨F, L', hF, h1, h2⟩
    refine ⟨fun j p => F p.1 (Sum.inr (j, 2 * Real.pi * p.2)),
      fun i p => F p.1 (Sum.inl (i, projIcc 0 1 zero_le_one p.2)),
      ((isResolvingFamily_iff h hε fun u => ⟨fun _ _ => rfl, fun i t => by simp⟩).1 hF).1,
      L'.toProperLink, fun j t => ?_, fun i t _ => ?_,
      (ProperLink.type_eq_type_iff (ProperLink.isSame_toProperLink L') hL).2 h2⟩
    · exact congrFun h1 (Sum.inr (j, 2 * Real.pi * t))
    · exact congrFun h1 (Sum.inl (i, projIcc 0 1 zero_le_one t))
  · rintro ⟨Φ, Ψ, hS, K', hc, ha, hK⟩
    obtain ⟨F, hF, hFb⟩ := exists_isResolvingFamily h hε hS L
    obtain ⟨L', hL'⟩ := hF.exists_link 1 one_pos
    have h1 := hFb 1 zero_le_one
    rw [bend_one, ← hL'] at h1
    exact ⟨F, L', hF, hL', (ProperLink.type_eq_type_iff (L := K') ⟨fun j t => (hc j t).trans
      (h1.circle j t), fun i t => (ha i t t.2).trans (h1.arc i t)⟩ hL).1 hK⟩

end Published2.Links.SingularProperLink
