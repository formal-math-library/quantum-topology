/-
Singular links with arcs as centres of unfoldings.
-/
import Canon.Lemmas.Links.Proofs.Clasper.Unfolding
import Canon.Lemmas.Links.Proofs.Clasper.SingularLink

/-!
# Every singular link is the centre of an unfolding

The branches of a singular link in a three-manifold can be pushed apart independently at the double
points by small amounts.  Made a function of all real parameters, these deformations are an
unfolding.

## Main result

* `Published.Links.Goussarov.exists_isUnfolding`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module

namespace Published.Links.Goussarov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {a c k : ℕ} {o : Manifold.Orientation J M}
  {S : Canon.SingularProperLink J M c a} {Q : Set (S.doublePoints → ℝ)}
  {F : Fin c ⊕ Fin a → (S.doublePoints → ℝ) × ℝ → M}

omit [T2Space M] in
/-- A separation of the branches at the double points, with unbounded parameters. -/
theorem exists_isUnfolding_of_isSeparation (h : S.IsSeparation o.toOther Q F)
    (hb : ∀ i b, HasBoundaryFunction J (S.arc i (Clasper.fromEnd b 0)))
    (hk : S.doublePoints.card = k) : ∃ (G : (Fin k → ℝ) → Clasper.CurveParam a c → M)
      (A B : Fin k → Clasper.CurveParam a c),
      Clasper.Link.vassilievFiltration.IsUnfolding o G A B ∧ G 0 = curvesOf S.circle S.arc := by
  obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.1 h.mem_nhds
  let e : S.doublePoints ≃ Fin k := S.doublePoints.equivFinOfCardEq hk
  choose p q hp hq hne hpx hqx using fun x : S.doublePoints => (Set.Finite.mem_toFinset _).1 x.2
  let β : (Fin k → ℝ) → S.doublePoints → ℝ := fun u x => r / 2 * Real.arctan (u (e x))
  have hβ : ∀ u, β u ∈ Q := fun u => hrQ <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro x
    have h1 := Real.arctan_lt_pi_div_two (u (e x))
    have h2 := Real.neg_pi_div_two_lt_arctan (u (e x))
    have h3 := Real.pi_le_four
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> simp only [β] <;> nlinarith
  have hβ0 : ∀ u x, β u x = 0 ↔ u (e x) = 0 := fun u x => by
    simp [β, hr.ne']
  have hβs : ContDiff ℝ ∞ β := contDiff_pi.2 fun x =>
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ (e x)))
  let G : (Fin k → ℝ) → Clasper.CurveParam a c → M := fun u =>
    curvesOf (fun j t => F (Sum.inl j) (β u, t)) fun i t => F (Sum.inr i) (β u, t)
  have hG : ∀ u x, G u x = F (toComponent x).1 (β u, (toComponent x).2) := by
    rintro u (⟨i, t⟩ | ⟨j, s⟩) <;> rfl
  have hbranch : ∀ (z : S.doublePoints) (x : Clasper.CurveParam a c),
      (toComponent x).point S.circle S.arc = z →
        Clasper.SameParam x (ofComponent (p z)) ∨ Clasper.SameParam x (ofComponent (q z)) :=
    fun z x hx => by
      rw [← ofComponent_toComponent x, sameParam_ofComponent_iff (isValid_toComponent x) (hp z),
        sameParam_ofComponent_iff (isValid_toComponent x) (hq z)]
      rcases S.eq_or_eq _ _ _ (isValid_toComponent x) (hp z) (hq z) (hx.trans (hpx z).symm)
        (hx.trans (hqx z).symm) with h | h | h
      exacts [Or.inl h, Or.inr h, absurd h (hne z)]
  have hdouble : ∀ u (z : S.doublePoints) (x : Canon.ComponentParam c a), x.IsValid → u (e z) = 0 →
      x.point S.circle S.arc = z → G u (ofComponent x) = z := fun u z x hx hu hxz => by
    rw [hG, toComponent_ofComponent hx]
    exact (h.eventuallyEq _ (hβ u) z x ((hβ0 u z).2 hu) hx hxz).1
  refine ⟨G, fun l => ofComponent (p (e.symm l)), fun l => ofComponent (q (e.symm l)),
    ⟨fun i => ?_, fun j => ?_, fun u => ⟨velocity_curvesOf_ne_zero (h.immersion _ (hβ u)),
      isProper_curvesOf (h.immersion _ (hβ u)) fun i b => ?_, fun i => ?_, fun x y => ?_,
      fun l hl => ?_⟩⟩, ?_⟩
  · exact (h.smooth (Sum.inr i)).comp_contMDiff
      (f := fun p : (Fin k → ℝ) × Icc (0 : ℝ) 1 => (β p.1, (p.2 : ℝ)))
      ((hβs.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd)) fun p => ⟨hβ _, p.2.2⟩
  · exact (h.smooth (Sum.inl j)).comp_contMDiff
      (f := fun p : (Fin k → ℝ) × ℝ => (β p.1, (2 * π)⁻¹ * p.2))
      ((hβs.contMDiff.comp contMDiff_fst).prodMk_space
        (contMDiff_const.mul contMDiff_snd)) fun p => ⟨hβ _, mem_univ _⟩
  · rw [h.ends _ (hβ u) i _ (Clasper.fromEnd_zero_mem b)]
    exact hb i b
  · exact ⟨(h.ends _ (hβ u) i 0 (by simp)).trans (h.ends _ (hβ 0) i 0 (by simp)).symm,
      (h.ends _ (hβ u) i 1 (by simp)).trans (h.ends _ (hβ 0) i 1 (by simp)).symm⟩
  · constructor
    · intro hxy
      rw [hG, hG] at hxy
      rcases h.coincide _ (hβ u) _ _ (isValid_toComponent x) (isValid_toComponent y) hxy with
        h | ⟨z, hz, hxz, hyz⟩
      · exact Or.inl (isSame_toComponent_iff.1 h)
      · by_cases hs : Clasper.SameParam x y
        · exact Or.inl hs
        refine Or.inr ⟨e z, (hβ0 u z).1 hz, ?_⟩
        simp only [e.symm_apply_apply]
        rcases hbranch z x hxz with h1 | h1 <;> rcases hbranch z y hyz with h2 | h2
        exacts [absurd (h1.trans h2.symm) hs, Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩,
          absurd (h1.trans h2.symm) hs]
    · have hsame := fun x y => curvesOf_eq_of_sameParam (h.immersion _ (hβ u)) (x := x) (y := y)
      rintro (hxy | ⟨l, hl, hxy⟩)
      · exact hsame x y hxy
      · obtain ⟨z, rfl⟩ := e.surjective l
        simp only [e.symm_apply_apply] at hxy
        have h1 := hdouble u z _ (hp z) hl (hpx z)
        have h2 := hdouble u z _ (hq z) hl (hqx z)
        rcases hxy with h | h
        · exact (hsame _ _ h.1).trans (h1.trans (h2.symm.trans (hsame _ _ h.2).symm))
        · exact (hsame _ _ h.1).trans (h2.trans (h1.symm.trans (hsame _ _ h.2).symm))
  · obtain ⟨z, rfl⟩ := e.surjective l
    simp only [e.symm_apply_apply]
    rw [hdouble u z _ (hp z) hl (hpx z)]
    have hd0 : β (update u (e z) 0) z = 0 := by simp [hβ0]
    have hd1 : HasDerivAt (fun s => β (update u (e z) s) z) (r / 2) 0 := by
      have := (Real.hasDerivAt_arctan 0).const_mul (r / 2)
      simpa [β] using this
    obtain ⟨hd, hf⟩ := h.positive (fun s => β (update u (e z) s)) z (r / 2) hd0 hd1
      (half_pos hr).ne' (p z) (q z) (hp z) (hq z) (hpx z) (hqx z) (hne z)
    rw [if_pos (half_pos hr)] at hf
    have hvel : ∀ x : Canon.ComponentParam c a, x.IsValid → x.point S.circle S.arc = z →
        Clasper.velocity J (G u) (ofComponent x) =
          speed (ofComponent x) • x.velocity J S.circle S.arc := fun x hx hxz => by
      obtain ⟨h1, h2⟩ := h.eventuallyEq _ (hβ u) z x ((hβ0 u z).2 hl) hx hxz
      rw [velocity_curvesOf (h.immersion _ (hβ u)).circle_smooth, toComponent_ofComponent hx,
        Canon.ComponentParam.velocity_eq_mfderivWithin, Canon.componentParam_curve_split,
        Canon.ComponentParam.velocity_eq_mfderivWithin]
      have h3 := h2.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := J) (h1.trans hxz.symm)
      exact congrArg (fun A : ℝ →L[ℝ] E => speed (ofComponent x) • A 1) h3
    have hdrift : ∀ x : Canon.ComponentParam c a, x.IsValid →
        Clasper.drift J G u (e z) (ofComponent x) =
          Canon.velocityWithin J (fun s => F x.1 (β (update u (e z) s), x.2)) univ 0 :=
      fun x hx => by
        have h1 : (fun s => G (update u (e z) s) (ofComponent x)) =
            fun s => F x.1 (β (update u (e z) s), x.2) := funext fun s => by
          rw [hG, toComponent_ofComponent hx]
        rw [Clasper.drift, h1, hl]
        exact (Canon.velocityWithin_univ _ _).symm
    refine isPositiveFrame_iff.2 ⟨hd, ?_⟩
    rw [hvel _ (hp z) (hpx z), hvel _ (hq z) (hqx z), hdrift _ (hp z), hdrift _ (hq z),
      isPositiveFrame_smul (speed_pos _) (speed_pos _)]
    exact hf
  · funext x
    have h0 : β 0 = 0 := funext fun x => by simp [β]
    rw [hG, h0]
    exact h.centre _ (isValid_toComponent x)

variable (o S)

/-- **Every singular link is the centre of an unfolding**, if the boundary is cut out at first order
at its ends, and the dimension is three or there is no double point. -/
theorem exists_isUnfolding (hb : ∀ i b, HasBoundaryFunction J (S.arc i (Clasper.fromEnd b 0)))
    (hd : S.doublePoints.Nonempty → finrank ℝ E = 3) (hk : S.doublePoints.card = k) :
    ∃ (G : (Fin k → ℝ) → Clasper.CurveParam a c → M) (A B : Fin k → Clasper.CurveParam a c),
      Clasper.Link.vassilievFiltration.IsUnfolding o G A B ∧ G 0 = curvesOf S.circle S.arc := by
  suffices h : ∃ Q F, S.IsSeparation o.toOther Q F by
    obtain ⟨Q, F, h⟩ := h
    exact exists_isUnfolding_of_isSeparation h hb hk
  rcases S.doublePoints.eq_empty_or_nonempty with h0 | h0
  swap
  · exact S.exists_separation o.toOther (hd h0)
  have hne : ∀ x : S.doublePoints, False := fun x => by simpa [h0] using x.2
  refine ⟨univ, fun k z => Sum.elim S.circle S.arc k z.2, univ_mem, convex_univ, fun k => ?_,
    fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => S.isProperImmersionFamily,
    fun b _ p q hp hq hpq => ?_, fun _ _ x => (hne x).elim, fun _ x => (hne x).elim⟩
  · exact (S.contMDiffOn_component k).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  · by_contra! hs
    exact hne ⟨_, (Set.Finite.mem_toFinset _).2 ⟨p, q, hp, hq, hs.1, hpq, rfl⟩⟩

end Published.Links.Goussarov
