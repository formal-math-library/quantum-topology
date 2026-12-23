/-
Singular links with arcs in the two parts of the library.
-/
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Links.Proofs.Clasper.ProperLink

/-!
# Singular links of a pattern in the two parts of the library

`Clasper.SingularLink` and `Canon.SingularProperLink` are both the proper immersions of arcs and
circles whose singularities are finitely many transverse double points.  The passage from the first
to the second keeps the points and the double points; it reaches the singular links that end where
the boundary is cut out at first order.

## Main definitions and results

* `Published.Links.Goussarov.toSingularProperLink` and
  `Published.Links.Goussarov.doublePoints_toSingularProperLink`.
* `Published.Links.Goussarov.exists_singularLink`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module

namespace Published.Links.Goussarov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- A singular link of a pattern, in the terms of `Canon.SingularProperLink`. -/
def toSingularProperLink (γ : Clasper.SingularLink J M P c) : Canon.SingularProperLink J M c a where
  circle j t := γ.curves (ofComponent (Sum.inl j, t))
  arc i t := γ.curves (ofComponent (Sum.inr i, t))
  isProperImmersionFamily := by
    have := γ.isManifold
    refine isProperImmersionFamily_of_isProper ?_ ?_ ?_ ?_ ?_
    · rw [curvesOf_eq]
      exact γ.curves_eq_of_sameParam
    · intro i
      simpa [ofComponent] using γ.arc_contMDiff i
    · exact fun j => (γ.circle_contMDiff j).comp (contDiff_const.mul contDiff_id).contMDiff
    · rw [curvesOf_eq]
      exact γ.velocity_ne_zero
    · rw [curvesOf_eq]
      exact γ.isProper
  eq_or_eq p q r hp hq hr hpq hpr := by
    simp only [point_ofComponent] at hpq hpr
    simp only [← sameParam_ofComponent_iff, hp, hq, hr]
    rcases γ.sameParam_of_eq _ _ _ hpq (hpq.symm.trans hpr) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  interior_of_double p q hp hq hpq hne := by
    simp only [point_ofComponent] at hpq ⊢
    exact γ.doublePoint_mem_interior ((γ.mem_doublePoints _).2 ⟨_, _,
      fun h => hne ((sameParam_ofComponent_iff hp hq).1 h), rfl, hpq.symm⟩)
  transverse p q hp hq hpq hne := by
    simp only [point_ofComponent] at hpq
    have h := γ.linearIndependent_velocity _ _
      (fun h => hne ((sameParam_ofComponent_iff hp hq).1 h)) hpq
    have hc : ∀ j, ContMDiff 𝓘(ℝ) J ∞ fun t => γ.curves (ofComponent (Sum.inl j, t)) := fun j =>
      (γ.circle_contMDiff j).comp (contDiff_const.mul contDiff_id).contMDiff
    rwa [← curvesOf_eq γ.curves, velocity_curvesOf hc, velocity_curvesOf hc,
      toComponent_ofComponent hp, toComponent_ofComponent hq,
      LinearIndependent.pair_smul_smul_iff (speed_pos _).ne'.isUnit (speed_pos _).ne'.isUnit] at h
  finite_doublePoints := γ.doublePoints.finite_toSet.subset <| by
    rintro _ ⟨p, q, hp, hq, hne, rfl, h⟩
    simp only [point_ofComponent] at h ⊢
    exact (γ.mem_doublePoints _).2 ⟨_, _,
      fun h => hne ((sameParam_ofComponent_iff hp hq).1 h), rfl, h⟩

/-- The curve system of a translated singular link is unchanged. -/
@[simp] theorem curvesOf_toSingularProperLink (γ : Clasper.SingularLink J M P c) :
    curvesOf (toSingularProperLink γ).circle (toSingularProperLink γ).arc = γ.curves :=
  curvesOf_eq γ.curves

/-- The double points of a translated singular link are unchanged. -/
@[simp] theorem doublePoints_toSingularProperLink (γ : Clasper.SingularLink J M P c) :
    (toSingularProperLink γ).doublePoints = γ.doublePoints := by
  ext x
  rw [γ.mem_doublePoints, Canon.SingularProperLink.doublePoints, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨p, q, hp, hq, hne, rfl, h⟩
    exact ⟨_, _, fun h => hne ((sameParam_ofComponent_iff hp hq).1 h),
      (point_ofComponent γ.curves p).symm,
      (point_ofComponent γ.curves q).symm.trans h⟩
  · rintro ⟨x, y, hne, rfl, h⟩
    refine ⟨toComponent x, toComponent y, isValid_toComponent x, isValid_toComponent y,
      fun h => hne (isSame_toComponent_iff.1 h), ?_, ?_⟩
    · exact (point_ofComponent γ.curves _).trans (by rw [ofComponent_toComponent])
    · exact (point_ofComponent γ.curves _).trans (by rw [ofComponent_toComponent, h])

/-- The ends of the arcs of a singular link are pairwise different points. -/
theorem injective_ends (S : Canon.SingularProperLink J M c a) :
    Injective fun e : Fin a × Bool => S.arc e.1 (Clasper.fromEnd e.2 0) := by
  have hI : ∀ b, Clasper.fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fun b => Clasper.fromEnd_mem_Icc (by simp)
  let p : Fin a × Bool → Canon.ComponentParam c a := fun e => (Sum.inr e.1, Clasper.fromEnd e.2 0)
  intro e e' h
  by_cases hs : (p e).IsSame (p e')
  · obtain ⟨h1, h2⟩ := hs
    refine Prod.ext (Sum.inr_injective h1) ?_
    simp only [p, Sum.elim_inr] at h2
    cases h3 : e.2 <;> cases h4 : e'.2 <;> simp [Clasper.fromEnd, h3, h4] at h2 ⊢
  · exact absurd ((S.isProperImmersionFamily.arc_boundary e.1 _ (hI _)).2
      (Clasper.fromEnd_zero_mem e.2)) ((J.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (S.interior_of_double (p e) (p e') (hI _) (hI _) h hs))

/-- A singular link of `Canon.SingularProperLink` comes from a singular link of the pattern of its
ends if the boundary is cut out at first order there. -/
theorem exists_singularLink [IsManifold J ∞ M] [T2Space M] (S : Canon.SingularProperLink J M c a)
    (hP : ∀ i b, S.arc i (Clasper.fromEnd b 0) = P (i, b)) (hb : ∀ e, HasBoundaryFunction J (P e)) :
    ∃ γ : Clasper.SingularLink J M P c, γ.curves = curvesOf S.circle S.arc := by
  have h := S.isProperImmersionFamily
  refine ⟨{ curves := curvesOf S.circle S.arc
            doublePoints := S.doublePoints
            curves_eq_of_sameParam := fun x y => curvesOf_eq_of_sameParam h
            arc_contMDiff := fun i =>
              (h.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
            circle_contMDiff := fun j =>
              (h.circle_smooth j).comp (contDiff_const.mul contDiff_id).contMDiff
            velocity_ne_zero := velocity_curvesOf_ne_zero h
            isProper := isProper_curvesOf h fun i b => hP i b ▸ hb _
            arc_zero := fun i => ?_
            arc_one := fun i => ?_
            pattern_injective := ?_
            mem_doublePoints := fun x => ?_
            sameParam_of_eq := fun x y z hxy hyz => ?_
            linearIndependent_velocity := fun x y hne hxy => ?_ }, rfl⟩
  · simpa [Clasper.fromEnd] using hP i false
  · simpa [Clasper.fromEnd] using hP i true
  · have := injective_ends S
    simpa only [hP] using this
  · rw [Canon.SingularProperLink.doublePoints, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨p, q, hp, hq, hne, rfl, h⟩
      exact ⟨_, _, fun h => hne ((sameParam_ofComponent_iff hp hq).1 h), curvesOf_ofComponent hp,
        (curvesOf_ofComponent hq).trans h⟩
    · rintro ⟨x, y, hne, rfl, h⟩
      exact ⟨toComponent x, toComponent y, isValid_toComponent x, isValid_toComponent y,
        fun h => hne (isSame_toComponent_iff.1 h), rfl, h⟩
  · simp only [← isSame_toComponent_iff]
    rcases S.eq_or_eq _ _ _ (isValid_toComponent y) (isValid_toComponent x) (isValid_toComponent z)
      hxy.symm hyz with h | h | h
    exacts [Or.inl h.symm, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · rw [velocity_curvesOf h.circle_smooth, velocity_curvesOf h.circle_smooth,
      LinearIndependent.pair_smul_smul_iff (speed_pos _).ne'.isUnit (speed_pos _).ne'.isUnit]
    exact S.transverse _ _ (isValid_toComponent x) (isValid_toComponent y) hxy
      fun h => hne (isSame_toComponent_iff.1 h)

end Published.Links.Goussarov
