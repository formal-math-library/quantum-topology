/-
Drawn coupons with straight legs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.RibbonGraph.SmoothLegs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Ribbons

/-!
# Drawn coupons with straight legs

Coupons of a bordism whose legs begin on straight lines of their squares are drawn in space with
straight legs.  The coupons of the dual graph are such.

## Main results

* `FurtherNotions.DualGraph.hasSmoothLegs_reading`: coupons read in space.
* `FurtherNotions.DualGraph.hasSmoothCoupons_dualRibbons`: the dual graph read in space.
-/

open Set RibbonGraphB DefectTQFT CategoryTheory MonoidalCategory DGGPR FieldTheoryResults.Orbifold
  FieldTheoryResults.Orbifold.Dual
open TangleB (revParam)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

section Reading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface} {X : BordismRibbons R R' W}

/-- **A coupon of a bordism whose legs begin on straight lines of its square** has straight legs in
space. -/
theorem hasSmoothLegs_reading (F : X.Reading) (c : Fin X.graph.coupons)
    {x : ∀ top, Fin (X.graph.legs c top).length → ℝ} (hx : ∀ top, StrictMono (x top))
    (hxm : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1)
    (h : ∀ top i, ∃ m > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t ∈ Icc 0 ε,
      X.strand ((X.graph.legs c top).get i).1 (revParam ((X.graph.legs c top).get i).2 t) =
        X.plaque c (x top i, level top + outward top * (m * t))) :
    F.cobordismGraph.diagram.HasSmoothLegs c x := by
  obtain ⟨O, hO, hsq, hsm⟩ := X.plaque_contMDiffOn c
  have hO' : IsOpen (O ∩ X.plaque c ⁻¹' F.dom) :=
    hsm.continuousOn.isOpen_inter_preimage hO F.isOpen_dom
  have hg : ContDiffOn ℝ ∞ (F.map ∘ X.plaque c) (O ∩ X.plaque c ⁻¹' F.dom) :=
    contMDiffOn_iff_contDiffOn.1 (F.contMDiffOn.comp (hsm.mono inter_subset_left)
      fun _ h => h.2)
  have hsqc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hδO⟩ := hsqc.exists_cthickening_subset_open hO' fun q hq =>
    ⟨hsq hq, F.plaque_mem_dom c hq⟩
  obtain ⟨κ, hκ, hκe⟩ := CGP.Bridge.exists_contDiff_eqOn_compact hO' hg hsqc.cthickening hδO
  refine ⟨hx, hxm, κ, hκ, fun q hq => ?_, fun top i => ?_⟩
  · exact (hκe (Metric.self_subset_cthickening _ hq)).trans (F.square_eq c hq).symm
  · obtain ⟨m, hm, ε, hε, h⟩ := h top i
    refine ⟨m, hm, min (min ε 1) (δ / m), lt_min (lt_min hε one_pos) (div_pos hδ hm),
      fun t ht => ?_⟩
    have ht1 : t ∈ Icc 0 ε := ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hmt : m * t ≤ δ := (le_div_iff₀' hm).1 (ht.2.trans (min_le_right _ _))
    have hq : (x top i, level top + outward top * (m * t)) ∈ Metric.cthickening δ unitSquare := by
      refine Metric.mem_cthickening_of_dist_le _ (x top i, level top) δ _
        ⟨Ioo_subset_Icc_self (hxm top i), by cases top <;> simp [level]⟩ ?_
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_mul,
        show |outward top| = 1 by cases top <;> norm_num [outward], one_mul,
        abs_of_nonneg (mul_nonneg hm.le ht.1)]
      exact max_le hδ.le hmt
    rw [hκe hq, Function.comp_apply, ← h t ht1]
    have hrev : ∀ e, revParam e t ∈ Icc (0 : ℝ) 1 := by
      have ht2 : t ≤ 1 := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
      rintro (_ | _)
      · exact ⟨ht.1, ht2⟩
      · exact ⟨sub_nonneg.2 ht2, sub_le_self _ ht.1⟩
    exact F.curve_eq _ (hrev _)

end Reading

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {P L : Fin (orbifoldSystem t).card × Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {Q : ∀ c, CouponSquare (T := t.toTriangulation) (orbifoldTet t c) (tetSign t c)}

/-- The foot of a leg of the dual graph. -/
theorem dualStrand_foot (hP : IsDualGerms t P) (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a))
    (c : Fin (orbifoldSystem t).card) (top : Bool) (i : Fin 2) :
    ∃ m > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ u ∈ Icc 0 ε,
      (dualStrand t L ((orbifoldSystem t).arcOf (c, (orbifoldSystem t).port c top i))
        (revParam (!top) u)).1 =
          (Q c).square (![1 / 4, 3 / 4] i, level top + outward top * (m * u)) := by
  have ho := (orbifoldSystem t).outgoing_port c top i
  have hl : legPlace ((orbifoldSystem t).port c top i).rev = ![(1 / 4 : ℝ), 3 / 4] i := by
    cases hp : (orbifoldSystem t).positive c <;> cases top <;> fin_cases i <;>
      simp [TetraSystem.port, hp, legPlace, Fin.rev]
  set a : Fin (orbifoldSystem t).card × Fin 4 := (c, (orbifoldSystem t).port c top i)
  let m : ℝ := if (orbifoldSystem t).mate a = none then 1 else 2
  have hm : 0 < m ∧ m ≤ 2 := by simp only [m]; split_ifs <;> norm_num
  refine ⟨m, hm.1, 1 / 8, by norm_num, fun u hu => ?_⟩
  have hmu : m * u ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨mul_nonneg hm.1.le hu.1, by nlinarith [hu.1, hu.2, hm.2]⟩
  have hpar : (orbifoldSystem t).arcParam a (m * u) = revParam (!top) u := by
    rw [arcParam_eq, legRate, ho]
    have h : m * u / (outward top * m) = outward top * u := by
      rw [mul_comm (outward top), mul_div_mul_left _ _ hm.1.ne']
      cases top <;> simp [outward, div_neg]
    refine (congrArg (level (!top) + ·) h).trans ?_
    cases top <;> simp [outward, level, revParam, sub_eq_add_neg]
  have hs := congrArg Bundle.TotalSpace.proj
    (dualStrand_arcParam hP hL a ⟨hmu.1, hmu.2.trans (by norm_num)⟩)
  rw [hpar, (hL a).stretch _ hmu, legStart, legSide_eq_outward, ho, hl] at hs
  refine hs.trans (congrArg (Q c).square (Prod.ext rfl ?_))
  cases top <;> simp only [outward, level, Bool.false_eq_true, if_false, if_true] <;> ring

/-- **The dual graph** is drawn in space with legs that continue its coupons smoothly. -/
theorem hasSmoothCoupons_dualRibbons (hP : IsDualGerms t P)
    (hL : ∀ a, IsLeg (Q a.1) a.2.rev (P a) (L a)) (n)
    (F : (dualRibbons D (isDualRibbon_dualStrand hP hL) n).Reading) :
    F.cobordismGraph.diagram.HasSmoothCoupons := by
  intro c
  have hx : ∀ i, ![(1 / 4 : ℝ), 3 / 4] i = 1 / 4 ∨ ![(1 / 4 : ℝ), 3 / 4] i = 3 / 4 := fun i => by
    fin_cases i <;> simp
  have hxm : StrictMono ![(1 / 4 : ℝ), 3 / 4] :=
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  have key (top : Bool) (i : Fin 2) : ∃ m > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ u ∈ Icc 0 ε,
      (dualStrand t L ((orbifoldSystem t).arcEquiv.symm ((orbifoldSystem t).baseAt c top i).1)
        (revParam ((orbifoldSystem t).baseAt c top i).2 u)).1 =
          (Q c).square (![1 / 4, 3 / 4] i, level top + outward top * (m * u)) := by
    have e : (orbifoldSystem t).arcEquiv.symm ((orbifoldSystem t).baseAt c top i).1 =
        (orbifoldSystem t).arcOf (c, (orbifoldSystem t).port c top i) :=
      (orbifoldSystem t).arcEquiv.symm_apply_apply _
    rw [e]
    exact dualStrand_foot hP hL c top i
  refine ⟨fun _ => ![1 / 4, 3 / 4], hasSmoothLegs_reading F c (fun _ => hxm) (fun _ i => ?_)
    fun top => ?_, fun _ => hx⟩
  · rcases hx i with h | h <;> rw [h] <;> norm_num
  · rintro ⟨_ | _ | i, hi⟩
    · exact key top 0
    · exact key top 1
    · exact absurd hi (by simp [dualRibbons, TetraSystem.dualGraph])

end FurtherNotions.DualGraph

end
