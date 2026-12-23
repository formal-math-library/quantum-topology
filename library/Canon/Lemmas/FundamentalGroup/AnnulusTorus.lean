/-
The product of an unbounded annulus and the circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# The group of an annulus times a circle

The loops of `{z | ρ < ‖z‖} × S¹` come from the torus `(u, v) ↦ (R * u, v)`, so homomorphisms of
its group are determined by their values on the two slices.

## Main result

* `FundamentalGroup.monoidHom_eq_of_annulus`.
-/

open Set Function Topology unitInterval
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace FundamentalGroup

/-- Two homomorphisms of the group of a space homeomorphic to `{z | ρ < ‖z‖} × S¹` which agree
on the two slices of the torus over the circle of radius `R` are equal. -/
theorem monoidHom_eq_of_annulus {T : Type*} [TopologicalSpace T] {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : ρ < R) (e : T ≃ₜ {z : ℂ // ρ < ‖z‖} × Circle) (ι : C(Circle × Circle, T))
    (hι : ∀ p, ((e (ι p)).1 : ℂ) = (R : ℂ) * p.1 ∧ (e (ι p)).2 = p.2) {G : Type*} [Group G]
    (f g : FundamentalGroup T (ι (1, 1)) →* G)
    (hl : f (map (ι.comp (sliceLeft 1)) 1 (circleClass (ContinuousMap.id Circle))) =
      g (map (ι.comp (sliceLeft 1)) 1 (circleClass (ContinuousMap.id Circle))))
    (hr : f (map (ι.comp (sliceRight 1)) 1 (circleClass (ContinuousMap.id Circle))) =
      g (map (ι.comp (sliceRight 1)) 1 (circleClass (ContinuousMap.id Circle)))) : f = g := by
  have hR0 : 0 < R := hρ.trans_lt hR
  have hsurj : Surjective (map ι (1, 1)) := by
    intro a
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
    let z : I → ℂ := fun t => (e (l t)).1
    have hz : Continuous z :=
      continuous_subtype_val.comp (continuous_fst.comp (e.continuous.comp l.continuous))
    have hzn : ∀ t, ρ < ‖z t‖ := fun t => (e (l t)).1.2
    have hz0 : ∀ t, z t ≠ 0 := fun t h => by
      have := hzn t
      rw [h, norm_zero] at this
      linarith
    have hend : ∀ t, l t = ι (1, 1) → Jordan.dir (z t) = 1 ∧ (e (l t)).2 = 1 := fun t h => by
      refine ⟨?_, by rw [h, (hι _).2]⟩
      simp only [z, h, (hι _).1]
      exact Jordan.dir_ofReal_mul hR0 1
    let k : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
      { toFun := fun t => (Jordan.dir (z t), (e (l t)).2)
        continuous_toFun :=
          (Jordan.continuousOn_dir.comp_continuous hz fun t => hz0 t).prodMk
            (continuous_snd.comp (e.continuous.comp l.continuous))
        source' := Prod.ext (hend 0 l.source).1 (hend 0 l.source).2
        target' := Prod.ext (hend 1 l.target).1 (hend 1 l.target).2 }
    refine ⟨fromPath (mk k), Eq.trans ?_ (congrArg fromPath hl)⟩
    refine congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    have hmem : ∀ p : I × I,
        ρ < ‖((((1 - (p.1 : ℝ)) * R + (p.1 : ℝ) * ‖z p.2‖ : ℝ) : ℂ) *
          (Jordan.dir (z p.2) : ℂ))‖ := fun p => by
      have h0 : ρ < (1 - (p.1 : ℝ)) * R + (p.1 : ℝ) * ‖z p.2‖ := by
        rcases p.1.2.1.lt_or_eq with h | h
        · nlinarith [mul_lt_mul_of_pos_left (hzn p.2) h, p.1.2.2]
        · rw [← h]; simpa using hR
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hρ.trans h0.le)]
      exact h0
    let F : I × I → T := fun p => e.symm (⟨_, hmem p⟩, (e (l p.2)).2)
    have hFc : Continuous F := e.symm.continuous.comp ((Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (hz.comp continuous_snd).norm))).mul
        (continuous_subtype_val.comp
          ((Jordan.continuousOn_dir.comp_continuous hz fun t => hz0 t).comp continuous_snd))) _
      ).prodMk (continuous_snd.comp (e.continuous.comp (l.continuous.comp continuous_snd))))
    have hF0 : ∀ t, F (0, t) = ι (k t) := fun t => e.injective (by
      refine (e.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) (hι (k t)).2.symm)
      rw [(hι _).1]
      simp [k])
    have hF1 : ∀ t, F (1, t) = l t := fun t => e.injective (by
      refine (e.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) rfl)
      simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [Jordan.coe_dir (hz0 t), mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz0 t)))])
    have hbase : ∀ (s t : I), l t = ι (1, 1) → F (s, t) = ι (1, 1) := fun s t h => e.injective (by
      refine (e.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) ?_)
      · have hzt : z t = (R : ℂ) := by simp [z, h, (hι _).1]
        show (((1 - (s : ℝ)) * R + (s : ℝ) * ‖z t‖ : ℝ) : ℂ) * (Jordan.dir (z t) : ℂ) = _
        rw [(hι _).1, (hend t h).1, hzt, Complex.norm_real, Real.norm_of_nonneg hR0.le]
        simp [sub_mul]
      · rw [(hι _).2]
        exact (hend t h).2)
    exact ⟨{
      toFun := F
      continuous_toFun := hFc
      map_zero_left := hF0
      map_one_left := hF1
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · exact (hbase s 0 l.source).trans (k.map ι.continuous).source.symm
        · exact (hbase s 1 l.target).trans (k.map ι.continuous).target.symm }⟩
  let gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  have hpow : ∀ β : FundamentalGroup Circle 1,
      β = gen ^ (Circle.fundamentalGroupEquiv 1 β).toAdd := fun β => by
    refine (Circle.fundamentalGroupEquiv 1).injective ?_
    rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  refine MonoidHom.ext fun a => ?_
  obtain ⟨c, rfl⟩ := hsurj a
  have hc : c = map (sliceLeft 1) 1 (prodMulEquiv (1 : Circle) (1 : Circle) c).1 *
      map (sliceRight 1) 1 (prodMulEquiv (1 : Circle) (1 : Circle) c).2 := by
    refine (prodMulEquiv (1 : Circle) (1 : Circle)).injective (Eq.trans ?_ ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (prodMulEquiv_map_inl _ _ _) (prodMulEquiv_map_inr _ _ _))).symm)
    exact Prod.ext (mul_one _).symm (one_mul _).symm
  have key : ∀ (s : C(Circle, Circle × Circle)) (F' G' : FundamentalGroup T (ι (s 1)) →* G)
      (β : FundamentalGroup Circle 1), F' (map (ι.comp s) 1 gen) = G' (map (ι.comp s) 1 gen) →
        F' (map ι (s 1) (map s 1 β)) = G' (map ι (s 1) (map s 1 β)) := by
    intro s F' G' β h
    rw [← map_comp_apply, hpow β, map_zpow]
    exact ((map_zpow F' _ _).trans (by rw [h])).trans (map_zpow G' _ _).symm
  rw [hc]
  exact ((congrArg f (map_mul _ _ _)).trans (map_mul f _ _)).trans ((congrArg₂ (· * ·)
    (key (sliceLeft 1) f g _ hl) (key (sliceRight 1) f g _ hr)).trans
      ((map_mul g _ _).symm.trans (congrArg g (map_mul _ _ _).symm)))

end FundamentalGroup
