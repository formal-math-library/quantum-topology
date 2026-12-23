/-
Linking numbers of loops of a surface as winding numbers.
-/
import Canon.Lemmas.GordonLitherland.HomologyWinding
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.GordonLitherland.Transfer

/-!
# Linking numbers of the loops of a surface

The solid angle of a closed curve `z` off a surface `F` is a function on `F` with values in
`ℝ / 4π`, whose increase round a loop is `4π` times its linking number with `z`.  For a closed
curve `a` of `F` the sum of the solid angles of `a` at the two ends of a short normal segment does
not depend on the order of the ends, so it is such a function too, and its increase round `b` is
`4π lk (a, τ b)`.  Hence both linking numbers depend on homotopy classes of loops only, and
additively.

## Main definitions

* `Knot.GordonLitherland.sideAngleSum`: the sum of the solid angles at the two ends of a short
  normal segment.

## Main results

* `Knot.GordonLitherland.curveLinkingNumber_eq_windingHom`
* `Knot.GordonLitherland.exists_hom_isTransferLinkingNumber`,
  `Knot.GordonLitherland.exists_hom_two_mul_isTransferLinkingNumber`: linearity in either loop.
* `Knot.GordonLitherland.exists_continuousOn_transfer_left`,
  `Knot.GordonLitherland.exists_continuousOn_transfer_right`: circle maps with these increases.
* `Knot.GordonLitherland.curveLinkingNumber_eq_of_homotopy`,
  `Knot.GordonLitherland.isTransferLinkingNumber_of_homotopy_left`,
  `Knot.GordonLitherland.isTransferLinkingNumber_of_homotopy_right`: homotopy invariance.
-/

open scoped Manifold ContDiff Topology
open Set AddCircle

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

variable {F C : Set E3}

/-- A closed curve of `F`, read along the line, has period `2π`. -/
private theorem periodic_coe (a : C(Circle, F)) :
    Function.Periodic (fun t : ℝ => (a (Circle.exp t) : E3)) (2 * Real.pi) := fun t => by
  simp [Circle.exp_add, Circle.exp_two_pi]

/-- Linking numbers are symmetric. -/
theorem curveLinkingNumber_symm {a z : ℝ → E3} (ha : ContDiff ℝ 1 a)
    (hz : ContDiff ℝ 1 z) (hne : ∀ s t, a s ≠ z t) :
    curveLinkingNumber a z = curveLinkingNumber z a := by
  rw [curveLinkingNumber, curveLinkingNumber, Knot.linkingIntegral_symm ha hz hne]

/-- The linking number of a closed curve of `F` with one off `F` as the increase of a solid
angle. -/
theorem mul_curveLinkingNumber_eq_liftIncrease {z x : ℝ → E3}
    (hz : ContDiff ℝ 1 z) (hzp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F)
    (hx : ContDiff ℝ 1 x) (hxp : Function.Periodic x (2 * Real.pi)) (hxF : ∀ t, x t ∈ F) :
    4 * Real.pi * curveLinkingNumber x z =
      liftIncrease (fun t => solidAngleAt z (x t)) 0 (2 * Real.pi) := by
  have hne : ∀ s t, x s ≠ z t := fun s t h => hzF t (h ▸ hxF s)
  rw [liftIncrease_solidAngleAt_eq_mul hz hzp hx hxp fun u t => (hne t u).symm,
    curveLinkingNumber_symm hx hz hne]

/-- The linking number of a loop of `F` with a closed curve off `F` is the winding number of the
solid angle of the curve on the class of the loop. -/
theorem curveLinkingNumber_eq_windingHom {z : ℝ → E3} (hz : ContDiff ℝ 1 z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hzF : ∀ t, z t ∉ F)
    {x₀ : F} {g : FundamentalGroup F x₀} {a : C(Circle, F)}
    (hg : FundamentalGroup.RepresentsLoop g a)
    (ha : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : E3)) :
    curveLinkingNumber (fun t => (a (Circle.exp t) : E3)) z =
      FundamentalGroup.addCircleWindingHom x₀
        ⟨fun q : F => solidAngleAt z q, (continuousOn_solidAngleAt hz hzp).comp_continuous
          continuous_subtype_val fun q ⟨t, ht⟩ => hzF t (ht ▸ q.2)⟩
        (Additive.ofMul (Abelianization.of g)) := by
  have h1 := FundamentalGroup.liftIncrease_eq_mul_addCircleWindingHom
    (⟨fun q : F => solidAngleAt z q, (continuousOn_solidAngleAt hz hzp).comp_continuous
      continuous_subtype_val fun q ⟨t, ht⟩ => hzF t (ht ▸ q.2)⟩ : C(F, AddCircle (4 * Real.pi))) hg
  simp only [ContinuousMap.coe_mk] at h1
  rw [← mul_curveLinkingNumber_eq_liftIncrease hz hzp hzF ha (periodic_coe a) fun t => (a _).2,
    mul_comm] at h1
  exact_mod_cast mul_right_cancel₀ (by positivity) h1

open scoped Classical in
/-- The sum of the solid angles of the curve `a` at the two ends of the normal segment of length
`2 ε` of the surface `F` about `q`; it is `0` where `F` has no unit normal. -/
def sideAngleSum (F : Set E3) (a : ℝ → E3) (ε : ℝ) (q : E3) : AddCircle (4 * Real.pi) :=
  if h : ∃ v : E3, ‖v‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ v w = 0 then
    solidAngleAt a (q + ε • h.choose) + solidAngleAt a (q - ε • h.choose)
  else 0

variable (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)

include hint hedge in
/-- Either unit normal computes the sum. -/
theorem sideAngleSum_eq {a : ℝ → E3} {ε : ℝ} {q v : E3} (hq : q ∈ F)
    (hv : ‖v‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ v w = 0) :
    sideAngleSum F a ε q = solidAngleAt a (q + ε • v) + solidAngleAt a (q - ε • v) := by
  obtain ⟨U, n, -, hqU, -, -, hn⟩ := exists_localNormal hint hedge hq
  have hset := (hn q ⟨hqU, hq⟩).2
  have h : ∃ v : E3, ‖v‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ v w = 0 := ⟨v, hv⟩
  rw [sideAngleSum, dif_pos h]
  have h1 : h.choose = n q ∨ h.choose = -n q := by
    simpa using hset.subset h.choose_spec
  have h2 : v = n q ∨ v = -n q := by simpa using hset.subset hv
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
    simp [sub_eq_add_neg, add_comm]

/-- Short normal segments of `F` have length below `δ`: their ends are off `F`. -/
private def IsCollarWidth (F : Set E3) (δ : ℝ) : Prop :=
  ∀ q ∈ F, ∀ v : E3, (‖v‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ v w = 0) →
    ∀ ε ∈ Ioo 0 δ, q + ε • v ∉ F ∧ q - ε • v ∉ F

include hint hedge in
/-- A compact surface has a collar width. -/
private theorem exists_isCollarWidth (hF : IsCompact F) : ∃ δ > 0, IsCollarWidth F δ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_smul_normal_notMem hF hint hedge
  refine ⟨δ, hδ, fun q hq v hv ε hε => ⟨h q hq v hv ε hε, ?_⟩⟩
  rw [sub_eq_add_neg, ← smul_neg]
  exact h q hq (-v) ⟨by rw [norm_neg, hv.1], fun w hw => by
    rw [inner_neg_left, hv.2 w hw, neg_zero]⟩ ε hε

include hint hedge in
/-- The sum of the solid angles on the two sides is continuous on the surface. -/
private theorem continuousOn_sideAngleSum {a : ℝ → E3} (ha : ContDiff ℝ 1 a)
    (hap : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F) {δ ε : ℝ}
    (hδ : IsCollarWidth F δ) (hε : ε ∈ Ioo 0 δ) : ContinuousOn (sideAngleSum F a ε) F := by
  intro q hq
  obtain ⟨U, n, hU, hqU, hn, -, hnF⟩ := exists_localNormal hint hedge hq
  have hΩ := continuousOn_solidAngleAt ha hap
  have hnor : ∀ y ∈ U ∩ F, ‖n y‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F y, inner ℝ (n y) w = 0 :=
    fun y hy => (hnF y hy).2.ge (mem_insert _ _)
  have hc : ContinuousOn (fun y => solidAngleAt a (y + ε • n y) + solidAngleAt a (y - ε • n y))
      (U ∩ F) := by
    refine (hΩ.comp (continuousOn_id.add ((hn.continuousOn.mono inter_subset_left).const_smul ε))
      fun y hy => ?_).add (hΩ.comp (continuousOn_id.sub
        ((hn.continuousOn.mono inter_subset_left).const_smul ε)) fun y hy => ?_)
    · rintro ⟨t, ht⟩
      exact (hδ y hy.2 _ (hnor y hy) ε hε).1 (ht.subst (motive := (· ∈ F)) (haF t))
    · rintro ⟨t, ht⟩
      exact (hδ y hy.2 _ (hnor y hy) ε hε).2 (ht.subst (motive := (· ∈ F)) (haF t))
  have hc' : ContinuousOn (sideAngleSum F a ε) (U ∩ F) :=
    hc.congr fun y hy => sideAngleSum_eq hint hedge hy.2 (hnor y hy)
  exact (hc' q ⟨hqU, hq⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU)) self_mem_nhdsWithin)

/-- A curve run twice as fast. -/
private theorem liftIncrease_comp_two_mul {Φ : ℝ → AddCircle (4 * Real.pi)} {T : ℝ} (hT : 0 ≤ T)
    (hΦ : Continuous Φ) :
    liftIncrease (fun t => Φ (2 * t)) 0 T = liftIncrease Φ 0 (2 * T) := by
  obtain ⟨θ, hθ, h⟩ := exists_lift_uIcc (a := 0) (b := 2 * T) hΦ.continuousOn
  have hm : MapsTo (fun t : ℝ => 2 * t) (uIcc 0 T) (uIcc 0 (2 * T)) := fun t ht => by
    rw [uIcc_of_le hT] at ht
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [liftIncrease_eq (θ := fun t => θ (2 * t)) (c := 0)
      (hθ.comp (continuous_const.mul continuous_id).continuousOn hm)
      fun t ht => by rw [h (2 * t) (hm ht), add_zero],
    liftIncrease_eq (c := 0) hθ fun t ht => by rw [h t ht, add_zero]]
  simp

include hint hedge in
/-- The linking numbers of `a` with the two push-offs of a loop `β`, of any small width, are given
by the increase of the side angle sum of `a` round `β`. -/
private theorem curveLinkingNumber_normal_add {a β : ℝ → E3}
    (ha : ContDiff ℝ ∞ a) (hap : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F) {δ : ℝ}
    (hδ : IsCollarWidth F δ) {ε₀ ε : ℝ} (hε₀ : ε₀ ∈ Ioo 0 δ) (hε : ε ∈ Ioo 0 δ)
    (hbs : ContDiff ℝ ∞ β) (hβp : Function.Periodic β (2 * Real.pi)) (hβF : ∀ t, β t ∈ F)
    {ν : ℝ → E3} (hν : IsTransferLinkingNumber.IsNormalAlong F β ν) :
    4 * Real.pi * ((curveLinkingNumber a (fun t => β (2 * t) + ε • ν (2 * t)) +
      curveLinkingNumber a (fun t => β (2 * t) - ε • ν (2 * t)) : ℤ) : ℝ) =
    2 * liftIncrease (fun t => sideAngleSum F a ε₀ (β t)) 0 (2 * Real.pi) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le ENat.LEInfty.out
  have hΩ := continuousOn_solidAngleAt ha1 hap
  have hoff : ∀ e ∈ Ioo 0 δ, ∀ t u, a u ≠ β t + e • ν t ∧ a u ≠ β t - e • ν t :=
    fun e he t u => ⟨fun h => (hδ _ (hβF t) _ (hν.2 t) e he).1 (h ▸ haF u),
      fun h => (hδ _ (hβF t) _ (hν.2 t) e he).2 (h ▸ haF u)⟩
  have hcΦ : ∀ e ∈ Ioo 0 δ, Continuous fun t => sideAngleSum F a e (β t) := fun e he =>
    (continuousOn_sideAngleSum hint hedge ha1 hap haF hδ he).comp_continuous hbs.continuous hβF
  have hpΦ : ∀ e, Function.Periodic (fun t => sideAngleSum F a e (β t)) (2 * Real.pi) :=
    fun e t => congrArg (sideAngleSum F a e) (hβp t)
  have hcP : Continuous fun t => solidAngleAt a (β t + ε • ν t) :=
    hΩ.comp_continuous (hbs.continuous.add (hν.1.continuous.const_smul ε))
      fun t ⟨u, hu⟩ => (hoff ε hε t u).1 hu
  have hcQ : Continuous fun t => solidAngleAt a (β t - ε • ν t) :=
    hΩ.comp_continuous (hbs.continuous.sub (hν.1.continuous.const_smul ε))
      fun t ⟨u, hu⟩ => (hoff ε hε t u).2 hu
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hν2 := hν.periodic_double hint hedge hβF hβp
  have hβ2 : Function.Periodic (fun t => β (2 * t)) (2 * Real.pi) := fun t => by
    show β (2 * (t + 2 * Real.pi)) = β (2 * t)
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hβp, hβp]
  have hKp : Function.Periodic (fun t => β (2 * t) + ε • ν (2 * t)) (2 * Real.pi) :=
    hβ2.add fun t => congrArg (ε • ·) (hν2 t)
  have hKm : Function.Periodic (fun t => β (2 * t) - ε • ν (2 * t)) (2 * Real.pi) :=
    hβ2.sub fun t => congrArg (ε • ·) (hν2 t)
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have e1 := liftIncrease_solidAngleAt_eq_mul ha1 hap
    (((hbs.comp h2).add ((hν.1.comp h2).const_smul ε)).of_le ENat.LEInfty.out) hKp
    fun u t => (hoff ε hε (2 * t) u).1
  have e2 := liftIncrease_solidAngleAt_eq_mul ha1 hap
    (((hbs.comp h2).sub ((hν.1.comp h2).const_smul ε)).of_le ENat.LEInfty.out) hKm
    fun u t => (hoff ε hε (2 * t) u).2
  simp only [Function.comp_apply] at e1 e2
  rw [liftIncrease_comp_two_mul hπ hcP] at e1
  rw [liftIncrease_comp_two_mul hπ hcQ] at e2
  have e3 : liftIncrease (fun t => solidAngleAt a (β t + ε • ν t)) 0 (2 * (2 * Real.pi)) +
      liftIncrease (fun t => solidAngleAt a (β t - ε • ν t)) 0 (2 * (2 * Real.pi)) =
        2 * liftIncrease (fun t => sideAngleSum F a ε (β t)) 0 (2 * Real.pi) := by
    rw [← liftIncrease_add hcP.continuousOn hcQ.continuousOn,
      liftIncrease_congr (Ψ := fun t => sideAngleSum F a ε (β t))
        fun t _ => (sideAngleSum_eq hint hedge (hβF t) (hν.2 t)).symm,
      show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      ← liftIncrease_add_adjacent hπ (by linarith) (hcΦ ε hε).continuousOn,
      liftIncrease_periodic (hcΦ ε hε) (hpΦ ε) (2 * Real.pi) 0, zero_add]
    ring
  have e4 : liftIncrease (fun t => sideAngleSum F a ε (β t)) 0 (2 * Real.pi) =
      liftIncrease (fun t => sideAngleSum F a ε₀ (β t)) 0 (2 * Real.pi) := by
    have hs : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * ε + s * ε₀ ∈ Ioo 0 δ := fun s hs =>
      (convex_Ioo 0 δ) hε hε₀ (by linarith [hs.2]) hs.1 (by ring)
    have hcont : ContinuousOn (fun x : ℝ × ℝ => sideAngleSum F a ((1 - x.1) * ε + x.1 * ε₀)
        (β x.2)) (Icc 0 1 ×ˢ uIcc 0 (2 * Real.pi)) := by
      refine ContinuousOn.congr ?_ fun x _ => sideAngleSum_eq hint hedge (hβF x.2) (hν.2 x.2)
      have hb' : Continuous fun x : ℝ × ℝ => β x.2 := hbs.continuous.comp continuous_snd
      have hv' : Continuous fun x : ℝ × ℝ => ((1 - x.1) * ε + x.1 * ε₀) • ν x.2 :=
        (by fun_prop : Continuous fun x : ℝ × ℝ => (1 - x.1) * ε + x.1 * ε₀).smul
          (hν.1.continuous.comp continuous_snd)
      exact (hΩ.comp (hb'.add hv').continuousOn fun x hx ⟨u, hu⟩ =>
        (hoff _ (hs _ hx.1) x.2 u).1 hu).add (hΩ.comp (hb'.sub hv').continuousOn
          fun x hx ⟨u, hu⟩ => (hoff _ (hs _ hx.1) x.2 u).2 hu)
    simpa using liftIncrease_eq_of_homotopy
      (H := fun s t => sideAngleSum F a ((1 - s) * ε + s * ε₀) (β t)) hcont
      fun s _ => (congrArg (sideAngleSum F a _) hβp.eq).symm
  rw [← e4, ← e3, e1, e2]
  push_cast
  ring

include hint hedge in
/-- For a fixed loop `a` the transfer linking number is a homomorphism of the first homology in
the other loop. -/
theorem exists_hom_isTransferLinkingNumber (hF : IsCompact F) {a : ℝ → E3}
    (ha : ContDiff ℝ ∞ a) (hap : Function.Periodic a (2 * Real.pi)) (haF : ∀ t, a t ∈ F)
    (x₀ : F) :
    ∃ W : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
      ∀ (b : C(Circle, F)) (h : FundamentalGroup F x₀),
        ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : E3)) →
        FundamentalGroup.RepresentsLoop h b →
          IsTransferLinkingNumber F a (fun t => (b (Circle.exp t) : E3))
            (W (Additive.ofMul (Abelianization.of h))) := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  have hε₀ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  refine ⟨FundamentalGroup.addCircleWindingHom x₀ ⟨fun q : F => sideAngleSum F a (δ / 2) q,
    (continuousOn_sideAngleSum hint hedge (ha.of_le ENat.LEInfty.out) hap haF hw
      hε₀).comp_continuous continuous_subtype_val fun q => q.2⟩, fun b h hbs hb => ?_⟩
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hint hedge hbs fun t => (b _).2
  refine ⟨ν, hν, Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε => ?_⟩
  have e := curveLinkingNumber_normal_add hint hedge ha hap haF hw hε₀ hε hbs (periodic_coe b)
    (fun t => (b _).2) hν
  have e5 := FundamentalGroup.liftIncrease_eq_mul_addCircleWindingHom (⟨fun q : F =>
      sideAngleSum F a (δ / 2) q,
    (continuousOn_sideAngleSum hint hedge (ha.of_le ENat.LEInfty.out) hap haF hw
      hε₀).comp_continuous continuous_subtype_val fun q => q.2⟩ :
        C(F, AddCircle (4 * Real.pi))) hb
  simp only [ContinuousMap.coe_mk] at e5
  rw [e5] at e
  have e' := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (e.trans (by push_cast; ring :
    _ = 4 * Real.pi * ((2 * FundamentalGroup.addCircleWindingHom x₀
      (⟨fun q : F => sideAngleSum F a (δ / 2) q, (continuousOn_sideAngleSum hint hedge
        (ha.of_le ENat.LEInfty.out) hap haF hw hε₀).comp_continuous continuous_subtype_val
          fun q => q.2⟩ : C(F, AddCircle (4 * Real.pi)))
      (Additive.ofMul (Abelianization.of h)) : ℤ) : ℝ)))
  exact Int.cast_injective e'

include hint hedge in
/-- For a fixed loop `b` twice the transfer linking number is a homomorphism of the first
homology in the other loop. -/
theorem exists_hom_two_mul_isTransferLinkingNumber (hF : IsCompact F) (x₀ : F) {b : ℝ → E3}
    (hb : ContDiff ℝ ∞ b) (hbp : Function.Periodic b (2 * Real.pi)) (hbF : ∀ t, b t ∈ F) :
    ∃ φ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
      ∀ (a : C(Circle, F)) (g : FundamentalGroup F x₀) (m : ℤ),
        ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : E3)) →
        FundamentalGroup.RepresentsLoop g a →
        IsTransferLinkingNumber F (fun t => (a (Circle.exp t) : E3)) b m →
          φ (Additive.ofMul (Abelianization.of g)) = 2 * m := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hint hedge hb hbF
  have hν2 := hν.periodic_double hint hedge hbF hbp
  set ε := δ / 2 with hε'
  have hε : ε ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hb2 : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun t => by
    show b (2 * (t + 2 * Real.pi)) = b (2 * t)
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hbp, hbp]
  have hKp : ContDiff ℝ 1 fun t => b (2 * t) + ε • ν (2 * t) :=
    ((hb.comp h2).add ((hν.1.comp h2).const_smul ε)).of_le ENat.LEInfty.out
  have hKm : ContDiff ℝ 1 fun t => b (2 * t) - ε • ν (2 * t) :=
    ((hb.comp h2).sub ((hν.1.comp h2).const_smul ε)).of_le ENat.LEInfty.out
  have hPp : Function.Periodic (fun t => b (2 * t) + ε • ν (2 * t)) (2 * Real.pi) :=
    hb2.add fun t => congrArg (ε • ·) (hν2 t)
  have hPm : Function.Periodic (fun t => b (2 * t) - ε • ν (2 * t)) (2 * Real.pi) :=
    hb2.sub fun t => congrArg (ε • ·) (hν2 t)
  refine ⟨FundamentalGroup.addCircleWindingHom x₀
      ⟨fun q : F => solidAngleAt (fun t => b (2 * t) + ε • ν (2 * t)) q,
        (continuousOn_solidAngleAt hKp hPp).comp_continuous continuous_subtype_val
          fun q ⟨t, ht⟩ => (hw _ (hbF _) _ (hν.2 _) ε hε).1 (ht ▸ q.2)⟩ +
    FundamentalGroup.addCircleWindingHom x₀
      ⟨fun q : F => solidAngleAt (fun t => b (2 * t) - ε • ν (2 * t)) q,
        (continuousOn_solidAngleAt hKm hPm).comp_continuous continuous_subtype_val
          fun q ⟨t, ht⟩ => (hw _ (hbF _) _ (hν.2 _) ε hε).2 (ht ▸ q.2)⟩,
    fun a g m ha hg hm => ?_⟩
  have ha1 : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : E3) := ha.of_le ENat.LEInfty.out
  rw [AddMonoidHom.add_apply,
    ← curveLinkingNumber_eq_windingHom hKp hPp (fun t => (hw _ (hbF _) _ (hν.2 _) ε hε).1) hg ha1,
    ← curveLinkingNumber_eq_windingHom hKm hPm (fun t => (hw _ (hbF _) _ (hν.2 _) ε hε).2) hg ha1]
  -- the sum does not depend on the width
  obtain ⟨ν', hν', hev⟩ := hm
  obtain ⟨e, hsum, he⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have hW := fun (e : ℝ) (he : e ∈ Ioo 0 δ) => curveLinkingNumber_normal_add hint hedge ha
    (periodic_coe a) (fun t => (a _).2) hw hε he hb hbp hbF hν
  have hW2 := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0)
    ((hW ε hε).trans (hW e he).symm)
  rw [Int.cast_inj] at hW2
  rcases hν.eq_or_eq_neg hint hedge hbF hν' with rfl | rfl
  · exact hW2.trans hsum
  · simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at hsum
    linarith

include hint hedge in
/-- For a fixed first loop some circle-valued map of `F` increases round every loop `b` by `4π`
times the transfer linking number with `b`. -/
theorem exists_continuousOn_transfer_left (hF : IsCompact F) {a : ℝ → E3} (ha : IsLoopIn F a) :
    ∃ Φ : E3 → AddCircle (4 * Real.pi), ContinuousOn Φ F ∧ ∀ (b : ℝ → E3) (m : ℤ),
      IsLoopIn F b → IsTransferLinkingNumber F a b m →
        liftIncrease (fun t => Φ (b t)) 0 (2 * Real.pi) = 4 * Real.pi * m := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  have hε₀ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  refine ⟨sideAngleSum F a (δ / 2), continuousOn_sideAngleSum hint hedge
    (ha.contDiff.of_le ENat.LEInfty.out) ha.periodic ha.mem hw hε₀, fun b m hb hm => ?_⟩
  obtain ⟨ν, hν, hev⟩ := hm
  obtain ⟨e, hsum, he⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have h := curveLinkingNumber_normal_add hint hedge ha.contDiff ha.periodic ha.mem hw hε₀ he
    hb.contDiff hb.periodic hb.mem hν
  rw [hsum] at h
  push_cast at h
  linarith

include hint hedge in
/-- For a fixed second loop some circle-valued map of `F` increases round every loop `x` by `8π`
times the transfer linking number of `x` with it. -/
theorem exists_continuousOn_transfer_right (hF : IsCompact F) {b : ℝ → E3} (hb : IsLoopIn F b) :
    ∃ Φ : E3 → AddCircle (4 * Real.pi), ContinuousOn Φ F ∧ ∀ (x : ℝ → E3) (m : ℤ),
      IsLoopIn F x → IsTransferLinkingNumber F x b m →
        liftIncrease (fun t => Φ (x t)) 0 (2 * Real.pi) = 8 * Real.pi * m := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  obtain ⟨ν, hν⟩ := exists_isNormalAlong hint hedge hb.contDiff hb.mem
  have hν2 := hν.periodic_double hint hedge hb.mem hb.periodic
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hb2 : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun t => by
    show b (2 * (t + 2 * Real.pi)) = b (2 * t)
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hb.periodic, hb.periodic]
  set ε := δ / 2 with hε'
  have hε : ε ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  set P := fun t => b (2 * t) + ε • ν (2 * t) with hP
  set Q := fun t => b (2 * t) - ε • ν (2 * t) with hQ
  have hPl : IsLoopIn Fᶜ P :=
    ⟨(hb.contDiff.comp h2).add ((hν.1.comp h2).const_smul ε),
      hb2.add fun t => congrArg (ε • ·) (hν2 t),
      fun t => (hw _ (hb.mem _) _ (hν.2 _) ε hε).1⟩
  have hQl : IsLoopIn Fᶜ Q :=
    ⟨(hb.contDiff.comp h2).sub ((hν.1.comp h2).const_smul ε),
      hb2.sub fun t => congrArg (ε • ·) (hν2 t),
      fun t => (hw _ (hb.mem _) _ (hν.2 _) ε hε).2⟩
  have hcP : ContinuousOn (solidAngleAt P) F :=
    (continuousOn_solidAngleAt (hPl.contDiff.of_le ENat.LEInfty.out) hPl.periodic).mono
      fun q hq ⟨t, ht⟩ => hPl.mem t (ht ▸ hq)
  have hcQ : ContinuousOn (solidAngleAt Q) F :=
    (continuousOn_solidAngleAt (hQl.contDiff.of_le ENat.LEInfty.out) hQl.periodic).mono
      fun q hq ⟨t, ht⟩ => hQl.mem t (ht ▸ hq)
  refine ⟨fun q => solidAngleAt P q + solidAngleAt Q q, hcP.add hcQ, fun x m hx hm => ?_⟩
  have hx1 : ContDiff ℝ 1 x := hx.contDiff.of_le ENat.LEInfty.out
  rw [liftIncrease_add (Φ := fun t => solidAngleAt P (x t)) (Ψ := fun t => solidAngleAt Q (x t))
      (hcP.comp hx.contDiff.continuous.continuousOn fun t _ => hx.mem t)
      (hcQ.comp hx.contDiff.continuous.continuousOn fun t _ => hx.mem t),
    ← mul_curveLinkingNumber_eq_liftIncrease (hPl.contDiff.of_le ENat.LEInfty.out) hPl.periodic
      hPl.mem hx1 hx.periodic hx.mem,
    ← mul_curveLinkingNumber_eq_liftIncrease (hQl.contDiff.of_le ENat.LEInfty.out) hQl.periodic
      hQl.mem hx1 hx.periodic hx.mem]
  obtain ⟨ν', hν', hev⟩ := hm
  obtain ⟨e, hsum, he⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have hW := fun (e : ℝ) (he : e ∈ Ioo 0 δ) => curveLinkingNumber_normal_add hint hedge
    hx.contDiff hx.periodic hx.mem hw hε he hb.contDiff hb.periodic hb.mem hν
  have hW2 := mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0)
    ((hW ε hε).trans (hW e he).symm)
  rw [Int.cast_inj] at hW2
  have htot : curveLinkingNumber x P + curveLinkingNumber x Q = 2 * m := by
    rcases hν.eq_or_eq_neg hint hedge hb.mem hν' with rfl | rfl
    · exact hW2.trans hsum
    · simp only [Pi.neg_apply, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add] at hsum
      linarith
  have htot' : ((curveLinkingNumber x P : ℝ) + curveLinkingNumber x Q) = 2 * (m : ℝ) := by
    exact_mod_cast htot
  linear_combination 4 * Real.pi * htot'

/-- Loops of `F` that are homotopic in `F` link a closed curve off `F` alike. -/
theorem curveLinkingNumber_eq_of_homotopy {x y z : ℝ → E3}
    (hx : IsLoopIn F x) (hy : IsLoopIn F y) (hz : IsLoopIn Fᶜ z)
    {H : ℝ → ℝ → E3}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)))
    (hHF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H s t ∈ F)
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi))
    (h0 : EqOn (H 0) x (Icc 0 (2 * Real.pi))) (h1 : EqOn (H 1) y (Icc 0 (2 * Real.pi))) :
    curveLinkingNumber x z = curveLinkingNumber y z := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hz1 : ContDiff ℝ 1 z := hz.contDiff.of_le ENat.LEInfty.out
  have key := liftIncrease_eq_of_homotopy (a := 0) (b := 2 * Real.pi)
    (H := fun s t => solidAngleAt z (H s t))
    (by
      rw [uIcc_of_le hπ]
      exact (continuousOn_solidAngleAt hz1 hz.periodic).comp hH fun p hp ⟨u, hu⟩ =>
        hz.mem u (hu ▸ hHF _ hp.1 _ hp.2))
    fun s hs => congrArg (solidAngleAt z) (hclosed s hs)
  rw [liftIncrease_congr (Ψ := fun t => solidAngleAt z (x t)) fun t ht =>
      congrArg (solidAngleAt z) (h0 (uIcc_of_le hπ ▸ ht)),
    liftIncrease_congr (Ψ := fun t => solidAngleAt z (y t)) fun t ht =>
      congrArg (solidAngleAt z) (h1 (uIcc_of_le hπ ▸ ht)),
    ← mul_curveLinkingNumber_eq_liftIncrease hz1 hz.periodic hz.mem
      (hx.contDiff.of_le ENat.LEInfty.out) hx.periodic hx.mem,
    ← mul_curveLinkingNumber_eq_liftIncrease hz1 hz.periodic hz.mem
      (hy.contDiff.of_le ENat.LEInfty.out) hy.periodic hy.mem] at key
  exact_mod_cast mul_left_cancel₀ (by positivity) key

include hint hedge in
/-- The transfer linking number depends on the homotopy class of the first loop only. -/
theorem isTransferLinkingNumber_of_homotopy_left (hF : IsCompact F)
    {x y b : ℝ → E3} (hx : IsLoopIn F x) (hy : IsLoopIn F y)
    (hb : IsLoopIn F b) {H : ℝ → ℝ → E3}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)))
    (hHF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H s t ∈ F)
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi))
    (h0 : EqOn (H 0) x (Icc 0 (2 * Real.pi))) (h1 : EqOn (H 1) y (Icc 0 (2 * Real.pi))) {m : ℤ}
    (hm : IsTransferLinkingNumber F x b m) : IsTransferLinkingNumber F y b m := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  obtain ⟨ν, hν, hev⟩ := hm
  refine ⟨ν, hν, ?_⟩
  filter_upwards [hev, Ioo_mem_nhdsGT hδ] with ε hsum hε
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hν2 := hν.periodic_double hint hedge hb.mem hb.periodic
  have hb2 : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun t => by
    show b (2 * (t + 2 * Real.pi)) = b (2 * t)
    rw [mul_add, two_mul (2 * Real.pi), ← add_assoc, hb.periodic, hb.periodic]
  have hp : IsLoopIn Fᶜ fun t => b (2 * t) + ε • ν (2 * t) :=
    ⟨(hb.contDiff.comp h2).add ((hν.1.comp h2).const_smul ε),
      hb2.add fun t => congrArg (ε • ·) (hν2 t),
      fun t => (hw _ (hb.mem _) _ (hν.2 _) ε hε).1⟩
  have hq : IsLoopIn Fᶜ fun t => b (2 * t) - ε • ν (2 * t) :=
    ⟨(hb.contDiff.comp h2).sub ((hν.1.comp h2).const_smul ε),
      hb2.sub fun t => congrArg (ε • ·) (hν2 t),
      fun t => (hw _ (hb.mem _) _ (hν.2 _) ε hε).2⟩
  rw [← curveLinkingNumber_eq_of_homotopy hx hy hp hH hHF hclosed h0 h1,
    ← curveLinkingNumber_eq_of_homotopy hx hy hq hH hHF hclosed h0 h1]
  exact hsum

include hint hedge in
/-- The transfer linking number depends on the homotopy class of the second loop only. -/
theorem isTransferLinkingNumber_of_homotopy_right (hF : IsCompact F)
    {a x y : ℝ → E3} (ha : IsLoopIn F a) (hx : IsLoopIn F x)
    (hy : IsLoopIn F y) {H : ℝ → ℝ → E3}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)))
    (hHF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H s t ∈ F)
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi))
    (h0 : EqOn (H 0) x (Icc 0 (2 * Real.pi))) (h1 : EqOn (H 1) y (Icc 0 (2 * Real.pi))) {m : ℤ}
    (hm : IsTransferLinkingNumber F a x m) : IsTransferLinkingNumber F a y m := by
  obtain ⟨δ, hδ, hw⟩ := exists_isCollarWidth hint hedge hF
  have hε₀ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨ν, hν, hev⟩ := hm
  obtain ⟨ν', hν'⟩ := exists_isNormalAlong hint hedge hy.contDiff hy.mem
  refine ⟨ν', hν', Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε => ?_⟩
  obtain ⟨e, hsum, he⟩ := (hev.and (Ioo_mem_nhdsGT hδ)).exists
  have key := liftIncrease_eq_of_homotopy (a := 0) (b := 2 * Real.pi)
    (H := fun s t => sideAngleSum F a (δ / 2) (H s t))
    (by
      rw [uIcc_of_le hπ]
      exact (continuousOn_sideAngleSum hint hedge (ha.contDiff.of_le ENat.LEInfty.out) ha.periodic
        ha.mem hw hε₀).comp hH fun p hp => hHF _ hp.1 _ hp.2)
    fun s hs => congrArg (sideAngleSum F a (δ / 2)) (hclosed s hs)
  rw [liftIncrease_congr (Ψ := fun t => sideAngleSum F a (δ / 2) (x t)) fun t ht =>
      congrArg (sideAngleSum F a (δ / 2)) (h0 (uIcc_of_le hπ ▸ ht)),
    liftIncrease_congr (Ψ := fun t => sideAngleSum F a (δ / 2) (y t)) fun t ht =>
      congrArg (sideAngleSum F a (δ / 2)) (h1 (uIcc_of_le hπ ▸ ht))] at key
  have ex := curveLinkingNumber_normal_add hint hedge ha.contDiff ha.periodic ha.mem hw hε₀ he
    hx.contDiff hx.periodic hx.mem hν
  have ey := curveLinkingNumber_normal_add hint hedge ha.contDiff ha.periodic ha.mem hw hε₀ hε
    hy.contDiff hy.periodic hy.mem hν'
  rw [← key, ← ex, hsum] at ey
  exact_mod_cast mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) ey

end Knot.GordonLitherland
