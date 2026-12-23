/-
Directions transverse to the gauge orbits of Sobolev connections.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieValues
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Linearisation
import Canon.Lemmas.Geometry.Manifold.LoopGroup.SliceFamily

/-!
# Transverse directions

Through every connection with values in the Lie algebra `𝔤` there is a linear family, parametrised
by `𝔤`, of connections along which the transport over a period is multiplied on the left by
exponentials, and no nonzero member of which is tangent to the orbit of the based gauge group.

## Main results

* `LoopGauge.exists_directions`: the family.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ}

/-- Conjugation of functions by a loop. -/
def conjVec {t : ℝ} (hs : 1 / 2 < s) (ht : |t| ≤ s) (g : Vec A s) : Vec A t →L[ℝ] Vec A t :=
  (Vec.bilin (mulMap A).flip hs ht (Vec.map (starMap A) g)).comp (Vec.bilin (mulMap A) hs ht g)

/-- The values of a conjugate. -/
@[simp] theorem vals_conjVec (hs : 1 / 2 < s) (g w : Vec A s) (x : AddCircle T) :
    Vec.vals hs (conjVec hs (abs_self_le hs) g w) x =
      Vec.vals hs g x * Vec.vals hs w x * star (Vec.vals hs g x) := by
  simp [conjVec, mul_assoc]

/-- Conjugation commutes with the inclusion in the preceding order. -/
theorem incl_conjVec (hs : 1 / 2 < s) (g w : Vec A s) :
    Vec.incl (sub_le_self s zero_le_one) (conjVec hs (abs_self_le hs) g w) =
      conjVec hs (abs_sub_one_le hs) g (Vec.incl (sub_le_self s zero_le_one) w) := by
  rw [conjVec, conjVec, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs),
    Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs)]

/-- Conjugation by a unitary loop is injective. -/
theorem conjVec_injective (hs : 1 / 2 < s) {g : Vec A s}
    (hg : ∀ x : AddCircle T, Vec.vals hs g x ∈ unitary A) :
    Injective (conjVec hs (abs_sub_one_le hs) g) := fun y z h => by
  have hinv : ∀ w, Vec.bilin (mulMap A) hs (abs_sub_one_le hs) (Vec.map (starMap A) g)
      (Vec.bilin (mulMap A).flip hs (abs_sub_one_le hs) g
        (conjVec hs (abs_sub_one_le hs) g w)) = w := fun w => by
    rw [conjVec, ContinuousLinearMap.comp_apply, ← mul_right_mul hs (abs_sub_one_le hs),
      star_mul_eq_one hg, mul_right_one, ← mul_left_mul hs (abs_sub_one_le hs),
      star_mul_eq_one hg, mul_left_one]
  rw [← hinv y, h, hinv]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  {𝔤 : Submodule ℝ A}

/-- **Transverse directions.** -/
theorem exists_directions (hι : Continuous ι) (hu : ∀ g, ι g ∈ unitary A)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) (hs : 1 / 2 < s)
    (a₀ : Vec 𝔤 (s - 1)) :
    ∃ Ψ : 𝔤 →L[ℝ] Vec 𝔤 s,
      (∀ X : 𝔤, ∀ t ∈ Icc 0 T, transport T hs
          (Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ X))) t =
        exp (step T t • (X : A)) * transport T hs (Vec.map 𝔤.subtypeL a₀) t) ∧
      ∀ (v : Vec 𝔤 s) (X : 𝔤), Vec.vals hs v (0 : AddCircle T) = 0 →
        infAct T hs (Vec.map 𝔤.subtypeL a₀) (Vec.map 𝔤.subtypeL v) +
          Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) (Ψ X)) = 0 →
        v = 0 ∧ X = 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set a := Vec.map 𝔤.subtypeL a₀ with ha_def
  have ha : Vec.map (starMap A) a = -a := map_star_subtype hu h𝔤 a₀
  obtain ⟨g, ξ, hξ, -, hg, hg0, heq⟩ := exists_isConstantGauge (T := T) hs a ha
  set c : Vec A (s - 1) := Vec.incl (sub_le_self s zero_le_one) (Vec.const T ξ : Vec A s) with hc
  have hact : act T hs g c = a := (isConstantGauge_iff hg).1 heq
  set r := max s 2 + 1 with hr
  have hsr : s ≤ r := by linarith [le_max_left s 2]
  have hr1 : 1 / 2 < r - 1 := by linarith [le_max_right s 2]
  have hsr' : s ≤ r - 1 := by linarith [le_max_left s 2]
  obtain ⟨F, hFd, hF⟩ := exists_family T hr1 ξ
  have htr : ∀ t : ℝ, transport T hs a t = exp (t • ξ) * star (Vec.vals hs g (t : AddCircle T)) :=
    fun t => by rw [transport_eq_of_isConstantGauge ha hξ hg heq, hg0, one_mul]
  set ψ : A →L[ℝ] Vec A s := (conjVec hs (abs_self_le hs) g).comp ((Vec.incl hsr').comp F) with hψ
  have hψv : ∀ X, ∀ t ∈ Icc 0 T, Vec.vals hs (ψ X) (t : AddCircle T) = deriv (step T) t •
      (star (transport T hs a t) * X * transport T hs a t) := fun X t ht => by
    rw [hψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, vals_conjVec,
      Vec.vals_incl hs hr1, hF X t ht, htr, star_mul, star_star,
      UnitaryEquation.star_exp_mul_exp hξ]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  set Ψ : 𝔤 →L[ℝ] Vec 𝔤 s := (Vec.map (WittenVolume.proj 𝔤)).comp (ψ.comp 𝔤.subtypeL) with hΨ
  have hsub : ∀ X : 𝔤, Vec.map 𝔤.subtypeL (Ψ X) = ψ X := fun X =>
    Vec.ext_vals (T := T) hs fun x => by
      obtain ⟨t, ht, rfl⟩ := AddCircle.coe_image_Ico_eq T 0 ▸ Set.mem_univ x
      simp only [hΨ, ContinuousLinearMap.comp_apply, Vec.vals_map, Submodule.subtypeL_apply,
        hψv (X : A) t ⟨ht.1, by linarith [ht.2]⟩]
      obtain ⟨k, hk⟩ := transport_subtype_mem (T := T) hι hu h𝔤 hs a₀ t
      have hmem : deriv (step T) t • (star (transport T hs a t) * (X : A) * transport T hs a t)
          ∈ 𝔤 := by
        refine 𝔤.smul_mem _ ?_
        have h := conj_mem hu h𝔤 k⁻¹ X.2
        rwa [← star_apply_eq_inv hu, star_star, ← hk, ← ha_def] at h
      exact congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨_, hmem⟩)
  refine ⟨Ψ, fun X t ht => ?_, fun v X hv0 heq0 => ?_⟩
  · have hb : ∀ u ∈ Icc 0 T, Vec.vals hr1 (Vec.const T ξ + F X : Vec A (r - 1))
        (u : AddCircle T) = ξ + deriv (step T) u • (exp ((-u) • ξ) * X * exp (u • ξ)) :=
      fun u hu' => by rw [map_add, ContinuousMap.add_apply, Vec.vals_const, hF _ u hu']
    have hbd : ContDiff ℝ ∞ fun u : ℝ =>
        Vec.vals (T := T) hr1 (Vec.const T ξ + F X : Vec A (r - 1)) u := by
      simpa using (contDiff_const (c := ξ)).add (hFd X)
    set b : Vec A (s - 1) :=
      Vec.incl (sub_le_sub_right hsr 1) (Vec.const T ξ + F X : Vec A (r - 1)) with hb_def
    have hskew : Vec.map (starMap A) b = -b := by
      rw [hb_def, ← Vec.incl_map, ← map_neg]
      refine congrArg _ (Vec.ext_vals (T := T) hr1 fun x => ?_)
      obtain ⟨u, hu', rfl⟩ := AddCircle.coe_image_Ico_eq T 0 ▸ Set.mem_univ x
      simp only [Vec.vals_map, map_neg, ContinuousMap.neg_apply, starMap_apply,
        hb u ⟨hu'.1, by linarith [hu'.2]⟩]
      rw [star_add, star_smul, star_trivial (deriv (step T) u), star_mul, star_mul, hξ,
        star_eq_neg_of_mem hu h𝔤 X.2, UnitaryEquation.star_exp_mul_exp hξ,
        UnitaryEquation.star_exp_mul_exp hξ, neg_neg, neg_add, ← smul_neg, neg_mul, mul_neg,
        mul_assoc]
    have hsum : Vec.map 𝔤.subtypeL (a₀ + Vec.incl (sub_le_self s zero_le_one) (Ψ X)) =
        act T hs g b := by
      rw [map_add, ← Vec.incl_map, hsub, ← ha_def, ← hact, hψ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, incl_conjVec, Vec.incl_incl, act_eq_add hs g b,
        act_eq_add hs g c, conjVec, ContinuousLinearMap.comp_apply, hb_def, hc]
      simp only [map_add, Vec.incl_const, add_assoc]
    rw [hsum, transport_act hg hskew, hg0, one_mul,
      transport_family hs hsr hr1 hξ (star_eq_neg_of_mem hu h𝔤 X.2) _ hbd hb ht, htr, mul_assoc]
  · set vA := Vec.map 𝔤.subtypeL v with hvA
    set gs := Vec.map (starMap A) g with hgs
    set w := conjVec hs (abs_self_le hs) gs vA with hw
    have hgsu : ∀ x : AddCircle T, Vec.vals hs gs x ∈ unitary A := fun x => by
      simpa [hgs] using Unitary.star_mem (hg x)
    have hvskew : ∀ x : AddCircle T, star (Vec.vals hs vA x) = -Vec.vals hs vA x := fun x => by
      simpa [hvA] using star_eq_neg_of_mem hu h𝔤 (Vec.vals hs v x).2
    have hwskew : Vec.map (starMap A) w = -w := Vec.ext_vals (T := T) hs fun x => by
      simp [hw, hgs, hvskew, mul_assoc]
    have hvw : conjVec hs (abs_self_le hs) g w = vA := Vec.ext_vals (T := T) hs fun x => by
      rw [vals_conjVec, hw, vals_conjVec, hgs, Vec.vals_map, starMap_apply, star_star]
      simp only [← mul_assoc, (Unitary.mem_iff.1 (hg x)).2, one_mul]
      rw [mul_assoc, (Unitary.mem_iff.1 (hg x)).2, mul_one]
    have heq1 : infAct T hs c w + Vec.incl (sub_le_self s zero_le_one) (Vec.incl hsr' (F X)) =
        0 := by
      refine conjVec_injective hs hg ?_
      rw [map_add, map_zero, ← incl_conjVec]
      have h := infAct_act hg c hwskew
      rw [hact] at h
      rw [show conjVec hs (abs_sub_one_le hs) g (infAct T hs c w) = infAct T hs a vA by
        rw [← hvw]; exact h.symm]
      rwa [← Vec.incl_map, hsub] at heq0
    have hderiv : Vec.deriv T w = Vec.incl (sub_le_self s zero_le_one)
        (Vec.bilin (mulMap A).flip hs (abs_self_le hs) (Vec.map (starMap A) w) (Vec.const T ξ) +
          Vec.bilin (mulMap A) hs (abs_self_le hs) w (Vec.const T ξ) + Vec.incl hsr' (F X)) := by
      rw [infAct_apply, hc, ← Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs),
        ← Vec.incl_bilin _ hs (abs_sub_one_le hs) (abs_self_le hs), sub_add_eq_add_sub,
        sub_eq_zero] at heq1
      rw [map_add, map_add, ← heq1]
    have hd : ∀ y : ℝ, HasDerivAt (fun z : ℝ => Vec.vals hs w (z : AddCircle T))
        (Vec.vals hs w (y : AddCircle T) * ξ - ξ * Vec.vals hs w (y : AddCircle T) +
          Vec.vals hr1 (F X) (y : AddCircle T)) y := fun y => by
      refine (Vec.hasDerivAt_vals_of_deriv_eq_incl hs hderiv y).congr_deriv ?_
      rw [map_add, map_add, ContinuousMap.add_apply, ContinuousMap.add_apply, hwskew,
        Vec.vals_incl hs hr1]
      simp
      abel
    have hw0 : Vec.vals hs w (0 : AddCircle T) = 0 := by
      simp [hw, hvA, hv0]
    set U : ℝ → A := fun y =>
      exp (y • ξ) * Vec.vals hs w (y : AddCircle T) * exp ((-y) • ξ) - step T y • (X : A) with hU
    have hUd : ∀ y ∈ Icc 0 T, HasDerivWithinAt U 0 (Icc 0 T) y := fun y hy => by
      have h₁ : HasDerivAt (fun z : ℝ => exp ((-z) • ξ)) (-ξ * exp ((-y) • ξ)) y := by
        simpa [neg_smul] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-ξ) y
      have hc1 : exp (y • ξ) * exp ((-y) • ξ) = 1 := by
        rw [← exp_add_of_commute (((Commute.refl ξ).smul_left y).smul_right (-y)), ← add_smul,
          add_neg_cancel, zero_smul, exp_zero]
      refine ((((hasDerivAt_exp_smul_const (𝕂 := ℝ) ξ y).mul (hd y)).mul h₁).sub
        ((((contDiff_step (T := T)).differentiable (by simp) y).hasDerivAt).smul_const
          (X : A))).hasDerivWithinAt.congr_deriv ?_
      rw [hF _ y hy]
      simp only [Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        neg_mul, mul_neg, mul_assoc]
      rw [← mul_assoc (exp (y • ξ)) (exp ((-y) • ξ)) (_ * _), hc1, one_mul, mul_one]
      abel
    have hconst := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hUd
      (fun u _ => norm_zero.le) (left_mem_Icc.2 hT.out.le) (right_mem_Icc.2 hT.out.le)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
    have hX : (X : A) = 0 := by
      simpa [hU, hw0, AddCircle.coe_period, step_eq_zero (T := T) (t := 0) (by linarith [hT.out]),
        step_eq_one (T := T) (t := T) (by linarith [hT.out])] using hconst
    refine ⟨?_, Subtype.ext hX⟩
    have hzero : w = 0 := Vec.ext_vals (T := T) hs fun x =>
      QuotientAddGroup.induction_on x fun y => by
        have h := UnitaryEquation.eq_exp_mul_mul_exp (k := fun z : ℝ =>
          Vec.vals hs w (z : AddCircle T)) (X := ξ) (Y := ξ)
          (fun z => by simpa [hX] using hd z) y
        simpa [hw0] using h
    refine Vec.ext_vals (T := T) hs fun x => Subtype.ext ?_
    have h := congrArg (fun z : Vec A s => Vec.vals (T := T) hs z x) hvw
    simpa [hzero, hvA] using h.symm

end LoopGauge
