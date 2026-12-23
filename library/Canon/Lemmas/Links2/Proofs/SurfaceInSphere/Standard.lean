import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Surface.StandardModel
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Surface
import Canon.Published2.SurfaceInSphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The standard surfaces in the 3-sphere

The surface `Canon.HandlebodyProfile.Surface g`, which `Canon.JohnsonModel.param g` places in the
3-sphere, and the standard surface `Surface.standard g` are doubles of discs with `g` holes in a
plane, of different sizes and positions and with different heights over the plane. A homeomorphism
of the plane carries the one disc with holes onto the other, and a rescaling of the vertical lines
then matches the heights. So a homeomorphism of the 3-sphere carries the one surface in it onto the
other.

## Main results

* `Published2.Links.SurfaceInSphere.exists_homeomorph_param`: a homeomorphism of the 3-sphere
  carries `Canon.JohnsonModel.param g` to `Published2.SurfaceInSphere.standard g`.
-/

open Set Metric Topology

noncomputable section

namespace Published2.Links.SurfaceInSphere

open Bridge.HolesHomeomorph

/-- The interior of a closed disc without finitely many open discs is the open disc without the
closed discs. -/
theorem interior_holed {ι : Type*} [Finite ι] {R r : ℝ} (hR : R ≠ 0) (hr : ι → r ≠ 0) (c : ι → ℂ) :
    interior (closedBall (0 : ℂ) R ∩ ⋂ i, (ball (c i) r)ᶜ) =
      ball 0 R ∩ ⋂ i, (closedBall (c i) r)ᶜ := by
  rw [interior_inter, interior_closedBall _ hR, interior_iInter_of_finite]
  exact congrArg _ (iInter_congr fun i => by rw [interior_compl, closure_ball _ (hr i)])

/-- The odd rescaling of the line which carries `u` to `v` and is a translation beyond `u`. -/
def rescale (u v z : ℝ) : ℝ := z + (v - u) * max (-1) (min 1 (z / u))

/-- The rescaling carries `u` and `-u` to `v` and `-v`. -/
theorem rescale_sq_eq {u v z : ℝ} (h : u = 0 ↔ v = 0) (hz : z ^ 2 = u ^ 2) :
    rescale u v z ^ 2 = v ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp_all [rescale]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with rfl | rfl
    · simp [rescale, hu]
    · simp [rescale, hu]
      ring

/-- The rescalings with the radii exchanged are inverse. -/
theorem rescale_rescale {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u = 0 ↔ v = 0) (z : ℝ) :
    rescale v u (rescale u v z) = z := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [rescale, h.1 rfl]
  have hv : 0 < v := hv.lt_of_ne fun e => hu.ne' (h.2 e.symm)
  have key : ∀ {a b x : ℝ}, 0 < a → (a ≤ x → rescale a b x = x + (b - a)) ∧
      (x ≤ -a → rescale a b x = x - (b - a)) ∧ (-a ≤ x → x ≤ a → rescale a b x = b / a * x) := by
    intro a b x ha
    refine ⟨fun hx => ?_, fun hx => ?_, fun h1 h2 => ?_⟩
    · rw [rescale, min_eq_left ((one_le_div ha).2 hx), max_eq_right (by norm_num), mul_one]
    · have hx' : x / a ≤ -1 := by rwa [div_le_iff₀ ha, neg_one_mul]
      rw [rescale, min_eq_right (hx'.trans (by norm_num)), max_eq_left hx']
      ring
    · rw [rescale, min_eq_right ((div_le_one ha).2 h2),
        max_eq_right (by rwa [le_div_iff₀ ha, neg_one_mul])]
      field_simp
      ring
  rcases le_total z (-u) with h1 | h1
  · rw [(key hu).2.1 h1, (key hv).2.1 (by linarith)]
    ring
  rcases le_total u z with h2 | h2
  · rw [(key hu).1 h2, (key hv).1 (by linarith)]
    ring
  · rw [(key hu).2.2 h1 h2, (key hv).2.2 ?_ ?_]
    · field_simp
    · rw [div_mul_eq_mul_div, le_div_iff₀ hu]
      nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ hu]
      nlinarith

/-- The rescaling is continuous in all variables while the radii vanish together. -/
theorem continuous_rescale {X : Type*} [TopologicalSpace X] {u v z : X → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hz : Continuous z) (h : ∀ x, u x = 0 ↔ v x = 0) :
    Continuous fun x => rescale (u x) (v x) (z x) := by
  refine hz.add (continuous_iff_continuousAt.2 fun x => ?_)
  by_cases hx : u x = 0
  · have h0 : Filter.Tendsto (fun y => v y - u y) (𝓝 x) (𝓝 0) :=
      (hv.sub hu).tendsto' x 0 (by simp [hx, (h x).1 hx])
    have h1 := h0.zero_mul_isBoundedUnder_le (g := fun y => max (-1) (min 1 (z y / u y)))
      (Filter.isBoundedUnder_of ⟨1, fun y => ?_⟩)
    · simpa [ContinuousAt, hx, (h x).1 hx] using h1
    · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact (hv.sub hu).continuousAt.mul (continuousAt_const.max
      (continuousAt_const.min (hz.continuousAt.div hu.continuousAt hx)))

/-- Rescaling vertical lines: if `P` and `Q` are positive at the same points and nonnegative at the
same points, then a homeomorphism over the plane carries the double of `P` onto that of `Q`. -/
theorem exists_homeomorph_height {X : Type*} [TopologicalSpace X] {P Q : X → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (h0 : ∀ x, 0 ≤ P x ↔ 0 ≤ Q x)
    (h1 : ∀ x, 0 < P x ↔ 0 < Q x) :
    ∃ H : X × ℝ ≃ₜ X × ℝ, ∀ p, (H p).1 = p.1 ∧ ((H p).2 ^ 2 = Q p.1 ↔ p.2 ^ 2 = P p.1) := by
  have h : ∀ x, √(P x) = 0 ↔ √(Q x) = 0 := fun x => by
    rw [Real.sqrt_eq_zero', Real.sqrt_eq_zero', ← not_lt, h1, not_lt]
  have hs := fun x => Real.sqrt_nonneg (P x)
  have hs' := fun x => Real.sqrt_nonneg (Q x)
  refine ⟨{ toFun := fun p => (p.1, rescale √(P p.1) √(Q p.1) p.2)
            invFun := fun p => (p.1, rescale √(Q p.1) √(P p.1) p.2)
            left_inv := fun p => Prod.ext rfl (rescale_rescale (hs _) (hs' _) (h _) _)
            right_inv := fun p => Prod.ext rfl (rescale_rescale (hs' _) (hs _) (h _).symm _)
            continuous_toFun := continuous_fst.prodMk (continuous_rescale (by fun_prop)
              (by fun_prop) continuous_snd fun p => h p.1)
            continuous_invFun := continuous_fst.prodMk (continuous_rescale (by fun_prop)
              (by fun_prop) continuous_snd fun p => (h p.1).symm) }, fun p => ⟨rfl, ?_⟩⟩
  show rescale √(P p.1) √(Q p.1) p.2 ^ 2 = Q p.1 ↔ _
  by_cases hp : 0 ≤ P p.1
  · rw [← Real.sq_sqrt hp, ← Real.sq_sqrt ((h0 _).1 hp), Real.sqrt_sq (hs _), Real.sqrt_sq (hs' _)]
    refine ⟨fun e => ?_, rescale_sq_eq (h _)⟩
    rw [← rescale_rescale (hs _) (hs' _) (h _) p.2]
    exact rescale_sq_eq (h _).symm e
  · exact iff_of_false (fun e => hp ((h0 _).2 (e ▸ sq_nonneg _))) fun e => hp (e ▸ sq_nonneg _)

/-- A translation tapered to the identity: a homeomorphism of the plane fixes the points within `a`
of `c` and carries the disc of radius `R` about `c` onto the disc of radius `R` about the origin. -/
theorem exists_homeomorph_slide {c : ℂ} {a R : ℝ} (h : ‖c‖ < R - a) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, ‖z - c‖ ≤ a → T z = z) ∧ ∀ z, ‖T z‖ ≤ R ↔ ‖z - c‖ ≤ R := by
  have hd : 0 < R - a := (norm_nonneg c).trans_lt h
  set t : ℂ → ℝ := fun z => max 0 (min 1 ((‖z - c‖ - a) / (R - a))) with ht
  have hlip : ∀ z w, |t z - t w| ≤ (R - a)⁻¹ * ‖z - w‖ := fun z w => by
    have h1 : ∀ x y : ℝ, |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := fun x y => by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
    refine (h1 _ _).trans ?_
    rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd, div_eq_inv_mul]
    have h2 := abs_norm_sub_norm_le (z - c) (w - c)
    rw [sub_sub_sub_cancel_right] at h2
    gcongr
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = (R - a)⁻¹ * ‖c‖ :=
    CanLift.prf _ (by positivity)
  have hf : ApproximatesLinearOn (fun z => z - (t z : ℂ) * c)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ K := by
    intro z _ w _
    have e : z - (t z : ℂ) * c - (w - (t w : ℂ) * c) - (z - w) = ((t w - t z : ℝ) : ℂ) * c := by
      push_cast
      ring
    show ‖z - (t z : ℂ) * c - (w - (t w : ℂ) * c) - (z - w)‖ ≤ K * ‖z - w‖
    rw [hK, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hlip z w) (norm_nonneg c)
  have hc : K < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    have e : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      NNReal.eq ContinuousLinearMap.norm_id
    rw [e, inv_one, ← NNReal.coe_lt_coe, hK]
    exact (inv_mul_lt_one₀ hd).2 h
  have ht0 : ∀ z, 0 ≤ t z := fun z => le_max_left _ _
  refine ⟨hf.toHomeomorph _ (Or.inr hc), fun z hz => ?_, fun z => ?_⟩
  · have h0 : t z = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) hd.le))
    show z - (t z : ℂ) * c = z
    simp [h0]
  · show ‖z - (t z : ℂ) * c‖ ≤ R ↔ _
    rcases le_total R ‖z - c‖ with hz | hz
    · have h1 : t z = 1 := by
        rw [ht]
        simp only
        rw [min_eq_left ((one_le_div hd).2 (by linarith)), max_eq_right zero_le_one]
      simp [h1]
    · refine iff_of_true ?_ hz
      have h1 : t z ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have e : z - (t z : ℂ) * c = (z - c) + ((1 - t z : ℝ) : ℂ) * c := by
        push_cast
        ring
      have h2 : (‖z - c‖ - a) / (R - a) ≤ t z :=
        (le_min ((div_le_one hd).2 (by linarith)) le_rfl).trans (le_max_right _ _)
      rw [div_le_iff₀ hd] at h2
      have h3 := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1)]
      linarith

/-- The outer circle may be moved, with nothing happening to the middle: a homeomorphism of the
plane fixes the points within `a` of `c` and carries the disc of radius `b` about `c` onto the disc
of radius `R` about the origin. -/
theorem exists_homeomorph_outer {c : ℂ} {a b R : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ‖c‖ < R - a) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, ‖z - c‖ ≤ a → T z = z) ∧ ∀ z, ‖T z‖ ≤ R ↔ ‖z - c‖ ≤ b := by
  obtain ⟨T, h1, h2⟩ := exists_homeomorph_slide h
  have haR : a < R := by linarith [norm_nonneg c]
  refine ⟨(radialHomeomorph ha ha hab haR c).trans T, fun z hz => ?_, fun z => ?_⟩
  · have e : radial a a b R c z = z := by
      rw [radial, (factor_mul_cases ha hab haR).2 hz, div_self ha.ne']
      simp
    show T (radial a a b R c z) = z
    rw [e, h1 z hz]
  · exact (h2 _).trans (norm_radial_le_iff ha ha hab haR c z)

/-- The inflation carries the hole of radius `a` about a centre onto that of radius `a'`. -/
theorem le_norm_inflate_iff {g : ℕ} {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hab : a < 5 / 4)
    (hab' : a' < 5 / 4) (i : Fin g) (w : ℂ) :
    a' ≤ ‖inflate g a a' w - centre i‖ ↔ a ≤ ‖w - centre i‖ := by
  by_cases h : ∃ j : Fin g, ‖w - centre j‖ < 5 / 4
  · obtain ⟨j, hj⟩ := h
    rw [inflate_eq_radial ha hab hab' j hj.le]
    rcases eq_or_ne j i with rfl | hne
    · exact le_norm_radial_iff ha ha' hab hab' _ _
    · have h1 := three_le_norm_centre_sub fun e => hne (Fin.ext e)
      have h2 : ∀ x, ‖x - centre j‖ ≤ 5 / 4 → 5 / 4 ≤ ‖x - centre i‖ := fun x hx => by
        have := norm_sub_le_norm_sub_add_norm_sub (centre j) x (centre i)
        rw [norm_sub_rev (centre j) x] at this
        linarith
      exact iff_of_true (hab'.le.trans (h2 _ ((norm_radial_le_iff ha ha' hab hab' _ _).2 hj.le)))
        (hab.le.trans (h2 _ hj.le))
  · push Not at h
    rw [inflate_eq_self ha hab hab' h]
    exact iff_of_true (hab'.le.trans (h i)) (hab.le.trans (h i))

/-- A homeomorphism of the plane carries the one disc with `g` holes onto the other. -/
theorem exists_homeomorph_plane (g : ℕ) : ∃ F : ℂ ≃ₜ ℂ, ∀ z,
    F z ∈ closedBall (0 : ℂ) (3 * g + 2) ∩ ⋂ i : Fin g, (ball (centre i) 1)ᶜ ↔
      z ∈ closedBall (0 : ℂ) 1 ∩
        ⋂ i : Fin g, (ball ((-1 + (2 * (i : ℝ) + 1) / g : ℝ) : ℂ) (1 / (3 * g)))ᶜ := by
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ball, mem_closedBall, dist_eq_norm,
    not_lt, sub_zero]
  rcases g.eq_zero_or_pos with rfl | hg
  · refine ⟨Homeomorph.mulLeft₀ 2 two_ne_zero, fun z => ?_⟩
    simp
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  set c : ℂ := ((3 * (g + 1) / 2 : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = 3 * (g + 1) / 2 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hs : ((3 * g / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (3 * g / 2 : ℝ) ≠ 0)
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((3 * g / 2 : ℝ) : ℂ) hs).trans (Homeomorph.addRight c)
  have hA : ∀ z, A z = ((3 * g / 2 : ℝ) : ℂ) * z + c := fun _ => rfl
  let J : ℂ ≃ₜ ℂ :=
    { toFun := inflate g (1 / 2) 1
      invFun := inflate g 1 (1 / 2)
      left_inv := inflate_inflate (by norm_num) one_pos (by norm_num) (by norm_num)
      right_inv := inflate_inflate one_pos (by norm_num) (by norm_num) (by norm_num)
      continuous_toFun := continuous_id.add (continuous_finsetSum _ fun i _ =>
        (continuous_radial (by norm_num) _).sub continuous_id)
      continuous_invFun := continuous_id.add (continuous_finsetSum _ fun i _ =>
        (continuous_radial one_pos _).sub continuous_id) }
  obtain ⟨T, hT, hT'⟩ := exists_homeomorph_outer (c := c) (a := 3 * g / 2 - 1 / 4) (b := 3 * g / 2)
    (R := 3 * g + 2) (by linarith) (by linarith) (by rw [hcn]; linarith)
  -- the neighbourhoods of the holes are in the middle
  have hin : ∀ (x : ℂ) (i : Fin g), ‖x - centre i‖ ≤ 5 / 4 → ‖x - c‖ ≤ 3 * g / 2 - 1 / 4 :=
    fun x i hx => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h1 := norm_sub_le_norm_sub_add_norm_sub x (centre i) c
    have h2 : ‖centre i - c‖ ≤ 3 * g / 2 - 3 / 2 := by
      rw [centre, hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith
  have hJ : ∀ w, ‖J w - c‖ ≤ 3 * g / 2 ↔ ‖w - c‖ ≤ 3 * g / 2 := fun w => by
    show ‖inflate g (1 / 2) 1 w - c‖ ≤ _ ↔ _
    by_cases h : ∃ i : Fin g, ‖w - centre i‖ < 5 / 4
    · obtain ⟨i, hi⟩ := h
      have h1 := hin w i hi.le
      have h2 := hin (inflate g (1 / 2) 1 w) i (by
        rw [inflate_eq_radial (by norm_num) (by norm_num) (by norm_num) i hi.le]
        exact (norm_radial_le_iff (by norm_num) one_pos (by norm_num) (by norm_num) _ _).2 hi.le)
      exact iff_of_true (by linarith) (by linarith)
    · push Not at h
      rw [inflate_eq_self (by norm_num) (by norm_num) (by norm_num) h]
  have hTi : ∀ (u : ℂ) (i : Fin g), 1 ≤ ‖T u - centre i‖ ↔ 1 ≤ ‖u - centre i‖ := fun u i => by
    rcases le_or_gt ‖u - centre i‖ (5 / 4) with h | h
    · rw [hT u (hin u i h)]
    · refine iff_of_true ?_ (by linarith)
      by_contra h'
      have h1 := T.injective (hT (T u) (hin _ i (by linarith)))
      rw [h1] at h'
      linarith
  refine ⟨(A.trans J).trans T, fun z => and_congr ?_ (forall_congr' fun i => ?_)⟩
  · show ‖T (J (A z))‖ ≤ _ ↔ _
    rw [hT', hJ, hA, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_le_iff_le_one_right (by positivity)]
  · have e : A z - centre i = ((3 * g / 2 : ℝ) : ℂ) *
        (z - ((-1 + (2 * (i : ℝ) + 1) / g : ℝ) : ℂ)) := by
      rw [hA, centre, hc]
      push_cast
      field_simp
      ring
    show 1 ≤ ‖T (J (A z)) - centre i‖ ↔ _
    refine (hTi _ i).trans ((le_norm_inflate_iff (by norm_num) one_pos (by norm_num)
      (by norm_num) i _).trans ?_)
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_iff₀ (by positivity : (0 : ℝ) < 3 * g)]
    constructor <;> intro h <;> linarith

/-- The squared distance of a point of the plane from a real point. -/
theorem sq_norm_sub_ofReal (z : ℂ) (x : ℝ) : ‖z - x‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The profile of `Surface.standard g` is nonnegative on the disc with holes and positive in its
interior. -/
theorem profile_standard_iff (g : ℕ) (z : ℂ) :
    (0 ≤ Surface.StandardModel.profile g z.re z.im ↔ z ∈ closedBall (0 : ℂ) 1 ∩
        ⋂ i : Fin g, (ball ((-1 + (2 * (i : ℝ) + 1) / g : ℝ) : ℂ) (1 / (3 * g)))ᶜ) ∧
      (0 < Surface.StandardModel.profile g z.re z.im ↔ z ∈ ball (0 : ℂ) 1 ∩
        ⋂ i : Fin g, (closedBall ((-1 + (2 * (i : ℝ) + 1) / g : ℝ) : ℂ) (1 / (3 * g)))ᶜ) := by
  have h0 : 1 - z.re ^ 2 - z.im ^ 2 = 1 ^ 2 - ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hi : ∀ i : Fin g, Surface.StandardModel.hole g i z.re z.im =
      ‖z - ((-1 + (2 * (i : ℝ) + 1) / g : ℝ) : ℂ)‖ ^ 2 - (1 / (3 * g)) ^ 2 := fun i => by
    rw [sq_norm_sub_ofReal, Surface.StandardModel.hole]
  have hr : (0 : ℝ) ≤ 1 / (3 * g) := by positivity
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ball, mem_closedBall, dist_eq_norm,
    not_lt, not_le, sub_zero]
  constructor
  · rw [Surface.StandardModel.profile_nonneg_iff, h0, sub_nonneg,
      sq_le_sq₀ (norm_nonneg _) zero_le_one]
    exact and_congr Iff.rfl (forall_congr' fun i => by
      rw [hi, sub_nonneg, sq_le_sq₀ hr (norm_nonneg _)])
  · rw [lt_iff_le_and_ne, ne_comm, Ne, Surface.StandardModel.profile_nonneg_iff,
      Surface.StandardModel.profile_eq_zero_iff, not_or, not_exists, and_and_and_comm,
      ← ne_eq, ← ne_comm, ← lt_iff_le_and_ne, ← forall_and, h0, sub_pos,
      sq_lt_sq₀ (norm_nonneg _) zero_le_one]
    exact and_congr Iff.rfl (forall_congr' fun i => by
      rw [← ne_eq, ← ne_comm, ← lt_iff_le_and_ne, hi, sub_pos, sq_lt_sq₀ hr (norm_nonneg _)])

/-- The profile of `Canon.HandlebodyProfile.Surface g` is nonnegative on the disc with holes and
positive in its interior. -/
theorem profile_rounded_iff (g : ℕ) (z : ℂ) :
    (0 ≤ Canon.HandlebodyProfile.profile g !₂[z.re, z.im, 0] ↔
        z ∈ closedBall (0 : ℂ) (3 * g + 2) ∩ ⋂ i : Fin g, (ball (centre i) 1)ᶜ) ∧
      (0 < Canon.HandlebodyProfile.profile g !₂[z.re, z.im, 0] ↔
        z ∈ ball (0 : ℂ) (3 * g + 2) ∩ ⋂ i : Fin g, (closedBall (centre i) 1)ᶜ) := by
  have h0 : Canon.HandlebodyProfile.factor g none !₂[z.re, z.im, 0] =
      (3 * g + 2) ^ 2 - ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Canon.HandlebodyProfile.factor]
    ring
  have hi : ∀ i : Fin g, Canon.HandlebodyProfile.factor g (some i) !₂[z.re, z.im, 0] =
      ‖z - centre i‖ ^ 2 - 1 ^ 2 := fun i => by
    rw [centre, sq_norm_sub_ofReal]
    simp [Canon.HandlebodyProfile.factor]
  have hr : (0 : ℝ) ≤ 3 * g + 2 := by positivity
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ball, mem_closedBall, dist_eq_norm,
    not_lt, not_le, sub_zero]
  constructor
  · rw [show 0 ≤ Canon.HandlebodyProfile.profile g !₂[z.re, z.im, 0] ↔
        ∀ k, 0 ≤ Canon.HandlebodyProfile.factor g k !₂[z.re, z.im, 0] from
      ⟨Canon.HandlebodyProfile.factor_nonneg,
        Canon.HandlebodyProfile.profile_nonneg_of_factor_nonneg⟩, Option.forall, h0, sub_nonneg,
      sq_le_sq₀ (norm_nonneg _) hr]
    exact and_congr Iff.rfl (forall_congr' fun i => by
      rw [hi, sub_nonneg, sq_le_sq₀ zero_le_one (norm_nonneg _)])
  · rw [Canon.HandlebodyProfile.profile_pos_iff, Option.forall, h0, sub_pos,
      sq_lt_sq₀ (norm_nonneg _) hr]
    exact and_congr Iff.rfl (forall_congr' fun i => by
      rw [hi, sub_pos, sq_lt_sq₀ zero_le_one (norm_nonneg _)])

/-- **The two standard surfaces of genus `g` in the 3-sphere agree**: for every `g` a homeomorphism
of the 3-sphere carries the embedding `Canon.JohnsonModel.param g` to the standard embedding
`Published2.SurfaceInSphere.standard g`, along a homeomorphism of the two surfaces. -/
theorem exists_homeomorph_param (g : ℕ) :
    ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (e : Canon.HandlebodyProfile.Surface g ≃ₜ Surface.standard g),
      ∀ a, Φ (Canon.JohnsonModel.param g a) = Published2.SurfaceInSphere.standard g (e a) := by
  obtain ⟨F, hF⟩ := exists_homeomorph_plane g
  have hint := fun z => Set.ext_iff.1 ((F.preimage_interior _).trans
    (congrArg interior (Set.ext hF))) z
  obtain ⟨H, hH⟩ := exists_homeomorph_height
    (P := fun z : ℂ => Surface.StandardModel.profile g z.re z.im)
    (Q := fun z : ℂ => Canon.HandlebodyProfile.profile g !₂[(F z).re, (F z).im, 0])
    (by unfold Surface.StandardModel.profile; fun_prop)
    ((Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop))
    (fun z => ((profile_standard_iff g z).1.trans (hF z).symm).trans
      (profile_rounded_iff g (F z)).1.symm)
    (fun z => by
      rw [(profile_standard_iff g z).2, (profile_rounded_iff g (F z)).2,
        ← interior_holed one_ne_zero fun i => (Surface.StandardModel.radius_pos i).ne',
        ← interior_holed (by positivity) fun _ => one_ne_zero]
      exact (hint z).symm)
  -- the homeomorphism of space which carries the standard surface onto the rounded one
  let s := FarFloer.Contact.spaceCoord.toHomeomorph
  let φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    s.trans ((H.trans (F.prodCongr (Homeomorph.refl ℝ))).trans s.symm)
  have hφ : ∀ q, q ∈ Surface.standard g ↔
      (Canon.HandlebodyProfile.regular g).toFun (φ q) = 0 := fun q => by
    obtain ⟨h1, h2⟩ := hH (s q)
    have e : Canon.HandlebodyProfile.profile g (φ q) =
        Canon.HandlebodyProfile.profile g !₂[(F (s q).1).re, (F (s q).1).im, 0] := by
      rw [← h1]
      exact Canon.HandlebodyProfile.profile_congr rfl rfl
    show q 2 ^ 2 = Surface.StandardModel.profile g (q 0) (q 1) ↔
      Canon.HandlebodyProfile.profile g (φ q) - (H (s q)).2 ^ 2 = 0
    rw [e, sub_eq_zero, eq_comm (b := (H (s q)).2 ^ 2)]
    exact h2.symm
  obtain ⟨Φ, hΦ, -⟩ := Knot.exists_homeomorph_sphere_stereoInv
    (Canon.JohnsonModel.turn.symm.toHomeomorph.trans φ.symm)
  refine ⟨Φ, (φ.subtype hφ).symm, fun a => ?_⟩
  rw [Canon.JohnsonModel.param, Knot.toSphereThree_eq_stereoInv, hΦ]
  exact congrArg (fun x => Knot.stereoInv (φ.symm x))
    (Canon.JohnsonModel.turn.symm_apply_apply (Canon.RegularFunction.incl a))

end Published2.Links.SurfaceInSphere
