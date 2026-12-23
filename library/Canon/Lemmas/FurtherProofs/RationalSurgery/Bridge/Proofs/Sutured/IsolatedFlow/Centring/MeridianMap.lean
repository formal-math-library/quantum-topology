/-
The map to the circle of the complement of a knot that marks the fibres across a sheet.
-/
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Exterior

/-!
# The map to the circle from a surface exterior

The tube of a surface exterior run against the surface gives the outside of a positive tube in
which the angle of the sheet is minus the meridian angle.  For an angle `c` between `0` and `π` the
direction of `cos c - φ` extends to the complement of the knot: it is `-i` where `φ` is at `c`,
`i` where it is at `-c`, has negative real part between, and loses one turn along a positive
meridian.  A motion of the sphere from the identity which keeps the side and its edge may be
interposed: inside the tube the map follows it back to the identity.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_isExteriorSide_rev`
* `Canon.Sutured.IsSurfaceExterior.exists_meridianMap`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

/-- The outside of a tube is the outside of the tube of the reversed knot. -/
theorem IsExteriorSide.rev {M : ClosedOrientedManifold 3}
    {L : _root_.Knot.Link (𝓡 3) M.carrier 1} {T : _root_.Knot.Tube L} {r : ℝ}
    {h s : M.carrier → ℝ} (he : IsExteriorSide T r h s) : IsExteriorSide T.rev r h s where
  radius_pos := he.radius_pos
  contMDiff_height := he.contMDiff_height
  contMDiff_sign := he.contMDiff_sign
  height_eq t w hw := by
    rw [_root_.Knot.Tube.rev_apply, he.height_eq _ _ (by rwa [Complex.norm_conj]),
      Complex.norm_conj]
  sign_eq t w hw := by
    rw [_root_.Knot.Tube.rev_apply, he.sign_eq _ _ (by rwa [Complex.norm_conj]), Real.cos_neg]
  height_pos x hx := he.height_pos x fun t w hw e =>
    hx (-t) (conj w) (by rwa [Complex.norm_conj]) (by simpa using e)

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The exterior with two meridians as sutures is the outside of a positive tube that runs against
the tube of the surface. -/
theorem exists_isExteriorSide_rev (hX : IsSurfaceExterior F τ E φ) :
    ∃ (L : _root_.Knot.Link (𝓡 3) SphereThree 1) (T : _root_.Knot.Tube L),
      L.carrier = K.1.sphereImage ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ (t : ℝ) (w : ℂ),
        T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp (-t), conj w))) ∧
      ∀ E₁ : Piece SphereThree, E₁.height = E.height →
        (∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) →
        IsExteriorSide (M := { carrier := SphereThree,
                               orientation := ManifoldOrientation.sphere 3 })
          T 1 E₁.height fun x => E₁.sign x / 2 := by
  obtain ⟨L, T, hL, hT, happ, hside⟩ := hX.exists_isExteriorSide
  exact ⟨L.reverse, T.rev, L.carrier_reverse.trans hL, hT.rev,
    fun t w => (_root_.Knot.Tube.rev_apply T 0 t w).trans (happ _ _),
    fun E₁ h₁ h₂ => (hside E₁ h₁ h₂).rev⟩

open Classical in
/-- **The map to the circle of the complement of the knot.** Let a motion from the identity keep
the side and its edge.  Near the knot the map is a function of the meridian angle of the positive
tube that loses one turn along it, and on the side it is `-i`, `i` and of negative real part where
the angle of the sheet, carried by the end of the motion, is `c`, `-c` and between them. -/
theorem exists_meridianMap (hX : IsSurfaceExterior F τ E φ)
    {L : _root_.Knot.Link (𝓡 3) SphereThree 1} {T : _root_.Knot.Tube L}
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp (-t), conj w)))
    {c : ℝ} (hc : c ∈ Ioo 0 π) (m : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree))
    (hm : Continuous fun p : ℝ × SphereThree => m p.1 p.2) (hm₀ : ∀ x, m 0 x = x)
    (hside : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (0 < E.height (m r x) ↔ 0 < E.height x) ∧
      (E.height (m r x) = 0 ↔ E.height x = 0)) :
    ∃ (Φ : C(↥(range (L.toCircle 0))ᶜ, Circle)) (g : ℝ → ℝ), Continuous g ∧
      (∀ a, g (a + 2 * π) = g a - 2 * π) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 → ∀ (hm : T.toFun 0 (t, w) ∈ (range (L.toCircle 0))ᶜ) (a : ℝ),
        w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (g a)) ∧
      ∀ x (hx : x ∈ (range (L.toCircle 0))ᶜ), 0 ≤ E.height x →
        ((Φ ⟨x, hx⟩ : ℂ) = -Complex.I ↔ φ ((m 1).symm x) = Complex.exp (c * Complex.I)) ∧
        ((Φ ⟨x, hx⟩ : ℂ) = Complex.I ↔ φ ((m 1).symm x) = Complex.exp (-c * Complex.I)) ∧
        ((Φ ⟨x, hx⟩ : ℂ).re < 0 ↔ Real.cos c < (φ ((m 1).symm x)).re) := by
  set k : ℝ := Real.cos c
  have hk : |k| < 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hc.1 hc.2
    rw [abs_lt]
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq c]
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hemb : IsOpenEmbedding f := hX.isSeifertFramedTube.1.isOpenEmbedding
  set e := hemb.toOpenPartialHomeomorph f
  -- the motion undone
  have hsurj : ∀ q ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ E.height ((m q).symm x) ↔ 0 ≤ E.height x :=
    fun q hq x => by
      obtain ⟨y, rfl⟩ : ∃ y, m q y = x := ⟨(m q).symm x, (m q).apply_symm_apply x⟩
      rw [(m q).symm_apply_apply]
      simp only [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), (hside q hq y).1, (hside q hq y).2]
  have hinv : Continuous fun p : Icc (0 : ℝ) 1 × SphereThree => (m p.1).symm p.2 := by
    let q : Icc (0 : ℝ) 1 × SphereThree ≃ Icc (0 : ℝ) 1 × SphereThree :=
      { toFun := fun p => (p.1, m p.1 p.2)
        invFun := fun p => (p.1, (m p.1).symm p.2)
        left_inv := fun p => Prod.ext rfl ((m p.1).symm_apply_apply p.2)
        right_inv := fun p => Prod.ext rfl ((m p.1).apply_symm_apply p.2) }
    have hq : Continuous q := continuous_fst.prodMk
      (hm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    exact continuous_snd.comp (Continuous.continuous_symm_of_equiv_compact_to_t2 hq)
  -- the angle: the carried one on the side, in the tube that of the motion half way to the core
  set ρ : ℂ → Icc (0 : ℝ) 1 := fun w => projIcc (0 : ℝ) 1 zero_le_one (2 * ‖w‖ - 1)
  set θ : SphereThree → ℂ := fun x =>
    if 0 ≤ E.height x then φ ((m 1).symm x)
    else φ ((m (ρ (e.symm x).2)).symm
      (f ((e.symm x).1, (e.symm x).2 / (‖(e.symm x).2‖ : ℂ))))
  have hzero : ∀ z, f (z, 0) ∈ range (L.toCircle 0) := fun z => by
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨Circle.exp (-t), ?_⟩
    rw [_root_.Knot.Link.toCircle_exp, ← T.core, hT, neg_neg, map_zero]
    rfl
  have hin : ∀ x ∈ (range (L.toCircle 0))ᶜ, E.height x ≤ 0 →
      ∃ z, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ f (z, w) = x := fun x hx hle => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, e'⟩ := not_not.1 fun hn => hle.not_gt ((hX.height_pos_iff x).2 hn)
    exact ⟨z, w, fun h0 => hx (e' ▸ h0 ▸ hzero z), mem_closedBall_zero_iff.1 hw, e'⟩
  have hef : ∀ p, e.symm (f p) = p := fun p => hemb.toOpenPartialHomeomorph_left_inv f
  have hedge : ∀ z, ∀ w : ℂ, w ≠ 0 → E.height (f (z, w / (‖w‖ : ℂ))) = 0 := fun z w hw => by
    have h1 : ‖w / (‖w‖ : ℂ)‖ = 1 := by simp [hw]
    show E.height (toSphereThree (τ (z, _))) = 0
    rw [hX.height_tube z _ (by linarith), h1]
    norm_num
  have hθ : ∀ x ∈ (range (L.toCircle 0))ᶜ, ‖θ x‖ = 1 := fun x hx => by
    simp only [θ]
    split_ifs with hpos
    · exact hX.isSheet.norm_eq_one _ ((hsurj 1 (right_mem_Icc.2 zero_le_one) x).2 hpos)
    · obtain ⟨z, w, hw, -, rfl⟩ := hin x hx (not_le.1 hpos).le
      rw [hef]
      exact hX.isSheet.norm_eq_one _ ((hsurj _ (ρ w).2 _).2 (hedge z w hw).ge)
  have hθc : ContinuousOn θ (range (L.toCircle 0))ᶜ := by
    have hd : (range (L.toCircle 0))ᶜ = (range (L.toCircle 0))ᶜ ∩ {x | 0 ≤ E.height x} ∪
        (range (L.toCircle 0))ᶜ ∩ {x | E.height x ≤ 0} := by
      rw [← inter_union_distrib_left, inter_eq_left.2]
      exact fun x _ => le_total 0 (E.height x)
    have hEc : Continuous E.height := E.isCompactSide.contMDiff.continuous
    have hφc : Continuous φ := hX.isSheet.contMDiff.continuous
    have h1 : ContinuousOn θ ((range (L.toCircle 0))ᶜ ∩ {x | 0 ≤ E.height x}) :=
      (hφc.comp (m 1).symm.continuous).continuousOn.congr fun x hx => if_pos hx.2
    have h2 : ContinuousOn θ ((range (L.toCircle 0))ᶜ ∩ {x | E.height x ≤ 0}) := by
      have hsub : ∀ x ∈ (range (L.toCircle 0))ᶜ ∩ {x | E.height x ≤ 0},
          x ∈ e.target ∧ (e.symm x).2 ≠ 0 := fun x hx => by
        obtain ⟨z, w, hw, -, rfl⟩ := hin x hx.1 hx.2
        exact ⟨by simp [e], by rwa [hef]⟩
      have hs : ContinuousOn (fun x => e.symm x)
          ((range (L.toCircle 0))ᶜ ∩ {x | E.height x ≤ 0}) :=
        e.continuousOn_symm.mono fun x hx => (hsub x hx).1
      have hw := continuous_snd.comp_continuousOn hs
      refine ((hφc.comp hinv).comp_continuousOn
        (((continuous_projIcc (h := zero_le_one)).comp_continuousOn
          (((continuousOn_const (c := (2 : ℝ))).mul hw.norm).sub
            (continuousOn_const (c := (1 : ℝ))))).prodMk
        (hemb.continuous.comp_continuousOn ((continuous_fst.comp_continuousOn hs).prodMk
          (hw.div (Complex.continuous_ofReal.comp_continuousOn hw.norm)
            fun x hx => by simpa using (hsub x hx).2))))).congr fun x hx => ?_
      simp only [θ]
      split_ifs with hpos
      · obtain ⟨z, w, -, hw1, rfl⟩ := hin x hx.1 hx.2
        have h0 : E.height (f (z, w)) = 0 := le_antisymm hx.2 hpos
        rw [show E.height (f (z, w)) = ‖w‖ ^ 2 - 1 from hX.height_tube z w (by linarith)] at h0
        have h1' : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
        simp [hef, h1', show (2 : ℝ) - 1 = 1 by norm_num]
      · rfl
    intro x hx
    have hA : IsClosed {x | 0 ≤ E.height x} := isClosed_le continuous_const hEc
    have hB : IsClosed {x | E.height x ≤ 0} := isClosed_le hEc continuous_const
    rw [hd]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : x ∈ {x | 0 ≤ E.height x}
      · exact h1 x ⟨hx, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (hA.closure_subset (closure_mono inter_subset_right hcl))
    · by_cases h : x ∈ {x | E.height x ≤ 0}
      · exact h2 x ⟨hx, h⟩
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          h (hB.closure_subset (closure_mono inter_subset_right hcl))
  have hne : ∀ v : ℂ, ‖v‖ = 1 → (k : ℂ) - v ≠ 0 := fun v hv h0 => by
    rw [← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_eq_abs] at hv
    linarith
  have hζc : ContinuousOn (fun x => ((k : ℂ) - θ x) / (‖(k : ℂ) - θ x‖ : ℂ))
      (range (L.toCircle 0))ᶜ :=
    (continuousOn_const.sub hθc).div
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hθc).norm)
      fun x hx => by simpa using hne _ (hθ x hx)
  let Φ : C(↥(range (L.toCircle 0))ᶜ, Circle) :=
    ⟨fun x => ⟨((k : ℂ) - θ x.1) / (‖(k : ℂ) - θ x.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        simp [hne _ (hθ x.1 x.2)])⟩,
      hζc.domRestrict.subtype_mk _⟩
  -- the angle near the knot
  have hslit : ∀ a : ℝ, (1 : ℂ) - k * Complex.exp (a * Complex.I) ∈ Complex.slitPlane := fun a =>
    Or.inl (by
      have h := Real.abs_cos_le_one a
      have h' : |k * Real.cos a| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg k) h).trans_lt hk
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
      linarith [(abs_lt.1 h').2])
  set g : ℝ → ℝ := fun a => -a + π + Complex.arg (1 - k * Complex.exp (a * Complex.I))
  refine ⟨Φ, g, ?_, fun a => ?_, fun t w hw hK a ha => ?_, fun x hx hpos => ?_⟩
  · exact (by fun_prop : Continuous fun a : ℝ => -a + π).add (continuous_iff_continuousAt.2
      fun a => (Complex.continuousAt_arg (hslit a)).comp
        (f := fun a : ℝ => (1 : ℂ) - k * Complex.exp (a * Complex.I))
        (by fun_prop : Continuous fun a : ℝ =>
          (1 : ℂ) - k * Complex.exp (a * Complex.I)).continuousAt)
  · have : Complex.exp ((a + 2 * π : ℝ) * Complex.I) = Complex.exp (a * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [g, this]
    ring
  · have hw0 : w ≠ 0 := fun h0 => by
      subst h0
      rw [T.core] at hK
      exact hK ⟨Circle.exp t, _root_.Knot.Link.toCircle_exp L 0 t⟩
    have hneg : E.height (T.toFun 0 (t, w)) < 0 := by
      rw [hT, hX.height_tube _ _ (by rw [Complex.norm_conj]; linarith), Complex.norm_conj]
      nlinarith [norm_nonneg w]
    have hθv : θ (T.toFun 0 (t, w)) = Complex.exp ((-a : ℝ) * Complex.I) := by
      simp only [θ, if_neg (not_le.2 hneg)]
      rw [show e.symm (T.toFun 0 (t, w)) = (Circle.exp (-t), conj w) by
        rw [hT]; exact hef _]
      have h2 : conj w = (‖w‖ : ℂ) * Complex.exp ((-a : ℝ) * Complex.I) := by
        conv_lhs => rw [ha]
        simp [← Complex.exp_conj]
      have hρ : ((ρ (conj w) : Icc (0 : ℝ) 1) : ℝ) = 0 := by
        simp only [ρ, Complex.norm_conj]
        rw [projIcc_of_le_left _ (by linarith)]
      have hi : ∀ y, (m 0).symm y = y := fun y => by
        conv_lhs => rw [← hm₀ y, (m 0).symm_apply_apply]
      simp only [Complex.norm_conj]
      rw [hρ, hi, h2, mul_div_cancel_left₀ _ (by simpa using hw0)]
      exact (hX.angle_tube _ _ (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num)
        (by rw [Complex.norm_exp_ofReal_mul_I]; norm_num)).trans
          (by rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one])
    refine Subtype.ext ?_
    change ((k : ℂ) - θ (T.toFun 0 (t, w))) / (‖(k : ℂ) - θ (T.toFun 0 (t, w))‖ : ℂ) = _
    rw [hθv]
    have e1 : (k : ℂ) - Complex.exp ((-a : ℝ) * Complex.I) =
        Complex.exp ((-a + π : ℝ) * Complex.I) * (1 - k * Complex.exp (a * Complex.I)) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_mul, Complex.exp_neg]
      field_simp
      ring
    rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc, Circle.coe_exp]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 - (k : ℂ) * Complex.exp (a * Complex.I))]
    have hne' := Complex.slitPlane_ne_zero (hslit a)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm,
      mul_div_cancel_left₀ _ (by simpa using hne'), ← Complex.exp_add, ← add_mul]
    simp [g]
  · set v := φ ((m 1).symm x)
    have hv : ‖v‖ = 1 := hX.isSheet.norm_eq_one _ ((hsurj 1 (right_mem_Icc.2 zero_le_one) x).2 hpos)
    have hv2 : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
    have hΦ : (Φ ⟨x, hx⟩ : ℂ) = ((k : ℂ) - v) / (‖(k : ℂ) - v‖ : ℂ) := by
      change ((k : ℂ) - θ x) / (‖(k : ℂ) - θ x‖ : ℂ) = _
      simp only [θ, if_pos hpos, v]
    have hn : 0 < ‖(k : ℂ) - v‖ := norm_pos_iff.2 (hne v hv)
    have hs := Real.sin_pos_of_pos_of_lt_pi hc.1 hc.2
    have hre : (Φ ⟨x, hx⟩ : ℂ).re = (k - v.re) / ‖(k : ℂ) - v‖ := by
      rw [hΦ, Complex.div_ofReal_re]
      simp
    have him : (Φ ⟨x, hx⟩ : ℂ).im = -v.im / ‖(k : ℂ) - v‖ := by
      rw [hΦ, Complex.div_ofReal_im]
      simp
    have key : v.re = k → ‖(k : ℂ) - v‖ = Real.sin c ∧ v.im * v.im = Real.sin c * Real.sin c :=
      fun h => by
        have h2 : v.im * v.im = Real.sin c * Real.sin c := by
          rw [h] at hv2
          nlinarith [Real.sin_sq_add_cos_sq c]
        refine ⟨?_, h2⟩
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [h, h2, Real.sqrt_mul_self hs.le]
    have hexp : ∀ d : ℝ, v = Complex.exp (d * Complex.I) ↔
        v.re = Real.cos d ∧ v.im = Real.sin d := fun d => by
      simp [Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp c, Complex.ext_iff, hre, him]
      constructor
      · rintro ⟨h1, h2⟩
        have h : v.re = k := by
          simp [hn.ne', sub_eq_zero] at h1
          exact h1.symm
        rw [(key h).1, Complex.neg_im, Complex.I_im, div_eq_iff hs.ne'] at h2
        exact ⟨h, by linarith⟩
      · rintro ⟨h1, h2⟩
        rw [(key h1).1, h1, h2]
        simp [k, hs.ne']
    · rw [show (-c : ℂ) = ((-c : ℝ) : ℂ) by simp, hexp (-c), Real.cos_neg, Real.sin_neg,
        Complex.ext_iff, hre, him]
      constructor
      · rintro ⟨h1, h2⟩
        have h : v.re = k := by
          simp [hn.ne', sub_eq_zero] at h1
          exact h1.symm
        rw [(key h).1, Complex.I_im, div_eq_iff hs.ne'] at h2
        exact ⟨h, by linarith⟩
      · rintro ⟨h1, h2⟩
        rw [(key h1).1, h1, h2]
        simp [k, hs.ne']
    · rw [hre, div_neg_iff]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h hn.not_gt
        · linarith
      · exact fun h => Or.inr ⟨by linarith, hn⟩

end IsSurfaceExterior

end FurtherProofs.RationalSurgery.Canon.Sutured

end
