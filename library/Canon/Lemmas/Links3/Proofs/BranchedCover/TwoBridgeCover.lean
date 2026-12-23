/-
The double covers of the ball and the involution of the lens space in the proofs on two-bridge links
are the official ones.
-/
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.Links3.BranchedCover.SolidTorusMap
import Canon.Lemmas.TwoBridgeCover.LensTube
import Canon.Lemmas.TwoBridgeCover.Shell
import Canon.Published3.BranchedCover.LensSpaceInvolution
import Canon.Published3.BranchedCover.TrivialTangle

/-!
# The double branched covers of two-bridge links

The proofs on two-bridge links use an explicit map of the torus onto the sphere, two chords of the
ball, and maps of the solid torus onto the ball with prescribed fibres.  They agree with the
official pillowcase maps, trivial tangles and double branched coverings.

## Main results

* `Published3.Links.TwoBridgeCover.solidTorusInvolution_eq`: the involution of the solid torus.
* `Published3.Links.TwoBridgeCover.isPillowcaseMap_iff`: the pillowcase maps.
* `Published3.Links.TwoBridgeCover.exists_isTrivial`: the two chords are a trivial tangle.
* `Published3.Links.TwoBridgeCover.isBallCover_iff`: the double coverings of the ball.
* `Published3.Links.TwoBridgeCover.lensSpaceInvolution_eq`: the involution of the lens space.
-/

open Metric Set Topology
open Knot.TwoBridgeCover

namespace Published3.Links.TwoBridgeCover

/-- The involution of the solid torus in the proofs is complex conjugation in both factors. -/
theorem solidTorusInvolution_eq : ⇑solidTorusInvolution = Knot.TwoBridgeCover.flip := rfl

/-- The involution of the lens space in the proofs is the one that complex conjugation induces. -/
theorem lensSpaceInvolution_eq (n : ℕ) (m : ℤ) : ⇑(lensSpaceInvolution n m) = lensConj n m := by
  refine funext (Quotient.ind fun x => ?_)
  rfl

/-- The explicit map of the torus onto the sphere is a pillowcase map. -/
theorem isPillowcaseMap_pillow : IsPillowcaseMap pillow :=
  ⟨continuous_pillow.isClosedMap.isQuotientMap continuous_pillow pillow_surjective, pillow_eq_iff⟩

/-- The pillowcase maps are the explicit map of the torus onto the sphere, followed by a
homeomorphism. -/
theorem isPillowcaseMap_iff {S : Type*} [TopologicalSpace S] (p : Circle × Circle → S) :
    IsPillowcaseMap p ↔
      ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S, ∀ x, e (pillow x) = p x := by
  obtain ⟨hq, hfib⟩ := isPillowcaseMap_pillow
  constructor
  · rintro ⟨hp, hpf⟩
    have hfac : Function.FactorsThrough (⟨p, hp.continuous⟩ : C(_, S))
        (⟨pillow, continuous_pillow⟩ : C(_, _)) := fun x y hxy => (hpf x y).2 ((hfib x y).1 hxy)
    let f := IsQuotientMap.lift (f := ⟨pillow, continuous_pillow⟩) hq _ hfac
    have hf (x) : f (pillow x) = p x := DFunLike.congr_fun (hq.lift_comp _ hfac) x
    have hfq : IsQuotientMap f := by
      refine IsQuotientMap.of_comp hq.continuous f.continuous ?_
      rwa [show f ∘ pillow = p from funext hf]
    have hfi : Function.Injective f := by
      intro a b hab
      obtain ⟨x, rfl⟩ := hq.surjective a
      obtain ⟨y, rfl⟩ := hq.surjective b
      rw [hf, hf] at hab
      exact (hfib x y).2 ((hpf x y).1 hab)
    exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hfq, hfi⟩).homeomorph, hf⟩
  · rintro ⟨e, he⟩
    have hp : p = e ∘ pillow := funext fun x => (he x).symm
    subst hp
    exact ⟨e.isQuotientMap.comp hq, fun x y => by simp [hfib]⟩

/-- The two chords of the ball in the proofs form a trivial tangle of two strings. -/
theorem exists_isTrivial : ∃ T : Knot.BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1,
    T.IsTrivial ∧ T.arcs = 2 ∧ T.carrier = chords := by
  refine ⟨BranchedCover.chordPair, BranchedCover.isTrivial_chordPair, rfl, ?_⟩
  ext v
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hc (ε t : ℝ) : BranchedCover.chordCurve ε t =
      Knot.BallCurve.vec ((2 * t - 1) / √2) (ε / √2) 0 := by
    rw [BranchedCover.chordCurve, Knot.BallCurve.smul_vec]
    simp [div_eq_inv_mul]
  rw [BranchedCover.mem_carrier_chordPair]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    have hi := BranchedCover.chordSign_sq i
    rw [hc]
    refine ⟨by simp, by simp [div_pow, hi, h2], ?_⟩
    simp only [Knot.BallCurve.vec_apply_zero, div_pow, h2]
    nlinarith [ht.1, ht.2]
  · rintro ⟨hv2, hv1, hv0⟩
    have h3 : (v 1 * √2) ^ 2 = 1 := by rw [mul_pow, hv1, h2]; norm_num
    have h4 : |v 0 * √2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, mul_pow, h2]
      linarith
    obtain ⟨i, hi⟩ : ∃ i, BranchedCover.chordSign i = v 1 * √2 := by
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h3) with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
    rw [abs_le] at h4
    refine ⟨i, (v 0 * √2 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    refine Eq.trans ?_ (Knot.BallCurve.eq_vec v).symm
    rw [hc, hi, Knot.BallCurve.vec_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, mul_div_cancel_right₀ _ h0.ne']
    · rw [mul_div_cancel_right₀ _ h0.ne']
    · exact hv2.symm

/-- The chords form a closed set. -/
theorem isClosed_chords : IsClosed chords := by
  have h (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  exact (isClosed_eq (h 2) continuous_const).inter
    ((isClosed_eq ((h 1).pow 2) continuous_const).inter
      (isClosed_le ((h 0).pow 2) continuous_const))

/-- A point of the boundary torus of the solid torus is given by its two angles. -/
theorem exists_boundary_eq {x : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ = 1) :
    ∃ a b, boundary a b = x :=
  ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, x.2, rfl⟩

/-- Complex conjugation inverts the two angles of a point of the boundary torus. -/
theorem flip_boundary (a b : Circle) : Knot.TwoBridgeCover.flip (boundary a b) = boundary a⁻¹ b⁻¹ :=
  Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj a).symm) rfl

/-- Different pairs of angles give different points of the boundary torus. -/
theorem boundary_inj {a b c d : Circle} : boundary a b = boundary c d ↔ a = c ∧ b = d := by
  rw [Prod.ext_iff, Subtype.ext_iff]
  exact and_congr Circle.coe_inj Iff.rfl

variable {T : Knot.BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {P : C(closedBall (0 : ℂ) 1 × Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  {h : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- A map of the solid torus onto the ball with the orbits of complex conjugation as fibres is a
double covering branched along the two chords. -/
theorem isSolidTorusCover_of_isBallCover (hT : T.carrier = chords)
    (hP : IsBallCover (fun x => (P x : EuclideanSpace ℝ (Fin 3))) h) : IsSolidTorusCover T h P := by
  have hPq : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous fun y => by
    obtain ⟨x, hx⟩ := hP.exists_eq y (mem_closedBall_zero_iff.1 y.2)
    exact ⟨x, Subtype.ext hx⟩
  have hfib (x y) : P x = P y ↔ y = x ∨ y = Knot.TwoBridgeCover.flip x := by
    rw [Subtype.ext_iff]
    exact hP.eq_iff x y
  have hlt (x) : ‖(P x : EuclideanSpace ℝ (Fin 3))‖ < 1 ↔ ‖(x.1 : ℂ)‖ < 1 := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, hP.norm_eq_one_iff x]
    exact and_congr_left fun _ => iff_of_true (hP.norm_le x) (mem_closedBall_zero_iff.1 x.1.2)
  refine ⟨⟨?_, fun x y => ?_⟩, hP.apply_boundary, fun x => (hlt x).2, ?_⟩
  · have hc : Continuous h := by
      refine continuous_induced_rng.2 ((hP.continuous.comp continuous_boundary).congr fun x => ?_)
      exact hP.apply_boundary x.1 x.2
    refine hc.isClosedMap.isQuotientMap hc fun y => ?_
    obtain ⟨x, hx⟩ := hP.exists_eq y (mem_sphere_zero_iff_norm.1 y.2).le
    obtain ⟨a, b, rfl⟩ := exists_boundary_eq ((hP.norm_eq_one_iff x).1
      (hx.symm ▸ mem_sphere_zero_iff_norm.1 y.2))
    exact ⟨(a, b), Subtype.ext ((hP.apply_boundary a b).symm.trans hx)⟩
  · rw [Subtype.ext_iff, ← hP.apply_boundary x.1 x.2, ← hP.apply_boundary y.1 y.2, hP.eq_iff,
      flip_boundary, boundary_inj, boundary_inj, Prod.ext_iff, Prod.ext_iff]
    rfl
  · have key := BranchedCover.isDoubleBranchedCover_restrictPreimage_of_conj
      (τ := Knot.TwoBridgeCover.flip) (fun x => ⟨rfl, rfl⟩) hPq hfib
      (S := {y | ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1})
      (isOpen_lt (by fun_prop) continuous_const) hlt
    convert key using 1
    ext y
    rw [mem_ofPred_eq, hT, ← hP.image_fixed]
    exact exists_congr fun x => and_congr_right fun _ => Subtype.ext_iff.symm

/-- A double covering of the ball that complex conjugation preserves sends the fixed points inside
the solid torus to the tangle. -/
theorem apply_mem_of_flip_eq (hP : IsSolidTorusCover T h P)
    (hinv : ∀ x, P (Knot.TwoBridgeCover.flip x) = P x) {x : closedBall (0 : ℂ) 1 × Circle}
    (hx : ‖(x.1 : ℂ)‖ < 1) (hfix : Knot.TwoBridgeCover.flip x = x) :
    (P x : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier := by
  by_contra hxT
  set S := {y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖(y : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hcov : IsCoveringMapOn (S.restrictPreimage P)
      {y | (y : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier}ᶜ :=
    fun y hy => (hP.isDoubleBranchedCover.1 y hy).to_isEvenlyCovered_preimage
  obtain ⟨e, hxe, he⟩ := hcov.isLocalHomeomorphOn ⟨x, hP.norm_lt_one x hx⟩ hxT
  -- move the point along the circle
  let c : ℝ → P ⁻¹' S := fun s => ⟨(x.1, x.2 * Circle.exp s), hP.norm_lt_one _ hx⟩
  let c' : ℝ → P ⁻¹' S := fun s => ⟨Knot.TwoBridgeCover.flip (c s), by
    rw [mem_preimage, hinv]
    exact (c s).2⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hc' : Continuous c' := by
    refine Continuous.subtype_mk (solidTorusInvolution.continuous.comp ?_) _
    exact continuous_subtype_val.comp hc
  have hc0 : c 0 = ⟨x, hP.norm_lt_one x hx⟩ := Subtype.ext (Prod.ext rfl (by simp [c]))
  have hc0' : c' 0 = ⟨x, hP.norm_lt_one x hx⟩ :=
    Subtype.ext ((congrArg (fun y => Knot.TwoBridgeCover.flip y.1) hc0).trans hfix)
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ e.source :=
    hc.continuousAt.preimage_mem_nhds (hc0 ▸ e.open_source.mem_nhds hxe)
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), c' s ∈ e.source :=
    hc'.continuousAt.preimage_mem_nhds (hc0' ▸ e.open_source.mem_nhds hxe)
  obtain ⟨s, ⟨h1, h2⟩, h0, h3⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have h4 : c' s = c s := by
    refine e.injOn h2 h1 ?_
    rw [← he]
    exact Subtype.ext (hinv _)
  have h5 := ((flip_eq_self_iff _).1 (congrArg Subtype.val h4)).2
  have h6 := ((flip_eq_self_iff x).1 hfix).2
  have h7 := circle_re_sq_add_im_sq x.2
  have h8 := Real.sin_pos_of_pos_of_lt_pi h0 (h3.trans (one_lt_two.trans_le Real.two_le_pi))
  have h9 : (x.2 : ℂ).re * Real.sin s = 0 := by
    simpa [c, h6, Complex.mul_im, Complex.exp_ofReal_mul_I_im] using h5
  rcases mul_eq_zero.1 h9 with h | h
  · simp [h, h6] at h7
  · exact h8.ne' h

/-- A double covering of the ball branched along the two chords that complex conjugation preserves
has the orbits of complex conjugation as fibres. -/
theorem isBallCover_of_isSolidTorusCover (hT : T.carrier = chords) (hP : IsSolidTorusCover T h P)
    (hinv : ∀ x, P (Knot.TwoBridgeCover.flip x) = P x) :
    IsBallCover (fun x => (P x : EuclideanSpace ℝ (Fin 3))) h := by
  have hnorm (x) : ‖(P x : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ ‖(x.1 : ℂ)‖ = 1 := by
    constructor
    · intro hx
      by_contra hne
      exact (hP.norm_lt_one x (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.1.2) hne)).ne hx
    · intro hx
      obtain ⟨a, b, rfl⟩ := exists_boundary_eq hx
      exact (congrArg norm (hP.apply_boundary a b)).trans (mem_sphere_zero_iff_norm.1 (h (a, b)).2)
  have hlt (x) : ‖(P x : EuclideanSpace ℝ (Fin 3))‖ < 1 ↔ ‖(x.1 : ℂ)‖ < 1 := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, hnorm x]
    exact and_congr_left fun _ =>
      iff_of_true (mem_closedBall_zero_iff.1 (P x).2) (mem_closedBall_zero_iff.1 x.1.2)
  refine ⟨continuous_subtype_val.comp P.continuous, fun x y => ⟨fun hxy => ?_, ?_⟩,
    fun x => mem_closedBall_zero_iff.1 (P x).2, fun q hq => ?_, hnorm, hP.apply_boundary, ?_⟩
  · replace hxy : P x = P y := Subtype.ext hxy
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 x.1.2) with hx | hx
    · have hy : ‖(y.1 : ℂ)‖ = 1 := (hnorm y).1 (hxy ▸ (hnorm x).2 hx)
      obtain ⟨a, b, rfl⟩ := exists_boundary_eq hx
      obtain ⟨c, d, rfl⟩ := exists_boundary_eq hy
      rw [flip_boundary, boundary_inj, boundary_inj]
      refine ((hP.isPillowcaseMap.2 (a, b) (c, d)).1 (Subtype.ext ?_)).imp
        Prod.ext_iff.1 Prod.ext_iff.1
      exact (hP.apply_boundary a b).symm.trans
        ((congrArg Subtype.val hxy).trans (hP.apply_boundary c d))
    · have hx' := hP.norm_lt_one x hx
      have hy' : ‖(P y : EuclideanSpace ℝ (Fin 3))‖ < 1 := hxy ▸ hx'
      by_cases hxT : (P x : EuclideanSpace ℝ (Fin 3)) ∈ T.carrier
      · obtain ⟨z, -, hz⟩ :=
          BranchedCover.existsUnique_of_mem hP.isDoubleBranchedCover (b := ⟨P x, hx'⟩) hxT
        exact Or.inl (congrArg Subtype.val ((hz ⟨y, hy'⟩ (Subtype.ext hxy.symm)).trans
          (hz ⟨x, hx'⟩ rfl).symm))
      · by_contra! hne
        have hfx : Knot.TwoBridgeCover.flip x ≠ x :=
          fun hf => hxT (apply_mem_of_flip_eq hP hinv hx hf)
        let e := (hP.isDoubleBranchedCover.1 ⟨P x, hx'⟩ hxT).fiberHomeomorph
        have key : ∀ i j k : Fin 2, i ≠ j → i ≠ k → j = k := by decide
        have hf' : ‖(P (Knot.TwoBridgeCover.flip x) : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
          (hinv x).symm ▸ hx'
        have h1 := key (e.symm ⟨⟨x, hx'⟩, rfl⟩) (e.symm ⟨⟨y, hy'⟩, Subtype.ext hxy.symm⟩)
          (e.symm ⟨⟨Knot.TwoBridgeCover.flip x, hf'⟩, Subtype.ext (hinv x)⟩)
          (e.symm.injective.ne fun h => hne.1 (congrArg (fun z => z.1.1) h).symm)
          (e.symm.injective.ne fun h => hfx (congrArg (fun z => z.1.1) h).symm)
        exact hne.2 (congrArg (fun z => z.1.1) (e.symm.injective h1))
  · rintro (rfl | rfl)
    · rfl
    · exact congrArg Subtype.val (hinv x).symm
  · rcases hq.eq_or_lt with hq | hq
    · obtain ⟨x, hx⟩ := hP.isPillowcaseMap.1.surjective ⟨q, mem_sphere_zero_iff_norm.2 hq⟩
      exact ⟨boundary x.1 x.2, (hP.apply_boundary x.1 x.2).trans (congrArg Subtype.val hx)⟩
    · by_cases hqT : q ∈ T.carrier
      · obtain ⟨z, hz, -⟩ := BranchedCover.existsUnique_of_mem hP.isDoubleBranchedCover
          (b := ⟨⟨q, mem_closedBall_zero_iff.2 hq.le⟩, hq⟩) hqT
        exact ⟨z, congrArg (fun y => (y.1 : EuclideanSpace ℝ (Fin 3))) hz⟩
      · obtain ⟨z, hz⟩ := (hP.isDoubleBranchedCover.1
          ⟨⟨q, mem_closedBall_zero_iff.2 hq.le⟩, hq⟩ hqT).fiberHomeomorph 0
        exact ⟨z, congrArg (fun y => (y.1 : EuclideanSpace ℝ (Fin 3))) hz⟩
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 x.1.2) with h1 | h1
      · obtain ⟨a, b, rfl⟩ := exists_boundary_eq h1
        have hc : Continuous fun r => (P (radialPoint r (a, b)) : EuclideanSpace ℝ (Fin 3)) :=
          continuous_subtype_val.comp (P.continuous.comp
            (continuous_radialPoint.comp (continuous_id.prodMk continuous_const)))
        have hb : radialPoint 1 (a, b) = boundary a b :=
          Prod.ext (Subtype.ext (by simp [radialPoint, boundary])) rfl
        rw [← hb]
        refine isClosed_chords.mem_of_tendsto
          ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
        rw [← hT]
        refine apply_mem_of_flip_eq hP hinv ?_ ?_
        · rw [norm_radialPoint (Ioo_subset_Icc_self hr)]
          exact hr.2
        · rw [mem_ofPred_eq, flip_boundary, boundary_inj] at hx
          rw [flip_radialPoint, hx.1, hx.2]
      · exact hT ▸ apply_mem_of_flip_eq hP hinv h1 hx
    · have hcl : IsClosed ((fun x => (P x : EuclideanSpace ℝ (Fin 3))) ''
          {x | Knot.TwoBridgeCover.flip x = x}) :=
        ((isClosed_eq solidTorusInvolution.continuous continuous_id).isCompact.image
          (continuous_subtype_val.comp P.continuous)).isClosed
      have hc : Continuous fun r : ℝ => Knot.TwoBridgeCover.vec (r * q 0) (q 1) (q 2) := by fun_prop
      have h1 : Knot.TwoBridgeCover.vec (1 * q 0) (q 1) (q 2) = q := by
        rw [one_mul]
        exact (Knot.TwoBridgeCover.eq_vec q).symm
      rw [← h1]
      refine hcl.mem_of_tendsto ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      obtain ⟨hq2, hq1, hq0⟩ := hq
      have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
      have hlt' : ‖Knot.TwoBridgeCover.vec (r * q 0) (q 1) (q 2)‖ < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_eq]
        simp only [vec_apply_zero, vec_apply_one, vec_apply_two, hq2, hq1, mul_pow]
        nlinarith
      have hmem : Knot.TwoBridgeCover.vec (r * q 0) (q 1) (q 2) ∈ T.carrier := by
        rw [hT]
        refine ⟨hq2, hq1, ?_⟩
        rw [vec_apply_zero, mul_pow]
        nlinarith
      obtain ⟨z, hz, huniq⟩ := BranchedCover.existsUnique_of_mem hP.isDoubleBranchedCover
        (b := ⟨⟨_, mem_closedBall_zero_iff.2 hlt'.le⟩, hlt'⟩) hmem
      have hz' : ‖(P (Knot.TwoBridgeCover.flip z) : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
        (hinv z).symm ▸ z.2
      refine ⟨z, ?_, congrArg (fun y => (y.1 : EuclideanSpace ℝ (Fin 3))) hz⟩
      exact congrArg Subtype.val (huniq ⟨Knot.TwoBridgeCover.flip z, hz'⟩
        ((Subtype.ext (hinv z)).trans hz))

/-- **The ball covers in the proofs** are the double coverings of the ball by the solid torus,
branched along the two chords, that complex conjugation preserves. -/
theorem isBallCover_iff (hT : T.carrier = chords) :
    IsBallCover (fun x => (P x : EuclideanSpace ℝ (Fin 3))) h ↔
      (∀ x, P (solidTorusInvolution x) = P x) ∧ IsSolidTorusCover T h P :=
  ⟨fun hP => ⟨fun x => Subtype.ext
      ((hP.eq_iff _ _).2 (Or.inr (solidTorusInvolution.left_inv x).symm)),
    isSolidTorusCover_of_isBallCover hT hP⟩,
    fun hP => isBallCover_of_isSolidTorusCover hT hP.2 hP.1⟩

end Published3.Links.TwoBridgeCover
