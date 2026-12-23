/-
The parallels of a tube of a knot act on the skein module of the complement as longitudes.
-/
import Canon.Lemmas.Skein.PeripheralAction.Existence
import Canon.Lemmas.Skein.SurgeryFilling.Collar
import Canon.Lemmas.Skein.TorusLinkClass

/-!
# The parallel of a tube is a longitude

The annulus ruled by the radii of a tube of a knot, between two parallels, is the vertical annulus
over a curve of slope `(j, 1)` in the collar of a zero-framed tube, for some integer `j`.  So its
union with a framed link off the tube is the value at that link of the threaded curve `(j, 1)`.

## Main results

* `Skein.exists_isZeroFramed_isCollarOfEnd`: a tube can be turned, and reflected, into a
  zero-framed one whose collar is compatible with the orientations.
* `Skein.IsKnotPeripheralAction.exists_mk_union_ruled`: the parallel of a tube is a longitude.
-/

open scoped Manifold ComplexConjugate
open Set Metric

noncomputable section

namespace Skein

/-- The discs of a tube of a knot can be turned, some number of times along the knot, and
reflected so that the tube becomes zero-framed and its collar compatible with the orientations. -/
theorem exists_isZeroFramed_isCollarOfEnd
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K) :
    ∃ (T' : Knot.Tube K) (j : ℤ), T'.IsZeroFramed ∧
      IsCollarOfEnd Surface.torusOrientation
        ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T') ∧
      (∀ s r : ℝ, T' 0 (s, r * Complex.exp ((j * s : ℝ) * Complex.I)) = T 0 (s, r)) ∧
      ∀ s w, ∃ w', ‖w'‖ = ‖w‖ ∧ T' 0 (s, w) = T 0 (s, w') := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, hk⟩ := T.exists_twist_abelianization_parallel_eq_one
  obtain ⟨c, hc⟩ := (T.twist k).exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set N := (T.twist k).conjOn c
  have hN : N.IsZeroFramed := fun i =>
    hk i _ (N.parallelLoop i) fun s => (T.twist k).conjOn_apply_one c i _
  have hv (s : ℝ) (w : ℂ) : N.conj 0 (s, w) =
      T 0 (s, Complex.exp (k 0 * s * Complex.I) * if c 0 then w else conj w) := by
    rw [Knot.Tube.conj_apply, Knot.Tube.conjOn_apply]
    cases c 0 <;> simp [Knot.Tube.discConjIf, Knot.Tube.twist_apply]
  refine ⟨N.conj, if c 0 then -k 0 else k 0, (Knot.Tube.isZeroFramed_conj_iff N).2 hN,
    Knot.Tube.isCollarOfEnd_tubeCollar_conj N hc, fun s r => ?_, fun s w => ⟨_, ?_, hv s w⟩⟩
  · rw [hv]
    cases c 0
    · simp [← Complex.exp_conj, mul_left_comm _ (r : ℂ), ← Complex.exp_add]
    · simp [mul_left_comm _ (r : ℂ), ← Complex.exp_add]
  · have : ‖Complex.exp (k 0 * s * Complex.I)‖ = 1 := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    cases c 0 <;> simp [this]

/-- **The parallel of a tube is a longitude.**  For each tube of a knot there is an integer `j`
such that adding, to a framed link off the tube, the annulus ruled by the radii of the tube between
two parallels is the action of the threaded curve `(j, 1)` of the boundary torus. -/
theorem IsKnotPeripheralAction.exists_mk_union_ruled {R : Type*} [CommRing R] {A : Rˣ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[R] Module.End R (KnotSkeinModule K R A)}
    (hρ : IsKnotPeripheralAction K A ρ) (T : Knot.Tube K) :
    ∃ j : ℤ, ∀ (X L : FramedLink (𝓡 3) K.complement) (a b c : ℝ), 0 < a → a < b → b < c →
      Disjoint (Subtype.val '' (X : Set K.complement)) (T 0 '' (univ ×ˢ ball (0 : ℂ) c)) →
      Subtype.val '' (L : Set K.complement) = Subtype.val '' (X : Set K.complement) ∪
        (fun p : ℝ × ℝ => T 0 (p.1, (p.2 : ℂ))) '' (univ ×ˢ Icc a b) →
      (SkeinModule.mk _ R A L : KnotSkeinModule K R A) =
        ρ (QuantumTorus.threaded A detForm (j, 1)) (SkeinModule.mk _ R A X) := by
  obtain ⟨T', j, hT', h, hj, hw⟩ := exists_isZeroFramed_isCollarOfEnd T
  refine ⟨j, fun X L a b c ha hab hbc hX hL => ?_⟩
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hbc' : 0 < Real.log c - Real.log b := sub_pos.2 (Real.log_lt_log hb hbc)
  have hab' : Real.log c - Real.log b < Real.log c - Real.log a :=
    sub_lt_sub_left (Real.log_lt_log ha hab) _
  have hcop : IsCoprime j 1 := isCoprime_one_right
  have e : peripheralAction h R A (QuantumTorus.threaded A detForm (j, 1)) =
      collarAction h R A (torusThreaded R A (j, 1)) := by
    show collarAction h R A ((torusIdentification R A).symm _) = _
    rw [← torusIdentification_torusThreaded, AlgEquiv.symm_apply_apply]
  have hoff : Disjoint (tubeCollar T' '' {p | p.2 ∈ Ioi (-Real.log c)}) (X : Set K.complement) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hpX
    obtain ⟨w, hw, hpw⟩ := hw (Complex.arg p.1.2) ((Real.exp (-p.2) : ℂ) * p.1.1)
    refine disjoint_left.1 hX ⟨_, hpX, rfl⟩ ⟨_, ⟨mem_univ _, ?_⟩, hpw.symm⟩
    rw [mem_ball_zero_iff, hw, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.lt_log_iff_exp_lt hc]
    exact neg_lt.1 hp
  obtain ⟨M, hM, hv⟩ := h.exists_collarAction_mk_level R A (le_max_left 1 (1 - Real.log c))
    (FramedLink.ofSet _ (torusCurve j 1 ×ˢ Icc (Real.log (Real.log c - Real.log b))
      (Real.log (Real.log c - Real.log a)))) (L₂ := X) (hoff.mono_left (image_mono fun p hp => by
        have := (le_max_right 1 (1 - Real.log c)).trans hp
        show -Real.log c < p.2
        linarith))
  rw [hρ.unique ⟨T', hT', h, rfl⟩, e, ← mk_ofSet_torusCurve_prod_Icc R A hcop
    (Real.log_lt_log hbc' hab'), hv]
  refine (Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (Collar.contDiff_lift_add _) (Collar.contDiff_lift_add (-1 - Real.log c))
    (Collar.deriv_lift_add_pos _) (Collar.deriv_lift_add_pos _) (fun u t => ?_) hoff _ hM ?_).symm
  · have h1 := Collar.one_lt_lift t
    have h2 := Height.lt_mix (h₀ := fun t => Collar.lift t + max 1 (1 - Real.log c))
      (h₁ := fun t => Collar.lift t + (-1 - Real.log c)) (a := -Real.log c) (b := -Real.log c)
      (t := t) (by linarith [le_max_right 1 (1 - Real.log c)]) (by linarith) u
    show -Real.log c < _
    linarith
  · have key (s t : ℝ) : (tubeCollar T' ((Circle.exp s ^ j, Circle.exp s ^ (1 : ℤ)),
        Collar.lift t + (-1 - Real.log c)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (s, (Real.exp (Real.log c - Real.exp t) : ℝ)) := by
      rw [zpow_one, ← Circle.exp_intCast_mul, coe_tubeCollar_exp, ← hj, Collar.lift]
      ring_nf
    apply Subtype.val_injective.image_injective
    rw [hL, union_comm, image_union, image_image, coe_ofSet_torusCurve_prod_Icc hcop
      (Real.log_lt_log hbc' hab')]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨s, r⟩, ⟨-, har, hrb⟩, rfl⟩
      have hr : 0 < r := ha.trans_le har
      have hrb' := Real.log_le_log hr hrb
      have har' := Real.log_le_log ha har
      refine ⟨((_, _), Real.log (Real.log c - Real.log r)), ⟨⟨Circle.exp s, rfl⟩,
        Real.log_le_log hbc' (by linarith), Real.log_le_log (by linarith) (by linarith)⟩,
        (key s _).trans ?_⟩
      rw [Real.exp_log (by linarith), sub_sub_cancel, Real.exp_log hr]
    · rintro ⟨⟨_, t⟩, ⟨⟨z, rfl⟩, hbt, hta⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      rw [Real.log_le_iff_le_exp hbc'] at hbt
      rw [Real.le_log_iff_exp_le (hbc'.trans hab')] at hta
      refine ⟨(s, Real.exp (Real.log c - Real.exp t)), ⟨mem_univ _, ?_, ?_⟩, (key s t).symm⟩
      · rw [← Real.log_le_iff_le_exp ha]
        linarith
      · rw [← Real.le_log_iff_exp_le hb]
        linarith

end Skein
