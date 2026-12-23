import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Cables

`Knot.IsCable` relates oriented knots of the 3-sphere, `Canon.Knot.IsCable` knots of space. The
second one reads the cable off a solid torus and forgets the direction in which the cable runs. So
a knot of space is a cable of another one exactly when the knots of the 3-sphere that they represent
are in the relation `Knot.IsCable`, the cable being reversed if need be.

The two solid tori are those of the tubes of the companion. The point is that a tube that preserves
orientation topologically does so smoothly: otherwise its composite with the complex conjugation of
the disc would preserve orientation as well.

## Main results

* `Published.Links.Cable.isCable_iff`: the two relations agree up to the direction of the cable.
* `Published.Links.Cable.isCable_iff_exists`: the same for the images of the knots in the 3-sphere.
* `Published.Links.Cable.isOrientationPreservingTube_solidTorus_iff`: the two senses in which a tube
  preserves orientation agree.
-/

open Set Metric Knot Filter Topology
open scoped Manifold ContDiff

namespace Published.Links.Cable

section Orientation

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of space. -/
private noncomputable def flip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.toContinuousLinearEquiv <|
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
      if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem flip_apply (u : EuclideanSpace ℝ (Fin 3)) : flip u = !₂[u 0, u 1, -u 2] := by
  ext i
  fin_cases i <;> simp [flip]

private theorem det_flip :
    (flip : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det < 0 := by
  have h : (flip : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det =
      (Matrix.diagonal ![1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    change LinearMap.det _ = _
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, flip_apply, Matrix.diagonal]
  rw [h, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

private theorem continuous_solidTorusCoord : Continuous Canon.solidTorusCoord := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 3) => (⟨v 1, v 2⟩ : ℂ) := by
    have e : (fun v : EuclideanSpace ℝ (Fin 3) => (⟨v 1, v 2⟩ : ℂ)) =
        fun v => Complex.equivRealProdCLM.symm (v 1, v 2) := by
      funext v
      apply Complex.ext <;> simp
    rw [e]
    fun_prop
  exact (Circle.exp.continuous.comp (by fun_prop)).prodMk h

/-- A solid torus of the 3-sphere and its composite with the complex conjugation of the disc do not
both preserve orientation. -/
theorem not_isOrientationPreservingTube_conj {τ τ' : Canon.SolidTorus → Canon.SphereThree}
    (h : Canon.IsOrientationPreservingTube τ) (hτ : ∀ p q : Canon.SolidTorus, p.1 = q.1 →
      (q.2 : ℂ) = starRingEnd ℂ p.2 → τ' p = τ q) :
    ¬ Canon.IsOrientationPreservingTube τ' := by
  rintro ⟨f', -, hfτ', ho'⟩
  obtain ⟨f, hf, hfτ, ho⟩ := h
  -- a point of the core that is not sent to the pole
  obtain ⟨t, ht⟩ : ∃ t : ℝ, f (Circle.exp t, 0) ≠ Canon.SphereThree.northPole := by
    by_contra hc
    push Not at hc
    have h1 := congrArg Prod.fst (hf.injective ((hc 0).trans (hc 1).symm))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hm' : (m : ℝ) * (2 * Real.pi) = -1 := by linarith
    have h2 := Real.two_le_pi
    have h3 : m < 0 := by
      by_contra h4
      have : (0 : ℝ) ≤ m := by exact_mod_cast not_lt.1 h4
      nlinarith
    have h5 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
    nlinarith
  let v : EuclideanSpace ℝ (Fin 3) := !₂[t, 0, 0]
  have hv : Canon.solidTorusCoord v = (Circle.exp t, 0) := by
    refine Prod.ext (by simp [Canon.solidTorusCoord, v]) ?_
    apply Complex.ext <;> simp [Canon.solidTorusCoord, v]
  have hfv : flip v = v := by rw [flip_apply]; ext i; fin_cases i <;> simp [v]
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    Canon.ofSphereThree (f (Canon.solidTorusCoord u))
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | f (Canon.solidTorusCoord u) ≠ Canon.SphereThree.northPole} ∩ ball v 1
  have hUo : IsOpen U := (isOpen_ne_fun (hf.continuous.comp continuous_solidTorusCoord)
    continuous_const).inter isOpen_ball
  have hvU : v ∈ U := ⟨by rw [mem_ofPred_eq, hv]; exact ht, mem_ball_self one_pos⟩
  have hgc : ContinuousOn g U := Canon.continuousOn_ofSphereThree.comp
    (hf.continuous.comp continuous_solidTorusCoord).continuousOn fun u hu => hu.1
  have hco : ∀ u ∈ ball v 1, |u 0 - t| < 1 ∧ ‖(⟨u 1, u 2⟩ : ℂ)‖ < 1 := fun u hu => by
    have h1 : ‖u - v‖ ^ 2 < 1 := by
      rw [sq_lt_one_iff₀ (norm_nonneg _)]
      exact mem_ball_iff_norm.1 hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
    simp only [v, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero] at h1
    refine ⟨(sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]), ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
    nlinarith [sq_nonneg (u 0 - t)]
  have hgi : InjOn g U := fun u hu w hw e => by
    have e1 := congrArg Canon.toSphereThree e
    rw [Canon.toSphereThree_ofSphereThree hu.1, Canon.toSphereThree_ofSphereThree hw.1] at e1
    have e2 := hf.injective e1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e2)
    have e3 : (⟨u 1, u 2⟩ : ℂ) = ⟨w 1, w 2⟩ := congrArg Prod.snd e2
    have h1 := abs_lt.1 (hco u hu.2).1
    have h2 := abs_lt.1 (hco w hw.2).1
    have h3 := Real.pi_gt_three
    have hm0 : m = 0 := by
      have a : (m : ℝ) < 1 := by nlinarith
      have b : (-1 : ℝ) < m := by nlinarith
      have a' : m < 1 := by exact_mod_cast a
      have b' : -1 < m := by exact_mod_cast b
      omega
    subst hm0
    ext i
    fin_cases i
    · simpa using hm
    · exact congrArg Complex.re e3
    · exact congrArg Complex.im e3
  have h1 : IsOrientationPreservingAt g v :=
    Bridge.preservingAt_of_otherPreservingAt
      (eventually_of_mem (hUo.mem_nhds hvU) fun u hu => hgc.continuousAt (hUo.mem_nhds hu))
      (ho v fun e => ht ((congrArg f hv).symm.trans e))
  have hev : ∀ u ∈ ball v 1, f' (Canon.solidTorusCoord u) =
      f (Canon.solidTorusCoord (flip u)) := fun u hu => by
    have hn := (hco u hu).2.le
    have e := (hfτ' (Circle.exp (u 0), ⟨⟨u 1, u 2⟩, mem_closedBall_zero_iff.2 hn⟩)).symm.trans
      (hτ _ (Circle.exp (u 0), ⟨starRingEnd ℂ ⟨u 1, u 2⟩, mem_closedBall_zero_iff.2
        ((Complex.norm_conj _).trans_le hn)⟩) rfl rfl)
    refine e.trans ((hfτ _).trans (congrArg f (Prod.ext ?_ ?_)))
    · simp [Canon.solidTorusCoord, flip_apply]
    · apply Complex.ext <;> simp [Canon.solidTorusCoord, flip_apply]
  have h2 : IsOrientationPreservingAt (g ∘ flip) v := by
    have hg' : (fun u => Canon.ofSphereThree (f' (Canon.solidTorusCoord u))) =ᶠ[𝓝 v] g ∘ flip :=
      eventually_of_mem (ball_mem_nhds v one_pos) fun u hu =>
        congrArg Canon.ofSphereThree (hev u hu)
    have hc : ∀ᶠ u in 𝓝 v, ContinuousAt (g ∘ flip) u :=
      (flip.continuous.continuousAt.eventually (by
        rw [hfv]
        exact eventually_of_mem (hUo.mem_nhds hvU) fun u hu =>
          hgc.continuousAt (hUo.mem_nhds hu))).mono fun u hu =>
            ContinuousAt.comp hu flip.continuous.continuousAt
    refine Bridge.preservingAt_of_otherPreservingAt hc
      ((Canon.isOrientationPreservingAt_iff.1 (ho' v ?_)).congr hg')
    have e := hev v (mem_ball_self one_pos)
    rw [hfv] at e
    exact fun e' => ht (((congrArg f hv).symm.trans e.symm).trans e')
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg
    (flip : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt det_flip
    (h2.of_comp_left (by rwa [hfv]) hUo hgc hgi
      (by rwa [hfv]) flip.continuous.continuousAt)

/-- **A tube of a knot of the 3-sphere preserves orientation topologically exactly when it does so
smoothly.** -/
theorem isOrientationPreservingTube_solidTorus_iff
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) :
    Canon.IsOrientationPreservingTube T.solidTorus ↔
      T.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine ⟨fun h => ?_, T.isOrientationPreservingTube_solidTorus⟩
  obtain ⟨T', ho, hT'⟩ := T.exists_preservesOrientation_eq
  have hext : ∀ R : Tube K, T' 0 = R 0 → T' = R := fun R h => by
    cases T'
    cases R
    simp only [Tube.mk.injEq]
    exact funext fun i => Subsingleton.elim 0 i ▸ h
  rcases hT' 0 with h0 | h0
  · exact hext T h0 ▸ ho
  · obtain rfl := hext T.conj h0
    refine absurd (T.conj.isOrientationPreservingTube_solidTorus ho)
      (not_isOrientationPreservingTube_conj h fun p q h1 h2 => ?_)
    change T.conj 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) = T 0 (Complex.arg (q.1 : ℂ), (q.2 : ℂ))
    rw [Tube.conj_apply, h1, h2]

end Orientation

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p q : ℤ}

/-- The reverse of a cable is a cable of the reversed knot. -/
theorem isCable_reverse (h : IsCable p q K C) : IsCable p q K.reverse C.reverse := by
  obtain ⟨T, hz, hpos, C₀, hC₀, hiso⟩ := h
  refine ⟨T.rev, T.isZeroFramed_rev_iff.2 hz, fun i => Tube.rev_preserves (hpos i), C₀.reverse,
    fun t => ?_, hiso.reverse⟩
  rw [Link.reverse_apply, hC₀ (-t), Tube.rev_apply, ← Complex.exp_conj]
  refine congrArg (T 0) (Prod.ext (by ring) (congrArg Complex.exp ?_))
  simp

/-- A cable of a knot is a cable of every knot isotopic to it. -/
theorem isCable_of_isotopic {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsCable p q K C) (hK : K.IsotopicB K') : IsCable p q K' C := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨T, hz, ho, C₀, hC₀, hiso⟩ := h
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  refine ⟨T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    ho.mapDiffeo ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1),
    C₀.mapDiffeo (ψ 1), fun t => ?_, hiso.trans
      (Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩)⟩
  rw [Link.mapDiffeo_apply, hC₀ t]
  rfl

/-- **Cables agree up to the direction in which they run.** For knots `K` and `C` of the 3-sphere,
represented by the knots `k` and `c` of space, the period-one forms of `k` and `c` are in the
relation `Canon.Knot.IsCable p q` exactly when `Knot.IsCable p q` holds for `K` and `C` or for `K`
and the reverse of `C`. Every knot of the 3-sphere is represented by one of space, and every
`Canon.Knot` is the period-one form of a knot of space. -/
theorem isCable_iff (hK : K.IsotopicB k.toSphere) (hC : C.IsotopicB c.toSphere) (p q : ℤ) :
    Canon.Knot.IsCable p q k.toPeriodOneKnot c.toPeriodOneKnot ↔
      IsCable p q K C ∨ IsCable p q K C.reverse := by
  constructor
  · rintro ⟨hpq, τ, L, ho, hf, hs, hJ, hL, hiso⟩
    obtain ⟨K₀, T, rfl⟩ := SharedLemmasB.exists_tube_solidTorus_eq hs
    have hT := SharedLemmasB.isZeroFramed_of_isSeifertFramed hf
    have ho' := (isOrientationPreservingTube_solidTorus_iff T).1 ho
    let D := T.torusKnot 0 p q 1 one_ne_zero hpq
    have hD : ∀ D', D'.IsotopicB D → IsCable p q K₀ D' := fun D' h =>
      ⟨T, hT, ho', D, fun t => by rw [Tube.torusKnot_apply, one_mul], h⟩
    -- the cable is the torus curve of the tube, up to its direction
    have hCD : C.IsotopicB D ∨ C.reverse.IsotopicB D := by
      obtain ⟨l, rfl⟩ := SharedLemmasB.exists_toPeriodOneKnot_eq L
      have h := T.torusKnot_isotopic 0 p q (z' := 1 / 2) one_ne_zero (by norm_num) hpq
      have e : l.toSphere.carrier = (T.torusKnot 0 p q (1 / 2) (by norm_num) hpq).carrier :=
        (Link.sphereImage_toPeriodOne l).symm.trans
          (hL.trans (T.image_cablePattern_solidTorus hpq))
      have h' := ((Link.unorientedEquivalent_iff_isIsotopicUnoriented_toPeriodOne hC
        (.refl l.toSphere)).2 hiso).ambientIsotopic_carrier
      rw [e] at h'
      exact (Link.isotopicB_or_reverse_of_ambientIsotopic_carrier h').imp
        (fun h₁ => h₁.trans h.symm) fun h₁ => h₁.trans h.symm
    -- the core of the tube is the companion, up to its direction
    have hK₀ : K₀.IsotopicB K ∨ K₀.reverse.IsotopicB K := by
      have e : K₀.carrier = k.toSphere.carrier :=
        T.tubeCore_solidTorus.symm.trans (hJ.trans (Link.sphereImage_toPeriodOne k))
      refine (Link.isotopicB_or_reverse_of_ambientIsotopic_carrier (K' := k.toSphere)
        (e ▸ .refl _)).imp (fun h => h.trans hK.symm) fun h => h.trans hK.symm
    rcases hK₀ with h₀ | h₀
    · exact hCD.imp (fun h => isCable_of_isotopic (hD _ h) h₀)
        fun h => isCable_of_isotopic (hD _ h) h₀
    · refine hCD.symm.imp (fun h => ?_) fun h => isCable_of_isotopic (isCable_reverse (hD _ h)) h₀
      simpa using isCable_of_isotopic (isCable_reverse (hD _ h)) h₀
  · rintro (h | h)
    · exact h.toOther hK hC
    · have hC' : C.reverse.IsotopicB c.reverse.toSphere := by
        rw [Link.toSphere_reverse]
        exact hC.reverse
      obtain ⟨hpq, τ, L, ho, hf, hs, hJ, hL, hiso⟩ := h.toOther hK hC'
      exact ⟨hpq, τ, L, ho, hf, hs, hJ, hL, (Link.isIsotopicUnoriented_toPeriodOne_iff.2
        c.unorientedEquivalent_reverse).trans hiso⟩

/-- **Cables agree as subsets of the 3-sphere.** A knot `J'` of space is a `(p, q)`-cable of `J` in
the sense of `Canon.Knot.IsCable` exactly when the images of `J` and `J'` in the 3-sphere are
traversed by oriented knots `K` and `C` with `Knot.IsCable p q K C`. -/
theorem isCable_iff_exists (J J' : Canon.Knot) (p q : ℤ) :
    Canon.Knot.IsCable p q J J' ↔
      ∃ K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = J.1.sphereImage ∧ C.carrier = J'.1.sphereImage ∧ IsCable p q K C := by
  obtain ⟨k, rfl⟩ := SharedLemmasB.exists_toPeriodOneKnot_eq J
  obtain ⟨c, rfl⟩ := SharedLemmasB.exists_toPeriodOneKnot_eq J'
  have hk : k.toSphere.carrier = k.toPeriodOneKnot.1.sphereImage :=
    (Link.sphereImage_toPeriodOne k).symm
  have hc : c.toSphere.carrier = c.toPeriodOneKnot.1.sphereImage :=
    (Link.sphereImage_toPeriodOne c).symm
  rw [← hk, ← hc]
  constructor
  · intro h
    rcases (isCable_iff (.refl k.toSphere) (.refl c.toSphere) p q).1 h with h | h
    · exact ⟨_, _, rfl, rfl, h⟩
    · exact ⟨_, _, rfl, Link.carrier_reverse _, h⟩
  · rintro ⟨K, C, hK, hC, h⟩
    have h' := isCable_reverse h
    have hK' : AmbientIsotopic K.carrier k.toSphere.carrier := hK ▸ .refl _
    have hC' : AmbientIsotopic C.carrier c.toSphere.carrier := hC ▸ .refl _
    rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier hK' with h₁ | h₁ <;>
    rcases Link.isotopicB_or_reverse_of_ambientIsotopic_carrier hC' with h₂ | h₂
    · exact (isCable_iff h₁ h₂ p q).2 (.inl h)
    · exact (isCable_iff h₁ h₂ p q).2 (.inr (by simpa using h))
    · exact (isCable_iff h₁ h₂ p q).2 (.inr h')
    · exact (isCable_iff h₁ h₂ p q).2 (.inl h')

end Published.Links.Cable
