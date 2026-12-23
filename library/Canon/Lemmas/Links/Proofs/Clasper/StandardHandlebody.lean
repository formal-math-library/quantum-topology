/-
The standard handlebody of genus three in the coordinates of the flat Y-clasper.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.Lemmas.Links.Proofs.Clasper.SurfaceSqueeze

/-!
# The standard handlebody and the region of the flat Y-clasper

The standard handlebody of genus three (`Canon.yGraphDomain`, space less three skew lines) and the
region covered by the charts of the flat Y-clasper (`Clasper.flatYDomain`) embed in each other by
orientation-preserving maps `K` and `J`, so that `J ∘ K` fixes the surface of the clasper and its
solid tori, and `K` carries these solid tori to standard tubes about the six standard curves in the
handlebody.  The embedding `K` is a straightening of the lines followed by an ambient isotopy; the
isotopy of the six cores is the one of `Clasper.map_yFiltration_eq`.

## Main results

* `Published.Links.YGraph.exists_handlebodyModel`: the two embeddings.
-/

open Real Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

namespace Published.Links.YGraph

/-! ### The embeddings before the isotopy -/

/-- The half turns about the axes of the flat Y-clasper, followed by the change of coordinates to
space. -/
def turnedMap : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := spaceMap ∘ axisTurns fun _ => flipAngle

/-- The inverse of `turnedMap`. -/
def turnedMapInv : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ :=
  axisTurnsInv (fun _ => flipAngle) ∘ heightMap (fun h => 7 / 5 * h + -(14 / 3)) ∘ yGraphStraighten

theorem straighten_spaceMap (p : ℝ × ℂ) :
    heightMap (fun h => 7 / 5 * h + -(14 / 3)) (yGraphStraighten (spaceMap p)) = p := by
  rw [spaceMap_eq, yGraphStraighten_unstraighten]
  refine Prod.ext ?_ rfl
  show 7 / 5 * (5 / 7 * p.1 + 10 / 3) + -(14 / 3) = p.1
  ring

theorem spaceMap_straighten (q : EuclideanSpace ℝ (Fin 3)) :
    spaceMap (heightMap (fun h => 7 / 5 * h + -(14 / 3)) (yGraphStraighten q)) = q := by
  rw [spaceMap_eq]
  have e : heightMap (fun h => 5 / 7 * h + 10 / 3)
      (heightMap (fun h => 7 / 5 * h + -(14 / 3)) (yGraphStraighten q)) = yGraphStraighten q := by
    refine Prod.ext ?_ rfl
    show 5 / 7 * (7 / 5 * (yGraphStraighten q).1 + -(14 / 3)) + 10 / 3 = _
    ring
  rw [e, yGraphUnstraighten_straighten]

theorem turnedMapInv_turnedMap (p : ℝ × ℂ) : turnedMapInv (turnedMap p) = p := by
  simp only [turnedMapInv, turnedMap, comp_apply, straighten_spaceMap]
  exact leftInverse_axisTurnsInv _ p

theorem turnedMap_turnedMapInv (q : EuclideanSpace ℝ (Fin 3)) : turnedMap (turnedMapInv q) = q := by
  simp only [turnedMapInv, turnedMap, comp_apply]
  rw [rightInverse_axisTurnsInv, spaceMap_straighten]

theorem smoothPosAt_axisTurns (p : ℝ × ℂ) : SmoothPosAt (axisTurns fun _ => flipAngle) p :=
  (smoothPosAt_axisTurn 2 contDiff_flipAngle _).comp
    ((smoothPosAt_axisTurn 1 contDiff_flipAngle _).comp
      (smoothPosAt_axisTurn 0 contDiff_flipAngle _))

theorem smoothPosAt_axisTurnsInv (p : ℝ × ℂ) : SmoothPosAt (axisTurnsInv fun _ => flipAngle) p :=
  (smoothPosAt_axisTurn 0 contDiff_flipAngle.neg _).comp
    ((smoothPosAt_axisTurn 1 contDiff_flipAngle.neg _).comp
      (smoothPosAt_axisTurn 2 contDiff_flipAngle.neg _))

theorem contDiff_spaceMap : ContDiff ℝ ∞ spaceMap := by
  rw [funext spaceMap_eq]
  exact (contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten).comp
    (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const))

theorem contDiff_turnedMap : ContDiff ℝ ∞ turnedMap :=
  contDiff_spaceMap.comp (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_axisTurns p).1)

theorem contDiff_turnedMapInv : ContDiff ℝ ∞ turnedMapInv :=
  (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_axisTurnsInv p).1).comp
    ((contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const)).comp
      (contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten))

theorem preservesAt_turnedMap (p : ℝ × ℂ) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) turnedMap p := by
  have h : turnedMap = yGraphUnstraighten ∘
      (heightMap (fun h => 5 / 7 * h + 10 / 3) ∘ axisTurns fun _ => flipAngle) :=
    funext fun p => spaceMap_eq _
  have hs := (smoothPosAt_heightMap_affine (a := 5 / 7) (by norm_num) (10 / 3) _).comp
    (smoothPosAt_axisTurns p)
  rw [h]
  exact Manifold.Orientation.PreservesAt.comp (preservesAt_yGraphUnstraighten _) hs.preservesAt
    (contMDiff_yGraphUnstraighten.mdifferentiableAt (by simp))
    (hs.contMDiffAt.mdifferentiableAt (by simp))

theorem preservesAt_turnedMapInv (q : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt stdOr turnedMapInv q := by
  have hs := (smoothPosAt_axisTurnsInv _).comp
    (smoothPosAt_heightMap_affine (a := 7 / 5) (by norm_num) (-(14 / 3)) (yGraphStraighten q))
  exact Manifold.Orientation.PreservesAt.comp (f := yGraphStraighten) hs.preservesAt
    (preservesAt_yGraphStraighten q) (hs.contMDiffAt.mdifferentiableAt (by simp))
    (contMDiff_yGraphStraighten.mdifferentiableAt (by simp))

theorem mapsTo_turnedMap : MapsTo turnedMap flatYPunctured Canon.yGraphDomain := fun p hp => by
  have hk : Real.sin (flipAngle (26 / 5)) = 0 := by rw [flipAngle_hole, sin_neg, sin_pi, neg_zero]
  have h := axisTurn_mem_flatYPunctured (k := 2) hk flipAngle_far
    (axisTurn_mem_flatYPunctured (k := 1) hk flipAngle_far
      (axisTurn_mem_flatYPunctured (k := 0) hk flipAngle_far hp))
  rw [turnedMap, comp_apply, spaceMap_eq]
  exact mapsTo_yGraphUnstraighten (mapsTo_heightMap_flatYPunctured _ h)

theorem mapsTo_turnedMapInv : MapsTo turnedMapInv Canon.yGraphDomain flatYPunctured := by
  intro q hq
  have hk : Real.sin (-flipAngle (26 / 5)) = 0 := by rw [flipAngle_hole, neg_neg, sin_pi]
  have h0 : -flipAngle (-(13 / 5)) = 0 := by rw [flipAngle_far, neg_zero]
  exact axisTurn_mem_flatYPunctured (k := 0) (α := fun x => -flipAngle x) hk h0
    (axisTurn_mem_flatYPunctured (k := 1) (α := fun x => -flipAngle x) hk h0
      (axisTurn_mem_flatYPunctured (k := 2) (α := fun x => -flipAngle x) hk h0
        (mapsTo_heightMap_flatYPunctured _ (mapsTo_yGraphStraighten hq))))

/-! ### The move of the cores to the standard curves -/

/-- The images of the six cores move to the six standard curves: by the turn of the leaves in the
first half of the time, then straight; both moves are slowed down smoothly at their ends. -/
def coreMove (c : Bool × Fin 3) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - smoothTransition (2 * u - 1)) •
      spaceMap (turnedFamily c (smoothTransition (2 * u)) (2 * π * t)) +
    smoothTransition (2 * u - 1) • targetCurve c (2 * π * t)

/-- At every time the move is one of the two moves of which it consists. -/
theorem coreMove_cases (u : ℝ) :
    (∃ v, ∀ c, coreMove c u = fun t => spaceMap (turnedFamily c v (2 * π * t))) ∨
      ∃ v ∈ Icc (0 : ℝ) 1, ∀ c, coreMove c u = fun t => straightFamily c v (2 * π * t) := by
  rcases le_total u (1 / 2) with h | h
  · refine Or.inl ⟨smoothTransition (2 * u), fun c => funext fun t => ?_⟩
    rw [coreMove, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · refine Or.inr ⟨smoothTransition (2 * u - 1),
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun c => funext fun t => ?_⟩
    rw [coreMove, smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
      turnedFamily_one, straightFamily]

theorem contDiff_coreMove (c : Bool × Fin 3) : ContDiff ℝ ∞ (uncurry (coreMove c)) := by
  have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition (2 * p.1 - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  exact ((contDiff_const.sub hv).smul (contDiff_spaceMap.comp ((contDiff_turnedFamily c).comp
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_snd))))).add
    (hv.smul ((contDiff_targetCurve c).comp (contDiff_const.mul contDiff_snd)))

theorem periodic_coreMove (c : Bool × Fin 3) (u : ℝ) : Periodic (coreMove c u) 1 := fun t => by
  simp only [coreMove, mul_add, mul_one, periodic_turnedFamily c _ _, periodic_targetCurve c _]

theorem coreMove_mem (c : Bool × Fin 3) (u t : ℝ) : coreMove c u t ∈ Canon.yGraphDomain := by
  rcases coreMove_cases u with ⟨v, e⟩ | ⟨v, hv, e⟩ <;> rw [e c]
  · beta_reduce
    rw [spaceMap_eq]
    exact mapsTo_yGraphUnstraighten (mapsTo_heightMap_flatYPunctured _ (turnedFamily_mem c _ _))
  · exact straightFamily_mem c v hv _

theorem deriv_coreMove_ne_zero (c : Bool × Fin 3) (u t : ℝ) : deriv (coreMove c u) t ≠ 0 := by
  rcases coreMove_cases u with ⟨v, e⟩ | ⟨v, hv, e⟩ <;> rw [e c]
  · intro h0
    have hF : ContDiff ℝ ∞ fun t => turnedFamily c v t :=
      (contDiff_turnedFamily c).comp (contDiff_prodMk_right _)
    have hK : ContDiff ℝ ∞ fun t => spaceMap (turnedFamily c v (2 * π * t)) :=
      contDiff_spaceMap.comp (hF.comp (contDiff_const.mul contDiff_id))
    have hL : ContDiff ℝ ∞ fun q => heightMap (fun h => 7 / 5 * h + -(14 / 3))
        (yGraphStraighten q) :=
      (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const)).comp
        (contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten)
    have h1 := (hL.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hK.differentiable (by simp) t).hasDerivAt
    rw [comp_def, h0, map_zero] at h1
    have h2 : HasDerivAt (fun t => turnedFamily c v (2 * π * t)) 0 t := by
      simpa only [straighten_spaceMap] using h1
    have h3 := h2.unique (HasDerivAt.scomp t (hF.differentiable (by simp) _).hasDerivAt
      ((hasDerivAt_id t).const_mul (2 * π)))
    rw [mul_one, eq_comm, smul_eq_zero] at h3
    exact deriv_turnedFamily_ne_zero c _ _ (h3.resolve_left two_pi_pos.ne')
  · intro h0
    rw [deriv_comp_mul_left] at h0
    exact deriv_straightFamily_ne_zero c v hv _ ((smul_eq_zero.1 h0).resolve_left two_pi_pos.ne')

theorem eq_of_coreMove_eq {c e : Bool × Fin 3} {u s t : ℝ} (h : coreMove c u s = coreMove e u t) :
    c = e ∧ ∃ k : ℤ, t = s + k := by
  have hexp : ∀ {s t : ℝ}, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) →
      ∃ k : ℤ, t = s + k := fun {s t} h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
    refine ⟨m, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    rw [hm]
    ring
  have hinj : Injective spaceMap := fun p q h => by
    rw [← straighten_spaceMap p, h, straighten_spaceMap]
  rcases coreMove_cases u with ⟨v, f⟩ | ⟨v, hv, f⟩ <;> rw [f c, f e] at h
  · exact ⟨(eq_of_turnedFamily_eq (hinj h)).1, hexp (eq_of_turnedFamily_eq (hinj h)).2⟩
  · exact ⟨(eq_of_straightFamily_eq v hv c e _ _ h).1,
      hexp (eq_of_straightFamily_eq v hv c e _ _ h).2⟩

theorem coreMove_zero (c : Bool × Fin 3) (t : ℝ) :
    coreMove c 0 t = turnedMap (flatYTube c (2 * π * t, 0)) := by
  simp only [coreMove, mul_zero, zero_sub,
    smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
    smoothTransition.zero_of_nonpos (le_refl (0 : ℝ)), sub_zero, one_smul, zero_smul, add_zero,
    turnedFamily_zero]
  rfl

theorem range_coreMove_one (c : Bool × Fin 3) : range (coreMove c 1) = Canon.yGraphComponent c := by
  have e : coreMove c 1 = targetCurve c ∘ fun t => 2 * π * t := funext fun t => by
    norm_num [coreMove, smoothTransition.one]
  rw [e, Surjective.range_comp (mul_left_surjective₀ two_pi_pos.ne'), range_targetCurve]

/-! ### The ambient isotopy -/

/-- A move `H` of six disjoint smooth closed curves inside the standard handlebody extends to the
handlebody: there is an orientation-preserving diffeomorphism `Φ` of space, with inverse `Ψ`, which
carries the handlebody to itself and the first position of the curves to the last. -/
theorem exists_diffeo_of_move {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c u t, H c u t ∈ Canon.yGraphDomain) (hHd : ∀ c u t, deriv (H c u) t ≠ 0)
    (hHi : ∀ c e u s t, H c u s = H e u t → c = e ∧ ∃ k : ℤ, t = s + k) :
    ∃ Φ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      LeftInverse Ψ Φ ∧ LeftInverse Φ Ψ ∧ ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ p, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) Φ p) ∧
      (∀ p, (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) Ψ p) ∧
      MapsTo Φ Canon.yGraphDomain Canon.yGraphDomain ∧
      MapsTo Ψ Canon.yGraphDomain Canon.yGraphDomain ∧ ∀ c t, Φ (H c 0 t) = H c 1 t := by
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin (Bool × Fin 3)
  let track : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ c, (uncurry (H c)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have htrack : IsCompact track :=
    isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image (hH c).continuous
  have hmem : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ track := fun c u hu t => by
    obtain ⟨s, hs, e⟩ := (hHp c u).exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨c, ⟨(u, s), ⟨hu, Ico_subset_Icc_self hs⟩, e.symm⟩⟩
  obtain ⟨ψ, hψ, hfix⟩ := Canon.Link.exists_ambientIsotopy_of_family_fixing
    (H := fun i => H (η.symm i)) (fun i => hH _) (a := 0) (b := 1)
    (fun u _ => ⟨⟨n, fun i => H (η.symm i) u, fun i => (hH _).comp (contDiff_prodMk_right u),
      fun i => hHp _ u, fun i => hHd _ u, fun i j s t e =>
        ⟨η.symm.injective (hHi _ _ _ _ _ e).1, (hHi _ _ _ _ _ e).2⟩⟩, Equiv.refl _, fun i => rfl⟩)
    (F := Canon.yGraphDomainᶜ) (U := trackᶜ) Canon.isOpen_yGraphDomain.isClosed_compl
    htrack.isClosed.isOpen_compl
    (compl_subset_compl.2 fun p hp => by
      obtain ⟨c, ⟨u, t⟩, -, rfl⟩ := mem_iUnion.1 hp
      exact hHD c u t)
    (fun i u hu t h => absurd (hmem _ u (by rwa [uIcc_of_le zero_le_one] at hu) t) h)
  refine ⟨ψ.toFun 1, ψ.invFun 1, ψ.left_inv 1, ψ.right_inv 1,
    ψ.smooth.comp (contDiff_prodMk_right 1), ψ.smooth_inv.comp (contDiff_prodMk_right 1),
    fun p => (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.det_fderiv_pos 1 p),
    fun p => (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.symm.det_fderiv_pos 1 p),
    fun p hp => ?_, fun p hp => ?_, fun c t => ?_⟩
  · by_contra h
    have e : ψ.toFun 1 p = p := by simpa [ψ.left_inv] using congrArg (ψ.invFun 1) (hfix _ h)
    exact h (e.symm ▸ hp)
  · by_contra h
    have e := hfix _ h
    rw [ψ.right_inv] at e
    exact h (e ▸ hp)
  · simpa using hψ (η c) t

/-! ### The two embeddings -/

/-- **The standard handlebody and the region of the flat Y-clasper.**  There are an embedding `K`
of `ℝ × ℂ` in space, which carries the region of the flat Y-clasper into the standard handlebody
and its six solid tori to standard tubes, and an embedding `J` of the handlebody in the region,
which undoes `K` on the surface of the clasper and on the solid tori.  Both are smooth and preserve
orientation. -/
theorem exists_handlebodyModel :
    ∃ (K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (J : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ),
      (Injective K ∧ ContDiff ℝ ∞ K ∧
        (∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y) ∧
        MapsTo K flatYDomain Canon.yGraphDomain) ∧
      (InjOn J Canon.yGraphDomain ∧ ContDiffOn ℝ ∞ J Canon.yGraphDomain ∧
        (∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt stdOr J p) ∧
        MapsTo J Canon.yGraphDomain flatYDomain) ∧
      (∀ y ∈ flatYCore, J (K y) = y) ∧
      Canon.IsStandardYGraphTubes fun c => K ∘ tubeCircleForm flatYTube c := by
  obtain ⟨S, hSi, hS, hSo, hSD, hSid⟩ := exists_surfaceSqueeze
  obtain ⟨Φ, Ψ, hΨΦ, hΦΨ, hΦ, hΨ, hΦo, hΨo, hΦD, hΨD, hmove⟩ := exists_diffeo_of_move
    contDiff_coreMove periodic_coreMove coreMove_mem deriv_coreMove_ne_zero
    fun c e u s t => eq_of_coreMove_eq
  have hK : ContDiff ℝ ∞ (Φ ∘ turnedMap) := hΦ.comp contDiff_turnedMap
  have hKi : Injective (Φ ∘ turnedMap) :=
    hΨΦ.injective.comp (LeftInverse.injective turnedMapInv_turnedMap)
  have hKo : ∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) (Φ ∘ turnedMap) y :=
    fun y => Manifold.Orientation.PreservesAt.comp (hΦo _) (preservesAt_turnedMap y)
      (hΦ.contMDiff.mdifferentiableAt (by simp))
      (contDiff_turnedMap.contMDiff.mdifferentiableAt (by simp))
  have hJD : MapsTo (turnedMapInv ∘ Ψ) Canon.yGraphDomain flatYPunctured :=
    mapsTo_turnedMapInv.comp hΨD
  have hJi : Injective (turnedMapInv ∘ Ψ) :=
    (LeftInverse.injective turnedMap_turnedMapInv).comp hΦΨ.injective
  have hJs : ContDiff ℝ ∞ (turnedMapInv ∘ Ψ) := contDiff_turnedMapInv.comp hΨ
  have hl := isFramedLinkTubes_comp_flatYTube hKi.injOn hK.contMDiff.contMDiffOn fun y _ => hKo y
  have hKD : MapsTo (Φ ∘ turnedMap) flatYDomain Canon.yGraphDomain := fun y hy =>
    hΦD (mapsTo_turnedMap (flatYDomain_subset_flatYPunctured hy))
  have hcore : ∀ c, Canon.coreCircle ((Φ ∘ turnedMap) ∘ tubeCircleForm flatYTube c) =
      Canon.yGraphComponent c := fun c => by
    have e : ∀ t, coreMove c 1 t = Φ (turnedMap (flatYTube c (2 * π * t, 0))) := fun t => by
      rw [← hmove, coreMove_zero]
    rw [← range_coreMove_one, Canon.coreCircle]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg (z : ℂ) / (2 * π), ?_⟩
      rw [e, mul_div_cancel₀ _ (by positivity)]
      rfl
    · rintro _ ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * π * t), ?_⟩
      rw [e]
      exact congrArg (Φ ∘ turnedMap) (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _)
  refine ⟨Φ ∘ turnedMap, S ∘ turnedMapInv ∘ Ψ, ⟨hKi, hK, hKo, hKD⟩,
    ⟨?_, ?_, ?_, hSD.comp hJD⟩, fun y hy => ?_, fun c => ⟨?_, ?_⟩, fun a b hab => hl.disjoint hab⟩
  · exact fun p hp q hq e => hJi (hSi (hJD hp) (hJD hq) e)
  · exact (contMDiffOn_iff_contDiffOn.1 hS).comp hJs.contDiffOn hJD
  · exact fun p hp => Manifold.Orientation.PreservesAt.comp (hSo _ (hJD hp))
      (Manifold.Orientation.PreservesAt.comp (preservesAt_turnedMapInv _) (hΨo p)
        (contDiff_turnedMapInv.contMDiff.mdifferentiableAt (by simp))
        (hΨ.contMDiff.mdifferentiableAt (by simp)))
      ((hS.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hJD hp))).mdifferentiableAt (by simp))
      (hJs.contMDiff.mdifferentiableAt (by simp))
  · show S (turnedMapInv (Ψ (Φ (turnedMap y)))) = y
    rw [hΨΦ, turnedMapInv_turnedMap]
    exact hSid hy
  · exact hcore c ▸ isSeifertFramedTube_comp_flatYTube hK.continuous hKi c (hl.tube c)
  · rintro _ ⟨q, rfl⟩
    exact hKD (flatYTube_mem_flatYDomain _ _)

end Published.Links.YGraph
