/-
Two incomplete hyperbolic structures on a thickened annulus.
-/
import Canon.Lemmas.Hyperbolic.SpinLift.Existence
import Canon.Lemmas.Hyperbolic.SpinLift.OpensSpin
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A thickened annulus with a parabolic and with a trivial monodromy

The thickened annulus `(ℂ ∖ {0}) × (0, 1)` is covered by the slab `ℂ × (0, 1)` through
`(z, t) ↦ (exp (2πiz), t)`, with the translations by the integers as covering transformations.
The inclusion of the slab in `H³` gives it an incomplete hyperbolic structure with monodromy the
parabolic translations, and the inclusion of the annulus itself one with trivial monodromy.

* `Hyperbolic.ThickenedAnnulus.parabolicPair`, `Hyperbolic.ThickenedAnnulus.trivialPair`: the
  two developing pairs, with immersed developing maps.
* `Hyperbolic.ThickenedAnnulus.developedFrame_parabolicPair`,
  `Hyperbolic.ThickenedAnnulus.developedFrame_trivialPair`: their developed frames.
-/

open Filter Topology Set
open scoped Manifold MatrixGroups
open Module Manifold

noncomputable section

namespace Hyperbolic

namespace ThickenedAnnulus

open UpperHalfSpace OrientedFrameBundle DevelopingPair

/-- The slab `ℂ × (0, 1)`. -/
def slab : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{y | 0 < y.2 ∧ y.2 < 1},
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)⟩

/-- The thickened annulus `(ℂ ∖ {0}) × (0, 1)`. -/
def space : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{y | y.1 ≠ 0 ∧ 0 < y.2 ∧ y.2 < 1},
    (isOpen_ne.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))⟩

/-- The point `(0, 1/2)` of the slab. -/
def basePoint : slab :=
  ⟨(0, 1 / 2), by norm_num, by norm_num⟩

/-- The map `(z, t) ↦ (exp (2πiz), t)`. -/
def wrapMap (y : ℂ × ℝ) : ℂ × ℝ :=
  (Complex.exp (2 * Real.pi * Complex.I * y.1), y.2)

/-- The covering projection of the annulus. -/
def wrap (q : slab) : space :=
  ⟨wrapMap q.1, Complex.exp_ne_zero _, q.2⟩

/-- The differential of the map `(z, t) ↦ (exp (2πiz), t)`. -/
theorem hasFDerivAt_wrapMap (y : ℂ × ℝ) :
    HasFDerivAt wrapMap ((((ContinuousLinearMap.mul ℝ ℂ)
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * y.1))).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)) y := by
  refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
  have h : HasDerivAt (fun z : ℂ => Complex.exp (2 * Real.pi * Complex.I * z))
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * y.1)) y.1 := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * Real.pi * Complex.I * z)
        (2 * Real.pi * Complex.I) y.1 := by
      simpa using (hasDerivAt_id y.1).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    exact h1.cexp.congr_deriv (mul_comm _ _)
  refine ((h.hasFDerivAt.restrictScalars ℝ).comp y hasFDerivAt_fst).congr_fderiv ?_
  ext v <;> simp [mul_comm]

/-- The differential of the map, applied to a vector. -/
theorem fderiv_wrapMap (y v : ℂ × ℝ) :
    fderiv ℝ wrapMap y v =
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * y.1) * v.1, v.2) := by
  rw [(hasFDerivAt_wrapMap y).fderiv]
  rfl

/-- The map `(z, t) ↦ (exp (2πiz), t)` is smooth. -/
theorem contDiff_wrapMap : ContDiff ℝ 1 wrapMap :=
  ((contDiff_const.mul contDiff_fst).cexp).prodMk contDiff_snd

/-- The map `(z, t) ↦ (exp (2πiz), t)` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_wrapMap (y : ℂ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 1 wrapMap y := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I * Complex.exp (2 * Real.pi * Complex.I * y.1)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun z => contDiff_wrapMap.contMDiff.contMDiffAt) ?_
  have hb : Function.Bijective fun v : ℂ × ℝ => fderiv ℝ wrapMap y v := by
    refine ⟨fun v w h => ?_, fun w => ⟨(w.1 /
      (2 * (Real.pi : ℂ) * Complex.I * Complex.exp (2 * Real.pi * Complex.I * y.1)), w.2), ?_⟩⟩
    · simp only [fderiv_wrapMap, Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ hc h.1) h.2
    · simp only [fderiv_wrapMap]
      exact Prod.ext (mul_div_cancel₀ _ hc) rfl
  rw [mfderiv_eq_fderiv]
  exact hb

/-- The covering projection is continuous. -/
theorem continuous_wrap : Continuous wrap :=
  (contDiff_wrapMap.continuous.comp continuous_subtype_val).subtype_mk _

/-- The covering projection is onto. -/
theorem surjective_wrap : Function.Surjective wrap := fun x => by
  refine ⟨⟨(Complex.log x.1.1 / (2 * Real.pi * Complex.I), x.1.2), x.2.2⟩,
    Subtype.ext (Prod.ext ?_ rfl)⟩
  show Complex.exp (2 * Real.pi * Complex.I *
    (Complex.log x.1.1 / (2 * Real.pi * Complex.I))) = x.1.1
  rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), Complex.exp_log x.2.1]

/-- The covering projection is open. -/
theorem isOpenMap_wrap : IsOpenMap wrap := fun s hs => by
  rw [space.2.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, image_image]
  have h : IsLocalHomeomorph wrapMap :=
    IsLocalDiffeomorph.isLocalHomeomorph isLocalDiffeomorphAt_wrapMap
  have h1 : (fun q : slab => (wrap q : ℂ × ℝ)) '' s = wrapMap '' (Subtype.val '' s) := by
    rw [image_image]
    rfl
  rw [h1]
  exact h.isOpenMap _ (slab.2.isOpenMap_subtype_val s hs)

/-- The translations by the integers act on the slab. -/
@[instance_reducible]
def deckAction : MulAction (Multiplicative ℤ) slab where
  smul n q := ⟨(q.1.1 + ((Multiplicative.toAdd n : ℤ) : ℂ), q.1.2), q.2⟩
  one_smul q := Subtype.ext (Prod.ext (by
    show q.1.1 + ((0 : ℤ) : ℂ) = q.1.1
    simp) rfl)
  mul_smul m n q := Subtype.ext (Prod.ext (by
    show q.1.1 + ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℂ) =
      q.1.1 + ((Multiplicative.toAdd n : ℤ) : ℂ) + ((Multiplicative.toAdd m : ℤ) : ℂ)
    push_cast
    ring) rfl)

attribute [local instance] deckAction

/-- A translation of the slab. -/
theorem smul_val (n : Multiplicative ℤ) (q : slab) :
    (n • q : slab).1 = (q.1.1 + ((Multiplicative.toAdd n : ℤ) : ℂ), q.1.2) :=
  rfl

/-- The fibres of the covering projection are the orbits of the translations. -/
theorem wrap_eq_iff {q q' : slab} :
    wrap q = wrap q' ↔ MulAction.orbitRel (Multiplicative ℤ) slab q q' := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · intro h
    have h1 := congrArg (fun x : space => x.1.1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    refine ⟨Multiplicative.ofAdd n, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show q'.1.1 + (n : ℂ) = q.1.1
      have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      refine mul_left_cancel₀ hc ?_
      linear_combination -hn
    · exact (congrArg (fun x : space => x.1.2) h).symm
  · rintro ⟨n, rfl⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    show Complex.exp (2 * Real.pi * Complex.I * (q'.1.1 + ((Multiplicative.toAdd n : ℤ) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * q'.1.1)
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨Multiplicative.toAdd n, by ring⟩

/-- The orbit map of the slab is a covering map with the translations as deck group. -/
theorem isQuotientCoveringMap :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) slab))
      (Multiplicative ℤ) where
  __ := isQuotientMap_quotient_mk'
  continuous_const_smul n :=
    (((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint q := by
    refine ⟨{q' : slab | |q'.1.1.re - q.1.1.re| < 1 / 2}, (isOpen_lt
      ((Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)).sub
        continuous_const).abs continuous_const).mem_nhds (by simp), fun n hn => ?_⟩
    obtain ⟨-, ⟨q', hq', rfl⟩, hn'⟩ := hn
    have h1 := abs_lt.1 (show |q'.1.1.re - q.1.1.re| < 1 / 2 from hq')
    have h2 := abs_lt.1 (show |(n • q' : slab).1.1.re - q.1.1.re| < 1 / 2 from hn')
    rw [smul_val] at h2
    simp at h2
    have h3 : Multiplicative.toAdd n < 1 ∧ -1 < Multiplicative.toAdd n :=
      ⟨by exact_mod_cast (show ((Multiplicative.toAdd n : ℤ) : ℝ) < 1 by linarith),
        by exact_mod_cast (show (-1 : ℝ) < ((Multiplicative.toAdd n : ℤ) : ℝ) by linarith)⟩
    exact Multiplicative.toAdd.injective (show Multiplicative.toAdd n = 0 by omega)

/-- The thickened annulus is the orbit space of the slab. -/
def toQuotient : space ≃ₜ MulAction.orbitRel.Quotient (Multiplicative ℤ) slab :=
  ((Equiv.ofBijective (fun c => Quotient.liftOn' c wrap fun _ _ h => wrap_eq_iff.2 h)
    ⟨fun c c' => Quotient.inductionOn₂' c c' fun _ _ h => Quotient.sound (wrap_eq_iff.1 h),
      fun x => let ⟨q, hq⟩ := surjective_wrap x
        ⟨Quotient.mk _ q, hq⟩⟩).toHomeomorphOfContinuousOpen
    (continuous_wrap.quotient_liftOn' _) (fun s hs => by
      have h : (fun c => Quotient.liftOn' c wrap fun _ _ h => wrap_eq_iff.2 h) '' s =
          wrap '' (Quotient.mk _ ⁻¹' s) := by
        ext x
        constructor
        · rintro ⟨c, hc, rfl⟩
          obtain ⟨q, rfl⟩ := Quotient.exists_rep c
          exact ⟨q, hc, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨_, hq, rfl⟩
      exact h ▸ isOpenMap_wrap _ (hs.preimage continuous_quotient_mk'))).symm

/-- The projection of the quotient is the covering projection. -/
theorem toQuotient_symm_mk (q : slab) : toQuotient.symm (Quotient.mk _ q) = wrap q :=
  rfl

/-- The slab is simply connected. -/
theorem simplyConnectedSpace_slab : SimplyConnectedSpace slab := by
  have : ContractibleSpace slab :=
    (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℝ)).inter
      ((convex_Iio (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℝ))).contractibleSpace
        ⟨(0, 1 / 2), by norm_num⟩
  infer_instance

/-- The thickened annulus is connected. -/
instance : ConnectedSpace space :=
  have := simplyConnectedSpace_slab
  surjective_wrap.connectedSpace continuous_wrap

/-- The point of `H³` of a point of the slab. -/
def slabPoint (q : slab) : UpperHalfSpace :=
  UpperHalfSpace.mk q.1.1 q.1.2 q.2.1

/-- The point of `H³` of a point of the annulus. -/
def spacePoint (x : space) : UpperHalfSpace :=
  UpperHalfSpace.mk x.1.1 x.1.2 x.2.2.1

/-- The inclusion of the slab in `H³` is a local homeomorphism. -/
theorem isLocalHomeomorph_slabPoint : IsLocalHomeomorph slabPoint := by
  refine IsOpenEmbedding.isLocalHomeomorph
    (IsOpenEmbedding.of_comp _ UpperHalfSpace.isOpenEmbedding_coords ?_)
  exact slab.2.isOpenEmbedding_subtypeVal

/-- The inclusion of the annulus in `H³` is a local homeomorphism. -/
theorem isLocalHomeomorph_spacePoint : IsLocalHomeomorph spacePoint := by
  refine IsOpenEmbedding.isLocalHomeomorph
    (IsOpenEmbedding.of_comp _ UpperHalfSpace.isOpenEmbedding_coords ?_)
  exact space.2.isOpenEmbedding_subtypeVal

/-- The matrix of the translation by an integer. -/
def translationMatrix : Multiplicative ℤ →* SL(2, ℂ) where
  toFun n := ⟨!![1, ((Multiplicative.toAdd n : ℤ) : ℂ); 0, 1], by simp [Matrix.det_fin_two_of]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' m n := Subtype.ext (by
    show (!![1, ((Multiplicative.toAdd (m * n) : ℤ) : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, ((Multiplicative.toAdd m : ℤ) : ℂ); 0, 1] *
        !![1, ((Multiplicative.toAdd n : ℤ) : ℂ); 0, 1]
    simp [add_comm])

/-- The entries of the matrix of a translation. -/
theorem coe_translationMatrix (n : Multiplicative ℤ) :
    (translationMatrix n : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, ((Multiplicative.toAdd n : ℤ) : ℂ); 0, 1] :=
  rfl

/-- The translation by an integer on the inclusion of the slab. -/
theorem moebius_translationMatrix (n : Multiplicative ℤ) (q : slab) :
    moebius (translationMatrix n) (slabPoint q) = slabPoint (n • q) := by
  show translationMatrix n • slabPoint q = _
  refine UpperHalfSpace.ext ?_ ?_
  · rw [UpperHalfSpace.smul_z]
    simp [coe_translationMatrix, slabPoint, UpperHalfSpace.denom, smul_val]
  · rw [UpperHalfSpace.smul_t]
    simp [coe_translationMatrix, slabPoint, UpperHalfSpace.denom, smul_val]

/-- The hyperbolic structure with parabolic monodromy, developed by the inclusion of the slab. -/
def parabolicPair : DevelopingPair toQuotient :=
  DevelopingPair.ofDev toQuotient isQuotientCoveringMap simplyConnectedSpace_slab slabPoint
    (moebius.comp translationMatrix) isLocalHomeomorph_slabPoint
    fun n q => (moebius_translationMatrix n q).symm

/-- The hyperbolic structure with trivial monodromy, developed by the inclusion of the annulus. -/
def trivialPair : DevelopingPair toQuotient :=
  DevelopingPair.ofDev toQuotient isQuotientCoveringMap simplyConnectedSpace_slab
    (spacePoint ∘ wrap) 1
    (isLocalHomeomorph_spacePoint.comp
      (isQuotientCoveringMap.homeomorph_comp toQuotient.symm).isCoveringMap.isLocalHomeomorph)
    fun n _ => congrArg spacePoint (wrap_eq_iff.2 ⟨n, rfl⟩)

/-- The developed map of the trivial structure is the inclusion near the projection. -/
theorem developedMap_trivialPair_eventuallyEq (q : slab) :
    trivialPair.developedMap q =ᶠ[𝓝 (wrap q)] Subtype.val := by
  have hl := trivialPair.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
  filter_upwards [(hl.localInverseAt q).open_source.mem_nhds
    hl.apply_self_mem_localInverseAt_source] with x hx
  exact congrArg Subtype.val (hl.apply_localInverseAt_of_mem hx)

/-- The developed map of the parabolic structure, wrapped, is the inclusion near the
projection. -/
theorem wrapMap_developedMap_eventuallyEq (q : slab) :
    wrapMap ∘ parabolicPair.developedMap q =ᶠ[𝓝 (wrap q)] Subtype.val := by
  have hl := parabolicPair.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
  filter_upwards [(hl.localInverseAt q).open_source.mem_nhds
    hl.apply_self_mem_localInverseAt_source] with x hx
  exact congrArg Subtype.val (hl.apply_localInverseAt_of_mem hx)

/-- The inclusion of the annulus is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val (x : space) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 1 (Subtype.val : space → ℂ × ℝ) x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => contMDiff_subtype_val.contMDiffAt) ?_
  rw [mfderiv_opens_subtype_val]
  exact Function.bijective_id

/-- The developing map of the trivial structure is an immersion. -/
theorem isImmersion_trivialPair : trivialPair.IsImmersion 𝓘(ℝ, ℂ × ℝ) := fun q =>
  isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_val (wrap q))
    (developedMap_trivialPair_eventuallyEq q).symm

/-- The developing map of the parabolic structure is an immersion. -/
theorem isImmersion_parabolicPair : parabolicPair.IsImmersion 𝓘(ℝ, ℂ × ℝ) := fun q => by
  have hw := isLocalDiffeomorphAt_wrapMap q.1
  have hl := parabolicPair.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph
  have hq : parabolicPair.developedMap q (wrap q) = q.1 :=
    DevelopingPair.developedMap_proj parabolicPair q
  have hinv : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) 1 hw.localInverse (wrap q).1 :=
    hw.localInverse_isLocalDiffeomorphAt
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (isLocalDiffeomorphAt_val (wrap q)) hinv) ?_
  have hcont : ContinuousAt (parabolicPair.developedMap q) (wrap q) :=
    (UpperHalfSpace.continuous_coords.comp parabolicPair.continuous_dev).continuousAt.comp
      ((hl.localInverseAt q).continuousAt hl.apply_self_mem_localInverseAt_source)
  filter_upwards [wrapMap_developedMap_eventuallyEq q, hcont.eventually
    (hw.localInverse.open_target.mem_nhds (by rw [hq]; exact hw.localInverse_mem_target))]
    with x hx hxt
  show hw.localInverse (x : ℂ × ℝ) = _
  rw [← hx]
  exact hw.localInverse_left_inv hxt

/-- The ambient vectors of a frame are the developed frame of the trivial structure. -/
theorem developedFrame_trivialPair (q : slab)
    (p : OrientedFrameBundle (opensOrientation space)) (hp : p.1.1 = wrap q) (j : Fin 3) :
    trivialPair.developedFrame q p (finCongr finrank_halfSpace.symm j) = ambientVec p j := by
  rw [developedFrame_eq, hp, (developedMap_trivialPair_eventuallyEq q).mfderiv_eq,
    mfderiv_opens_subtype_val, ambientVec_eq]
  rfl

/-- The ambient vectors of a frame are the developed frame of the parabolic structure turned by
the differential of `(z, t) ↦ (exp (2πiz), t)`. -/
theorem developedFrame_parabolicPair (q : slab)
    (p : OrientedFrameBundle (opensOrientation space)) (hp : p.1.1 = wrap q) (j : Fin 3) :
    fderiv ℝ wrapMap q.1
      (parabolicPair.developedFrame q p (finCongr finrank_halfSpace.symm j)) = ambientVec p j := by
  have hq : parabolicPair.developedMap q (wrap q) = q.1 :=
    DevelopingPair.developedMap_proj parabolicPair q
  have hw : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) wrapMap
      (parabolicPair.developedMap q (wrap q)) (fderiv ℝ wrapMap q.1) := by
    rw [hq]
    exact (hasFDerivAt_wrapMap q.1).differentiableAt.hasFDerivAt.hasMFDerivAt
  have h := (hw.comp (wrap q)
    ((isImmersion_parabolicPair q).mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv
  rw [(wrapMap_developedMap_eventuallyEq q).mfderiv_eq, mfderiv_opens_subtype_val] at h
  rw [developedFrame_eq, hp, ambientVec_eq]
  exact (DFunLike.congr_fun h _).symm

end ThickenedAnnulus

end Hyperbolic
