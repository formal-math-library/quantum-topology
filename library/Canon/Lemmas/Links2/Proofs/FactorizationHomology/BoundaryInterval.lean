import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Collar
import Canon.FactorizationHomology.CollarCells
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace
import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Published2.BoundaryInterval

/-!
# Marked intervals as discs with a push off them

To attach discs to a surface along an interval in its boundary, the proofs mark a disc beside the
interval and an isotopy that pushes the surface off this disc.  The official notion of a marked
interval is its collar.  Every collar gives the disc and the isotopy of the proofs, namely those by
which discs are officially attached along it, and the disc determines the interval.  The disc and
the isotopy of the proofs come from a collar exactly when they have this form in its coordinates.
The proofs also allow others: the isotopy may rest before it pushes.

## Main definition

* `Published2.Links.BoundaryInterval.markedInterval`: the disc and the isotopy of the proofs.

## Main results

* `Published2.Links.BoundaryInterval.markedInterval_eq`: they are those of the official attachment.
* `Published2.Links.BoundaryInterval.eq_markedInterval_iff`: which ones come from a collar.
* `Published2.Links.BoundaryInterval.collar_eq_of_disc_eq`: they determine the interval.
* `Published2.Links.BoundaryInterval.exists_forall_ne_markedInterval`: there are others.
-/

open Filter Metric Set Topology CategoryTheory
open FactorizationHomology FactorizationHomology.Bridge FactorizationHomology.IncreasingMap
open Published2.Links.DiscSpace (Agree coords isPositiveAt_iff)

noncomputable section

namespace Published2.Links.BoundaryInterval

universe u

variable {S S' : FactorizationHomology.Surface.{u} false} {o : Canon.SurfaceOrientation S}
  {o' : Canon.SurfaceOrientation S'}

/-- An embedding of oriented surfaces takes positive maps of the plane to positive maps. -/
theorem isPositiveAt_comp (h : Agree o S.orientation) (h' : Agree o' S'.orientation) (j : S ⟶ S')
    {f : ℂ → S} {p : ℂ} (hf : o.IsPositiveAt f p) :
    o'.IsPositiveAt (fun z => Surface.Hom.toContinuousMap j (f z)) p := by
  obtain ⟨e, he, hp⟩ := o.exists_chart _ hf.1
  have hj := Surface.Hom.isOpenEmbedding j
  have : Nonempty S := ⟨f p⟩
  have hs := (h e he (e (f p)) (e.map_source hp)).comp_preservesAt
    (e.open_target.preimage coords.symm.continuous)
    (e.symm.continuousOn.comp coords.symm.continuous.continuousOn fun z hz => hz)
    (fun a ha b hb hab => coords.symm.injective (e.symm.injOn ha hb hab))
    (by simpa using e.map_source hp) ((Surface.Hom.isEmbedding j).2 _)
    ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) j).2 _)
  have hc : ContinuousOn (Surface.Hom.toContinuousMap j ∘ e.symm) e.target :=
    hj.continuous.comp_continuousOn e.symm.continuousOn
  have hi : InjOn (Surface.Hom.toContinuousMap j ∘ e.symm) e.target :=
    hj.injective.injOn.comp e.symm.injOn (mapsTo_univ _ _)
  have hint : (Surface.Hom.toContinuousMap j ∘ e.symm) (e (f p)) ∈
      Canon.manifoldInterior 2 S' := by
    rw [Function.comp_apply, e.left_inv hp]
    exact (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
      (hj.toOpenPartialHomeomorph _) (mem_univ _)).1 hf.1
  refine (((isPositiveAt_iff h' e.open_target hc hi (e.map_source hp) hint).2 hs).comp
    (hf.2.2 e he hp) ((e.continuousAt hp).comp hf.2.1) (e.open_target.mem_nhds (e.map_source hp))
    hc hi).congr ?_
  filter_upwards [hf.2.1.eventually_mem (e.open_source.mem_nhds hp)] with z hz
  exact congrArg (Surface.Hom.toContinuousMap j) (e.left_inv hz)

/-- An embedding of the plane in an oriented surface is positive. -/
theorem isPositiveAt_embeddedPlane (h : Agree o S.orientation)
    (f : FactorizationHomology.Surface.plane.{u} false ⟶ S) (z : ℂ) :
    o.IsPositiveAt (embeddedPlane f) z := by
  have hf := isOpenEmbedding_embeddedPlane f
  let P : EuclideanSpace ℝ (Fin 2) → FactorizationHomology.Surface.plane.{u} false :=
    ModelDisk.ofPlane
  have h0 : (FactorizationHomology.Surface.plane.{u} false).orientation.HasLocalSign P
      (coords z) 1 :=
    ⟨.refl ℝ _, Or.inl ⟨rfl, DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
      (M := EuclideanSpace ℝ (Fin 2)) _) _⟩, (isOrientationPreservingAt_id _).congr
        (.of_forall fun w => (ModelDisk.toPlane_ofPlane.{u} w).symm)⟩
  have hP : Continuous P := ModelDisk.continuous_ofPlane
  have hP' : P.Injective := fun a b hab => (ModelDisk.toPlane_ofPlane a).symm.trans
    ((congrArg ModelDisk.toPlane hab).trans (ModelDisk.toPlane_ofPlane b))
  refine (isPositiveAt_iff h isOpen_univ hf.continuous.continuousOn hf.injective.injOn
    (mem_univ z) ⟨(embeddedPlaneChart f).trans planePoint.toHomeomorph.toOpenPartialHomeomorph,
      (embeddedPlaneChart_source f).superset (mem_range_self z), mem_univ _⟩).2 ?_
  exact (h0.comp_preservesAt isOpen_univ hP.continuousOn hP'.injOn (mem_univ _)
    ((Surface.Hom.isEmbedding f).2 _)
    ((Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).2 _)).congr
      (.of_forall fun w => congrArg (Surface.Hom.toContinuousMap f ∘ P)
        (coords.apply_symm_apply w).symm)

/-- An embedded plane as an embedded disc: the plane is seen as the open unit disc. -/
def planeDisc (h : Agree o S.orientation)
    (f : FactorizationHomology.Surface.plane.{u} false ⟶ S) : Canon.DiscEmbeddings o 1 :=
  have hf := isOpenEmbedding_embeddedPlane f
  ⟨⟨fun q => embeddedPlane f (spreadDisc q.2),
      hf.continuous.comp (spreadDisc.continuous.comp continuous_snd)⟩,
    Canon.isPositiveEmbedding_of_slices (fun _ => hf.comp spreadDisc.isOpenEmbedding)
      (fun _ _ e => Prod.ext (Subsingleton.elim _ _) (spreadDisc.injective (hf.injective e)))
      fun i z hz => by
        refine ((isPositiveAt_embeddedPlane h f _).comp
          (isPlaneOrientationPreservingAt_univUnitBall_symm hz)
          (OpenPartialHomeomorph.continuousAt_symm _ hz) univ_mem hf.continuous.continuousOn
          hf.injective.injOn).congr ?_
        filter_upwards [isOpen_ball.mem_nhds hz] with v hv
        exact (Canon.discToPlane_coe (fun w => embeddedPlane f (spreadDisc w)) ⟨v, hv⟩).symm⟩

variable (B : BoundaryInterval S)

/-- The disc that is attached to a surface along a marked interval. -/
def attached : FactorizationHomology.Surface.plane.{u} false ⟶ S :=
  Surface.planeProd beyond IncreasingMap.id ≫ B.collar

/-- The stages of the isotopy that pushes a surface away from a marked interval. -/
def pushStage (t : unitInterval) : S ⟶ S :=
  Surface.push B.collar B.isProperAtEnd (mix t IncreasingMap.id squeeze)
    (fixesNonpos_id.mix fixesNonpos_squeeze t)

theorem pushStage_zero : pushStage B 0 = 𝟙 S :=
  (Surface.push_congr _ _ (mix_zero _ _) _ _).trans (Surface.push_id _ _)

theorem pushStage_one : pushStage B 1 =
    Surface.push B.collar B.isProperAtEnd squeeze fixesNonpos_squeeze :=
  Surface.push_congr _ _ (mix_one _ _) _ _

/-- The isotopy that pushes a surface away from a marked interval. -/
def pushBy : C(unitInterval × S, S) where
  toFun q := Surface.Hom.toContinuousMap (pushStage B q.1) q.2
  continuous_toFun := by
    have h : Continuous fun t => pushStage B t :=
      Surface.continuous_push _ _ _ _ (continuous_mix _ _)
    exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (h.comp continuous_fst)).prodMk continuous_snd)

/-- What has been pushed does not come back to the attached disc when it is pushed again. -/
theorem pushBy_pushBy_ne (t : unitInterval) (x : S)
    (y : FactorizationHomology.Surface.plane.{u} false) :
    pushBy B (t, pushBy B (1, x)) ≠ Surface.Hom.toContinuousMap (attached B) y := by
  have e : pushStage B 1 ≫ pushStage B t = Surface.push B.collar B.isProperAtEnd
      (squeeze.comp (mix t IncreasingMap.id squeeze))
      (fixesNonpos_squeeze.comp (fixesNonpos_id.mix fixesNonpos_squeeze t)) :=
    (congrArg (· ≫ pushStage B t) (pushStage_one B)).trans (Surface.push_comp _ _ _ _ _ _)
  have h := Surface.forget_map_push_ne (b := IncreasingMap.id) B.collar B.isProperAtEnd
    (fixesNonpos_squeeze.comp (fixesNonpos_id.mix fixesNonpos_squeeze t))
    (fun a b => ne_of_lt <| (mix_lt (t := t) (a := IncreasingMap.id) (b := squeeze)
      (squeeze_lt a) (squeeze_lt (squeeze a))).trans_le (by linarith [two_lt_beyond b])) x y
  rwa [← e] at h

/-- The isotopy does not raise the first coordinate of the attached disc. -/
theorem mix_squeeze_beyond_le (t : unitInterval) (x : ℝ) :
    mix t IncreasingMap.id squeeze (beyond x) ≤ beyond x := by
  have h := mul_le_mul_of_nonneg_left (squeeze_lt_beyond (beyond x) x).le t.2.1
  rw [mix_apply, id_apply]
  linarith

/-- The identification of the open unit disc with the plane keeps the sign of the real part. -/
theorem exists_re_eq (z : Canon.PlaneDisc) : ∃ c : ℝ, 0 < c ∧ (z : ℂ).re = c * (spreadDisc z).re :=
  ⟨_, by positivity, (congrArg Complex.re (squeeze_spreadDisc z)).symm.trans (Complex.smul_re _ _)⟩

/-- In the coordinates of the collar the isotopy moves the first coordinate. -/
theorem pushBy_collar (t : unitInterval) (z : ℂ) : pushBy B (t, embeddedPlane B.collar z) =
    embeddedPlane B.collar ⟨mix t IncreasingMap.id squeeze z.re, z.im⟩ := by
  refine (embeddedPlane_comp _ (pushStage B t) z).symm.trans ?_
  rw [pushStage, Surface.comp_push, embeddedPlane_planeProd]
  rfl

/-- The left part of the attached disc does not meet the right part when it is pushed. -/
theorem pushBy_attached_ne (t : unitInterval) {z w : Canon.PlaneDisc} (hz : (z : ℂ).re < 0)
    (hw : 0 < (w : ℂ).re) : pushBy B (t, embeddedPlane (attached B) (spreadDisc z)) ≠
      embeddedPlane (attached B) (spreadDisc w) := by
  intro e
  rw [attached, embeddedPlane_planeProd, embeddedPlane_planeProd, pushBy_collar] at e
  obtain ⟨c, hc, hcz⟩ := exists_re_eq z
  obtain ⟨d, hd, hdw⟩ := exists_re_eq w
  have hlt : (spreadDisc z).re < (spreadDisc w).re :=
    (neg_of_mul_neg_right (hcz ▸ hz) hc.le).trans (pos_of_mul_pos_right (hdw ▸ hw) hd.le)
  exact ((mix_squeeze_beyond_le t _).trans_lt (beyond.strictMono hlt)).ne
    (congrArg Complex.re ((isOpenEmbedding_embeddedPlane B.collar).injective e))

/-- The marked disc of the proofs with the push off it that the collar of a marked interval
gives. -/
def markedInterval (h : Agree o S.orientation) : Canon.MarkedInterval o :=
  have h0 x : pushBy B (0, x) = x :=
    congrArg (fun j => Surface.Hom.toContinuousMap j x) (pushStage_zero B)
  have hre (z : Canon.PlaneDisc) : |(z : ℂ).re| < 1 :=
    (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 z.2)
  ⟨.of (planeDisc h (attached B)) (pushBy B) h0
    (fun t => Surface.Hom.isOpenEmbedding (pushStage B t))
    (fun t _ _ hf => isPositiveAt_comp h h (pushStage B t) hf) fun x _ e =>
      pushBy_pushBy_ne B 0 x _ ((h0 _).trans e),
    fun t z w => pushBy_attached_ne B t
      (by simpa [Canon.DiscConfiguration.toFun, Canon.DiscConfiguration.pair] using
        (by linarith [(abs_lt.1 (hre z)).2] : -1 / 2 + 2⁻¹ * (z : ℂ).re < 0))
      (by simpa [Canon.DiscConfiguration.toFun, Canon.DiscConfiguration.pair] using
        (by linarith [(abs_lt.1 (hre w)).1] : 0 < 2⁻¹ + 2⁻¹ * (w : ℂ).re)),
    fun t x _ => pushBy_pushBy_ne B t x _⟩

/-- **Marked intervals.**  The disc and the isotopy of the proofs that a marked interval of an
oriented surface gives are those of the official attachment of discs along it: the isotopy pushes
the surface as the official isotopy `Mfld2Op.attachUnitPath` does, and the disc is the one that the
official embedding `Mfld2Op.attachHom` adds to the pushed surface. -/
theorem markedInterval_eq (h : Agree o S.orientation) :
    (∀ t, ∃ φ : S ⟶ S, (Mfld2Op.attachUnitPath B.collar B.isProperAtEnd t).1 0 = Sum.inr ⟨0, φ⟩ ∧
      ∀ x, (markedInterval B h).pushBy (t, x) = Surface.Hom.toContinuousMap φ x) ∧
    ∃ d : FactorizationHomology.Surface.plane.{u} false ⟶ S,
      (Mfld2Op.attachHom B.collar B.isProperAtEnd).1 1 = Sum.inr ⟨0, d⟩ ∧
        ∀ z, (markedInterval B h).disc.1 (0, z) = embeddedPlane d (spreadDisc z) :=
  ⟨fun _ => ⟨_, rfl, fun _ => rfl⟩, _, rfl, fun _ => rfl⟩

variable {B} (h : Agree o S.orientation)

/-- The disc in the coordinates of the collar. -/
theorem markedInterval_disc (z : Canon.PlaneDisc) : (markedInterval B h).disc.1 (0, z) =
    embeddedPlane B.collar ⟨beyond (spreadDisc z).re, (spreadDisc z).im⟩ :=
  embeddedPlane_planeProd B.collar beyond IncreasingMap.id (spreadDisc z)

/-- The isotopy rests outside the collar. -/
theorem pushBy_of_notMem (t : unitInterval) {x : S} (hx : x ∉ range (embeddedPlane B.collar)) :
    pushBy B (t, x) = x := by
  refine Surface.extend_of_notMem B.collar _ {p | 0 ≤ ModelDisk.toPlane p 0} (B.isProperAtEnd 0)
    (Surface.planeProd_apply_of_fixesNonpos (fixesNonpos_id.mix fixesNonpos_squeeze t))
    fun ⟨y, _, hy⟩ => hx ⟨planePoint.symm (ModelDisk.toPlane y), ?_⟩
  rw [embeddedPlane, LinearIsometryEquiv.apply_symm_apply]
  exact hy

/-- **Which discs and isotopies of the proofs come from a marked interval**: those that are, in the
coordinates of a collar, the part of depth `x > 2` and the isotopy that squeezes the depth. -/
theorem eq_markedInterval_iff (m : Canon.MarkedInterval o) : m = markedInterval B h ↔
    (∀ z, m.disc.1 (0, z) =
      embeddedPlane B.collar ⟨beyond (spreadDisc z).re, (spreadDisc z).im⟩) ∧
    ∀ t, (∀ z, m.pushBy (t, embeddedPlane B.collar z) =
      embeddedPlane B.collar ⟨mix t IncreasingMap.id squeeze z.re, z.im⟩) ∧
      ∀ x ∉ range (embeddedPlane B.collar), m.pushBy (t, x) = x := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro rfl
    exact ⟨markedInterval_disc h, fun t => ⟨pushBy_collar B t, fun _ => pushBy_of_notMem t⟩⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext (Canon.DiscEmbeddings.ext fun i z => ?_)
      (ContinuousMap.ext fun ⟨t, x⟩ => ?_)))
    · obtain rfl := Subsingleton.elim i 0
      exact (h1 z).trans (markedInterval_disc h z).symm
    · by_cases hx : x ∈ range (embeddedPlane B.collar)
      · obtain ⟨z, rfl⟩ := hx
        exact ((h2 t).1 z).trans (pushBy_collar B t z).symm
      · exact ((h2 t).2 x hx).trans (pushBy_of_notMem t hx).symm

/-- The disc of a marked interval determines the interval: it is the part of the collar of depth
`x > 2`, in its coordinates. -/
theorem collar_eq_of_disc_eq {B' : BoundaryInterval S}
    (e : (markedInterval B h).disc = (markedInterval B' h).disc) {z : ℂ} (hz : 2 < z.re) :
    embeddedPlane B.collar z = embeddedPlane B'.collar z := by
  obtain ⟨w, hw⟩ := spreadDisc.surjective ⟨Real.log (z.re - 2), z.im⟩
  have hb : beyond (Real.log (z.re - 2)) = z.re := by
    change Real.exp _ + 2 = _
    rw [Real.exp_log (by linarith), sub_add_cancel]
  have h1 := markedInterval_disc (B := B) h w
  rw [e, markedInterval_disc, hw, hb] at h1
  exact h1.symm

/-- The isotopy of the proofs can run at another speed. -/
theorem exists_pushBy_comp (m : Canon.MarkedInterval o) (φ : C(unitInterval, unitInterval))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : ∃ m' : Canon.MarkedInterval o,
      m'.disc = m.disc ∧ ∀ t x, m'.pushBy (t, x) = m.pushBy (φ t, x) := by
  have h2 (x : S) : m.pushBy (φ 1, x) = m.pushBy (1, x) := by rw [h1]
  refine ⟨⟨.of m.disc (m.pushBy.comp (φ.prodMap (.id S)))
    (fun x => (congrArg (fun t => m.pushBy (t, x)) h0).trans (m.pushBy_zero x))
    (fun t => m.isOpenEmbedding_pushBy (φ t)) (fun t _ _ => m.isPositiveAt_pushBy_comp (φ t))
    fun x z => (h2 x).trans_ne (m.pushBy_one_ne x z), fun t => m.push_halves_ne (φ t),
    fun t x z => ?_⟩, rfl, fun _ _ => rfl⟩
  exact (congrArg (fun y => m.pushBy (φ t, y)) (h2 x)).trans_ne (m.push_push_ne (φ t) x z)

/-- Other discs and isotopies of the proofs come from no marked interval: the isotopy can rest
before it pushes. -/
theorem exists_forall_ne_markedInterval (B : BoundaryInterval S) :
    ∃ m : Canon.MarkedInterval o, m.disc = (markedInterval B h).disc ∧
      m.push = (markedInterval B h).push ∧ ∀ B', m ≠ markedInterval B' h := by
  let φ : C(unitInterval, unitInterval) :=
    ⟨fun t => projIcc 0 1 zero_le_one (2 * t - 1), by fun_prop⟩
  have h1 : φ 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)
  have h2 : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → φ t = 0 := fun t ht =>
    projIcc_of_le_left zero_le_one (by linarith)
  obtain ⟨m, hd, hm⟩ := exists_pushBy_comp (markedInterval B h) φ (h2 0 (by norm_num)) h1
  refine ⟨m, hd, ContinuousMap.ext fun x => ?_, fun B' e => ?_⟩
  · exact (hm 1 x).trans (by rw [h1]; rfl)
  · let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h3 := (((eq_markedInterval_iff h _).1 e).2 t).1 ⟨2, 0⟩
    rw [hm, h2 t le_rfl, Canon.MarkedInterval.pushBy_zero] at h3
    have h4 := congrArg Complex.re ((isOpenEmbedding_embeddedPlane B'.collar).injective h3)
    have h5 := squeeze_lt 2
    rw [mix_apply, id_apply] at h4
    norm_num [t] at h4
    linarith

end Published2.Links.BoundaryInterval

end
