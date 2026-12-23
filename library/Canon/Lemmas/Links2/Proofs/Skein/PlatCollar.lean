/-
The action of the skeins of the four-punctured plane on those of the upper handlebody of a plat.
-/
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.Links2.Proofs.Skein.AlgebraMap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Skein.CollarActionLevel
import Canon.Lemmas.WRT.CollarKernel
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Generation

/-!
# Plane skeins acting on the handlebody above the plane

In the proofs a skein of the four-punctured plane acts on the skeins of the handlebody above the
plane: it is put close to the plane.  Officially a surface acts along a collar whose heights grow
towards the end of the manifold.  Here they grow downwards, so the plane gets the opposite
orientation and its skeins are turned upside down.

## Main results

* `Published2.Links.PlatCollar.isCollarOfEnd_floorCollar`: the collar of the floor.
* `Published2.Links.PlatCollar.moduleEquiv_collarUnion`: the two actions agree.
* `Published2.Links.PlatCollar.moduleEquiv_markedAction`: the same for the skeins of the half plane
  with four marked points.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.PlatCollar

open Canon.PlatModel Skein Skein.OtherBridge SkeinBoundary

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M} {R : Type*} [CommRing R] {A : Rˣ}

/-- The action along a collar on a link below some level: the skeins of the surface are put into the
collar above that level, with any change of height. -/
theorem unionRight_eq_collarAction (h : IsCollarOfEnd oF o e) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη' : ∀ t, 0 < deriv η t) {c : ℝ} (hc : ∀ t, c < η t) {U : FramedLink I' M}
    (hU : Disjoint (e '' {p | c < p.2}) (U : Set M)) (x : SkeinAlgebra oF R A) :
    SkeinModule.unionRight (thickenedOrientation oF) o R A (fun p => e (p.1, η p.2)) U x =
      collarAction h R A x (SkeinModule.mk o R A U) := by
  have hd : Disjoint (range fun p : F × ℝ => e (p.1, η p.2)) (U : Set M) :=
    hU.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨(p.1, η p.2), hc p.2, rfl⟩)
  refine LinearMap.congr_fun (g := (collarAction h R A).toLinearMap.flip (SkeinModule.mk o R A U))
    (SkeinModule.hom_ext _ R A fun V => ?_) x
  obtain ⟨W, hW, hact⟩ := h.exists_collarAction_mk_level R A (le_max_left 1 (c + 1)) V (L₂ := U)
    (hU.mono_left (image_mono fun p hp => (lt_add_one c).trans_le ((le_max_right _ _).trans hp)))
  have hj := Collar.contMDiff_level h.1.contMDiff hη
  have hi := Collar.injective_level h.2.1 hη'
  have ho := Collar.preserves_level h.1.contMDiff h.2.2.1 hη hη'
  refine (SkeinModule.unionRight_mk hj hi ho hd V).trans (Eq.trans ?_ hact.symm)
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1 hη
    (Collar.contDiff_lift_add _) hη' (Collar.deriv_lift_add_pos _) (S := Ioi c) (fun u t => ?_) hU V
    (FramedLink.coe_map_union hj hi ho V hd) hW
  have h3 := Height.lt_mix (h₀ := η) (h₁ := fun t => Collar.lift t + max 1 (c + 1)) (hc t) (b := c)
    (by linarith [Collar.one_lt_lift t, le_max_right 1 (c + 1)]) u
  show c < _
  linarith

end Collar

/-- The official orientation of the four-punctured plane. -/
abbrev planeOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane :=
  Manifold.Orientation.ofOther planarOrientation

/-- The official orientation of the upper handlebody. -/
abbrev handlebodyOrientation : Manifold.Orientation (𝓡 3) upperHandlebody :=
  Manifold.Orientation.ofOther upperOrientation

/-- The thickened plane turned upside down. -/
def turnOver (p : fourPuncturedPlane × ℝ) : fourPuncturedPlane × ℝ := (p.1, -p.2)

theorem isLayer_eighth : IsLayer 0 (1 / 8) := ⟨by norm_num, le_rfl, by norm_num⟩

/-- The points of the handlebody below the height `1 / 8` as a collar of the floor: `(p, t)` goes to
the point over `p` at the height `1 / (8 (1 + exp t))`. -/
def floorCollar (p : fourPuncturedPlane × ℝ) : upperHandlebody :=
  layerMap isLayer_eighth (toThickening (turnOver p))

theorem contMDiff_turnOver :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ turnOver :=
  contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)

theorem turnOver_turnOver (p : fourPuncturedPlane × ℝ) : turnOver (turnOver p) = p :=
  Prod.ext rfl (neg_neg p.2)

theorem preserves_turnOver (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane) :
    (thickenedOrientation o).Preserves (thickenedOrientation (-o)) turnOver := by
  rw [thickenedOrientation, thickenedOrientation, Manifold.Orientation.neg_prod,
    ← Manifold.Orientation.prod_neg]
  exact (Manifold.Orientation.Preserves.id o).prodMap
    (fun t => Manifold3.preservesAt_neg_realLine_neg t) mdifferentiable_id
    differentiable_id.neg.mdifferentiable

/-- A layer of the handlebody, over heights on the line. -/
def layer {a w : ℝ} (h : IsLayer a w) : fourPuncturedPlane × ℝ → upperHandlebody :=
  layerMap h ∘ toThickening

theorem contMDiff_layer {a w : ℝ} (h : IsLayer a w) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (layer h) :=
  (contMDiff_layerMap h).comp contMDiff_toThickening

theorem injective_layer {a w : ℝ} (h : IsLayer a w) : Injective (layer h) :=
  (injective_layerMap h).comp toThickening_injective

theorem isOrientationPreserving_layer {a w : ℝ} (h : IsLayer a w) :
    Canon.IsOrientationPreserving (thickenedOrientation planeOrientation).toOther
      handlebodyOrientation.toOther (layer h) := fun p =>
  Canon.PreservesOrientationAt.comp (isOrientationPreserving_layerMap h _)
    (isOrientationPreserving_toThickening planeOrientation p)
    ((contMDiff_layerMap h).mdifferentiableAt (by simp))
    (contMDiff_toThickening.mdifferentiableAt (by simp))

theorem preserves_layer {a w : ℝ} (h : IsLayer a w) :
    (thickenedOrientation planeOrientation).Preserves handlebodyOrientation (layer h) :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).1 (isOrientationPreserving_layer h)

/-- The third coordinate of a point of the collar. -/
theorem floorCollar_apply_two (p : fourPuncturedPlane × ℝ) :
    (floorCollar p : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 8 * Real.sigmoid (-p.2) :=
  (layerMap_apply_two _ _).trans (zero_add _)

/-- A low layer of the handlebody in the collar. -/
theorem layerMap_toThickening (p : fourPuncturedPlane × ℝ) :
    layerMap isLayer_collar (toThickening (turnOver p)) = floorCollar (p.1, halfUp p.2) := by
  refine Subtype.ext ?_
  show layerSpace 0 (1 / 16) ((p.1 : ℝ × ℝ), Real.sigmoid (-p.2)) =
    layerSpace 0 (1 / 8) ((p.1 : ℝ × ℝ), Real.sigmoid (-halfUp p.2))
  have h : 1 / 16 * Real.sigmoid (-p.2) = 1 / 8 * Real.sigmoid (-halfUp p.2) := by
    rw [Real.sigmoid_def, Real.sigmoid_def, neg_neg, neg_neg, halfUp, Real.exp_log (by positivity)]
    field_simp
    ring
  simp only [layerSpace, h]

theorem isCollarOfEnd_floorCollar :
    IsCollarOfEnd (-planeOrientation) handlebodyOrientation floorCollar := by
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ floorCollar :=
    (contMDiff_layerMap _).comp (contMDiff_toThickening.comp contMDiff_turnOver)
  have ho : (thickenedOrientation (-planeOrientation)).Preserves handlebodyOrientation
      floorCollar := fun p => by
    have h := preserves_turnOver (-planeOrientation) p
    rw [Manifold.Orientation.neg_neg] at h
    exact (preserves_layer isLayer_eighth _).comp h
      ((contMDiff_layer _).mdifferentiableAt (by simp))
      (contMDiff_turnOver.mdifferentiableAt (by simp))
  refine ⟨fun p => ?_, ?_, ho, ?_⟩
  · obtain ⟨A, hA, -⟩ := ho p
    have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) floorCollar p) := by
      have : ⇑(mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) floorCollar p) = ⇑A :=
        funext fun v => (hA v).symm
      rw [this]
      exact A.bijective
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hs.contMDiffAt) hbij
  · exact (injective_layerMap _).comp
      (toThickening_injective.comp (LeftInverse.injective turnOver_turnOver))
  · have hc : IsClosed {q : upperHandlebody | (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 / 16} :=
      isClosed_le (by fun_prop) continuous_const
    convert hc using 1
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (floorCollar p : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 / 16
      rw [floorCollar_apply_two]
      have h := Real.sigmoid_le (neg_nonpos.2 (show 0 ≤ p.2 from hp))
      rw [Real.sigmoid_zero] at h
      linarith
    · intro (hq : (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 / 16)
      have h0 : 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 := q.2.1
      have hp : ((q : EuclideanSpace ℝ (Fin 3)) 0, (q : EuclideanSpace ℝ (Fin 3)) 1) ∉
          Canon.PlatModel.endPoints := fun h =>
        q.2.2 ((mem_straighten_cups_iff (by rw [abs_of_pos h0]; linarith)).2 h)
      obtain ⟨t, ht⟩ : 8 * (q : EuclideanSpace ℝ (Fin 3)) 2 ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        constructor <;> linarith
      refine ⟨(⟨_, hp⟩, -t), ?_, Subtype.ext (PiLp.ext fun i => ?_)⟩
      · show 0 ≤ -t
        rw [neg_nonneg, ← Real.sigmoid_le_iff, ht, Real.sigmoid_zero]
        linarith
      · fin_cases i
        · rfl
        · rfl
        · refine (floorCollar_apply_two _).trans ?_
          show 1 / 8 * Real.sigmoid (- -t) = (q : EuclideanSpace ℝ (Fin 3)) 2
          rw [neg_neg, ht]
          ring

variable {R : Type*} [CommRing R] (A : Rˣ)

theorem finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp

theorem finrank_space : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp

/-- A skein of the plane acts on a link of the handlebody by a union of links. -/
theorem exists_moduleEquiv_collarUnion (L : Canon.FramedLink (𝓡 3) upperHandlebody) :
    ∃ U : FramedLink (𝓡 3) upperHandlebody, Disjoint (range (layer isLayer_collar)) (U : Set _) ∧
      ∀ x : Canon.SkeinAlgebra planarOrientation R A,
        moduleEquiv handlebodyOrientation finrank_space R A
            (collarUnion R A x (Canon.SkeinModule.mk upperOrientation R A L)) =
          SkeinModule.unionRight (thickenedOrientation planeOrientation) handlebodyOrientation R A
            (layer isLayer_collar) U (algebraEquiv planeOrientation finrank_plane R A x) := by
  set N := L.map (contMDiff_heightMap isHeightMap_pushHeight) (injective_heightMap _)
    (isOrientationPreserving_heightMap _).injective_mfderiv
  have hO : IsOpen {q : upperHandlebody | 1 / 16 < (q : EuclideanSpace ℝ (Fin 3)) 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hN : N.image ⊆ {q : upperHandlebody | 1 / 16 < (q : EuclideanSpace ℝ (Fin 3)) 2} := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨q, -, rfl⟩
    show 1 / 16 < (heightMap isHeightMap_pushHeight q : EuclideanSpace ℝ (Fin 3)) 2
    rw [heightMap_apply_two]
    exact sixteenth_lt_pushHeight q.2.1
  have hjO : Disjoint (range (layer isLayer_collar))
      {q : upperHandlebody | 1 / 16 < (q : EuclideanSpace ℝ (Fin 3)) 2} := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ (hp : 1 / 16 < (layerMap isLayer_collar _ : EuclideanSpace ℝ (Fin 3)) 2)
    rw [layerMap_apply_two] at hp
    linarith [(isLayer_collar.height_mem (toThickening p).2).2]
  have hNj : Disjoint N.image (range (layer isLayer_collar)) := (hjO.mono_right hN).symm
  obtain ⟨U, hU, hΨ⟩ := exists_unionRight_eq_of_hom
    (moduleEquiv (thickenedOrientation planeOrientation) (finrank_thickening finrank_plane)
      R A).toLinearMap
    (fun _ _ h => moduleEquiv_mk _ _ R A (fun _ _ => BoundarylessManifold.isInteriorPoint) h)
    (moduleEquiv handlebodyOrientation finrank_space R A).toLinearMap
    (fun _ _ h => moduleEquiv_mk _ _ R A (fun _ _ => BoundarylessManifold.isInteriorPoint) h)
    (contMDiff_layer isLayer_collar) (injective_layer _) (isOrientationPreserving_layer _) N hNj hO
    hN hjO
  refine ⟨U, hU, fun x => Eq.trans ?_ (hΨ (Canon.SkeinModule.map R A contMDiff_fromThickening
    fromThickening_injective (isOrientationPreserving_fromThickening planeOrientation) x))⟩
  refine congrArg (moduleEquiv handlebodyOrientation finrank_space R A) (LinearMap.congr_fun
    (f := (collarUnion R A).flip (Canon.SkeinModule.mk upperOrientation R A L))
    (g := Canon.SkeinModule.unionMap R A (contMDiff_layer isLayer_collar) (injective_layer _)
      (isOrientationPreserving_layer _) N hNj ∘ₗ Canon.SkeinModule.map R A contMDiff_fromThickening
        fromThickening_injective (isOrientationPreserving_fromThickening planeOrientation))
    (Canon.SkeinModule.hom_ext fun K => (collarUnion_mk R A K L).trans (Eq.symm ?_)) x)
  refine (congrArg (Canon.SkeinModule.unionMap R A (contMDiff_layer isLayer_collar)
    (injective_layer _) (isOrientationPreserving_layer _) N hNj)
    (Canon.SkeinModule.map_mk ..)).trans ((Canon.SkeinModule.unionMap_mk ..).trans
      (Canon.SkeinModule.mk_eq_mk_of_isIsotopic (Canon.FramedLink.isIsotopic_of_support_eq ?_)))
  rw [Canon.FramedLink.support_union, Canon.FramedLink.support_union]
  refine congrArg (· ∪ N.support) ?_
  rw [Canon.FramedLink.support_map, Canon.FramedLink.support_map, Canon.FramedLink.support_map,
    image_image]
  refine image_congr fun v _ => ?_
  rw [← tangentMap_comp_at v ((contMDiff_layer isLayer_collar).mdifferentiableAt (by simp))
    (contMDiff_fromThickening.mdifferentiableAt (by simp))]
  exact congrArg (fun f => tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓡 3) f v)
    (funext fun q => congrArg (layerMap isLayer_collar) (toThickening_fromThickening q))

/-- **Plane skeins acting on the handlebody.**  The action of the skeins of the four-punctured plane
on those of the upper handlebody is the official action along the collar of the floor, after the
plane skeins have been turned upside down. -/
theorem moduleEquiv_collarUnion (x : Canon.SkeinAlgebra planarOrientation R A)
    (m : Canon.SkeinModule upperOrientation R A) :
    moduleEquiv handlebodyOrientation finrank_space R A (collarUnion R A x m) =
      Skein.collarAction isCollarOfEnd_floorCollar R A
        (SkeinModule.map (thickenedOrientation planeOrientation)
          (thickenedOrientation (-planeOrientation)) R A turnOver
          (algebraEquiv planeOrientation finrank_plane R A x))
        (moduleEquiv handlebodyOrientation finrank_space R A m) := by
  refine LinearMap.congr_fun (f := (moduleEquiv handlebodyOrientation finrank_space R A).toLinearMap
      ∘ₗ collarUnion R A x)
    (g := Skein.collarAction isCollarOfEnd_floorCollar R A _ ∘ₗ
      (moduleEquiv handlebodyOrientation finrank_space R A).toLinearMap)
    (Canon.SkeinModule.hom_ext fun L => ?_) m
  obtain ⟨U, hU, h⟩ := exists_moduleEquiv_collarUnion (R := R) A L
  have hLU : moduleEquiv handlebodyOrientation finrank_space R A
      (Canon.SkeinModule.mk upperOrientation R A L) =
        SkeinModule.mk handlebodyOrientation R A U := by
    have h1 := h 1
    rw [collarUnion_one] at h1
    exact (h1.trans (congrArg _ (map_one _))).trans (SkeinModule.unionRight_mk_of_coe_eq
      (contMDiff_layer _) (injective_layer _) (preserves_layer _) hU (L := ∅) (by simp))
  have hlow : Disjoint (floorCollar '' {p | 0 < p.2}) (U : Set upperHandlebody) := by
    refine hU.mono_left ?_
    rintro _ ⟨⟨q, u⟩, hu : 0 < u, rfl⟩
    have h2 : 0 < Real.exp u - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hu)
    refine ⟨turnOver (q, Real.log ((Real.exp u - 1) / 2)), (layerMap_toThickening _).trans ?_⟩
    refine congrArg (fun t => floorCollar (q, t)) ?_
    show Real.log (1 + 2 * Real.exp (Real.log ((Real.exp u - 1) / 2))) = u
    rw [Real.exp_log (half_pos h2), mul_div_cancel₀ _ two_ne_zero, add_sub_cancel, Real.log_exp]
  refine (h x).trans (Eq.trans ?_ (congrArg (Skein.collarAction isCollarOfEnd_floorCollar R A _)
    hLU.symm))
  rw [← unionRight_eq_collarAction isCollarOfEnd_floorCollar contDiff_halfUp deriv_halfUp_pos
    halfUp_pos hlow]
  have hcomp : (fun p : fourPuncturedPlane × ℝ => floorCollar (p.1, halfUp p.2)) ∘ turnOver =
      layer isLayer_collar := funext fun p =>
    (layerMap_toThickening (turnOver p)).symm.trans
      (congrArg (fun q => layerMap isLayer_collar (toThickening q)) (turnOver_turnOver p))
  have hrange : range (fun p : fourPuncturedPlane × ℝ => floorCollar (p.1, halfUp p.2)) ⊆
      range (layer isLayer_collar) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨turnOver p, layerMap_toThickening p⟩
  have hc := isCollarOfEnd_floorCollar
  have h3 := SkeinModule.unionRight_comp_map (R := R) (A := A) contMDiff_turnOver
    (LeftInverse.injective turnOver_turnOver) (preserves_turnOver planeOrientation)
    (Collar.contMDiff_level hc.1.contMDiff contDiff_halfUp)
    (Collar.injective_level hc.2.1 deriv_halfUp_pos)
    (Collar.preserves_level hc.1.contMDiff hc.2.2.1 contDiff_halfUp deriv_halfUp_pos)
    (hU.mono_left hrange)
  rw [hcomp] at h3
  exact (LinearMap.congr_fun h3 _).symm

/-- The same for the action as an algebra homomorphism out of the opposite skein algebra. -/
theorem moduleEquiv_collarAction (x : Canon.SkeinAlgebra planarOrientation R A)
    (m : Canon.SkeinModule upperOrientation R A) :
    moduleEquiv handlebodyOrientation finrank_space R A
        (Canon.PlatModel.collarAction R A (MulOpposite.op x) m) =
      Skein.collarAction isCollarOfEnd_floorCollar R A
        (SkeinModule.map (thickenedOrientation planeOrientation)
          (thickenedOrientation (-planeOrientation)) R A turnOver
          (algebraEquiv planeOrientation finrank_plane R A x))
        (moduleEquiv handlebodyOrientation finrank_space R A m) :=
  moduleEquiv_collarUnion A x m

/-- The orientation of the half plane with four marked points. -/
abbrev markedOrientation :
    Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.FourPuncturedSphere.markedPlane :=
  Manifold.Orientation.ofOther Canon.Skein.FourPuncturedSphere.orientation

theorem preserves_markedInclusion : markedOrientation.Preserves planeOrientation markedInclusion :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).1 isOrientationPreserving_markedInclusion

/-- The skeins of the marked plane act through their images in the four-punctured plane. -/
theorem moduleEquiv_markedAction
    (x : Canon.SkeinAlgebra Canon.Skein.FourPuncturedSphere.orientation R A)
    (m : Canon.SkeinModule upperOrientation R A) :
    moduleEquiv handlebodyOrientation finrank_space R A (markedAction R A (MulOpposite.op x) m) =
      Skein.collarAction isCollarOfEnd_floorCollar R A
        (SkeinModule.map (thickenedOrientation planeOrientation)
          (thickenedOrientation (-planeOrientation)) R A turnOver
          (SkeinAlgebra.map contMDiff_markedInclusion injective_markedInclusion
            preserves_markedInclusion R A (algebraEquiv markedOrientation finrank_plane R A x)))
        (moduleEquiv handlebodyOrientation finrank_space R A m) :=
  (moduleEquiv_collarUnion A (inclusionHom R A x) m).trans (congrArg
    (fun y => Skein.collarAction isCollarOfEnd_floorCollar R A (SkeinModule.map
      (thickenedOrientation planeOrientation) (thickenedOrientation (-planeOrientation)) R A
      turnOver y) (moduleEquiv handlebodyOrientation finrank_space R A m))
    (algebraEquiv_inducedMap finrank_plane finrank_plane contMDiff_markedInclusion
      injective_markedInclusion preserves_markedInclusion x))

end Published2.Links.PlatCollar
