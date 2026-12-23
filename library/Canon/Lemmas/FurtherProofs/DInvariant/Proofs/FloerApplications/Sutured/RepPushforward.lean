import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.StripTransversality
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Representatives under a diffeomorphism

A diffeomorphism `Φ` that carries two subsets to two subsets and a path `J` of structures to `J'`
carries the representatives over a class of discs to those over the image class: the map is
composed with `Φ`, the frame with its derivative, and the potential is kept.  The operator is
then the same function of the section.  At a holomorphic disc the linearised equation goes to the
linearised equation, as carrying is conjugation twice.

## Main definitions and results

* `FarFloer.Sutured.pushRep Φ r`: the carried representative.
* `FurtherProofs.DInvariant.FarFloer.Sutured.classImage`,
  `FurtherProofs.DInvariant.FarFloer.Sutured.intersectionImage`: classes and points.
* `FurtherProofs.DInvariant.FarFloer.Sutured.operator_pushRep`: the operators are equal.
* `FurtherProofs.DInvariant.FarFloer.Sutured.isOver_pushRep`,
  `FurtherProofs.DInvariant.FarFloer.Sutured.isLinearization_pushRep`: it is a representative over
  the image class, and a linearisation when the first is one. -/

open Set Metric

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Sutured

open _root_.HeegaardFloer HeegaardFloer.ModuliTransport _root_.HeegaardFloer.Conjugation
  FurtherProofs.DInvariant.HeegaardFloer.Conjugation _root_.FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')

/-- The representative carried by `Φ`. -/
def pushRep (r : StripRep d X) : StripRep d X' :=
  (fun p => Φ (r.map p), fun p => (diffeoDeriv Φ (r.map p)).comp (r.frame p),
    fun p => (r.coframe p).comp (diffeoDeriv Φ.symm (Φ (r.map p))), r.potential)

variable {Φ}

/-- Carrying back and forth gives the representative. -/
theorem pushRep_pushRep_symm (r : StripRep d X') : pushRep Φ (pushRep Φ.symm r) = r := by
  have h1 : ∀ (m : X') (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (diffeoDeriv Φ (Φ.symm m)).comp ((diffeoDeriv Φ.symm m).comp L) = L := fun m L =>
    ContinuousLinearMap.ext fun v => diffeoDeriv_symm_diffeoDeriv Φ.symm m (L v)
  have h2 : ∀ (m m' : X') (_ : m' = m) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (L.comp (diffeoDeriv Φ (Φ.symm m))).comp (diffeoDeriv Φ.symm m') = L := by
    rintro m _ rfl L
    exact ContinuousLinearMap.ext fun v =>
      congrArg L (diffeoDeriv_symm_diffeoDeriv Φ.symm _ v)
  refine Prod.ext (funext fun p => Φ.apply_symm_apply _)
    (Prod.ext (funext fun p => h1 _ _) (Prod.ext (funext fun p => ?_) rfl))
  exact h2 _ _ (Φ.apply_symm_apply _) _

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- **The operators are equal.** -/
theorem operator_pushRep (h : Intertwines Φ J J') (r : StripRep d X) :
    (pushRep Φ r).operator J' = r.operator J := by
  funext ξ p
  by_cases hp : p ∈ strip
  · simp only [StripRep.operator, if_pos hp]
    show _ + r.coframe p (diffeoDeriv Φ.symm (Φ (r.map p)) (J' p.1 (Φ (r.map p))
      (diffeoDeriv Φ (r.map p) (r.frame p _)))) + r.potential p (ξ p) = _
    have h1 := h p.1 (r.map p) (r.frame p (fderivWithin ℝ ξ strip p (0, 1)))
    unfold diffeoDeriv
    erw [← h1]
    erw [diffeoDeriv_symm_diffeoDeriv Φ (r.map p)]
  · simp only [StripRep.operator, if_neg hp]

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- The inverse carries the image of a set back onto it. -/
theorem image_symm_eq {T : Set X} {T' : Set X'} (hT : Φ '' T = T') : Φ.symm '' T' = T := by
  rw [← hT, image_image]
  simp

/-- The points of intersection correspond. -/
def intersectionImage (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') :
    ↥(Tα ∩ Tβ) ≃ ↥(Tα' ∩ Tβ') :=
  Φ.toEquiv.subtypeEquiv fun z => by
    rw [← hα, ← hβ]
    exact and_congr Φ.injective.mem_set_image.symm Φ.injective.mem_set_image.symm

/-- A point of intersection goes to its image. -/
@[simp]
theorem coe_intersectionImage (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') (x : ↥(Tα ∩ Tβ)) :
    (intersectionImage hα hβ x : X') = Φ x :=
  rfl

/-- The classes of discs correspond. -/
def classImage (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') {x y : X} {x' y' : X'} (hx : Φ x = x')
    (hy : Φ y = y') : WhitneyClass Tα Tβ x y ≃ WhitneyClass Tα' Tβ' x' y' :=
  PlaneModel.whitneyClassEquiv Φ.toHomeomorph (mapsTo_iff_image_subset.2 hα.le)
    (mapsTo_iff_image_subset.2 hβ.le) (mapsTo_iff_image_subset.2 (image_symm_eq hα).le)
    (mapsTo_iff_image_subset.2 (image_symm_eq hβ).le) hx hy

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ') {x y : X} {x' y' : X'} (hx : Φ x = x')
  (hy : Φ y = y') {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Carrying is conjugation twice. -/
theorem pushRep_eq_conjRep_conjRep (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (r : StripRep d X) :
    pushRep Φ r = conjRep Φ (conjRep (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) r) := by
  have hid : ∀ m : X, diffeoDeriv (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) m =
      ContinuousLinearMap.id ℝ (Fin d → ℂ) := fun m => mfderiv_id
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun p => ?_) (funext fun p => ?_)))
  · show Φ (r.map p) = Φ (r.map (reflectStrip (reflectStrip p)))
    rw [reflectStrip_reflectStrip]
  · show (diffeoDeriv Φ (r.map p)).comp (r.frame p) =
      (diffeoDeriv Φ (r.map (reflectStrip (reflectStrip p)))).comp
        ((diffeoDeriv _ (r.map (reflectStrip (reflectStrip p)))).comp
          (r.frame (reflectStrip (reflectStrip p))))
    rw [reflectStrip_reflectStrip, hid]
    rfl
  · show (r.coframe p).comp (diffeoDeriv Φ.symm (Φ (r.map p))) =
      ((r.coframe (reflectStrip (reflectStrip p))).comp
        (diffeoDeriv (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞)
          (r.map (reflectStrip (reflectStrip p))))).comp
          (diffeoDeriv Φ.symm (Φ (r.map (reflectStrip (reflectStrip p)))))
    rw [reflectStrip_reflectStrip, hid]
    rfl
  · show r.potential p = -(-r.potential (reflectStrip (reflectStrip p)))
    rw [neg_neg, reflectStrip_reflectStrip]

/-- **The carried representative lies over the image class.** -/
theorem isOver_pushRep (hr : r.IsOver φ) :
    (pushRep Φ r).IsOver (classImage hα hβ hx hy φ) := by
  subst hx hy
  have ha₀ : (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).toHomeomorph '' Tβ = Tβ := image_id _
  have hb₀ : (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).toHomeomorph '' Tα = Tα := image_id _
  have h := isOver_conjRep (Φ := Φ) hα hβ (isOver_conjRep ha₀ hb₀ hr)
  rw [pushRep_eq_conjRep_conjRep]
  suffices he : classImage hα hβ rfl rfl φ = classEquiv Φ.toHomeomorph hα hβ x y
      (classEquiv (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞).toHomeomorph ha₀ hb₀ x y φ) from
    he ▸ h
  induction φ using Quot.ind with
  | _ u =>
    refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => ?_))
    show Φ (u.1 z) = Φ (u.1 (reflect (reflect z)))
    rw [show reflect (reflect z) = z from Subtype.ext (by simp)]

/-- The path reflected in `s`, with the opposite sign. -/
def reflectedPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  fun s m => -(J (1 - s) m)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The reflected path is one of almost complex structures. -/
theorem isAlmostComplexPath_reflectedPath (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (reflectedPath J) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s hs m v => ?_, ?_⟩
  · show (-(J (1 - s) m)) ((-(J (1 - s) m)) v) = -v
    simp only [neg_apply, map_neg, neg_neg]
    exact hJ.1 _ (hmem s hs) m v
  · set F : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X → TangentBundle 𝓘(ℝ, Fin d → ℂ) X :=
      fun a => ⟨a.2.1, J a.1 a.2.1 a.2.2⟩ with hF
    have hin : ∀ {G : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X → TangentBundle 𝓘(ℝ, Fin d → ℂ) X},
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞ G
          (Icc 0 1 ×ˢ univ) →
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
          (fun a => F (1 - a.1, G a)) (Icc 0 1 ×ˢ univ) := fun hG =>
      hJ.2.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp
        contMDiff_fst).contMDiffOn.prodMk hG) fun a ha => ⟨hmem _ ha.1, mem_univ _⟩
    refine (hin (hin (hin contMDiffOn_snd))).congr fun a ha => ?_
    refine (Bundle.TotalSpace.mk_inj (F := Fin d → ℂ)).2 ?_
    show (-(J (1 - a.1) a.2.1)) a.2.2 =
      J (1 - a.1) a.2.1 (J (1 - a.1) a.2.1 (J (1 - a.1) a.2.1 a.2.2))
    rw [neg_apply, hJ.1 _ (hmem _ ha.1)]

/-- **The carried representative of the linearised equation at a holomorphic disc is the
linearised equation.** -/
theorem isLinearization_pushRep (h : Intertwines Φ J J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x y φ) (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hlin : r.IsLinearization J) :
    (pushRep Φ r).IsLinearization J' := by
  set ι := Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞
  have ha₀ : ι.toHomeomorph '' Tβ = Tβ := image_id _
  have hb₀ : ι.toHomeomorph '' Tα = Tα := image_id _
  have hJ₁ : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (fun s _ => reflectedPath J s) :=
    GenericPaths.isAlmostComplexFamily_const_iff.2 (isAlmostComplexPath_reflectedPath hJ)
  have hJ' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (fun s _ => J' s) :=
    GenericPaths.isAlmostComplexFamily_const_iff.2 (isAlmostComplexPath_of_intertwines h hJ)
  have hι : IntertwinesConjugateFamily ι (fun s _ => J s) fun s _ => reflectedPath J s := by
    intro t s _ m v
    show mfderiv _ _ id m (J s m v) = -(-(J (1 - (1 - s)) m)) (mfderiv _ _ id m v)
    simp only [mfderiv_id, sub_sub_cancel]
    exact (neg_neg (J s m v)).symm
  have hΦ : IntertwinesConjugateFamily Φ (fun s _ => reflectedPath J s) fun s _ => J' s := by
    intro t s _ m v
    show mfderiv _ _ Φ m ((-(J (1 - s) m)) v) = -J' (1 - s) (Φ m) (mfderiv _ _ Φ m v)
    rw [neg_apply, map_neg, h (1 - s) m v]
  have hu₀ : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) Tα Tβ x y φ :=
    ⟨GenericPaths.isAlmostComplexFamily_const_iff.2 hu.1, hu.2⟩
  have hu₁ := conjDisk_mem_continuationModuli hι hJ₁ ha₀ hb₀ hu₀
  have hmap₁ : ∀ p ∈ strip, (conjRep ι r).map p =
      diskExtension (diskEquiv ι.toHomeomorph u) (stripPoint p) := fun p hp => by
    show r.map (reflectStrip p) = _
    rw [diskEquiv_apply, diskExtension_conjDisk, hmap _ (reflectStrip_mem_strip_iff.2 hp),
      stripPoint_reflectStrip]
    rfl
  have h₂ := isFamilyLinearization_conjRep hΦ hJ' hu₁ (isOver_conjRep ha₀ hb₀ hr) hmap₁
    (isFamilyLinearization_conjRep hι hJ₁ hu₀ hr hmap hlin)
  rw [← pushRep_eq_conjRep_conjRep] at h₂
  exact h₂

/-- The velocity of translation is carried to the velocity of translation. -/
theorem isTranslationVelocity_pushRep (h : Intertwines Φ J J') (hr : r.IsOver φ)
    {v : ℝ × ℝ → Fin d → ℂ} (hv : r.IsTranslationVelocity J v) :
    (pushRep Φ r).IsTranslationVelocity J' v := by
  refine ⟨fun p hp => ?_, by rw [operator_pushRep h]; exact hv.2⟩
  set m := r.map p with hm
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) m
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hnhds : strip ∈ 𝓝 p :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  set G := chartMap (E := Fin d → ℂ) Φ m (Φ m)
  have hG : DifferentiableAt ℝ G (e m) := by
    refine ((contDiffOn_chartMap Φ.contMDiff m (Φ m)).contDiffAt
      ((isOpen_chartMapDomain Φ.continuous m (Φ m)).mem_nhds
        ⟨e.map_source (mem_extChartAt_source m), ?_⟩)).differentiableAt (by simp)
    show Φ (e.symm (e m)) ∈ (chartAt (Fin d → ℂ) (Φ m)).source
    rw [e.left_inv (mem_extChartAt_source m)]
    exact mem_chart_source _ _
  have hU : HasFDerivAt (fun q => e (r.map q)) (fderiv ℝ (fun q => e (r.map q)) p) p :=
    (((contDiffWithinAt_extChartAt_map hr hps (mem_extChartAt_source m)).contDiffAt
      hnhds).differentiableAt (by simp)).hasFDerivAt
  have hsrc : ∀ᶠ q in 𝓝 p, r.map q ∈ e.source :=
    ((contMDiffOn_map hr).continuousOn.continuousAt hnhds).preimage_mem_nhds
      ((isOpen_extChartAt_source m).mem_nhds (mem_extChartAt_source m))
  have hU' : HasFDerivAt (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ (r.map q)))
      ((fderiv ℝ G (e m)).comp (fderiv ℝ (fun q => e (r.map q)) p)) p := by
    refine (hG.hasFDerivAt.comp p hU).congr_of_eventuallyEq (hsrc.mono fun q hq => ?_)
    show _ = extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ (e.symm (e (r.map q))))
    rw [e.left_inv hq]
  show diffeoDeriv Φ m (r.frame p (v p)) =
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ m) (Φ (r.map q))) p (0, 1)
  rw [hU'.fderiv, hv.1 p hp]
  exact (fderiv_chartMap_self Φ.contMDiff m _).symm

end FurtherProofs.DInvariant.FarFloer.Sutured
