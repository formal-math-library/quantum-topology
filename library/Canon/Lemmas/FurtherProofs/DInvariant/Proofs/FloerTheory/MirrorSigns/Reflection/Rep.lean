import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.HeegaardFloer.Conjugation.Disk
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.RegularDiscs
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Reflected representatives

The reflection `(s, t) ↦ (1 - s, t)` exchanges the two edges of the strip and keeps the two ends.
A representative over a class of discs reflects to one over the reflected class, for the subsets
in the other order and the same ends, and its operator for the path `-J_{1-s}` is the reflected
operator with the opposite sign.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirrorRep`: the reflected representative.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirrorChange`: the change of sections by the
  reflection.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.mirrorClass`: the reflected classes.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.operator_mirrorRep`: the reflected operator.
* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.isOver_mirrorRep`: the reflected class of a
  representative. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis

open HeegaardFloer.Conjugation (reflectStrip reflectStrip_reflectStrip reflectStrip_mem_strip_iff
  contDiff_reflectStrip hasFDerivAt_reflectStrip reflectSection reflectDeriv)
open FurtherProofs.DInvariant.HeegaardFloer.Conjugation (mirrorPath)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

/-- The derivative of a reflected function, smooth or not. -/
theorem fderivWithin_mirror_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ → F) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (v : ℝ × ℝ) :
    fderivWithin ℝ (f ∘ reflectStrip) HeegaardFloer.strip p v =
      fderivWithin ℝ f HeegaardFloer.strip (reflectStrip p) (reflectDeriv v) := by
  by_cases hf : DifferentiableWithinAt ℝ f HeegaardFloer.strip (reflectStrip p)
  · rw [Conjugation.fderivWithin_reflectStrip hp hf]
    rfl
  have h : ¬ DifferentiableWithinAt ℝ (f ∘ reflectStrip) HeegaardFloer.strip p := fun h => hf <| by
    have := (show DifferentiableWithinAt ℝ (f ∘ reflectStrip) HeegaardFloer.strip
        (reflectStrip (reflectStrip p)) by rwa [reflectStrip_reflectStrip]).comp (reflectStrip p)
      (hasFDerivAt_reflectStrip (reflectStrip p)).differentiableAt.differentiableWithinAt
      fun _ hq => reflectStrip_mem_strip_iff.2 hq
    simpa [Function.comp_def] using this
  simp [fderivWithin_zero_of_not_differentiableWithinAt hf,
    fderivWithin_zero_of_not_differentiableWithinAt h]

variable {d : ℕ}

/-- The reflection of right-hand sides, with the opposite sign. -/
def mirrorOut (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun := reflectSection (-1)
  map_add' f g := funext fun p => smul_add (-1 : ℝ) (f (reflectStrip p)) (g (reflectStrip p))
  map_smul' c f := funext fun p => smul_comm (-1 : ℝ) c (f (reflectStrip p))

/-- The reflection of unknowns. -/
def mirrorBack (d : ℕ) : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) where
  toFun := reflectSection 1
  map_add' f g := funext fun p => smul_add (1 : ℝ) (f (reflectStrip p)) (g (reflectStrip p))
  map_smul' c f := funext fun p => smul_comm (1 : ℝ) c (f (reflectStrip p))

/-- The value of a reflected right-hand side. -/
@[simp]
theorem mirrorOut_apply (f : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    mirrorOut d f p = -f (reflectStrip p) :=
  neg_one_smul ℝ _

/-- The value of a reflected unknown. -/
@[simp]
theorem mirrorBack_apply (f : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    mirrorBack d f p = f (reflectStrip p) :=
  one_smul ℝ _

/-- A right-hand side reflected twice. -/
theorem mirrorOut_mirrorOut (f : ℝ × ℝ → Fin d → ℂ) : mirrorOut d (mirrorOut d f) = f :=
  funext fun p => by simp

/-- An unknown reflected twice. -/
theorem mirrorBack_mirrorBack (f : ℝ × ℝ → Fin d → ℂ) : mirrorBack d (mirrorBack d f) = f :=
  funext fun p => by simp

variable (d) in
/-- The change of sections by the reflection. -/
def mirrorChange : Orientation.SectionChange (Orientation.sectionSubmodule d)
    (Orientation.targetSubmodule d) (stripForms d) (Orientation.sectionSubmodule d)
    (Orientation.targetSubmodule d) (stripForms d) where
  out := mirrorOut d
  back := mirrorBack d
  bijOn_out := ⟨fun _ hf => Conjugation.reflectSection_mem_stripTargets _ hf,
    (Function.Involutive.injective mirrorOut_mirrorOut).injOn,
    fun f hf => ⟨mirrorOut d f, Conjugation.reflectSection_mem_stripTargets _ hf,
      mirrorOut_mirrorOut f⟩⟩
  bijOn_back := ⟨fun _ hf => Conjugation.reflectSection_mem_stripSections _ hf,
    (Function.Involutive.injective mirrorBack_mirrorBack).injOn,
    fun f hf => ⟨mirrorBack d f, Conjugation.reflectSection_mem_stripSections _ hf,
      mirrorBack_mirrorBack f⟩⟩
  form_mem := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨reflectStrip p, ℓ, reflectStrip_mem_strip_iff.2 hp,
      funext fun u => congrArg ℓ (mirrorBack_apply u p)⟩
  exists_form := by
    rintro q ⟨p, ℓ, hp, rfl⟩
    exact ⟨_, ⟨reflectStrip p, ℓ, reflectStrip_mem_strip_iff.2 hp, rfl⟩, fun u _ => by simp⟩

/-- A reflected border. -/
@[reducible] def mirrorBorder (b : StripBorder d) : StripBorder d :=
  b.transport (mirrorOut d) (mirrorBack d)

/-- A border reflected twice. -/
theorem mirrorBorder_mirrorBorder (b : StripBorder d) : mirrorBorder (mirrorBorder b) = b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [mirrorBorder, SingularInstanton.Border.transport, mirrorOut_mirrorOut,
    mirrorBack_mirrorBack]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The reflected representative. -/
def mirrorRep (r : StripRep d X) : StripRep d X :=
  (fun p => r.map (reflectStrip p), fun p => r.frame (reflectStrip p),
    fun p => r.coframe (reflectStrip p), fun p => -r.potential (reflectStrip p))

section Values

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable (r : StripRep d X) (p : ℝ × ℝ)

/-- The map of a reflected representative. -/
@[simp]
theorem map_mirrorRep : (mirrorRep r).map p = r.map (reflectStrip p) := rfl

/-- The frame of a reflected representative. -/
@[simp]
theorem frame_mirrorRep : (mirrorRep r).frame p = r.frame (reflectStrip p) := rfl

/-- The inverse frame of a reflected representative. -/
@[simp]
theorem coframe_mirrorRep : (mirrorRep r).coframe p = r.coframe (reflectStrip p) := rfl

/-- The potential of a reflected representative. -/
@[simp]
theorem potential_mirrorRep : (mirrorRep r).potential p = -r.potential (reflectStrip p) := rfl

/-- A representative reflected twice. -/
theorem mirrorRep_mirrorRep : mirrorRep (mirrorRep r) = r := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext q <;>
    simp [mirrorRep, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential]

end Values

/-- A path reflected twice. -/
theorem mirrorPath_mirrorPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    mirrorPath (mirrorPath J) = J := by
  funext s x
  show -(-(J (1 - (1 - s)) x)) = J s x
  rw [sub_sub_cancel]
  exact neg_neg _

/-- **The reflected operator** for the path `-J_{1-s}`. -/
theorem operator_mirrorRep (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : ℝ × ℝ → Fin d → ℂ) :
    (mirrorRep r).operator (mirrorPath J) ξ = mirrorOut d (r.operator J (mirrorBack d ξ)) := by
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have hq := reflectStrip_mem_strip_iff.2 hp
    have hd : ∀ v, fderivWithin ℝ (mirrorBack d ξ) HeegaardFloer.strip (reflectStrip p) v =
        fderivWithin ℝ ξ HeegaardFloer.strip p (reflectDeriv v) := fun v => by
      rw [show (mirrorBack d ξ : ℝ × ℝ → Fin d → ℂ) = ξ ∘ reflectStrip from
          funext (mirrorBack_apply ξ), fderivWithin_mirror_apply _ hq, reflectStrip_reflectStrip]
    have h1 : reflectDeriv (1, 0) = -((1, 0) : ℝ × ℝ) := by simp
    have h2 : reflectDeriv (0, 1) = ((0, 1) : ℝ × ℝ) := by simp
    simp only [StripRep.operator, mirrorOut_apply, if_pos hp, if_pos hq, hd, h1, h2, map_neg,
      mirrorBack_apply, reflectStrip_reflectStrip, map_mirrorRep, frame_mirrorRep,
      coframe_mirrorRep, potential_mirrorRep, neg_apply, Conjugation.reflectStrip_fst,
      mirrorPath, neg_add, neg_neg]
    congr 2
    exact map_neg (r.coframe (reflectStrip p)) _
  · simp [StripRep.operator, hp]

/-- The reflection intertwines the operators. -/
theorem intertwines_mirrorRep (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hm : MapsTo (r.operator J) (stripSections d) (stripTargets d)) :
    (mirrorChange d).Intertwines (r.operator J) ((mirrorRep r).operator (mirrorPath J)) where
  isLinearMap := Orientation.isLinearMap_operator r J
  mapsTo _ hu := hm hu
  eq _ _ := operator_mirrorRep r J _

/-- The reflected operator carries sections to right-hand sides where the operator does. -/
theorem mapsTo_mirrorRep {r : StripRep d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hm : MapsTo (r.operator J) (stripSections d) (stripTargets d)) :
    MapsTo ((mirrorRep r).operator (mirrorPath J)) (stripSections d) (stripTargets d) :=
  fun ξ hξ => by
    rw [operator_mirrorRep r J ξ]
    exact Conjugation.reflectSection_mem_stripTargets _
      (hm (Conjugation.reflectSection_mem_stripSections _ hξ))

/-- The frame of a reflected representative read in a chart. -/
theorem frameInChart_mirrorRep (r : StripRep d X) (x : X) :
    (mirrorRep r).frameInChart x = fun p => r.frameInChart x (reflectStrip p) := rfl

/-- An end keeps its side under the reflection. -/
theorem hasEnd_mirrorRep {r : StripRep d X} {x : X} {σ : ℤˣ} (h : r.HasEnd x σ) :
    (mirrorRep r).HasEnd x σ := by
  obtain ⟨l, l', hinv, hl, ⟨R, hR⟩, hmap, hfr, hpot⟩ := h
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => l (1 - s), fun s => l' (1 - s), fun s hs => hinv _ (hmem s hs),
    hl.comp (contDiff_const.sub contDiff_id).contDiffOn hmem,
    ⟨R, fun p hp hpR => hR _ (reflectStrip_mem_strip_iff.2 hp) (by simpa using hpR)⟩,
    ?_, ?_, ?_⟩
  · show ConvergesAtEnd (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map (reflectStrip p)))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ
    exact Conjugation.convergesAtEnd_reflectStrip
      (f := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map q))
      (l := fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) hmap
  · rw [frameInChart_mirrorRep r x]
    exact Conjugation.convergesAtEnd_reflectStrip hfr
  rw [show (mirrorRep r).potential = fun p => -r.potential (reflectStrip p) from
    funext (potential_mirrorRep r)]
  refine FarFloer.Signs.convergesAtEnd_congr_limit
    (Conjugation.convergesAtEnd_neg (Conjugation.convergesAtEnd_reflectStrip hpot)) fun s hs => ?_
  simp only [FarFloer.Signs.derivWithin_comp_one_sub hl hs, ContinuousLinearMap.comp_neg]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Beyond a time at which it is constant the reflected representative is constant. -/
theorem isStaticBeyond_mirrorRep {r : StripRep d X} {R : ℝ} (h : r.IsStaticBeyond R) :
    (mirrorRep r).IsStaticBeyond R := fun s t t' htt ht ht' => by
  obtain ⟨h1, h2, h3⟩ := h (1 - s) t t' htt ht ht'
  simp [Conjugation.reflectStrip, h1, h2, h3]

variable {Tα Tβ : Set X} {x y : X}

/-- The reflected classes, for the two subsets in the other order and the same ends. -/
def mirrorClass : WhitneyClass Tα Tβ x y ≃ WhitneyClass Tβ Tα x y :=
  Conjugation.classEquiv (Homeomorph.refl X) (image_id Tβ) (image_id Tα) x y

/-- A class reflected twice. -/
theorem mirrorClass_mirrorClass (φ : WhitneyClass Tα Tβ x y) :
    mirrorClass (mirrorClass φ) = φ := by
  induction φ using Quot.ind with
  | _ u =>
    exact congrArg (Quot.mk _)
      (Subtype.ext (Conjugation.conjDisk_conjDisk (Homeomorph.refl X) u.1))

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The reflected class**: a reflected representative lies over the reflected class. -/
theorem isOver_mirrorRep {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ) :
    (mirrorRep r).IsOver (mirrorClass φ) := by
  obtain ⟨⟨u, hu, hφ, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩ := hr
  refine ⟨⟨Conjugation.conjDisk (Homeomorph.refl X : C(X, X)) u,
    Conjugation.isWhitneyDisk_conjDisk _ (mapsTo_id _) (mapsTo_id _) rfl rfl hu, hφ ▸ rfl,
    fun p hp => ?_⟩, fun p hp => hinv _ (reflectStrip_mem_strip_iff.2 hp), ?_, ?_, fun t => ?_,
    hasEnd_mirrorRep hx, hasEnd_mirrorRep hy⟩
  · rw [map_mirrorRep, hmap _ (reflectStrip_mem_strip_iff.2 hp),
      Conjugation.stripPoint_reflectStrip, Conjugation.diskExtension_conjDisk]
    rfl
  · exact hsm.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (reflectStrip a.1, a.2))
      ((contDiff_reflectStrip.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
      fun a ha => ⟨reflectStrip_mem_strip_iff.2 ha.1, ha.2⟩
  · exact (hpot.comp contDiff_reflectStrip.contDiffOn
      fun _ hp => reflectStrip_mem_strip_iff.2 hp).neg
  · simp only [map_mirrorRep, frame_mirrorRep, Conjugation.reflectStrip, sub_self, sub_zero]
    exact (hedge t).symm

/-- A reflected representative with smooth limits of the frame has them. -/
theorem isSmoothlyOver_mirrorRep {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y}
    (hr : r.IsSmoothlyOver φ) : (mirrorRep r).IsSmoothlyOver (mirrorClass φ) := by
  refine ⟨isOver_mirrorRep hr.1, fun z σ hz => ?_⟩
  have h := hasEnd_mirrorRep hz
  rw [mirrorRep_mirrorRep] at h
  obtain ⟨l, hl, hc⟩ := hr.2 z σ h
  refine ⟨fun s => l (1 - s), hl.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  rw [frameInChart_mirrorRep r z]
  exact Conjugation.convergesAtEnd_reflectStrip hc

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
