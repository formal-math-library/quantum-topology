/-
Framed tori pulled back by partial biholomorphisms.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.PushedFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Transported
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists

/-!
# Framed tori pulled back by local biholomorphisms

Partial biholomorphisms that carry two tori onto two tori, and agree near the common points, pull
the frames of the second tori back to the first ones by their derivatives and keep the angles.

## Main definitions

* `FarFloer.Sutured.pullFrame`: a frame pulled back.
* `FarFloer.Sutured.pullTori`: framed tori pulled back.

## Main results

* `FarFloer.Sutured.extendsLocally_pullTori`: they extend locally.
* `FarFloer.Sutured.contDiffAt_chart_pushDeriv`: partial diffeomorphisms read in charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (pushDeriv)

noncomputable section

namespace FarFloer.Sutured

variable {d : ℕ} {X' X : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A frame of `X` pulled back along `Θ`, by the derivative of the inverse. -/
def pullFrame (Θ : OpenPartialHomeomorph X' X) (frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (z : X') : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Θ.symm (Θ z) :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).comp (frame (Θ z))

/-- The real derivative of a holomorphic map is the complex one. -/
theorem mfderiv_real_eq {f : X' → X} {z : X'}
    (hf : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f z) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f z :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ := by
  have hc := hf.hasMFDerivAt
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) z f)
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f z : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
      (Set.range 𝓘(ℂ, Fin d → ℂ)) (extChartAt 𝓘(ℂ, Fin d → ℂ) z z) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) f z
      ((mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f z :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ) := ⟨hc.1, h2.restrictScalars ℝ⟩
  exact hr.mfderiv

/-- A partial diffeomorphism read in charts is smooth, and its derivative carries the one
derivative of the charts to the other. -/
theorem contDiffAt_chart_pushDeriv [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Θ : OpenPartialHomeomorph X' X}
    (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source) {q w : X'} {z : X}
    (hq : q ∈ Θ.source) (hw : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source)
    (hz : Θ q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Θ ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).symm)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) w q) ∧
      (chartDeriv z (Θ q)).comp (pushDeriv Θ q) = (fderiv ℝ
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Θ ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).symm)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) w q)).comp (chartDeriv w q) := by
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) w with hew
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  have hΘq := hd.contMDiffAt (Θ.open_source.mem_nhds hq)
  have hc : ContDiffAt ℝ ∞ (ez ∘ Θ ∘ ew.symm) (ew q) := by
    have h := (contMDiffAt_iff_of_mem_source (n := ∞) (I := 𝓘(ℝ, Fin d → ℂ))
      (I' := 𝓘(ℝ, Fin d → ℂ)) (x := w) (y := z) (by simpa [ew] using hw)
      (by simpa [ez] using hz)).1 hΘq
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.2
  refine ⟨hc, ?_⟩
  have hcd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (ez ∘ Θ ∘ ew.symm) (ew q) :=
    (hc.differentiableAt (by simp)).mdifferentiableAt
  have hwd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ew q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hzd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ez (Θ q) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hev : (ez ∘ Θ : X' → Fin d → ℂ) =ᶠ[𝓝 q] (ez ∘ Θ ∘ ew.symm) ∘ ew := by
    filter_upwards [(isOpen_extChartAt_source w).mem_nhds hw] with u hu
    exact (congrArg (ez ∘ Θ) (ew.left_inv hu)).symm
  have h1 := mfderiv_comp q hzd (hΘq.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_comp q hcd hwd, mfderiv_eq_fderiv] at h1
  exact h1.symm

variable {Θ : OpenPartialHomeomorph X' X}
  (hΘ : Θ.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ))
include hΘ

/-- The derivative commutes with `i`. -/
theorem pushDeriv_smul {z : X'} (hz : z ∈ Θ.source) (c : ℂ) (v : Fin d → ℂ) :
    pushDeriv Θ z (c • v) = c • pushDeriv Θ z v := by
  simp only [pushDeriv]
  rw [mfderiv_real_eq (hΘ.mdifferentiableAt hz)]
  exact (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Θ z :
    (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).map_smul c v

/-- The derivative is bijective. -/
theorem bijective_pushDeriv {z : X'} (hz : z ∈ Θ.source) :
    Function.Bijective (pushDeriv (m := d) Θ z) := by
  simp only [pushDeriv]
  rw [mfderiv_real_eq (hΘ.mdifferentiableAt hz)]
  exact hΘ.mfderiv_bijective hz

/-- The pulled-back frame is carried to the frame. -/
theorem pushDeriv_pullFrame (frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) {z : X'}
    (hz : z ∈ Θ.source) (v : Fin d → ℂ) :
    pushDeriv Θ z (pullFrame Θ frame z v) = frame (Θ z) v := by
  have h := hΘ.comp_symm_deriv (Θ.map_source hz)
  rw [Θ.left_inv hz] at h
  simp only [pushDeriv]
  rw [mfderiv_real_eq (hΘ.mdifferentiableAt hz)]
  exact DFunLike.congr_fun h (frame (Θ z) v)

/-- The pulled-back frame is bijective where the frame is. -/
theorem bijective_pullFrame {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {z : X'}
    (hz : z ∈ Θ.source) (hb : Function.Bijective (frame (Θ z))) :
    Function.Bijective (pullFrame Θ frame z) :=
  (hΘ.symm.mfderiv_bijective (Θ.map_source hz)).comp hb

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (hd : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source)
  (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target)
include hd hd'

omit hd [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Tangent vectors are pulled back along a partial diffeomorphism that carries one set onto
another. -/
theorem pull_mem_tangentVectors {T : Set X} {T' : Set X'} (hT : T' ⊆ Θ.source) (hΘT : Θ '' T' = T)
    {x : X} {v : Fin d → ℂ} (hv : v ∈ tangentVectors T x) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Θ.symm x : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) v ∈
      tangentVectors T' (Θ.symm x) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  have hmem : ∀ t, c t ∈ Θ.target ∧ Θ.symm (c t) ∈ T' := fun t => by
    obtain ⟨z, hz, hzt⟩ := hΘT.symm ▸ hcT (mem_range_self t)
    exact ⟨hzt ▸ Θ.map_source (hT hz), hzt ▸ (Θ.left_inv (hT hz)).symm ▸ hz⟩
  refine ⟨Θ.symm ∘ c, hd'.comp_contMDiff hc fun t => (hmem t).1,
    range_subset_iff.2 fun t => (hmem t).2, rfl, ?_⟩
  have hdiff : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Θ.symm (c 0) :=
    hΘ.symm.mdifferentiableAt (hmem 0).1
  have h := mfderiv_comp 0
    ((hd'.contMDiffAt (Θ.open_target.mem_nhds (hmem 0).1)).mdifferentiableAt (by simp))
    ((hc 0).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
  exact DFunLike.congr_fun (mfderiv_real_eq hdiff) _

omit hΘ hd' [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Tangent vectors are carried. -/
theorem push_mem_tangentVectors {T : Set X} {T' : Set X'} (hT : T' ⊆ Θ.source)
    (hΘT : MapsTo Θ T' T) {x : X'} {v : Fin d → ℂ} (hv : v ∈ tangentVectors T' x) :
    pushDeriv Θ x v ∈ tangentVectors T (Θ x) := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  refine ⟨Θ ∘ c, hd.comp_contMDiff hc fun t => hT (hcT (mem_range_self t)),
    range_subset_iff.2 fun t => hΘT (hcT (mem_range_self t)), rfl, ?_⟩
  exact DFunLike.congr_fun (mfderiv_comp 0
    ((hd.contMDiffAt (Θ.open_source.mem_nhds (hT (hcT (mem_range_self 0))))).mdifferentiableAt
      (by simp)) ((hc 0).mdifferentiableAt (by simp))) (1 : ℝ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The pulled-back frame spans the tangent vectors. -/
theorem image_pullFrame {T : Set X} {T' : Set X'} (hT : T' ⊆ Θ.source) (hΘT : Θ '' T' = T)
    {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hframe : ∀ x ∈ T, frame x '' realVectors d = tangentVectors T x) {z : X'} (hz : z ∈ T') :
    pullFrame Θ frame z '' realVectors d = tangentVectors T' z := by
  have hzT : Θ z ∈ T := hΘT ▸ mem_image_of_mem Θ hz
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨v, hv, rfl⟩
    have h := pull_mem_tangentVectors hΘ hd' hT hΘT (hframe _ hzT ▸ mem_image_of_mem _ hv :
      frame (Θ z) v ∈ tangentVectors T (Θ z))
    rw [Θ.left_inv (hT hz)] at h
    exact h
  · obtain ⟨v, hv, he⟩ := (hframe _ hzT).symm ▸ push_mem_tangentVectors hd hT
      (mapsTo_iff_image_subset.2 hΘT.le) hw
    exact ⟨v, hv, (bijective_pushDeriv hΘ (hT hz)).1
      ((pushDeriv_pullFrame hΘ frame (hT hz) v).trans he)⟩

omit hd' in
/-- A smooth curve of framed vectors is pulled back to a smooth one. -/
theorem contMDiffOn_pullFrame (hd' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target)
    {T : Set X} {T' : Set X'} (hT : T' ⊆ Θ.source) (hΘT : Θ '' T' = T)
    {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hframe : ∀ (γ : ℝ → X) (s : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s →
      MapsTo γ s T → ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun t => (⟨γ t, frame (γ t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) s)
    (γ : ℝ → X') (s : Set ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s)
    (hγT : MapsTo γ s T') (v : Fin d → ℂ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨γ t, pullFrame Θ frame (γ t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X')) s := by
  have hu := Θ.open_target.uniqueMDiffOn (I := 𝓘(ℝ, Fin d → ℂ))
  have h1 := (hd'.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu).comp
    (hframe (Θ ∘ γ) s (hd.comp hγ fun t ht => hT (hγT ht))
      (fun t ht => hΘT ▸ mem_image_of_mem Θ (hγT ht)) v)
    fun t ht => Θ.map_source (hT (hγT ht))
  refine h1.congr fun t ht => ?_
  have hz := hT (hγT ht)
  have hm := Θ.map_source hz
  simp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (Θ.open_target.mem_nhds hm), Θ.left_inv hz]
  refine congrArg (Bundle.TotalSpace.mk (F := Fin d → ℂ) (γ t)) ?_
  exact (DFunLike.congr_fun (mfderiv_real_eq (hΘ.symm.mdifferentiableAt hm)) _).symm

omit hΘ hd hd' [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a point of both sources, partial biholomorphisms that agree have the same derivatives. -/
theorem pushDeriv_congr {Θ₂ : OpenPartialHomeomorph X' X} {z : X'} (h : Θ =ᶠ[𝓝 z] Θ₂) :
    pushDeriv (m := d) Θ z = pushDeriv Θ₂ z := by
  simp only [pushDeriv]
  rw [h.mfderiv_eq]

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {Θβ : OpenPartialHomeomorph X' X}
  (hΘβ : Θβ.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ))
  (hdβ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θβ Θβ.source)
  (hdβ' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θβ.symm Θβ.target)
  (hα : Tα' ⊆ Θ.source) (hβ : Tβ' ⊆ Θβ.source) (hΘTα : Θ '' Tα' = Tα) (hΘTβ : Θβ '' Tβ' = Tβ)
  (hagree : ∀ z ∈ Tα' ∩ Tβ', Θ =ᶠ[𝓝 z] Θβ) (F : FramedTori (d := d) Tα Tβ)

/-- The framed tori pulled back, by `Θ` along the first torus and by `Θβ` along the second. -/
def pullTori : FramedTori (d := d) Tα' Tβ' where
  frameα := pullFrame Θ F.frameα
  frameβ := pullFrame Θβ F.frameβ
  angle z := F.angle (Θβ z)
  bijective_α z hz := bijective_pullFrame hΘ (hα hz)
    (F.bijective_α _ (hΘTα ▸ mem_image_of_mem Θ hz))
  bijective_β z hz := bijective_pullFrame hΘβ (hβ hz)
    (F.bijective_β _ (hΘTβ ▸ mem_image_of_mem Θβ hz))
  image_α _ hz := image_pullFrame hΘ hd hd' hα hΘTα F.image_α hz
  image_β _ hz := image_pullFrame hΘβ hdβ hdβ' hβ hΘTβ F.image_β hz
  smooth_α := contMDiffOn_pullFrame hΘ hd hd' hα hΘTα F.smooth_α
  smooth_β := contMDiffOn_pullFrame hΘβ hdβ hdβ' hβ hΘTβ F.smooth_β
  isGeneric z hz := F.isGeneric _ ⟨by
    rw [← (hagree z hz).eq_of_nhds]
    exact hΘTα ▸ mem_image_of_mem Θ hz.1, hΘTβ ▸ mem_image_of_mem Θβ hz.2⟩
  rotation z hz v := by
    refine (bijective_pushDeriv hΘ (hα hz.1)).1 ((pushDeriv_pullFrame hΘ _ (hα hz.1) v).trans ?_)
    rw [pushDeriv_congr (hagree z hz), pushDeriv_pullFrame hΘβ _ (hβ hz.2),
      (hagree z hz).eq_of_nhds]
    exact F.rotation _ ⟨(hagree z hz).eq_of_nhds ▸ hΘTα ▸ mem_image_of_mem Θ hz.1,
      hΘTβ ▸ mem_image_of_mem Θβ hz.2⟩ v

omit hdβ hdβ' in
/-- Frames that extend locally are pulled back to frames that do. -/
theorem extendsLocallyAlong_pullFrame {T : Set X} {T' : Set X'} (hT : T' ⊆ Θ.source)
    (hΘT : Θ '' T' = T) {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hframe : ExtendsLocallyAlong T frame) : ExtendsLocallyAlong T' (pullFrame Θ frame) := by
  intro x hx
  set y := Θ x
  obtain ⟨O, hO, hyO, hOs, f, hf, hfF⟩ := hframe y (hΘT ▸ mem_image_of_mem Θ hx)
  set ex := extChartAt 𝓘(ℝ, Fin d → ℂ) x
  set ey := extChartAt 𝓘(ℝ, Fin d → ℂ) y
  set O' := (Θ.source ∩ Θ ⁻¹' O) ∩ ex.source
  have hO' : IsOpen O' :=
    (Θ.isOpen_inter_preimage hO).inter (isOpen_extChartAt_source x)
  refine ⟨O', hO', ⟨⟨hT hx, hyO⟩, mem_extChartAt_source x⟩, inter_subset_right,
    fun a => (fderiv ℝ (ex ∘ Θ.symm ∘ ey.symm) (ey (Θ (ex.symm a)))).comp
      (f (ey (Θ (ex.symm a)))), ?_, fun z hz => ?_⟩
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := ha
    refine ContDiffAt.contDiffWithinAt ?_
    have hg : ContDiffAt ℝ ∞ (ey ∘ Θ ∘ ex.symm) (ex z) := by
      have h := (contMDiffAt_iff_of_mem_source (n := ∞) (I := 𝓘(ℝ, Fin d → ℂ))
        (I' := 𝓘(ℝ, Fin d → ℂ)) (x := x) (y := y) (by simpa [ex] using hz.2)
        (by simpa [ey] using hOs hz.1.2)).1
        (hd.contMDiffAt (Θ.open_source.mem_nhds hz.1.1))
      rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
      exact h.2
    have hh := (contDiffAt_chart_pushDeriv (Θ := Θ.symm) hd' (Θ.map_source hz.1.1) (hOs hz.1.2)
      (z := x) (by rw [Θ.left_inv hz.1.1]; exact hz.2)).1
    have hy : ey (Θ (ex.symm (ex z))) = ey (Θ z) := by rw [ex.left_inv hz.2]
    have himg : ey '' O ∈ 𝓝 (ey (Θ z)) := by
      have h := (chartAt (Fin d → ℂ) y).isOpen_image_of_subset_source hO
        (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact hOs)
      exact (by simpa [ey] using h : IsOpen (ey '' O)).mem_nhds (mem_image_of_mem _ hz.1.2)
    refine ContDiffAt.clm_comp ?_ ?_
    · exact ((hy ▸ hh.fderiv_right (m := ∞) le_rfl).comp (ex z) hg :)
    · exact ((hy ▸ hf.contDiffAt himg).comp (ex z) hg :)
  · obtain ⟨hzT, hzO⟩ := hz
    have hzy : Θ z ∈ T := hΘT ▸ mem_image_of_mem Θ hzT
    beta_reduce
    rw [ex.left_inv hzO.2, ← hfF _ ⟨hzy, hzO.1.2⟩, ← ContinuousLinearMap.comp_assoc,
      ← (contDiffAt_chart_pushDeriv (Θ := Θ.symm) hd' (Θ.map_source hzO.1.1) (hOs hzO.1.2)
        (z := x) (by rw [Θ.left_inv hzO.1.1]; exact hzO.2)).2, Θ.left_inv hzO.1.1]
    refine ContinuousLinearMap.ext fun v => congrArg (chartDeriv x z) ?_
    exact (DFunLike.congr_fun (mfderiv_real_eq
      (hΘ.symm.mdifferentiableAt (Θ.map_source hzO.1.1))) _).symm

/-- The pulled-back tori extend locally. -/
theorem extendsLocally_pullTori (hF : F.ExtendsLocally) :
    (pullTori hΘ hd hd' hΘβ hdβ hdβ' hα hβ hΘTα hΘTβ hagree F).ExtendsLocally :=
  ⟨extendsLocallyAlong_pullFrame hΘ hd hd' hα hΘTα hF.1,
    extendsLocallyAlong_pullFrame hΘβ hdβ hdβ' hβ hΘTβ hF.2⟩

end FarFloer.Sutured
