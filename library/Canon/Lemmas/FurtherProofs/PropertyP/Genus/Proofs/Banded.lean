/-
A closed surface of genus two with a band, and coverings of its product with the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RootSurface
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandPairing
import Canon.Lemmas.Surface.TypeEuler

/-!
# Surfaces of genus two with a band

Every `SurfaceNeck` around a surface of genus `k + 1` is covered by a model: the `k`-sheeted cyclic
covering of the product of an annulus and a surface of genus two, which turns across a band of this
surface. The model is a case of a family: the map across the band may be changed by a function `V`
on the product of the band and the time.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface`: a closed surface of genus two with a band, a map to the
  circle and a stable frame.
* `FurtherProofs.PropertyP.BandedSurface.neck`: the neck around it.
* `FurtherProofs.PropertyP.BandedSurface.piece`: the covering for a function `V` and a number of
  sheets.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Canon.Band (phase contDiff_phase phase_of_notMem_Icc)

/-- The space of roots is a countable union of compact sets. -/
instance {W : Type*} [TopologicalSpace W] {k : ℕ} {F : C(W, ℂ)} [SigmaCompactSpace W] :
    SigmaCompactSpace (RootSpace k F) := by
  have h1 : SigmaCompactSpace ℂᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have h2 : SigmaCompactSpace ℂˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  exact (isClosed_eq (F.continuous.comp continuous_fst)
    ((Units.continuous_val.comp continuous_snd).pow k)).sigmaCompactSpace

section Band

variable {S : Type*} {e : ℝ × ℝ → S} {P : Type*}

/-- A family of functions of the height in the band, which are `1` far out, extended by `1`. -/
def bandExtend (e : ℝ × ℝ → S) (F : P × ℝ → ℂ) (p : P × S) : ℂ :=
  extend e (fun q => F (p.1, q.2)) 1 p.2

theorem bandExtend_of_notMem (F : P × ℝ → ℂ) (p : P) {s : S} (h : s ∉ range e) :
    bandExtend e F (p, s) = 1 := extend_apply' _ _ _ h

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

theorem bandExtend_apply (he : IsAnnularBand (𝓡 2) e) (F : P × ℝ → ℂ) (p : P) (q : ℝ × ℝ) :
    bandExtend e F (p, e q) = F (p, q.2) :=
  FactorsThrough.extend_apply (fun a b h => by simp only [(he.injective_mod a b h).1]) _ q

variable [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]

/-- The extended family is smooth. -/
theorem contMDiff_bandExtend (he : IsAnnularBand (𝓡 2) e) {F : P × ℝ → ℂ}
    (hF : ContMDiff (I'.prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ F) {r : ℝ} (hr : ∀ p h, r ≤ |h| → F (p, h) = 1) :
    ContMDiff (I'.prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (bandExtend e F) := by
  rintro ⟨p, s⟩
  by_cases hs : s ∈ range e
  · obtain ⟨q, rfl⟩ := hs
    have hq := he.isLocalDiffeomorph q
    have h1 : ContMDiffAt (I'.prod (𝓡 2)) (I'.prod 𝓘(ℝ)) ∞
        (fun x : P × S => (x.1, (hq.localInverse x.2).2)) (p, e q) :=
      contMDiffAt_fst.prodMk (contDiff_snd.contMDiff.contMDiffAt.comp _
        (hq.localInverse_contMDiffAt.comp (p, e q) contMDiffAt_snd))
    refine ((hF _).comp (p, e q) h1).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hq.localInverse_eventuallyEq_right] with x hx
    have h2 := bandExtend_apply he F x.1 (hq.localInverse x.2)
    rwa [show e (hq.localInverse x.2) = x.2 from hx] at h2
  · have hC : IsClosed (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-r) r)) :=
      ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hC.isOpen_compl.mem_nhds (x := s)
      fun ⟨q, _, hq⟩ => hs ⟨q, hq⟩)] with x hx
    by_cases h : x.2 ∈ range e
    · obtain ⟨q, hq⟩ := h
      refine (congrArg (fun s => bandExtend e F (x.1, s)) hq.symm).trans
        ((bandExtend_apply he F x.1 q).trans (hr _ _ (not_lt.1 fun h => hx ?_)))
      refine ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        abs_le.1 h.le⟩, ?_⟩
      rw [← he.apply_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor, ← hq]
    · exact bandExtend_of_notMem _ _ h

end Band

/-- A closed surface of genus two with a band whose core does not separate it, a map to the circle
which winds once along the core, and an orthonormal frame of the sum of its tangent bundle and a
line. -/
structure BandedSurface where
  /-- The surface. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  isOfType : Surface.IsOfType carrier 2 0 0
  /-- An orientation. -/
  orientation : Manifold.Orientation (𝓡 2) carrier
  /-- The normal parts of the frame. -/
  normal : Fin 3 → carrier → ℝ
  /-- The tangent parts of the frame. -/
  tangent : Fin 3 → (s : carrier) → TangentSpace (𝓡 2) s
  isStableFrame : IsStableFrame (𝓡 2) normal tangent
  /-- The band. -/
  band : ℝ × ℝ → carrier
  isAnnularBand : IsAnnularBand (𝓡 2) band
  isConnected : IsConnected {s | dualMap band s = 1}
  /-- The map to the circle. -/
  angle : C(carrier, Circle)
  contMDiff_angle : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (angle s : ℂ)
  hasDegree : HasDegree (fun s => (angle s : ℂ)) (fun t => band (t, 0)) 1

/-- Smooth functions on the plane which are one far out. -/
structure IsPlaneFun (V : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ V
  eq_one (z : ℂ) : 3 ≤ ‖z‖ → V z = 1

theorem isPlaneFun_one : IsPlaneFun 1 := ⟨contDiff_const, fun _ _ => rfl⟩

/-- A function of the radius in the plane which is used as a time. -/
def planeTime (ζ : ℂ) : ℝ := 8 * (‖ζ‖ ^ 2 - 1)

theorem contDiff_planeTime : ContDiff ℝ ∞ planeTime :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)

namespace BandedSurface

instance : CoeSort BandedSurface Type := ⟨carrier⟩

variable (B : BandedSurface)

instance : TopologicalSpace B := B.topologicalSpace
instance : T2Space B := B.t2Space
instance : CompactSpace B := B.compactSpace
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B := B.chartedSpace
instance : IsManifold (𝓡 2) ∞ B := B.isManifold

instance : ConnectedSpace B :=
  have := B.isOfType.pathConnectedSpace
  inferInstance

/-- The neck around the surface. -/
def neck : SurfaceNeck where
  carrier := B
  normal := B.normal
  tangent := B.tangent
  isStableFrame := B.isStableFrame
  left _ := 1
  right s := B.angle s
  contMDiff_left := contMDiff_const
  contMDiff_right := B.contMDiff_angle
  norm_left _ := norm_one
  norm_right _ := Circle.norm_coe _
  exists_odd := by
    refine ⟨B.orientation, fun s => dualMap B.band s, ?_⟩
    have h := abs_circlePairing_dualMap B.orientation B.isAnnularBand B.contMDiff_angle
      (fun s => Circle.norm_coe _) B.hasDegree
    rw [Int.cast_one, abs_one] at h
    rcases (abs_eq zero_le_one).1 h with h | h
    · exact ⟨1, B.isAnnularBand.contMDiff_dualMap, fun s => Circle.norm_coe _, odd_one,
        by simpa using h⟩
    · exact ⟨-1, B.isAnnularBand.contMDiff_dualMap, fun s => Circle.norm_coe _, odd_one.neg,
        by simpa using h⟩

theorem complexity_neck : B.neck.complexity = 2 := by
  rw [SurfaceNeck.complexity, show AlgebraicTopology.eulerCharacteristic B.neck = _ from
    B.isOfType.eulerCharacteristic_eq_of_compact.2]
  norm_num

variable {V : ℂ → ℂ} (hV : IsPlaneFun V) (k : ℕ)

include hV in
theorem contMDiff_bandExtend_plane : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
    (bandExtend B.band fun p : ℂ × ℝ => phase p.2 * V (p.2 + planeTime p.1 * Complex.I)) := by
  refine contMDiff_bandExtend (r := 3) B.isAnnularBand ?_ fun ζ h hh => ?_
  · have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
        (phase p.2 : ℂ) * V (p.2 + planeTime p.1 * Complex.I) :=
      (contDiff_phase.comp contDiff_snd).mul (hV.contDiff.comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
          (contDiff_planeTime.comp contDiff_fst)).mul contDiff_const)))
    have h2 := h1.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    exact h2
  · rw [phase_of_notMem_Icc fun h1 => by linarith [abs_le.2 h1], Circle.coe_one, one_mul]
    refine hV.eq_one _ (hh.trans ?_)
    simpa using Complex.abs_re_le_norm (h + planeTime ζ * Complex.I)

/-- The map across the band, changed by the function `V` on the product of the band and the time. -/
def hole : C(ℂ × B, ℂ) := ⟨_, (B.contMDiff_bandExtend_plane hV).continuous⟩

/-- The part over an annulus. -/
def region : Opens (RootSpace k (B.hole hV)) where
  carrier := {p | Real.exp (-1) < ‖p.proj.1‖ ∧ ‖p.proj.1‖ < Real.exp 1}
  is_open' := by
    have h : Continuous fun p : RootSpace k (B.hole hV) => ‖p.proj.1‖ :=
      (continuous_fst.comp RootSpace.continuous_proj).norm
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- The functions whose square roots define the covering. -/
def label : Fin 2 → RootSpace k (B.hole hV) → ℂ := ![fun p => p.proj.1, fun p => B.angle p.proj.2]

variable [NeZero k]

theorem isLabelling :
    IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (B.label hV k) (B.region hV k) where
  contMDiffOn := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        (RootSpace.proj : RootSpace k (B.hole hV) → ℂ × B) := RootSpace.contMDiff_proj
    exact Fin.forall_fin_two.2 ⟨(contMDiff_fst.comp h).contMDiffOn,
      (B.contMDiff_angle.comp (contMDiff_snd.comp h)).contMDiffOn⟩
  ne_zero := by
    refine Fin.forall_fin_two.2 ⟨fun p hp h => ?_, fun p _ => Circle.coe_ne_zero _⟩
    have h1 := (Real.exp_pos (-1)).trans hp.1
    rw [show p.proj.1 = 0 from h, norm_zero] at h1
    exact h1.false

theorem isLocalFrameOn : IsLocalFrameOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × EuclideanSpace ℝ (Fin 2)) ∞
    (fun i => VectorField.mpullback (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (RootSpace.proj : RootSpace k (B.hole hV) → ℂ × B)
      (stableFrame planeFrame B.normal B.tangent i)) univ :=
  isLocalFrameOn_mpullback (RootSpace.isLocalDiffeomorph_proj _ ∞)
    (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame B.isStableFrame)

/-- **The covering.** -/
def piece : Piece (Fin 2 → ℤˣ) pairTwist :=
  (B.isLabelling hV k).piece SurfaceNeck.finrank_neck (B.isLocalFrameOn hV k)

/-- The projection of the covering. -/
def base : B.piece hV k → RootSpace k (B.hole hV) :=
  (B.isLabelling hV k).base SurfaceNeck.finrank_neck (B.isLocalFrameOn hV k)

end BandedSurface

end FurtherProofs.PropertyP
