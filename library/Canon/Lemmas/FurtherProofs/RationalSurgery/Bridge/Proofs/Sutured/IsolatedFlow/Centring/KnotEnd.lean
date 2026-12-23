/-
The slab flow of a knot carried to the outside of a tube of the knot.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SheetFoot
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.ExteriorFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Slab
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.MeridianMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Closing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Back

/-!
# The knot end

The slab flow at the end of the fingers of the exterior of a surface goes back along a motion to a
side flow of the outside of a positive tube that runs against the surface, with two meridians as
sutures.  Its state avoids the middle fibres, the angle of the carried sheet gives the map to the
circle that counts them, and the carried open sheet is a section.

## Main definitions

* `Canon.Sutured.KnotEnd`, `Canon.Sutured.KnotEnd.exteriorFlow`

## Main results

* `Canon.Sutured.KnotEnd.isIsolated_image`, `Canon.Sutured.KnotEnd.disjoint_image`
* `Canon.Sutured.KnotEnd.exists_circleMap`, `Canon.Sutured.KnotEnd.isSection`
* `Canon.Sutured.IsSurfaceExterior.nonempty_knotEnd`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery
open _root_.Canon.Sutured.SideFlow (SlabIndex mid outer)

/-- The standard orientation of the three-sphere, as it is read from the other part of the library. -/
@[reducible] def sphereFlowOrientation : Manifold.Orientation (𝓡 3) SphereThree :=
  Manifold.Orientation.ofOther (ManifoldOrientation.sphere 3)

/-- A flow over the slab of the sheet of a knot exterior with an isolated state off the middle
fibres, and a motion that carries it to the outside of a positive tube with two meridians as
sutures. -/
structure KnotEnd (K : Knot) (E : Sutured.Piece SphereThree) (φ : SphereThree → ℂ)
    (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) where
  /-- The knot, parametrised against the surface. -/
  link : _root_.Knot.Link (𝓡 3) SphereThree 1
  /-- Its tube. -/
  tube : _root_.Knot.Tube link
  carrier_eq : link.carrier = K.1.sphereImage
  preservesOrientation : tube.PreservesOrientation sphereFlowOrientation
  tube_eq : ∀ (t : ℝ) (w : ℂ),
    tube.toFun 0 (t, w) = toSphereThree (τ (Circle.exp (-t), (starRingEnd ℂ) w))
  /-- The sign with two meridians as sutures. -/
  sign : SphereThree → ℝ
  isExteriorSide : IsExteriorSide
    (M := { carrier := SphereThree, orientation := ManifoldOrientation.sphere 3 })
    tube 1 E.height sign
  transverse_sign : ∀ x, E.height x = 0 → sign x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, sign y)) x)
  /-- The sign at the end of the fingers. -/
  endSign : SphereThree → ℝ
  contMDiff_endSign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ endSign
  transverse_endSign : ∀ x, E.height x = 0 → endSign x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, endSign y)) x)
  /-- The number of zeros of each kind in the cut. -/
  cutSize : ℕ
  /-- The flow along the sheet. -/
  sheetFlow : SheetFlow sphereFlowOrientation E.height endSign φ
  /-- The flow extended over the slab. -/
  flow : SideFlow sphereFlowOrientation E.height endSign
  /-- The indices of the zeros of index one. -/
  lo : SlabIndex cutSize sheetFlow.size ≃ Fin flow.size
  /-- The indices of the zeros of index two. -/
  hi : SlabIndex cutSize sheetFlow.size ≃ Fin flow.size
  /-- The state. -/
  state : Set SphereThree
  isolated : flow.IsIsolated state
  avoids : ∀ z, Disjoint state (flow.connection (lo (mid z)) (hi (mid z)))
  /-- The middle fibre over a saddle is one orbit. -/
  middle_connected : ∀ z, IsConnected (flow.connection (lo (mid z)) (hi (mid z)))
  /-- The angle of the middle copies of the sheet. -/
  angle : ℝ
  reading : flow.IsSlabReading sheetFlow lo hi angle
  /-- The motion back along the fingers. -/
  motion : ℝ → (SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
  continuous_motion : Continuous fun p : ℝ × SphereThree => motion p.1 p.2
  motion_zero : ∀ x, motion 0 x = x
  preserves_motion : sphereFlowOrientation.Preserves sphereFlowOrientation (motion 1)
  motion_side : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (0 < E.height (motion r x) ↔ 0 < E.height x) ∧
    (E.height (motion r x) = 0 ↔ E.height x = 0)
  sign_motion : ∀ x, E.height x = 0 →
    (0 < sign (motion 1 x) ↔ 0 < endSign x) ∧ (sign (motion 1 x) = 0 ↔ endSign x = 0)

namespace KnotEnd

variable {K : Knot} {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (D : KnotEnd K E φ τ)

/-- The flow carried to the outside of the tube. -/
def exteriorFlow : SideFlow sphereFlowOrientation E.height D.sign :=
  D.flow.carry (D.motion 1) D.preserves_motion E.isCompactSide E.isCompactSide
    D.contMDiff_endSign D.isExteriorSide.contMDiff_sign D.transverse_endSign D.transverse_sign
    (fun x => (D.motion_side 1 (right_mem_Icc.2 zero_le_one) x).1)
    (fun x => (D.motion_side 1 (right_mem_Icc.2 zero_le_one) x).2) D.sign_motion

/-- The motion keeps the open side. -/
theorem height_pos_iff (x : SphereThree) :
    0 < E.height ((D.motion 1).symm x) ↔ 0 < E.height x := by
  conv_rhs => rw [← (D.motion 1).apply_symm_apply x]
  exact (D.motion_side 1 (right_mem_Icc.2 zero_le_one) _).1.symm

/-- The discs of the carried flow are those of the flow, carried. -/
theorem discs_exteriorFlow (i : Fin D.flow.size) (p : SphereThree) :
    (D.motion 1 p ∈ unstableIn E.height D.exteriorFlow.field (D.exteriorFlow.low i) ↔
      p ∈ unstableIn E.height D.flow.field (D.flow.low i)) ∧
    (D.motion 1 p ∈ stableIn E.height D.exteriorFlow.field (D.exteriorFlow.low i) ↔
      p ∈ stableIn E.height D.flow.field (D.flow.low i)) ∧
    (D.motion 1 p ∈ unstableIn E.height D.exteriorFlow.field (D.exteriorFlow.high i) ↔
      p ∈ unstableIn E.height D.flow.field (D.flow.high i)) ∧
    (D.motion 1 p ∈ stableIn E.height D.exteriorFlow.field (D.exteriorFlow.high i) ↔
      p ∈ stableIn E.height D.flow.field (D.flow.high i)) := by
  obtain ⟨hu, hs⟩ := discs_congr (h := E.height ∘ (D.motion 1).symm) (h' := E.height)
    D.height_pos_iff (fieldImage (D.motion 1) D.flow.field)
  have hinj : Injective (D.motion 1 : SphereThree → SphereThree) := (D.motion 1).injective
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [exteriorFlow, SideFlow.carry, SideFlow.ofEdge, SideFlow.map, comp_apply, ← hu, ← hs,
      unstableIn_fieldImage, stableIn_fieldImage, hinj.mem_set_image]

/-- The connections of the carried flow are those of the flow, carried. -/
theorem connection_exteriorFlow (i j : Fin D.flow.size) :
    D.exteriorFlow.connection i j = D.motion 1 '' D.flow.connection i j := by
  ext y
  obtain ⟨p, rfl⟩ : ∃ p, D.motion 1 p = y :=
    ⟨(D.motion 1).symm y, (D.motion 1).apply_symm_apply y⟩
  rw [(show Injective (D.motion 1 : SphereThree → SphereThree) from
    (D.motion 1).injective).mem_set_image]
  exact and_congr (D.discs_exteriorFlow i p).1 (D.discs_exteriorFlow j p).2.2.2

/-- The carried state is isolated. -/
theorem isIsolated_image : D.exteriorFlow.IsIsolated (D.motion 1 '' D.state) :=
  D.isolated.carry _ _ _ _ _ _ _ _ _ _ _ _

/-- The carried state avoids the middle fibres. -/
theorem disjoint_image (z : Fin D.sheetFlow.size) :
    Disjoint (D.motion 1 '' D.state)
      (D.exteriorFlow.connection (D.lo (mid z)) (D.hi (mid z))) := by
  rw [D.connection_exteriorFlow]
  exact (disjoint_image_iff (show Injective (D.motion 1 : SphereThree → SphereThree) from
    (D.motion 1).injective)).2 (D.avoids z)

/-- The map to the circle of the complement of the knot that counts the middle fibres; on the
carried open sheet its real part is negative. -/
theorem exists_circleMap {F : SeifertSurface K.1} (hX : IsSurfaceExterior F τ E φ) :
    ∃ (Φ : C(↥(range (D.link.toCircle 0))ᶜ, Circle)) (g : ℝ → ℝ), Continuous g ∧
      (∀ a, g (a + 2 * π) = g a - 2 * π) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ < 1 / 2 →
        ∀ (hm : D.tube.toFun 0 (t, w) ∈ (range (D.link.toCircle 0))ᶜ) (a : ℝ),
        w = (‖w‖ : ℂ) * Complex.exp (a * Complex.I) → Φ ⟨_, hm⟩ = Circle.exp (g a)) ∧
      (∀ i x (hx : x ∈ (range (D.link.toCircle 0))ᶜ),
        x ∈ unstableIn E.height D.exteriorFlow.field (D.exteriorFlow.low i) →
          (Φ ⟨x, hx⟩ : ℂ) ≠ -Complex.I) ∧
      (∀ j x (hx : x ∈ (range (D.link.toCircle 0))ᶜ),
        x ∈ stableIn E.height D.exteriorFlow.field (D.exteriorFlow.high j) →
          (Φ ⟨x, hx⟩ : ℂ) ≠ Complex.I) ∧
      (∀ i j x (hx : x ∈ (range (D.link.toCircle 0))ᶜ), x ∈ D.exteriorFlow.connection i j →
        ((Φ ⟨x, hx⟩ : ℂ).re < 0 ↔ ∃ z, i = D.lo (mid z) ∧ j = D.hi (mid z))) ∧
      ∀ p (hp : D.motion 1 p ∈ (range (D.link.toCircle 0))ᶜ), 0 < E.height p → φ p = 1 →
        (Φ ⟨D.motion 1 p, hp⟩ : ℂ).re < 0 := by
  obtain ⟨Φ, g, hg, hg₂, hnear, hval⟩ := hX.exists_meridianMap D.tube_eq D.reading.angle_mem
    D.motion D.continuous_motion D.motion_zero D.motion_side
  have key : ∀ x, x ∈ range (D.motion 1) := (D.motion 1).surjective
  refine ⟨Φ, g, hg, hg₂, hnear, fun i x hx hm => ?_, fun j x hx hm => ?_, fun i j x hx hm => ?_,
    fun p hp h0 h1 => ?_⟩
  · obtain ⟨p, rfl⟩ := key x
    have hp := (D.discs_exteriorFlow i p).1.1 hm
    obtain ⟨c, -, hpos, rfl, -⟩ := id hp
    have h0 : 0 < E.height (c 0) := hpos 0 self_mem_Iic
    rw [ne_eq, (hval _ hx ((D.motion_side 1 (right_mem_Icc.2 zero_le_one) _).1.2 h0).le).1,
      (D.motion 1).symm_apply_apply]
    exact fun e => D.reading.notMem_upper _ h0 e i hp
  · obtain ⟨p, rfl⟩ := key x
    have hp := (D.discs_exteriorFlow j p).2.2.2.1 hm
    obtain ⟨c, -, hpos, rfl, -⟩ := id hp
    have h0 : 0 < E.height (c 0) := hpos 0 self_mem_Ici
    rw [ne_eq, (hval _ hx ((D.motion_side 1 (right_mem_Icc.2 zero_le_one) _).1.2 h0).le).2.1,
      (D.motion 1).symm_apply_apply]
    exact fun e => D.reading.notMem_lower _ h0 e j hp
  · obtain ⟨p, rfl⟩ := key x
    replace hm : p ∈ D.flow.connection i j :=
      ⟨(D.discs_exteriorFlow i p).1.1 hm.1, (D.discs_exteriorFlow j p).2.2.2.1 hm.2⟩
    obtain ⟨c, -, hpos, rfl, -⟩ := id hm.1
    have h0 : 0 < E.height (c 0) := hpos 0 self_mem_Iic
    rw [(hval _ hx ((D.motion_side 1 (right_mem_Icc.2 zero_le_one) _).1.2 h0).le).2.2,
      (D.motion 1).symm_apply_apply]
    exact D.reading.middle_iff i j _ hm
  · rw [(hval _ hp ((D.motion_side 1 (right_mem_Icc.2 zero_le_one) _).1.2 h0).le).2.2,
      (D.motion 1).symm_apply_apply, h1, Complex.one_re]
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl D.reading.angle_mem.2.le
      D.reading.angle_mem.1).trans_eq Real.cos_zero

/-- The carried flow rises through the carried sheet. -/
theorem rate_im_pos (hφ : E.IsSheet φ) {p : SphereThree} (hp : 0 < E.height p) (h1 : φ p = 1) :
    0 < rateAlong D.exteriorFlow.field ((fun y => (φ y).im) ∘ (D.motion 1).symm)
      (D.motion 1 p) := by
  show 0 < rateAlong (fieldImage (D.motion 1) D.flow.field) _ _
  rw [rateAlong_fieldImage _ (hφ.contMDiff_im.mdifferentiableAt (by simp))]
  exact D.reading.rise p hp h1

/-- The carried open sheet is a section of the carried flow. -/
theorem isSection (hφ : E.IsSheet φ) :
    D.exteriorFlow.IsSection (D.motion 1 '' {x | 0 < E.height x ∧ φ x = 1}) where
  pos := by
    rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact (D.motion_side 1 (right_mem_Icc.2 zero_le_one) p).1.2 hp
  notMem_stableIn := by
    rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩ i hm
    exact D.reading.notMem_stableIn_low p hp h1 i ((D.discs_exteriorFlow i p).2.1.1 hm)
  notMem_unstableIn := by
    rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩ j hm
    exact D.reading.notMem_unstableIn_high p hp h1 j ((D.discs_exteriorFlow j p).2.2.1.1 hm)
  transverse := by
    rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩
    refine ⟨(fun y => (φ y).im) ∘ (D.motion 1).symm,
      hφ.contMDiff_im.comp (D.motion 1).symm.contMDiff, by simp [h1],
      (D.rate_im_pos hφ hp h1).ne', ?_⟩
    have hre : ∀ᶠ q in 𝓝 p, 0 < (φ q).re ∧ 0 < E.height q :=
      ((Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually
        (lt_mem_nhds (by simp [h1] : (0 : ℝ) < (φ p).re))).and
        (E.isCompactSide.contMDiff.continuous.continuousAt.eventually (lt_mem_nhds hp))
    have hcont : Tendsto (D.motion 1).symm (𝓝 (D.motion 1 p)) (𝓝 p) := by
      simpa using (D.motion 1).symm.continuous.tendsto (D.motion 1 p)
    filter_upwards [hcont.eventually hre] with x hx h0
    refine ⟨(D.motion 1).symm x, ⟨hx.2, ?_⟩, (D.motion 1).apply_symm_apply x⟩
    have hn := hφ.norm_eq_one _ hx.2.le
    have him : (φ ((D.motion 1).symm x)).im = 0 := h0
    rw [← Complex.re_add_im (φ ((D.motion 1).symm x)), him] at hn ⊢
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx.1] at hn
    simp [hn]
  once := by
    intro γ t ht hγ hpos h0 h1
    have hγ' := isMIntegralCurveOn_fieldImage (D.motion 1).symm hγ
    have hfield : fieldImage (D.motion 1).symm D.exteriorFlow.field = D.flow.field :=
      fieldImage_symm (D.motion 1)
    rw [hfield] at hγ'
    obtain ⟨a, ⟨-, ha⟩, ea⟩ := h0
    obtain ⟨b, ⟨-, hb⟩, eb⟩ := h1
    refine D.reading.once _ t ht hγ' (fun u hu => (D.height_pos_iff _).2 (hpos u hu)) ?_ ?_
    · simp [← ea, ha]
    · simp [← eb, hb]

end KnotEnd

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}

/-- **The knot end.**  Given flows along sheets with vanishing pattern after fingers and their
extensions over thin cuts, a surface exterior has a slab flow carried to the outside of a positive
tube that runs against the surface, with an isolated state off the middle fibres. -/
theorem nonempty_knotEnd (hX : IsSurfaceExterior F τ E φ) {g : ℕ}
    (hg : K.1.HasSeifertGenus g) (hF : F.HasGenus g)
    (hsaddle : ∀ {P : Sutured.Piece SphereThree} {ψ : SphereThree → ℂ}, P.IsSheet ψ → P.MeetsEdge ψ
        →
      P.HasReachingRim ψ → P.filled = ∅ →
        ∃ S, P.IsFingerFamily ψ S ∧ S 0 = P.sign ∧ P.IsCrossingSign ψ (S 1) ∧
          ∃ G : SheetFlow sphereFlowOrientation P.height (S 1) ψ, G.HasVanishingPattern)
    (hextend : ∀ {Q : Sutured.Piece SphereThree} {ψ : SphereThree → ℂ} {S : ℝ → SphereThree → ℝ}
      (T : SheetTube Q.height ψ), Q.IsSheet ψ → Q.MeetsEdge ψ → Q.filled = ∅ →
      Q.IsFingerFamily ψ S →
      (∀ᶠ y in 𝓝ˢ (Q.rim ψ), rateAlong T.field (S 1) y = 0) →
      ∀ G : SheetFlow sphereFlowOrientation Q.height (S 1) ψ,
        (∀ᶠ y in 𝓝ˢ (Q.rim ψ), ψ y = 1 → rateAlong G.field Q.height y = -(S 1 y)) →
        G.HasVanishingPattern →
        ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth ψ δ →
          HasIsolatedFlow sphereFlowOrientation (Q.cutHeight ψ δ)
            (fun x => Piece.cutGauge ψ x * S 1 x - Q.height x * (ψ x).im) →
          ∃ (G' : SideFlow sphereFlowOrientation Q.height (S 1))
            (F₀ : SideFlow sphereFlowOrientation (Q.cutHeight ψ δ)
              fun x => Piece.cutGauge ψ x * S 1 x - Q.height x * (ψ x).im)
            (lo hi : SlabIndex F₀.size G.size ≃ Fin G'.size) (x₀ : Set SphereThree) (c : ℝ),
            G'.IsSlabExtension F₀ (Q.sheet ψ) lo hi ∧ F₀.IsIsolated x₀ ∧
              G'.IsSlabReading G lo hi c) :
    Nonempty (KnotEnd K E φ τ) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨E₁, Q, hh, -, -, hsign, hQh, hRQ, ⟨T₁, hT₁, hT₁0, hT₁1⟩, -⟩ :=
    hX.exists_exteriorFlow hg hF (o := sphereFlowOrientation)
      (R := Piece.HasSlabFlow sphereFlowOrientation) (fun _ _ h => h.hasIsolatedFlow) hsaddle
      fun hφ hm hf hv hvS hvR G hG =>
        Piece.exists_hasSlabFlow hextend hφ hm hf hv hvS hvR G hG
  obtain ⟨S, δ, G, G', F₀, lo, hi, x₀, c, hQφ, hS, hS0, hδ, -, hE, hx₀, hread⟩ := hRQ
  obtain ⟨T₂, hT₂, hT₂0, hT₂1⟩ := hT₁.exists_trans (hS.congr_height (hQh.trans hh.symm))
    (hT₁1.trans hS0.symm)
  obtain ⟨L, T, hL, hTpos, hTeq, hside⟩ := hX.exists_isExteriorSide_rev
  obtain ⟨e, hec, -, he0, -, he1, heside, hesign⟩ :=
    hT₂.exists_back sphereFlowOrientation (s := fun x => E₁.sign x / 2)
      (fun x _ => by rw [hT₂0, hT₁0]; constructor <;> constructor <;> intro h <;> linarith)
      isClosed_empty (fun x hx => hx.elim)
  rw [hT₂1] at hesign
  simp only [hh] at heside hesign
  have hend : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) := hS.contMDiff_apply 1
  have hiso := hE.isIsolated_extendedState Q.isCompactSide hend (hδ.2 δ ⟨hδ.1, le_rfl⟩).1
    (((Piece.contMDiff_cutGauge hQφ.contMDiff).mul hend).sub
      (Q.isCompactSide.contMDiff.mul hQφ.contMDiff_im)) hx₀
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G'.contMDiff_field
  have havoid := hE.disjoint_extendedState_middle (hδ.2 δ ⟨hδ.1, le_rfl⟩).1
    (((Piece.contMDiff_cutGauge hQφ.contMDiff).mul hend).sub
      (Q.isCompactSide.contMDiff.mul hQφ.contMDiff_im)) hθ hx₀.1
  have htr := hS.transverse 1
  have hhalf : ∀ x, E.height x = 0 → E₁.sign x / 2 = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, E₁.sign y / 2)) x) :=
    fun x hx hx' => by
      have hs1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) E₁.sign x :=
        (E₁.contMDiff_sign x).mdifferentiableAt (by simp)
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) E.height x :=
        (E.isCompactSide.contMDiff x).mdifferentiableAt (by simp)
      have h0 : E₁.sign x = 0 := by linarith
      have hp := (surjective_mfderiv_pair_iff hd hs1).1
        (hh ▸ E₁.transverse x (hh ▸ hx) (by simp [h0]))
      refine (surjective_mfderiv_pair_iff hd
        (((E₁.contMDiff_sign.div_const 2) x).mdifferentiableAt (by simp))).2 fun a b => ?_
      obtain ⟨w, hwa, hwb⟩ := hp a (2 * b)
      refine ⟨w, hwa, ?_⟩
      have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => E₁.sign y / 2) x w =
          (1 / 2 : ℝ) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) E₁.sign x w := by
        rw [show (fun y => E₁.sign y / 2) = (1 / 2 : ℝ) • E₁.sign from funext fun y => by
          simp; ring]
        exact DFunLike.congr_fun (const_smul_mfderiv hs1 (1 / 2 : ℝ)) w
      exact h2.trans ((congrArg (fun v : ℝ => (1 / 2 : ℝ) * v) hwb).trans (by ring))
  suffices ∀ (h : SphereThree → ℝ) (G₀ : SheetFlow sphereFlowOrientation h (S 1) φ)
      (F₁ : SideFlow sphereFlowOrientation h (S 1))
      (l₁ l₂ : SlabIndex F₀.size G₀.size ≃ Fin F₁.size) (x : Set SphereThree),
      h = E.height → F₁.IsIsolated x →
      (∀ z, Disjoint x (F₁.connection (l₁ (mid z)) (l₂ (mid z)))) →
      (∀ z, IsConnected (F₁.connection (l₁ (mid z)) (l₂ (mid z)))) →
      F₁.IsSlabReading G₀ l₁ l₂ c →
      (∀ y, h y = 0 → S 1 y = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun u => (h u, S 1 u)) y)) →
      Nonempty (KnotEnd K E φ τ) from this Q.height G G' lo hi _ hQh hiso havoid hE.middle hread htr
  rintro h G₀ F₁ l₁ l₂ x rfl hx hdis hmid hr ht
  exact ⟨{
    link := L
    tube := T
    carrier_eq := hL
    preservesOrientation := by
      rw [sphereFlowOrientation, ofOther_sphere]
      exact hTpos
    tube_eq := hTeq
    sign := fun y => E₁.sign y / 2
    isExteriorSide := hh ▸ hside E₁ hh hsign
    transverse_sign := hhalf
    endSign := S 1
    contMDiff_endSign := hend
    transverse_endSign := ht
    cutSize := F₀.size
    sheetFlow := G₀
    flow := F₁
    lo := l₁
    hi := l₂
    state := x
    isolated := hx
    avoids := hdis
    middle_connected := hmid
    angle := c
    reading := hr
    motion := e
    continuous_motion := hec
    motion_zero := he0
    preserves_motion := he1
    motion_side := heside
    sign_motion := hesign }⟩

end IsSurfaceExterior

end FurtherProofs.RationalSurgery.Canon.Sutured

end
