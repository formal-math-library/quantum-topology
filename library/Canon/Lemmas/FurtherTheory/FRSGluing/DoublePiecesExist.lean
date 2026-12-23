/-
The double of a cut world sheet is the double of the sheet cut along circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.BareSphere
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Circle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePieces
import Canon.Lemmas.FurtherTheory.FRSGluing.SheetPieces

/-!
# The double of a cut world sheet

The double of a world sheet that is cut along an interval or a circle is the double of the sheet cut
along the circles over it.

## Main results

* `FurtherTheory.FRSGluing.exists_isIntervalPieces`: the pieces for an interval.
* `FurtherTheory.FRSGluing.exists_isCirclePieces`: the pieces for a circle.
-/

open CategoryTheory MonoidalCategory BordismB Set TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}

/-- The surface of a double doubles the world sheet. -/
theorem isDoubling_double (D : Double X) :
    IsDoubling X.orientation D.height D.surface.surface D.incl :=
  ⟨D.isBoundaryDefining, D.contMDiff_incl, D.injective_incl, D.injective_mfderiv_incl, D.range_incl,
    D.upper_orientation, D.lower_orientation⟩

/-- The round sphere doubles the flat disc. -/
theorem isDoubling_flatIncl :
    IsDoubling planarDisc.orientation flatHeight (ClosedOrientedManifold.sphere 2) flatIncl :=
  ⟨isBoundaryDefining_flatHeight, contMDiff_flatIncl, injective_flatIncl,
    injective_mfderiv_flatIncl, range_flatIncl, fun s h => (orientation_flatProj s).1 h,
    fun s h => (orientation_flatProj s).2 h⟩

theorem sign_eq_coe_sign (t : ℝ) : Real.sign t = (SignType.sign t : ℝ) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · simp [Real.sign_of_neg h, h]
  · simp
  · simp [Real.sign_of_pos h, h]

/-- A point of a double is known by what it lies over and by its sheet. -/
theorem incl_eq_sheetPoint (D : Double X) {s : D.surface.surface.carrier} {x : X.carrier} {t : ℝ}
    (h : (D.incl s).1 = x) (ht : SignType.sign (D.incl s).2 = SignType.sign t) :
    D.incl s = sheetPoint D x t := by
  subst h
  refine Prod.ext rfl ?_
  show (D.incl s).2 = Real.sign t * √(D.height (D.incl s).1)
  rw [← (isDoubling_double D).incl_level, Real.sqrt_sq_eq_abs, sign_eq_coe_sign, ← ht,
    sign_mul_abs]

/-- There are positive pairs at every point. -/
theorem exists_pair {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (p : S) :
    ∃ v w : TangentSpace (𝓡∂ 2) p, IsPositivePair o p v w := by
  obtain ⟨σ, h0, hσ⟩ := exists_sign_isPositivePair o p
  exact ⟨show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 0 σ,
    show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 1 1, (hσ _ _).2 (by
      simpa [area, tangentCoord] using mul_self_pos.2 h0)⟩

section Interval

variable {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (Y : IntervalCut X f ε M N U U' ψ ψ')

/-- A half-disc, read on the flat disc, preserves orientation. -/
theorem preservesAt_halfDisc (b : Bool) {x : Carrier} (hx : flatCoord x ∈ discCap ε b) :
    planarDisc.orientation.PreservesAt Y.sheet.orientation (Y.cap b ∘ flatCoord) x := by
  obtain ⟨v, w, hvw⟩ := exists_pair planarDisc.orientation x
  refine preservesAt_of_isPositivePair hvw ?_
  have hn : flatCoord ⁻¹' discCap ε b ∈ 𝓝 x :=
    flatPt_flatCoord x ▸ eventually_mem_discCap b hx
  have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Y.cap b ∘ flatCoord) x
      ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (discCap ε b) (flatCoord x)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord x)) :=
    ((((Y.cap_smooth b _ hx).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).comp x
      (contMDiff_flatCoord.mdifferentiable (by simp) x).hasMFDerivAt.hasMFDerivWithinAt
        Subset.rfl).hasMFDerivAt hn
  rw [hd.mfderiv]
  exact (Y.cap_positive b _ hx).2 (flatDeriv v) (flatDeriv w) ((isPositivePair_iff v w).1 hvw)

/-- A world sheet cut along an interval, with the half-discs read on the flat disc. -/
def intervalSurface : CutSurface X.orientation planarDisc.orientation (f ∘ flatCoord)
    (fun x => (flatCoord x).2) ε where
  carrier := Y.sheet.carrier
  orientation := Y.sheet.orientation
  rest := Y.rest
  cap b := Y.cap b ∘ flatCoord
  isClosed_cut := image_chord_eq f ▸ Y.collar.isClosed_interval
  rest_spec x hx := by
    rw [image_chord_eq] at hx
    exact ⟨Y.isLocalDiffeomorphAt_rest Y.collar hx, (Y.rest_smooth x hx).2.1⟩
  cap_spec b x hx := ⟨flatPt_flatCoord x ▸ Y.isLocalDiffeomorphAt_cap b ⟨flatCoord_mem x, hx⟩,
    preservesAt_halfDisc Y b ⟨flatCoord_mem x, hx⟩⟩
  rest_injOn := image_chord_eq f ▸ Y.rest_injOn
  cap_injective b c x y hx hy h := by
    obtain ⟨hb, hxy⟩ := Y.cap_injective b c _ _ ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ h
    exact ⟨hb, flatCoord_injective hxy⟩
  overlap x hx b y hy := Y.overlap x (by rwa [image_chord_eq] at hx) b _ ⟨flatCoord_mem y, hy⟩
  cover y := by
    rw [image_chord_eq]
    refine (Y.cover y).imp id fun ⟨b, p, hp, h⟩ => ⟨b, flatPt p, ?_, ?_⟩
    · rw [flatCoord_flatPt hp.1]
      exact hp.2
    · rw [Function.comp_apply, flatCoord_flatPt hp.1, h]

/-- **The double of a sheet cut along an interval** is the double of the sheet cut along the circle
over it. -/
theorem exists_isIntervalPieces (D : Double X) (D' : Double Y.sheet) :
    ∃ (F : Unit → S2 → D.surface.surface.carrier)
      (K : CutPieces (M := D.surface.surface) F ε D'.surface.surface),
      IsIntervalPieces Y D D' K := by
  obtain ⟨F, K, h1, h2, h3⟩ := exists_cutPieces (intervalSurface Y) (isDoubling_double D)
    (isDoubling_double D') isDoubling_flatIncl Y.collar.width
    (continuous_snd.comp contMDiff_flatCoord.continuous) (fun x hx => Y.collar.spec hx)
    (fun x hx y hy h => flatCoord_injective
      (Y.collar.injOn ⟨flatCoord_mem x, hx⟩ ⟨flatCoord_mem y, hy⟩ h)) (e := fun _ : Unit => id)
    (fun _ u => ⟨contMDiffAt_id, Manifold.Orientation.preservesAt_id _ u⟩)
    (fun _ _ _ _ h => ⟨rfl, h⟩) (fun s => ⟨(), s, rfl⟩)
    fun _ u => (congrArg Prod.snd (flatCoord_flatProj u) :)
  exact ⟨F, K,
    ⟨fun i u hu => incl_eq_sheetPoint D
      ((h1 i u hu).1.trans (congrArg f (flatCoord_flatProj u))) (h1 i u hu).2,
    fun i b u hu => incl_eq_sheetPoint D'
      ((h2 i b u hu).1.trans (congrArg (Y.cap b) (flatCoord_flatProj u))) (h2 i b u hu).2,
    fun s hs => incl_eq_sheetPoint D' (h3 s hs).1 (h3 s hs).2⟩⟩

end Interval

section Circle

variable {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} (Y : CircleCut X f ε i j i' j' φ φ')

/-- A cap, read on the round sphere, is a local diffeomorphism that preserves orientation. -/
theorem cap_comp_coord_spec (b : Bool) {x : Sheet} (hx : coord x ∈ sphereCap ε b) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ coord) x ∧
      sheetOrientation.PreservesAt Y.sheet.orientation (Y.cap b ∘ coord) x := by
  constructor
  · have h := Y.isLocalDiffeomorphAt_cap b hx
    rw [show ofSpace (coord x) = toSheet.symm x from ofSpace_spacePoint _] at h
    exact (toSheet.symm.isLocalDiffeomorph x).comp (𝓡∂ 2) Y.sheet.carrier h
  · obtain ⟨v, w, hvw⟩ := exists_pair sheetOrientation x
    obtain ⟨O, hO, hOsub, hs⟩ := Y.cap_smooth b
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) (Y.cap b) (coord x) :=
      (hs.contMDiffAt (hO.mem_nhds (hOsub hx))).mdifferentiableAt (by simp)
    have hc := contMDiff_coord.mdifferentiable (n := ∞) (by simp) x
    refine preservesAt_of_isPositivePair hvw ?_
    rw [mfderiv_comp_apply x hd hc, mfderiv_comp_apply x hd hc]
    exact (Y.cap_positive b _ hx).2 _ _ (orth_mfderiv_coord x v) (orth_mfderiv_coord x w)
      (det3_coord hvw)

/-- A world sheet cut along a circle, with the caps read on the round sphere. -/
def circleSurface : CutSurface X.orientation sheetOrientation (f ∘ coord)
    (fun x => (coord x).2.2) ε where
  carrier := Y.sheet.carrier
  orientation := Y.sheet.orientation
  rest := Y.rest
  cap b := Y.cap b ∘ coord
  isClosed_cut := image_equator_eq f ▸ Y.collar.isClosed_circle
  rest_spec x hx := by
    rw [image_equator_eq] at hx
    exact ⟨Y.isLocalDiffeomorphAt_rest Y.collar hx, (Y.rest_smooth x hx).2.1⟩
  cap_spec b x hx := cap_comp_coord_spec Y b ⟨sqLength_coord x, hx⟩
  rest_injOn := image_equator_eq f ▸ Y.rest_injOn
  cap_injective b c x y hx hy h := by
    obtain ⟨hb, hxy⟩ := Y.cap_injective b c _ _ ⟨sqLength_coord x, hx⟩ ⟨sqLength_coord y, hy⟩ h
    exact ⟨hb, coord_injective hxy⟩
  overlap x hx b y hy := Y.overlap x (by rwa [image_equator_eq] at hx) b _ ⟨sqLength_coord y, hy⟩
  cover y := by
    rw [image_equator_eq]
    refine (Y.cover y).imp id fun ⟨b, p, hp, h⟩ => ⟨b, spaceMap p, ?_, ?_⟩
    · rw [coord_spaceMap hp.1]
      exact hp.2
    · rw [Function.comp_apply, coord_spaceMap hp.1, h]

/-- The reflection in the plane `y = 0`, in coordinates. -/
theorem coord_flip (u : S2) : coord (toSheet (flip u)) =
    ((spacePoint u).1, -(spacePoint u).2.1, (spacePoint u).2.2) := by
  have h := sqLength_spacePoint u
  conv_lhs => rw [← ofSpace_spacePoint u, flip_ofSpace (h ▸ one_pos)]
  exact coord_spaceMap (by simpa [sqLength] using h)

/-- **The double of a sheet cut along a circle** is the double of the sheet cut along the two
circles over it. -/
theorem exists_isCirclePieces (D : Double X) (D' : Double Y.sheet) :
    ∃ (F : Fin 2 → S2 → D.surface.surface.carrier)
      (K : CutPieces (M := D.surface.surface) F ε D'.surface.surface),
      IsCirclePieces Y D D' K := by
  have hd₀ : IsDoubling sheetOrientation (fun _ => (1 : ℝ))
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)) RoundSheets.incl :=
    isDoubling_double (BareSphere.double k A)
  obtain ⟨F, K, h1, h2, h3⟩ := exists_cutPieces (circleSurface Y) (isDoubling_double D)
    (isDoubling_double D') hd₀ Y.collar.width
    (continuous_snd.comp (continuous_snd.comp contMDiff_coord.continuous))
    (fun x hx => Y.collar.spec hx)
    (fun x hx y hy h => coord_injective
      (Y.collar.injOn ⟨sqLength_coord x, hx⟩ ⟨sqLength_coord y, hy⟩ h))
    (e := ![Sum.inl, Sum.inr])
    (Fin.forall_fin_two.2
      ⟨fun u => ⟨ContMDiff.inl u, Manifold.Orientation.preserves_inl _ _ u⟩,
        fun u => ⟨ContMDiff.inr u, Manifold.Orientation.preserves_inr _ _ u⟩⟩)
    (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨fun _ _ h => ⟨rfl, Sum.inl_injective h⟩, fun _ _ h => nomatch h⟩,
        Fin.forall_fin_two.2 ⟨fun _ _ h => (nomatch h), fun _ _ h => ⟨rfl, Sum.inr_injective h⟩⟩⟩)
    (by rintro (u | u); exacts [⟨0, u, rfl⟩, ⟨1, u, rfl⟩])
    (Fin.forall_fin_two.2
      ⟨fun u => rfl, fun u => (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (coord_flip u) :)⟩)
  refine ⟨F, K, ⟨fun u hu => ⟨incl_eq_sheetPoint D (h1 0 u hu).1 (h1 0 u hu).2,
    incl_eq_sheetPoint D ((h1 1 u hu).1.trans (congrArg f (coord_flip u))) (h1 1 u hu).2⟩,
    fun b u hu => ⟨incl_eq_sheetPoint D' (h2 0 b u hu).1 (h2 0 b u hu).2,
      incl_eq_sheetPoint D' ((h2 1 b u hu).1.trans (congrArg (Y.cap b) (coord_flip u)))
        (h2 1 b u hu).2⟩,
    fun s hs => incl_eq_sheetPoint D' (h3 s hs).1 (h3 s hs).2⟩⟩

end Circle

end FurtherTheory.FRSGluing

end
