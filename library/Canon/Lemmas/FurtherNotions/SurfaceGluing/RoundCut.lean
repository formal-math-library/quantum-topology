/-
The round sphere cut along its equator.
-/
import Canon.Lemmas.FurtherNotions.FRSGluing.TwiceCutExists

/-!
# The round sphere cut along its equator

A round sphere with a marked point at each pole, cut along its equator, is two such spheres: the
northern half of the old sphere with a lower hemisphere, and the southern half with an upper one.
A second cut splits off a third sphere.

## Main definitions

* `FurtherNotions.SurfaceGluing.poleSphere s c`: the round sphere with points of signs `s` and colours
  `c` at its poles.
* `FurtherNotions.SurfaceGluing.equatorRest`, `FurtherNotions.SurfaceGluing.equatorCap`: the maps of the
  pieces.

## Main results

* `FurtherNotions.SurfaceGluing.exists_surfaceCut_poleSphere`,
  `FurtherNotions.SurfaceGluing.exists_twiceCut_poleSphere`: the sphere that is cut once and twice.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere (S2 heightSign inHemisphere_pole mfderiv_polarCap ofSpace poleMark
  polarCap_injective shifted sqLength sqLength_shifted_pos)
open FurtherTheory.FRSGluing FurtherNotions.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

section Surface

variable {C : Type u}

/-- The round sphere with a marked point of sign `s b` and colour `c b` at the pole `b`, framed by
`(0, 1, 0)`. -/
def poleSphere (s : Bool → Bool) (c : Bool → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range fun b => poleMark (s b) c b
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ h
    rw [(polarCap_injective (inHemisphere_pole b) (inHemisphere_pole b') h).1]

variable {s : Bool → Bool} {c : Bool → C}

theorem shifted_pole (b : Bool) : shifted b (0, 0, heightSign b) = (2 : ℝ) • pole b := by
  cases b <;> norm_num [shifted, heightSign, pole]

theorem poleMark_pt (t : Bool) (b : Bool) : (poleMark t c b).pt = ofSpace (pole b) := by
  show ofSpace (shifted b _) = _
  rw [shifted_pole, DefectTQFT.RoundSheets.ofSpace_smul two_pos (by
    rw [sqLength_pole]; exact one_pos)]

/-- The marked points of the sphere, in the form in which a cut surface has them. -/
theorem hasMark_poleSphere (b : Bool) : HasMark (poleSphere s c) (ofSpace (pole b)) (s b)
    (poleVec (M := ClosedOrientedManifold.sphere 2) id b) (c b) := by
  refine ⟨poleMark (s b) c b, ⟨b, rfl⟩, poleMark_pt _ b, rfl, rfl, 1 / 2, by norm_num, ?_⟩
  have hp : 0 < sqLength (pole b) := by rw [sqLength_pole]; exact one_pos
  have h2 := DefectTQFT.RoundSheets.mfderiv_ofSpace_smul two_pos hp ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  rw [← shifted_pole] at h2
  have h1 := mfderiv_polarCap b (sqLength_shifted_pos b (inHemisphere_pole b))
    ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  have half : ∀ x y z : EuclideanSpace ℝ (Fin 2), y = (2 : ℝ) • x → z = x →
      z = (1 / 2 : ℝ) • y := by
    rintro x _ _ rfl rfl
    rw [smul_smul]
    norm_num
  exact half _ _ _ h2 h1

end Surface

/-- The heights of the points of the round sphere. -/
theorem exists_height_eq {t : ℝ} (ht : |t| ≤ 1) : ∃ u : S2, height u = t := by
  refine ⟨ofSpace (√(1 - t ^ 2), 0, t), ?_⟩
  have h : 0 ≤ 1 - t ^ 2 := by
    have := (sq_le_one_iff_abs_le_one t).2 ht
    linarith
  rw [height, spacePoint_ofSpace_of_sqLength (by
    simp only [sqLength, Real.sq_sqrt h]
    ring)]

/-- The northern half stays in the first sphere, the southern half in the second. -/
def equatorRest (x : S2) : S2 ⊕ S2 :=
  if 0 < height x then Sum.inl x else Sum.inr x

/-- The new lower hemisphere lies in the first sphere, the upper one in the second. -/
def equatorCap (_ : Unit) (b : Bool) (u : S2) : S2 ⊕ S2 :=
  if b then Sum.inr u else Sum.inl u

theorem mem_equators_iff_of_eqOn {f : Unit → S2 → S2} (hf : ∀ u, |height u| < 1 / 2 → f () u = u)
    {x : S2} : x ∈ equators f ↔ height x = 0 := by
  rw [mem_equators_iff]
  constructor
  · rintro ⟨-, u, hu, rfl⟩
    rwa [hf u (by rw [hu]; norm_num)]
  · exact fun h => ⟨(), x, h, hf x (by rw [h]; norm_num)⟩

theorem equatorRest_eventuallyEq_inl {x : S2} (hx : 0 < height x) :
    equatorRest =ᶠ[𝓝 x] Sum.inl := by
  filter_upwards [continuous_height.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
  exact if_pos hy

theorem equatorRest_eventuallyEq_inr {x : S2} (hx : height x < 0) :
    equatorRest =ᶠ[𝓝 x] Sum.inr := by
  filter_upwards [continuous_height.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
  exact if_neg (lt_asymm hy)

theorem mfderiv_equatorRest {x : S2} (hx : height x ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 2) equatorRest x v : EuclideanSpace ℝ (Fin 2)) = v := by
  have hid : (mfderiv (𝓡 2) (𝓡 2) (id : S2 → S2) x v : EuclideanSpace ℝ (Fin 2)) = v := by
    rw [mfderiv_id]
    rfl
  refine Eq.trans ?_ hid
  rcases lt_or_gt_of_ne hx with h | h
  · rw [(equatorRest_eventuallyEq_inr h).mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_inr_comp (I := 𝓡 2) (M := S2) (id : S2 → S2) x) v
  · rw [(equatorRest_eventuallyEq_inl h).mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_inl_comp (I := 𝓡 2) (M' := S2) (id : S2 → S2) x) v

/-- The pieces of the round sphere cut along its equator. -/
def equatorPieces {f : Unit → S2 → S2} (hf : ∀ u, |height u| < 1 / 2 → f () u = u) :
    CutPieces (M := ClosedOrientedManifold.sphere 2) f (1 / 2)
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)) where
  finite_index := inferInstance
  width := by norm_num
  collar_oriented _ u hu := IsOrientedAt.congr (f := id)
    ⟨contMDiff_id u, Orientation.preservesAt_id _ _⟩ <|
      (((continuous_abs.comp continuous_height).continuousAt.eventually
        (Iio_mem_nhds hu)).mono fun v hv => (hf v hv).symm)
  collar_injective _ _ u v hu hv h := ⟨rfl, by rwa [hf u hu, hf v hv] at h⟩
  rest := equatorRest
  cap := equatorCap
  rest_oriented x hx := by
    rw [mem_equators_iff_of_eqOn hf] at hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ((isOrientedAt_inr_comp_iff (g := id)).2 ⟨contMDiff_id x,
        Orientation.preservesAt_id _ _⟩).congr (equatorRest_eventuallyEq_inr h).symm
    · exact ((isOrientedAt_inl_comp_iff (g := id)).2 ⟨contMDiff_id x,
        Orientation.preservesAt_id _ _⟩).congr (equatorRest_eventuallyEq_inl h).symm
  rest_injOn x _ y _ h := by
    simp only [equatorRest] at h
    split_ifs at h
    exacts [Sum.inl.inj h, Sum.inr.inj h]
  cap_oriented _ b u _ := by
    cases b
    · exact (isOrientedAt_inl_comp_iff (g := id)).2 ⟨contMDiff_id u, Orientation.preservesAt_id _ _⟩
    · exact (isOrientedAt_inr_comp_iff (g := id)).2 ⟨contMDiff_id u, Orientation.preservesAt_id _ _⟩
  cap_injective _ _ b c u _ v _ h := by
    cases b <;> cases c
    · exact ⟨rfl, rfl, Sum.inl.inj h⟩
    · exact nomatch h
    · exact nomatch h
    · exact ⟨rfl, rfl, Sum.inr.inj h⟩
  overlap x hx _ b u hu := by
    rw [mem_equators_iff_of_eqOn hf] at hx
    have hu' : -(1 / 2) < side b * height u := hu
    have key : side b * height u < 0 → f () u = u := fun h => hf u (by
      cases b <;> simp only [side, Bool.false_eq_true, if_false, if_true] at h hu' <;>
        rw [abs_lt] <;> constructor <;> linarith)
    constructor
    · intro h
      cases b
      · simp only [equatorRest, equatorCap] at h
        split_ifs at h with h0
        · obtain rfl := Sum.inl.inj h
          have : side false * height x < 0 := by simpa [side] using h0
          exact ⟨this, (key this).symm⟩
        · contradiction
      · simp only [equatorRest, equatorCap] at h
        split_ifs at h with h0
        · obtain rfl := Sum.inr.inj h
          have : side true * height x < 0 := by
            simpa [side] using lt_of_le_of_ne (not_lt.1 h0) hx
          exact ⟨this, (key this).symm⟩
    · rintro ⟨h, rfl⟩
      rw [key h]
      cases b
      · exact if_pos (by simpa [side] using h)
      · exact if_neg (by simpa [side] using h.le)
  cover y := by
    rcases y with u | u
    · rcases lt_or_ge 0 (height u) with h | h
      · exact Or.inl ⟨u, by rw [mem_equators_iff_of_eqOn hf]; exact h.ne', if_pos h⟩
      · exact Or.inr ⟨(), false, u, mem_polarCap_of_nonneg (by norm_num) (by simpa [side] using h),
          rfl⟩
    · rcases lt_or_ge (height u) 0 with h | h
      · exact Or.inl ⟨u, by rw [mem_equators_iff_of_eqOn hf]; exact h.ne, if_neg h.not_gt⟩
      · exact Or.inr ⟨(), true, u, mem_polarCap_of_nonneg (by norm_num) (by simpa [side] using h),
          rfl⟩

section Marked

variable {C : Type u} (s s' : Bool → Bool) (c c' : Bool → C)

/-- Two round spheres: the first has the old northern point and a new southern one, the second a new
northern point and the old southern one. -/
def twoPoleSpheres : DecoratedSurface C :=
  (poleSphere (fun b => if b then s true else s' false) fun b =>
      if b then c true else c' false).sum
    (poleSphere (fun b => if b then s' true else s false) fun b => if b then c' true else c false)

variable {f : Unit → S2 → S2} (hf : ∀ u, |height u| < 1 / 2 → f () u = u)

theorem height_pole (b : Bool) : height (ofSpace (pole b)) = side b := by
  rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole b)]
  cases b <;> simp [pole, side]

theorem isMarked_equatorPieces :
    CutPieces.IsMarked (E := poleSphere s c) (Γ := twoPoleSpheres s s' c c') (equatorPieces hf) s'
      fun _ => c' where
  notMem := by
    rintro _ ⟨b, rfl⟩ h
    have h1 := (mem_equators_iff_of_eqOn hf).1 h
    rw [poleMark_pt, height_pole] at h1
    cases b <;> norm_num [side] at h1
  old := by
    rintro _ ⟨b, rfl⟩
    have hh : height (poleMark (s b) c b).pt = side b := by rw [poleMark_pt, height_pole]
    have hv : (mfderiv (𝓡 2) (𝓡 2) equatorRest (poleMark (s b) c b).pt (poleMark (s b) c b).vec :
        EuclideanSpace ℝ (Fin 2)) = (poleMark (s b) c b).vec := mfderiv_equatorRest (by
      rw [hh]
      cases b <;> norm_num [side]) _
    cases b
    · exact ⟨(poleMark (s false) (fun b => if b then c' true else c false) false).inr,
        Or.inr ⟨_, ⟨false, rfl⟩, rfl⟩, (if_neg (by rw [hh]; norm_num [side])).symm, rfl, rfl, 1,
        one_pos, Eq.trans (show _ = (poleMark (s false) c false).vec from rfl)
          (hv.symm.trans (one_smul ℝ _).symm)⟩
    · exact ⟨(poleMark (s true) (fun b => if b then c true else c' false) true).inl,
        Or.inl ⟨_, ⟨true, rfl⟩, rfl⟩, (if_pos (by rw [hh]; norm_num [side])).symm, rfl, rfl, 1,
        one_pos, Eq.trans (show _ = (poleMark (s true) c true).vec from rfl)
          (hv.symm.trans (one_smul ℝ _).symm)⟩
  new _ b := by
    cases b
    · exact (hasMark_inl_pole_iff (S := poleSphere _ _) (g := id)).2 (hasMark_poleSphere false)
    · exact (hasMark_inr_pole_iff (H := poleSphere _ _) (g := id)).2 (hasMark_poleSphere true)
  only := by
    rintro _ (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
    · cases b
      · exact Or.inr ⟨(), false, congrArg Sum.inl (poleMark_pt _ _)⟩
      · refine Or.inl ⟨_, ⟨true, rfl⟩, (if_pos ?_).symm⟩
        rw [poleMark_pt, height_pole]
        norm_num [side]
    · cases b
      · refine Or.inl ⟨_, ⟨false, rfl⟩, (if_neg ?_).symm⟩
        rw [poleMark_pt, height_pole]
        norm_num [side]
      · exact Or.inr ⟨(), true, congrArg Sum.inr (poleMark_pt _ _)⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

include hf in
/-- **The round sphere cut along its equator is two round spheres.** -/
theorem exists_surfaceCut_poleSphere (U : C) :
    ∃ K : SurfaceCut (poleSphere s c) f (1 / 2) (fun _ => U)
        (twoPoleSpheres s (! ·) c fun _ => U), K.rest = equatorRest ∧ K.cap = equatorCap := by
  obtain ⟨N, proj, h⟩ := exists_isCobordism (isMarked_equatorPieces s (! ·) c (fun _ => U) hf)
  have h0 : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
  exact ⟨.ofPieces _ N proj (isMarked_equatorPieces s (! ·) c (fun _ => U) hf) h
    (SetLike.ext fun a => iff_of_true (h0.elim a 0 ▸ zero_mem _) (h0.elim a 0 ▸ zero_mem _)),
    rfl, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The round sphere with two marked points is one round sphere. -/
theorem isSpheres_poleSphere (U U' : C) :
    IsSpheres (H := poleSphere (fun _ => true) fun b => if b then U' else U) (fun _ : Unit => id)
      (fun _ => U) fun _ => U' where
  oriented _ u := isOrientedAt_id (M := ClosedOrientedManifold.sphere 2) u
  injective _ _ _ _ h := ⟨rfl, h⟩
  surjective y := ⟨(), y, rfl⟩
  marks _ b := hasMark_poleSphere b
  marks_only := by
    rintro _ ⟨b, rfl⟩
    exact ⟨(), b, poleMark_pt _ _⟩

include hf in
/-- **The round sphere cut twice along its equator is two round spheres beside a third one.** -/
theorem exists_twiceCut_poleSphere {U U' : C} {H : DecoratedSurface C}
    {sphere : Unit → S2 → H.surface.carrier} (hs : IsSpheres sphere (fun _ => U) fun _ => U') :
    ∃ T : TwiceCut (poleSphere s c) f (1 / 2) (fun _ => U) (fun _ => U')
        (twoPoleSpheres s (fun _ => false) c fun b => if b then U else U') H,
      T.rest = equatorRest ∧ T.cap = equatorCap ∧ T.sphere = sphere := by
  have h0 : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
  exact exists_twiceCut (E := poleSphere s c)
    (S := twoPoleSpheres s (fun _ => false) c fun b => if b then U else U') (U := fun _ => U)
    (U' := fun _ => U') (equatorPieces hf) (isMarked_equatorPieces s (fun _ => false) c _ hf) hs
    fun _ _ a _ => (h0.elim 0 a) ▸ zero_mem _

end Marked

end FurtherNotions.SurfaceGluing

end
