/-
Two balls with arcs over the round two-point sphere.
-/
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.FlatFilling
import Canon.Lemmas.DefectTQFT.FRS.RoundTwoPoint
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Balls with arcs over the round two-point sphere

Two spheres with marks at the ends of their horizontal diameters, each turned by a quarter turn,
are a double of the round sphere with two fields, and two balls with straight arcs fill it, the one
over the upper sheet with the left objects of the fields and the other with the right ones.

## Main definitions

* `FurtherTheory.TwoPoint.turnedSphereDouble φ hφ`: the double.

## Main results

* `FurtherTheory.TwoPoint.isSphereDoubleCoord_turned`: its reading by the points of space.
* `FurtherTheory.TwoPoint.exists_isArcBalls_turnedSphereDouble`: the two balls, for all coupons.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.ArcBall
open DefectTQFT.FlatDisc (turn contMDiff_turn turn_injective turn_surjective spacePoint_turn
  spaceRate_turn injective_mfderiv_turn spaceRate toE3_spaceRate)

noncomputable section

universe w v u

namespace FurtherTheory.TwoPoint

/-- The quarter turn of space as an isometry: two reflections in planes. -/
def spaceTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((Submodule.span ℝ {toE3 (1, 0, 1)})ᗮ.reflection).trans
    ((Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection)

theorem toE3_one_zero_one_ne : toE3 (1, 0, 1) ≠ 0 := fun h => by
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  simp [toE3_apply] at this

theorem det_spaceTurn : LinearMap.det (spaceTurn.toLinearEquiv :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have h1 := (Submodule.span ℝ {toE3 (1, 0, 1)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton toE3_one_zero_one_ne, pow_one] at h1
  have h2 := (Submodule.span ℝ
    {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h2
  refine Eq.trans ?_ (by norm_num : (-1 : ℝ) * -1 = 1)
  unfold spaceTurn
  exact (LinearMap.det_comp _ _).trans (congrArg₂ (· * ·) h2 h1)

theorem spaceTurn_toE3 (p : ℝ × ℝ × ℝ) : spaceTurn (toE3 p) = toE3 (ArcBall.rotation p) := by
  unfold spaceTurn
  rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;>
    simp [toE3_apply, ArcBall.rotation_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      PiLp.inner_apply] <;> ring

theorem preserves_turn : (ClosedOrientedManifold.sphere 2).orientation.Preserves
    (ClosedOrientedManifold.sphere 2).orientation turn := by
  have h : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (Manifold.sphereEquiv spaceTurn) := by
    rw [Manifold.preserves_sphereEquiv_iff, det_spaceTurn]
    norm_num
  have he : (Manifold.sphereEquiv spaceTurn : S2 → S2) = turn := funext fun s => Subtype.ext <|
    (Manifold.coe_sphereEquiv _ s).trans <| (congrArg spaceTurn (toE3_spacePoint s).symm).trans <|
      (spaceTurn_toE3 _).trans <| (congrArg toE3 (spacePoint_turn s).symm).trans <|
        toE3_spacePoint _
  rw [he] at h
  exact h

theorem turn_endPoint (r : Fin 2) : turn (endPoint r) = polePt (decide (r = 0)) := by
  have h : spacePoint (endPoint r) = (ribbonSign r, 0, 0) :=
    toE3_injective ((toE3_spacePoint _).trans ((coe_endPoint r).trans (by
      ext i; fin_cases i <;> simp [toE3_apply])))
  rw [polePt_eq, ← ofSpace_spacePoint (turn (endPoint r)), spacePoint_turn, h,
    ← ofSpace_smul two_pos (show 0 < sqLength (ArcBall.rotation (ribbonSign r, 0, 0)) by
      fin_cases r <;> simp [ArcBall.rotation_apply, sqLength, ribbonSign])]
  fin_cases r <;> simp [ArcBall.rotation_apply, heightSign, ribbonSign]

theorem mfderiv_turn_endMark {C : Type u} (c : Fin 2 → C) (r : Fin 2) :
    HEq (mfderiv (𝓡 2) (𝓡 2) turn (endMark c r).pt (endMark c r).vec)
      (poleVec (decide (r = 0)) (0, 2, 0)) := by
  have hr : spaceRate (endMark c r).pt (endMark c r).vec = (0, 1, 0) := by
    refine toE3_injective (((toE3_spaceRate _ _).trans
      (CGP.spaceVector_sphereTangent (endPoint r) (EuclideanSpace.single 1 1)
        (CGP.inner_single_one (endPoint_one r)))).trans ?_)
    ext i
    fin_cases i <;> simp [toE3_apply]
  have h1 : toE3 (0, 1, 0) = CGP.spaceVector (turn (endMark c r).pt)
      (mfderiv (𝓡 2) (𝓡 2) turn (endMark c r).pt (endMark c r).vec) :=
    Eq.trans (congrArg toE3 ((spaceRate_turn _ _).trans ((congrArg ArcBall.rotation hr).trans
      (by simp [ArcBall.rotation_apply]))).symm) (toE3_spaceRate _ _)
  have h2 : CGP.spaceVector (polePt (decide (r = 0))) (poleVec (decide (r = 0)) (0, 2, 0)) =
      toE3 (0, 1, 0) := by
    refine (spaceVector_mfderiv_ofSpace (sqLength_polePt_pos _)).trans ?_
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases r <;> norm_num [shifted, sqLength, heightSign, h4]
  have key : ∀ p q : S2, p = q → ∀ (u : TangentSpace (𝓡 2) p) (v : TangentSpace (𝓡 2) q),
      CGP.spaceVector p u = CGP.spaceVector q v → HEq u v := by
    rintro p _ rfl u v huv
    exact heq_of_eq (CGP.spaceVector_injective p huv)
  exact key _ _ (turn_endPoint r) _ _ (h1.symm.trans h2.symm)

/-- Two turned spheres over the sheet, the lower one reflected. -/
def turnedPairIncl : C(S2 ⊕ S2, Sheet × ℝ) :=
  RoundSheets.incl.comp ⟨Sum.map turn turn, contMDiff_turn.continuous.sumMap
    contMDiff_turn.continuous⟩

theorem contMDiff_sumMap_turn : ContMDiff (𝓡 2) (𝓡 2) ∞ (Sum.map turn turn) :=
  contMDiff_turn.sumMap contMDiff_turn

theorem mfderiv_fst_turned_inl (p : S2) (u : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) (Sum.inl p) u =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (turn p) (mfderiv (𝓡 2) (𝓡 2) turn p u) :=
  (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
    (fun y => (turnedPairIncl y).1) p) u).symm.trans
    (mfderiv_comp_apply p (toSheet.mdifferentiable (by simp) _)
      (contMDiff_turn.mdifferentiable (by simp) _) u)

theorem mfderiv_fst_turned_inr (p : S2) (u : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) (Sum.inr p) u =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (RoundSheets.flip (turn p))
        (mfderiv (𝓡 2) (𝓡 2) RoundSheets.flip (turn p) (mfderiv (𝓡 2) (𝓡 2) turn p u)) :=
  ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ 2) (M := S2) (M' := S2)
    (fun y => (turnedPairIncl y).1) p) u).symm.trans
    (mfderiv_comp_apply (g := toSheet ∘ RoundSheets.flip) p
      ((toSheet.mdifferentiable (by simp) _).comp _ (RoundSheets.flip.mdifferentiable (by simp) _))
      (contMDiff_turn.mdifferentiable (by simp) _) u)).trans
    (mfderiv_comp_apply _ (toSheet.mdifferentiable (by simp) _)
      (RoundSheets.flip.mdifferentiable (by simp) _) _)

theorem injective_mfderiv_turnedPairIncl (s : S2 ⊕ S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) turnedPairIncl s) := by
  have hd : MDifferentiableAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) turnedPairIncl s :=
    (contMDiff_incl.comp contMDiff_sumMap_turn).mdifferentiable (by simp) s
  intro v w h
  have hv : mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) s v =
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) s w := by
    rw [show (fun y => (turnedPairIncl y).1) = Prod.fst ∘ turnedPairIncl from rfl,
      mfderiv_comp s mdifferentiableAt_fst hd, mfderiv_fst]
    exact congrArg Prod.fst h
  rcases s with p | p
  · replace hv := (mfderiv_fst_turned_inl p v).symm.trans (hv.trans (mfderiv_fst_turned_inl p w))
    exact injective_mfderiv_turn p
      (((toSheet.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1 hv)
  · replace hv := (mfderiv_fst_turned_inr p v).symm.trans (hv.trans (mfderiv_fst_turned_inr p w))
    exact injective_mfderiv_turn p (((RoundSheets.flip.isLocalDiffeomorph _).bijective_mfderiv
      (by simp)).1 (((toSheet.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1 hv))

theorem sheet_above {C : Type u} (c : Fin 2 → C) (r : Fin 2) :
    HEq (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) (Sum.inl (endMark c r).pt)
      (endMark c r).vec) (sheetVec (decide (r = 0)) (0, 2, 0)) := by
  rw [mfderiv_fst_turned_inl]
  have key : ∀ p q : S2, p = q → ∀ (u : TangentSpace (𝓡 2) p) (v : TangentSpace (𝓡 2) q),
      HEq u v → HEq (mfderiv (𝓡 2) (𝓡∂ 2) toSheet p u) (mfderiv (𝓡 2) (𝓡∂ 2) toSheet q v) := by
    rintro p _ rfl u _ ⟨⟩
    rfl
  exact key _ _ (turn_endPoint r) _ _ (mfderiv_turn_endMark c r)

theorem sheet_below {C : Type u} (c : Fin 2 → C) (r : Fin 2) :
    HEq (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (turnedPairIncl y).1) (Sum.inr (endMark c r).pt)
      (endMark c r).vec) (sheetVec (decide (r = 0)) (0, -2, 0)) := by
  rw [mfderiv_fst_turned_inr]
  have key : ∀ p q : S2, p = q → ∀ (u : TangentSpace (𝓡 2) p) (v : TangentSpace (𝓡 2) q),
      HEq u v → HEq (mfderiv (𝓡 2) (𝓡∂ 2) toSheet (RoundSheets.flip p)
          (mfderiv (𝓡 2) (𝓡 2) RoundSheets.flip p u))
        (mfderiv (𝓡 2) (𝓡∂ 2) toSheet (RoundSheets.flip q)
          (mfderiv (𝓡 2) (𝓡 2) RoundSheets.flip q v)) := by
    rintro p _ rfl u _ ⟨⟩
    rfl
  refine (key _ _ (turn_endPoint r) _ _ (mfderiv_turn_endMark c r)).trans ?_
  rw [mfderiv_flip_poleVec, flip_polePt]
  rfl

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C}

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] in
theorem turn_mark_pt (c : Fin 2 → C) (n : Fin 2) :
    toSheet (turn (endMark c n).pt) = toSheet (polePt (decide (n = 0))) :=
  congrArg toSheet (turn_endPoint n)

/-- Two spheres with marks on their horizontal diameters, turned, are a double of the round
sphere with two fields. -/
def turnedSphereDouble (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) : Double (spherePair φ hφ) where
  height _ := 1
  isBoundaryDefining := (sphereDouble φ hφ).isBoundaryDefining
  surface := (arcSphere ![l true, l false]).sum (arcSphere ![r true, r false])
  incl := turnedPairIncl
  contMDiff_incl := contMDiff_incl.comp contMDiff_sumMap_turn
  injective_incl := (sphereDouble φ hφ).injective_incl.comp
    (turn_injective.sumMap turn_injective)
  injective_mfderiv_incl := injective_mfderiv_turnedPairIncl
  range_incl :=
    ((turn_surjective.sumMap turn_surjective).range_comp _).trans (sphereDouble φ hφ).range_incl
  upper_orientation := by
    rintro (p | p) h
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ p).1
        ((preserves_toSheet (turn p)).comp (preserves_turn p)
          (toSheet.mdifferentiable (by simp) _) (contMDiff_turn.mdifferentiable (by simp) _))
    · exact absurd (show (0 : ℝ) < -1 from h) (by norm_num)
  lower_orientation := by
    rintro (p | p) h
    · exact absurd (show (1 : ℝ) < 0 from h) (by norm_num)
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ p).1
        ((reverses_toSheet_flip (turn p)).comp (preserves_turn p)
          ((toSheet.mdifferentiable (by simp) _).comp _
            (RoundSheets.flip.mdifferentiable (by simp) _))
          (contMDiff_turn.mdifferentiable (by simp) _))
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b above := by
    obtain ⟨n, rfl⟩ : ∃ n : Fin 2, decide (n = 0) = b := by cases b <;> decide
    have hq : ∀ (u : TangentSpace (𝓡∂ 2) (toSheet (polePt (decide (n = 0))))),
        ∀ q, q = toSheet (polePt (decide (n = 0))) → ∀ u' : TangentSpace (𝓡∂ 2) q, HEq u' u →
          (IsPositivePair sheetOrientation (toSheet (polePt (decide (n = 0)))) u
              (sheetVec (decide (n = 0)) (-heightSign (decide (n = 0)), 0, 0)) →
            IsPositivePair sheetOrientation (toSheet (polePt (decide (n = 0)))) u'
              (sheetVec (decide (n = 0)) (-heightSign (decide (n = 0)), 0, 0))) ∧
          (IsPositivePair sheetOrientation (toSheet (polePt (decide (n = 0))))
              (sheetVec (decide (n = 0)) (-heightSign (decide (n = 0)), 0, 0)) u →
            IsPositivePair sheetOrientation (toSheet (polePt (decide (n = 0))))
              (sheetVec (decide (n = 0)) (-heightSign (decide (n = 0)), 0, 0)) u') := by
      rintro u _ rfl _ ⟨⟩
      exact ⟨id, id⟩
    cases above
    · refine ⟨MarkedPoint.inr (endMark ![r true, r false] n), Or.inr ⟨_, ⟨n, rfl⟩, rfl⟩,
        Prod.ext ?_ (show (-1 : ℝ) = -1 * Real.sqrt 1 by simp), rfl, ?_, ?_⟩
      · exact congrArg toSheet ((congrArg RoundSheets.flip (turn_endPoint n)).trans (flip_polePt _))
      · show (![r true, r false] : Fin 2 → C) n = r (decide (n = 0))
        fin_cases n <;> rfl
      · exact (hq _ _ (congrArg toSheet ((congrArg RoundSheets.flip (turn_endPoint n)).trans
          (flip_polePt _))) _ (sheet_below _ n)).2 (isPositivePair_sheetVec (by
            fin_cases n <;> norm_num [RibbonGraphB.det3, shifted, heightSign]))
    · refine ⟨MarkedPoint.inl (endMark ![l true, l false] n), Or.inl ⟨_, ⟨n, rfl⟩, rfl⟩,
        Prod.ext (turn_mark_pt _ n) (show (1 : ℝ) = 1 * Real.sqrt 1 by simp), rfl, ?_, ?_⟩
      · show (![l true, l false] : Fin 2 → C) n = l (decide (n = 0))
        fin_cases n <;> rfl
      · exact (hq _ _ (turn_mark_pt _ n) _ (sheet_above _ n)).1 (isPositivePair_sheetVec (by
            fin_cases n <;> norm_num [RibbonGraphB.det3, shifted, heightSign]))
  marks_bulk_opposite b m hm m' hm' h1 h1' h2 h2' := by
    rcases hm with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩
    swap
    · exact absurd (show (0 : ℝ) < -1 from h2) (by norm_num)
    rcases hm' with ⟨_, ⟨a', rfl⟩, rfl⟩ | ⟨_, ⟨a', rfl⟩, rfl⟩
    · exact absurd (show (1 : ℝ) < 0 from h2') (by norm_num)
    have ha : decide (a = 0) = b :=
      polePt_injective (toSheet.injective ((turn_mark_pt _ a).symm.trans h1))
    have ha' : decide (a' = 0) = b := polePt_injective (toSheet.injective
      (((congrArg toSheet ((congrArg RoundSheets.flip (turn_endPoint a')).trans
        (flip_polePt _))).symm).trans h1'))
    obtain rfl : a' = a := by
      revert ha ha'
      fin_cases a <;> fin_cases a' <;> cases b <;> simp
    refine ⟨1, one_pos, ?_⟩
    have hc : ∀ p q : Sheet, p = q → ∀ (u : TangentSpace (𝓡∂ 2) p)
        (v : TangentSpace (𝓡∂ 2) q), HEq u v → tangentCoord u = tangentCoord v := by
      rintro p _ rfl u _ ⟨⟩
      rfl
    refine (hc _ _ (congrArg toSheet ((congrArg RoundSheets.flip (turn_endPoint a')).trans
      (flip_polePt _))) _ _ (sheet_below _ a')).trans (Eq.trans ?_
      (congrArg (fun x => -(1 : ℝ) • x) (hc _ _ (turn_mark_pt _ a') _ _ (sheet_above _ a'))).symm)
    have h : sheetVec (decide (a' = 0)) (0, -2, 0) =
        (-1 : ℝ) • sheetVec (decide (a' = 0)) (0, 2, 0) := by
      rw [show ((0, -2, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • (0, 2, 0) by simp]
      simp only [sheetVec, poleVec]
      exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
    exact congrArg tangentCoord h
  marks_bdry b := b.elim
  marks_over := by
    rintro _ (⟨_, ⟨n, rfl⟩, rfl⟩ | ⟨_, ⟨n, rfl⟩, rfl⟩)
    · exact Or.inl ⟨decide (n = 0), (turn_mark_pt _ n).symm⟩
    · exact Or.inl ⟨decide (n = 0), (congrArg toSheet
        ((congrArg RoundSheets.flip (turn_endPoint n)).trans (flip_polePt _))).symm⟩

variable (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The coordinates on the two turned spheres: their points of space after the turn. -/
def turnedCoord : S2 ⊕ S2 → Fin 2 × (ℝ × ℝ × ℝ) :=
  Sum.elim (fun q => (0, spacePoint (turn q))) fun q => (1, spacePoint (turn q))

/-- The two turned spheres are read by their points of space. -/
theorem isSphereDoubleCoord_turned :
    IsSphereDoubleCoord (sphereTwoPoint φ hφ) (turnedSphereDouble φ hφ) turnedCoord := by
  have h := isSphereDoubleCoord_sphereTwoPoint φ hφ
  rintro (q | q)
  · exact h (Sum.inl (turn q))
  · exact h (Sum.inr (turn q))

variable [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- The image of a condition read in space under the inclusion of one of two balls. -/
theorem map_readSet {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {j : X → Y} {f : Y → ℝ × ℝ × ℝ}
    (hj : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j)
    (hs : ∀ x v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x v = v)
    (hf : MDifferentiable (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f)
    (P : (ℝ × ℝ × ℝ) → C → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop)
    (z : Σ y : Y, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) :
    z ∈ (BordismFigure.map j (({z | P (f (j z.1)) z.2.2.2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) z.1 z.2.1)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) z.1 z.2.2.1)}, ∅) :
          BordismFigure C X)).1 ↔
      z.1 ∈ range j ∧ P (f z.1) z.2.2.2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f z.1 z.2.1)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f z.1 z.2.2.1) := by
  have hd : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (f ∘ j) x v =
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) f (j x)
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x v) := fun x v =>
    mfderiv_comp_apply x (hf _) (hj x) v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mem_range_self _, by simpa only [mem_ofPred_eq, hd] using hy⟩
  · obtain ⟨w, τ, n, c⟩ := z
    rintro ⟨⟨x, rfl⟩, hz⟩
    refine ⟨⟨x, τ, n, c⟩, ?_, ?_⟩
    · simpa only [mem_ofPred_eq, hd, hs] using hz
    · exact Sigma.ext rfl (heq_of_eq (Prod.ext (hs x τ) (Prod.ext (hs x n) rfl)))

/-- The turned spheres are filled by two balls with straight arcs, for all coupons: the ball over
the upper sheet has the left objects of the fields, the other the right ones, from north to
south. -/
theorem exists_isArcBalls_turnedSphereDouble
    (coupon : ∀ n, (![l, r] : Fin 2 → Bool → C) n true ⟶ ((![l, r] : Fin 2 → Bool → C) n false)ᘁ) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty (turnedSphereDouble φ hφ).surface,
      IsArcBalls turnedCoord ![l, r] coupon M := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  let U : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty)
      (turnedSphereDouble φ hφ).surface :=
    ⟨B.W.sum B.W, (arcInBall B ![l true, l false] (coupon 0)).juxtapose
      (arcInBall B ![r true, r false] (coupon 1)) hδ, 0⟩
  let Ψ : B.W.carrier ⊕ B.W.carrier → Fin 2 × (ℝ × ℝ × ℝ) :=
    Sum.elim (fun x => (0, ballPoint B x)) fun x => (1, ballPoint B x)
  set f : B.W.carrier ⊕ B.W.carrier → ℝ × ℝ × ℝ := fun x => (Ψ x).2 with hfdef
  have hf : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f := by
    rw [show f = Sum.elim (ballPoint B) (ballPoint B) from funext fun x => by cases x <;> rfl]
    exact (contMDiff_ballPoint B).sumElim (contMDiff_ballPoint B)
  have hl : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (Sum.inl : B.W.carrier → B.W.carrier ⊕ B.W.carrier) x v = v := fun x v => by
    have h := Manifold.mfderiv_inl_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
      (M := B.W.carrier) (M' := B.W.carrier) id x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  have hr : ∀ x (v : TangentSpace (𝓡∂ (2 + 1)) x), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (Sum.inr : B.W.carrier → B.W.carrier ⊕ B.W.carrier) x v = v := fun x v => by
    have h := Manifold.mfderiv_inr_comp (I := 𝓡∂ (2 + 1)) (I₂ := 𝓡∂ (2 + 1))
      (M := B.W.carrier) (M' := B.W.carrier) id x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  let P : Fin 2 → (ℝ × ℝ × ℝ) → C → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop := fun n p X τ ν =>
    ∃ b : Bool, ∃ s ∈ Ico (1 / 4 : ℝ) 1, ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ x : ℝ,
      p = (0, 0, side b * s) ∧ X = (![l, r] : Fin 2 → Bool → C) n b ∧
        τ = ((0 : ℝ), (0 : ℝ), -(a * side b)) ∧ ν = ((0 : ℝ), d, x)
  have h1 : ∀ (n : Fin 2), (arcInBall B
        ![(![l, r] : Fin 2 → Bool → C) n true, (![l, r] : Fin 2 → Bool → C) n false]
          (coupon n)).figure.1 =
      {z | P n (ballPoint B z.1) z.2.2.2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.1)
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballPoint B) z.1 z.2.2.1)} := fun n => by
    refine (ribbon_figure B ((![l, r] : Fin 2 → Bool → C) n) (coupon n)).trans
      (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨_, b, s, hs, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      exact ⟨b, s, hs, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
    · rintro ⟨b, s, hs, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      exact ⟨0, b, s, hs, a, ha, d, hd, x, Prod.ext rfl hp, hX, hτ, hν⟩
  have hfst : ∀ x, (Ψ x).1 = 0 ↔ x ∈ range Sum.inl := by
    rintro (x | x) <;> simp [Ψ]
  have hfst' : ∀ x, (Ψ x).1 = 1 ↔ x ∈ range Sum.inr := by
    rintro (x | x) <;> simp [Ψ]
  refine ⟨U.relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm, rfl, Ψ, ?_, ?_, ?_, hf,
    ?_, ?_, ?_, 1 / 16, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · exact (congrArg IsOpen (Set.ext hfst)).mpr isOpen_range_inl
    · exact (congrArg IsOpen (Set.ext hfst')).mpr isOpen_range_inr
  · rintro (x | x) (y | y) h <;> simp [Ψ] at h
    · exact congrArg Sum.inl (ballPoint_injective B h)
    · exact congrArg Sum.inr (ballPoint_injective B h)
  · ext ⟨i, p⟩
    have hb : range (fun x => ((0 : Fin 1), ballPoint B x)) = univ ×ˢ roundBall := range_arcPoint B
    constructor
    · rintro ⟨x | x, h⟩ <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨trivial, (hb.subset (mem_range_self x)).2⟩
    · rintro ⟨-, hp⟩
      obtain ⟨x, hx⟩ := hb.superset (show ((0 : Fin 1), p) ∈ univ ×ˢ roundBall from ⟨trivial, hp⟩)
      obtain rfl := congrArg Prod.snd hx
      fin_cases i
      exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr x, rfl⟩]
  · exact (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨preserves_ballPoint B, preserves_ballPoint B⟩
  · rintro (q | q) <;>
      exact Prod.ext rfl ((congrArg ArcBall.rotation (B.ι_outEnd q)).trans (spacePoint_turn q).symm)
  · refine (CobordismGraph.figure_juxtapose_fst (δ := 1 / 8) (hδ := hδ)
      (arcInBall B ![l true, l false] (coupon 0))
      (arcInBall B ![r true, r false] (coupon 1))).trans (Set.ext fun z => ?_)
    simp only [BordismFigure.map]
    rw [show (arcInBall B ![l true, l false] (coupon 0)).figure.1 = _ from h1 0,
      show (arcInBall B ![r true, r false] (coupon 1)).figure.1 = _ from h1 1]
    refine (or_congr (map_readSet (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)) hl
      (hf.mdifferentiable (by simp)) (P 0) z) (map_readSet
        (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)) hr (hf.mdifferentiable (by simp))
          (P 1) z)).trans ⟨?_, ?_⟩
    · rintro (⟨hz, b, s, hs, a, ha, d, hd, x, hp, hX, hτ, hν⟩ |
        ⟨hz, b, s, hs, a, ha, d, hd, x, hp, hX, hτ, hν⟩)
      · exact ⟨0, b, s, hs, a, ha, d, hd, x, Prod.ext ((hfst _).2 hz) hp, hX, hτ, hν⟩
      · exact ⟨1, b, s, hs, a, ha, d, hd, x, Prod.ext ((hfst' _).2 hz) hp, hX, hτ, hν⟩
    · rintro ⟨i, b, s, hs, a, ha, d, hd, x, hp, hX, hτ, hν⟩
      have hi := congrArg Prod.fst hp
      fin_cases i
      · exact Or.inl ⟨(hfst _).1 hi, b, s, hs, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
      · exact Or.inr ⟨(hfst' _).1 hi, b, s, hs, a, ha, d, hd, x, congrArg Prod.snd hp, hX, hτ, hν⟩
  · refine (CobordismGraph.figure_juxtapose_snd (δ := 1 / 8) (hδ := hδ)
      (arcInBall B ![l true, l false] (coupon 0))
      (arcInBall B ![r true, r false] (coupon 1))).trans ?_
    simp only [BordismFigure.map]
    rw [show (arcInBall B ![l true, l false] (coupon 0)).figure.2 = _ from
        coupon_figure B ![l true, l false] (coupon 0),
      show (arcInBall B ![r true, r false] (coupon 1)).figure.2 = _ from
        coupon_figure B ![r true, r false] (coupon 1)]
    ext ⟨w, X⟩
    constructor
    · rintro (⟨⟨w', _⟩, ⟨_, rfl, ρ, hρ, e1, e2⟩, h⟩ | ⟨⟨w', _⟩, ⟨_, rfl, ρ, hρ, e1, e2⟩, h⟩) <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ⟨0, rfl, ρ, fun q => Prod.ext rfl (congrArg Prod.snd (hρ q) :), e1, e2⟩
      · exact ⟨1, rfl, ρ, fun q => Prod.ext rfl (congrArg Prod.snd (hρ q) :), e1, e2⟩
    · rintro ⟨i, rfl, ρ, hρ, e1, e2⟩
      fin_cases i
      · choose w' hw' using fun q => (hfst (w q)).1 (congrArg Prod.fst (hρ q) :)
        refine Or.inl ⟨(w', _), ⟨0, rfl, ρ, fun q => Prod.ext rfl ?_, e1, e2⟩,
          Prod.ext (funext hw') rfl⟩
        exact (congrArg (fun x => (Ψ x).2) (hw' q)).trans (congrArg Prod.snd (hρ q) :)
      · choose w' hw' using fun q => (hfst' (w q)).1 (congrArg Prod.fst (hρ q) :)
        refine Or.inr ⟨(w', _), ⟨0, rfl, ρ, fun q => Prod.ext rfl ?_, e1, e2⟩,
          Prod.ext (funext hw') rfl⟩
        exact (congrArg (fun x => (Ψ x).2) (hw' q)).trans (congrArg Prod.snd (hρ q) :)

end FurtherTheory.TwoPoint

end
