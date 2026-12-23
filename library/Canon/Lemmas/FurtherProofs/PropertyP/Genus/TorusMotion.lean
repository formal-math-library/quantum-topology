/-
Translations of products of a torus and a surface.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Translation
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# Translations of products of a torus and a surface

The translations of the torus preserve the frame of the product if the frame of the torus does not
turn, and translations along the coordinates lead to the actions of the group.

## Main definition

* `FurtherProofs.PropertyP.torusShift n hv t`: the translation by `t`.

## Main result

* `FurtherProofs.PropertyP.isTranslation_torusShift`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open Manifold.FlatTorus (torusPhase)

noncomputable section

namespace FurtherProofs.PropertyP

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

theorem productPoint_eq_iff {w w' : P × EuclideanSpace ℝ (Fin 2)} :
    productPoint n hv w = productPoint n hv w' ↔
      w.1 = w'.1 ∧ ∀ i, ∃ m : ℤ, w.2 i = w'.2 i + 2 * m :=
  (RootData.toPiece _ _ _).injective.eq_iff.trans torusLift_eq_iff

/-- The translation of the torus by the vector `t`. -/
def torusShift (t : EuclideanSpace ℝ (Fin 2)) (x : torusPiece n hv) : torusPiece n hv :=
  productPoint n hv ((surjective_productPoint n hv x).choose.1,
    (surjective_productPoint n hv x).choose.2 + t)

theorem torusShift_productPoint (t : EuclideanSpace ℝ (Fin 2))
    (w : P × EuclideanSpace ℝ (Fin 2)) :
    torusShift n hv t (productPoint n hv w) = productPoint n hv (w.1, w.2 + t) := by
  have h1 := (productPoint_eq_iff n hv).1
    (surjective_productPoint n hv (productPoint n hv w)).choose_spec
  refine (productPoint_eq_iff n hv).2 ⟨h1.1, fun i => (h1.2 i).imp fun m hm => ?_⟩
  rw [PiLp.add_apply, PiLp.add_apply, hm]
  ring

theorem isOpenQuotientMap_productPoint : IsOpenQuotientMap (productPoint n hv) where
  surjective := surjective_productPoint n hv
  continuous := (isLocalDiffeomorph_productPoint n hv).contMDiff.continuous
  isOpenMap := (isLocalDiffeomorph_productPoint n hv).isOpenMap

theorem continuous_torusShift :
    Continuous fun z : EuclideanSpace ℝ (Fin 2) × torusPiece n hv => torusShift n hv z.1 z.2 := by
  refine (IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_productPoint n hv)).continuous_comp_iff.1 ?_
  have h1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) × P × EuclideanSpace ℝ (Fin 2) =>
      productPoint n hv (z.2.1, z.2.2 + z.1) :=
    (isOpenQuotientMap_productPoint n hv).continuous.comp (by fun_prop)
  exact h1.congr fun z => (torusShift_productPoint n hv z.1 z.2).symm

theorem contMDiff_torusShift (t : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (torusShift n hv t) := fun x => by
  obtain ⟨w, rfl⟩ := surjective_productPoint n hv x
  refine contMDiffAt_of_comp_isLocalDiffeomorphAt (isLocalDiffeomorph_productPoint n hv w) ?_
  simp only [torusShift_productPoint]
  exact (isLocalDiffeomorph_productPoint n hv).contMDiff.comp (contMDiff_fst.prodMk
    (contMDiff_snd.add contMDiff_const)) w

theorem torusShift_torusShift (s t : EuclideanSpace ℝ (Fin 2)) (x : torusPiece n hv) :
    torusShift n hv s (torusShift n hv t x) = torusShift n hv (t + s) x := by
  obtain ⟨w, rfl⟩ := surjective_productPoint n hv x
  rw [torusShift_productPoint, torusShift_productPoint, torusShift_productPoint, add_assoc]

theorem torusShift_zero (x : torusPiece n hv) : torusShift n hv 0 x = x := by
  obtain ⟨w, rfl⟩ := surjective_productPoint n hv x
  rw [torusShift_productPoint, add_zero]

/-- The translations are diffeomorphisms. -/
def torusShiftDiffeomorph (t : EuclideanSpace ℝ (Fin 2)) :
    torusPiece n hv ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ torusPiece n hv where
  toFun := torusShift n hv t
  invFun := torusShift n hv (-t)
  left_inv x := by rw [torusShift_torusShift, add_neg_cancel, torusShift_zero]
  right_inv x := by rw [torusShift_torusShift, neg_add_cancel, torusShift_zero]
  contMDiff_toFun := contMDiff_torusShift n hv t
  contMDiff_invFun := contMDiff_torusShift n hv (-t)

theorem isLocalDiffeomorph_torusBase :
    IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (torusBase n hv) :=
  RootData.isLocalDiffeomorph_base

theorem mfderiv_torusBase_frame (i : Fin 4) (x : torusPiece n hv) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (torusBase n hv) x ((torusPiece n hv).frame i x) =
      stableFrame v torusNormal (torusTangent n) i (torusBase n hv x) :=
  RootData.mfderiv_base_frame i x

/-- The frame in the coordinates of the product. -/
theorem mfderiv_productPoint (w : P × EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (productPoint n hv) w
        (stableFrame v torusNormal (torusTangent n) i (Prod.map id FlatTorus.proj w)) =
      (torusPiece n hv).frame i (productPoint n hv w) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (productPoint n hv) w :=
    (isLocalDiffeomorph_productPoint n hv).contMDiff.mdifferentiable (by simp) w
  have h2 := mfderiv_comp_apply w ((isLocalDiffeomorph_torusBase n hv).contMDiff.mdifferentiable
    (by simp) _) h1 (stableFrame v torusNormal (torusTangent n) i (Prod.map id FlatTorus.proj w))
  have h3 : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) (Prod.map id FlatTorus.proj) w =
      .id ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) := by
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((Manifold.FlatTorus.contMDiff_proj ∞ w.2).mdifferentiableAt (by simp)), mfderiv_id,
      Manifold.FlatTorus.mfderiv_proj]
    rfl
  refine ((isLocalDiffeomorph_torusBase n hv _).mfderivToContinuousLinearEquiv
    (by simp)).injective (h2.symm.trans (Eq.trans ?_ (mfderiv_torusBase_frame n hv i _).symm))
  rw [show torusBase n hv ∘ productPoint n hv = Prod.map id FlatTorus.proj from
    funext (torusBase_productPoint n hv), h3, torusBase_productPoint]
  rfl

/-- The frame of a torus which does not turn. -/
theorem torusTangent_zero (i : Fin 3) (q : FlatTorus 2) : torusTangent 0 i q =
    (Fin.cons 0 fun k => .single k 2 : Fin 3 → EuclideanSpace ℝ (Fin 2)) i := by
  have h : torusPhase 0 q = 1 := by
    obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
    simp [Manifold.FlatTorus.torusPhase_proj]
  refine Fin.cases (PiLp.ext fun j => ?_) (fun k => PiLp.ext fun j => ?_) i
  · fin_cases j <;> simp [torusTangent]
  · rw [Fin.cons_succ]
    fin_cases k <;> fin_cases j <;> simp [torusTangent, h]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P] [SigmaCompactSpace P] in
/-- The frame of the product does not depend on the point of the torus. -/
theorem stableFrame_torusTangent_zero (i : Fin 4) (p : P) (q q' : FlatTorus 2) :
    (stableFrame v torusNormal (torusTangent 0) i (p, q) : ℂ × EuclideanSpace ℝ (Fin 2)) =
      stableFrame v torusNormal (torusTangent 0) i (p, q') := by
  refine Fin.cases rfl (fun i => Prod.ext rfl ?_) i
  exact (torusTangent_zero i q).trans (torusTangent_zero i q').symm

/-- Translations preserve the frame if it does not turn. -/
theorem mfderiv_torusShift (t : EuclideanSpace ℝ (Fin 2)) (x : torusPiece 0 hv) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) (torusShift 0 hv t) x ((torusPiece 0 hv).frame i x) =
      (torusPiece 0 hv).frame i (torusShift 0 hv t x) := by
  obtain ⟨w, rfl⟩ := surjective_productPoint 0 hv x
  have h1 := (isLocalDiffeomorph_productPoint 0 hv).contMDiff.mdifferentiable (by simp)
  have h2 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (fun w : P × EuclideanSpace ℝ (Fin 2) => (w.1, w.2 + t)) w
        (.id ℝ (ℂ × EuclideanSpace ℝ (Fin 2))) :=
    (hasMFDerivAt_fst w).prodMk
      (((hasFDerivAt_id w.2).add_const t).hasMFDerivAt.comp w (hasMFDerivAt_snd w))
  have h3 := ((contMDiff_torusShift 0 hv t _).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
    (h1 w).hasMFDerivAt
  have h4 := (h1 (w.1, w.2 + t)).hasMFDerivAt.comp w h2
  have h5 : torusShift 0 hv t ∘ productPoint 0 hv = fun w => productPoint 0 hv (w.1, w.2 + t) :=
    funext (torusShift_productPoint 0 hv t)
  rw [h5] at h3
  have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h3 h4)
    (stableFrame v torusNormal (torusTangent 0) i (Prod.map id FlatTorus.proj w))
  rw [← mfderiv_productPoint, torusShift_productPoint, ← mfderiv_productPoint]
  exact h6.trans (congrArg (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (productPoint 0 hv) (w.1, w.2 + t))
    (stableFrame_torusTangent_zero i _ _ _))

omit [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P] [SigmaCompactSpace P] in
/-- The coordinate fields of the torus are half of the fields of the frame. -/
theorem stableFrame_torusTangent_succ (k : Fin 2) (w : P × FlatTorus 2) :
    ((0, .single k 1) : ℂ × EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) • stableFrame v torusNormal (torusTangent 0) k.succ.succ w := by
  refine Prod.ext ?_ ?_
  · have h : ∀ z : ℂ, 0 = (1 / 2 : ℝ) • ((![1, 0, 0] : Fin 3 → ℝ) k.succ • z) := fun z => by
      fin_cases k <;> simp
    exact h (v 1 w.1)
  · have h : (.single k 1 : EuclideanSpace ℝ (Fin 2)) = (1 / 2 : ℝ) • .single k 2 :=
      PiLp.ext fun i => by by_cases h : i = k <;> simp [h]
    exact h.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (1 / 2 : ℝ) • x)
      (torusTangent_zero k.succ w.2)).symm

variable [MeasurableSpace (torusPiece 0 hv)] [BorelSpace (torusPiece 0 hv)]

/-- **Translations along the coordinates of the torus** lead to the actions of the group. -/
theorem isTranslation_torusShift (k : Fin 2) : IsTranslation (torusPiece 0 hv).frame k.succ.succ
    (1 / 2) (Pi.mulSingle k (-1) : Fin 2 → ℤˣ) fun s => torusShift 0 hv (s • .single k 1) where
  continuous := (continuous_torusShift 0 hv).comp
    ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  isMIntegralCurve x s := by
    obtain ⟨w, rfl⟩ := surjective_productPoint 0 hv x
    have h1 := (isLocalDiffeomorph_productPoint 0 hv).contMDiff.mdifferentiable (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod (𝓡 2))
        (fun s : ℝ => (w.1, w.2 + s • EuclideanSpace.single k (1 : ℝ))) s
          ((0 : ℝ →L[ℝ] ℂ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k (1 : ℝ)))) :=
      (hasMFDerivAt_const w.1 s).prodMk
        (((hasFDerivAt_id s).smul_const _).const_add w.2).hasMFDerivAt
    refine (((h1 _).hasMFDerivAt.comp s h2).congr_of_eventuallyEq (.of_forall fun s =>
      torusShift_productPoint 0 hv _ w)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    have h3 : ∀ y, y = productPoint 0 hv (w.1, w.2 + s • .single k 1) →
        mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (productPoint 0 hv) (w.1, w.2 + s • .single k 1)
          ((0, .single k 1) : ℂ × EuclideanSpace ℝ (Fin 2)) =
            ((1 / 2 : ℝ) • (torusPiece 0 hv).frame k.succ.succ y : EuclideanSpace ℝ (Fin 4)) := by
      rintro y rfl
      rw [← mfderiv_productPoint]
      refine Eq.trans (congrArg _ ?_) (map_smul (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4)
        (productPoint 0 hv) (w.1, w.2 + s • .single k 1)) (1 / 2 : ℝ) _)
      exact stableFrame_torusTangent_succ k _
    have h4 : ((0 : ℝ →L[ℝ] ℂ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single k (1 : ℝ)))) 1 = (0, .single k 1) := by simp
    have h5 : ∀ u : EuclideanSpace ℝ (Fin 4), ((1 : ℝ →L[ℝ] ℝ).smulRight u) 1 = u := fun u => by
      simp
    refine Eq.trans ?_ (h5 _).symm
    refine Eq.trans ?_ (h3 _ (torusShift_productPoint 0 hv _ w))
    exact congrArg (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) (productPoint 0 hv)
      (w.1, w.2 + s • .single k 1)) h4
  zero x := by rw [zero_smul, torusShift_zero]
  one x := by
    obtain ⟨w, rfl⟩ := surjective_productPoint 0 hv x
    rw [torusShift_productPoint, one_smul]
    refine (smul_productPoint 0 hv _ _ fun i => ?_).symm
    by_cases h : i = k <;> simp [h]
  measurePreserving s := measurePreserving_of_diffeomorph (F := torusShiftDiffeomorph 0 hv _)
    (mfderiv_torusShift hv _)

end FurtherProofs.PropertyP
