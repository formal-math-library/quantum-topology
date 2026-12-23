/-
The covering of the product of the plane without two points and a surface, as a half of a twisted
space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The product of a pair of pants and a surface as a half

The covering of the product of the plane without two points and a closed surface has no torus ends
and one product end, whose slices have three components.  The normal of the surface is a complex
structure on its forms without torsion.

## Main definitions

* `FurtherProofs.PropertyP.pantsHalf α hn`

## Main results

* `FurtherProofs.PropertyP.leftCommutator_pantsHalf`: the complex structure has no torsion.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {α : Fin 2 → C(R, Circle)}

/-! ### The projection to the product -/

/-- The projection of the covering to the product. -/
def pantsProj (x : (pantsRoots α).Cover) : pants × R := ((pantsRoots α).proj x).proj

theorem isLocalDiffeomorph_pantsProj : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
    (pantsProj : (pantsRoots α).Cover → pants × R) := fun x =>
  (RootData.isLocalDiffeomorph_proj (𝓡 4) ∞ x).comp _ _ (PantsProduct.isLocalDiffeomorph_proj _)

theorem contMDiff_pantsProj :
    ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (pantsProj : (pantsRoots α).Cover → pants × R) :=
  isLocalDiffeomorph_pantsProj.contMDiff

/-- The projection takes lifted fields to the fields. -/
theorem mfderiv_pantsProj_liftFrame {κ : Type*}
    (f : κ → (w : pants × R) → TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) w) (i : κ)
    (x : (pantsRoots α).Cover) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x ((pantsRoots α).liftFrame (fun i =>
      VectorField.mpullback (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) PantsProduct.proj (f i)) i x) =
        f i (pantsProj x) := by
  refine (mfderiv_comp_apply x (PantsProduct.contMDiff_proj.mdifferentiableAt (by simp))
    ((RootData.contMDiff_proj (n := ∞) x).mdifferentiableAt (by simp)) _).trans ?_
  rw [RootData.mfderiv_proj_liftFrame]
  exact mfderiv_mpullback PantsProduct.isLocalDiffeomorph_proj _ _

theorem mfderiv_pantsProj (i : Fin 4) (x : (pantsRoots α).Cover) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x
      ((pantsRoots α).liftFrame (pantsProductFrame n u) i x) =
        stableFrame pantsFrame n u i (pantsProj x) :=
  mfderiv_pantsProj_liftFrame _ i x

/-- Derivatives of functions of the product. -/
theorem frameDeriv_comp_pantsProj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : pants × R → V} (hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ f) (i : Fin 4)
    (x : (pantsRoots α).Cover) :
    frameDeriv ((pantsRoots α).liftFrame (pantsProductFrame n u)) i (fun x => f (pantsProj x)) x =
      frameDeriv (stableFrame pantsFrame n u) i f (pantsProj x) :=
  frameDeriv_eq_of_mfderiv (contMDiff_pantsProj.mdifferentiableAt (by simp)) (mfderiv_pantsProj i x)
    (hf.mdifferentiableAt (by simp))

/-! ### The half -/

/-- The normal is a unit quaternion without real part. -/
theorem IsStableFrame.normalField_mul_self (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (r : R) :
    normalField n r * normalField n r = -1 := by
  have h := hn.sum_mul_self r
  rw [Fin.sum_univ_three] at h
  refine Quaternion.ext _ _ ((Quaternion.re_mul _ _).trans ?_) ((Quaternion.imI_mul _ _).trans ?_)
    ((Quaternion.imJ_mul _ _).trans ?_) ((Quaternion.imK_mul _ _).trans ?_)
  all_goals
    simp only [normalField, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one]
    linarith

/-- The time on the ends has slope at most one. -/
theorem isNeckTimeFunction_pantsTime (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsNeckTimeFunction (Fin 2 → ℤˣ) ((pantsRoots α).liftFrame (pantsProductFrame n u))
      fun x => pantsTime (pantsProj x).1 where
  contMDiff := contMDiff_pantsTime.comp (contMDiff_fst.comp contMDiff_pantsProj)
  smul g x := rfl
  abs_frameDeriv_le i x := by
    have h1 := fun j => abs_frameDeriv_pantsTime_le j (pantsProj x).1
    rw [frameDeriv_comp_pantsProj (f := fun w => pantsTime w.1)
      (contMDiff_pantsTime.comp contMDiff_fst) i x,
      frameDeriv_stableFrame_comp_fst (f := fun z : pants => pantsTime z)
        ((contMDiff_pantsTime _).mdifferentiableAt (by simp))]
    refine Fin.cases (h1 0) (fun j => ?_) i
    rw [Fin.cons_succ, smul_eq_mul, abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) (h1 1)
    rw [← sq_le_one_iff_abs_le_one, sq, ← hn.sum_mul_self (pantsProj x).2]
    exact Finset.single_le_sum (f := fun i => n i (pantsProj x).2 * n i (pantsProj x).2)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
/-- The parts with bounded time are compact. -/
theorem isCompact_pantsTime_pantsProj_le [CompactSpace R] (r : ℝ) :
    IsCompact {x : (pantsRoots α).Cover | pantsTime (pantsProj x).1 ≤ r} := by
  have h1 : {w : pants × R | pantsTime w.1 ≤ r} = {z : pants | pantsTime z ≤ r} ×ˢ univ :=
    Set.ext fun w => (and_iff_left (mem_univ w.2)).symm
  have h2 : IsCompact {w : pants × R | pantsTime w.1 ≤ r} := by
    rw [h1]
    exact (isCompact_pantsTime_le r).prod isCompact_univ
  exact RootData.isCompact_preimage_proj (W := PantsProduct R) h2

/-- The time on the ends is an exhaustion. -/
theorem isExhaustion_pantsTime [CompactSpace R] (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsExhaustion ((pantsRoots α).liftFrame (pantsProductFrame n u))
      fun x => pantsTime (pantsProj x).1 where
  contMDiff := (isNeckTimeFunction_pantsTime hn).contMDiff
  isCompact_le := isCompact_pantsTime_pantsProj_le
  exists_bound := ⟨1, fun x i => (isNeckTimeFunction_pantsTime hn).abs_frameDeriv_le i x⟩

/-- The derivatives of the normal are bounded. -/
theorem exists_norm_frameDeriv_normalField_le [CompactSpace R] (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    ∃ C, ∀ i (x : (pantsRoots α).Cover), ‖frameDeriv ((pantsRoots α).liftFrame
      (pantsProductFrame n u)) i (fun x => normalField n (pantsProj x).2) x‖ ≤ C := by
  have h1 : ∀ i : Fin 3, ∃ C, ∀ r ∈ univ, ‖frameDeriv u i (normalField n) r‖ ≤ C := fun i =>
    isCompact_univ.exists_bound_of_continuousOn (contMDiff_frameDeriv (hn.contMDiff_tangent i)
      hn.contMDiff_normalField).continuous.continuousOn
  choose C hC using h1
  refine ⟨∑ i, max (C i) 0, fun i x => ?_⟩
  rw [frameDeriv_comp_pantsProj (f := fun w => normalField n w.2)
    (hn.contMDiff_normalField.comp contMDiff_snd) i x,
    frameDeriv_stableFrame_comp_snd ((hn.contMDiff_normalField _).mdifferentiableAt (by simp))]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero, norm_zero]
    exact Finset.sum_nonneg fun i _ => le_max_right _ _
  · exact ((hC j _ (mem_univ _)).trans (le_max_left _ _)).trans (Finset.single_le_sum
      (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ j))

variable [T2Space R] [CompactSpace R] [Nonempty R] (α) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)

/-- The covering of the product of the plane without two points and a closed surface, as a piece. -/
def pantsPiece : Piece (Fin 2 → ℤˣ) pairTwist where
  carrier := (pantsRoots α).Cover
  frame := (pantsRoots α).liftFrame (pantsProductFrame n u)
  isLocalFrameOn := RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_pantsProductFrame hn)
  isTwist := (pantsRoots α).isTwist _

/-- **The covering of the product** of the plane without two points and a closed surface, as a half
without torus ends. -/
def pantsHalf : TwistedHalf ((endRoots α).liftFrame (endSlicesFrame n u))
    (fun y => endRotation n ((endRoots α).proj y))
    fun y => normalField n ((endRoots α).proj y).proj.2 where
  toPiece := pantsPiece α hn
  time _ := -1
  card := 0
  ends := fun k => k.elim0
  neckTime x := pantsTime (pantsProj x).1
  neck := (exists_isProductEnd_pants α hn).choose
  complexField x := normalField n (pantsProj x).2
  isProductEnd := (exists_isProductEnd_pants α hn).choose_spec.2
  isNeckTimeFunction := isNeckTimeFunction_pantsTime hn
  contMDiff_time := contMDiff_const
  time_smul _ _ := rfl
  time_toFun k := k.elim0
  exists_toFun_eq _ h := absurd h (by norm_num)
  eq_of_toFun_eq k := k.elim0
  time_eq_of_neckTime _ _ := rfl
  neckTime_eq_of_time _ h := absurd h (by norm_num)
  isCompact_le r := (isCompact_pantsTime_pantsProj_le r).of_isClosed_subset (isClosed_const.and
    (isClosed_le (isNeckTimeFunction_pantsTime hn).contMDiff.continuous continuous_const))
      fun x hx => hx.2
  contMDiff_complexField := hn.contMDiff_normalField.comp (contMDiff_snd.comp contMDiff_pantsProj)
  complexField_mul_self x := hn.normalField_mul_self _
  complexField_smul g x := rfl
  complexField_neck t y ht := congrArg (fun w : PantsProduct R => normalField n w.proj.2)
    ((congrArg (pantsRoots α).proj (congrFun (exists_isProductEnd_pants α hn).choose_spec.1
      (t, y))).trans (RootData.proj_liftTube _ ht))
  exists_bound := exists_norm_frameDeriv_normalField_le hn
  exists_leftCommutator_eq_zero := ⟨0, fun _ h => absurd h (by norm_num)⟩

/-- The coordinates of the end. -/
theorem pantsHalf_neck : ⇑(pantsHalf α hn).neck = RootData.liftTube (pantsRoots_pantsTube α) :=
  (exists_isProductEnd_pants α hn).choose_spec.1

/-- **The complex structure has no torsion.** -/
theorem leftCommutator_pantsHalf (x : (pantsHalf α hn).toPiece) :
    leftCommutator (pantsHalf α hn).toPiece.isLocalFrameOn (pantsHalf α hn).complexField x = 0 := by
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := R)
  refine (leftCommutator_eq_of_mfderiv (isLocalFrameOn_stableFrame isLocalFrameOn_pantsFrame hn)
    (pantsHalf α hn).toPiece.isLocalFrameOn contMDiff_pantsProj mfderiv_pantsProj
    (hn.contMDiff_normalField.comp contMDiff_snd) x).trans ?_
  exact congrFun (leftCommutator_normalField isLocalFrameOn_pantsFrame hn
    (φ := (Subtype.val : pants → ℂ)) (contMDiff_subtype_val) (fun z => by
      rw [mfderiv_opens_subtype_val]
      exact Function.injective_id) hψ hψ') _

end FurtherProofs.PropertyP
