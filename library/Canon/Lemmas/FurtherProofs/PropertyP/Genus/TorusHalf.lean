/-
The product of a torus and a covering of the plane, as a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PlaneTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Products of a torus and a covering of the plane

The product of a torus and the covering of the plane on which a function has a root is a half of a
twisted space.  The ends far out are one neck, whose slices are copies of the three-torus, and the
ends at the zeros of the function are torus ends.  The neck does not depend on the zeros.

## Main definitions

* `FurtherProofs.PropertyP.HalfTorus`: the three-torus with half translations.
* `FurtherProofs.PropertyP.HalfTori k`: the slices of the neck.
* `FurtherProofs.PropertyP.torusHalf Z n`: the half.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module
open Manifold.FlatTorus (torusPhase torusFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The slices -/

/-- The torus `ℝ³ / ℤ³` with the half translations of two coordinates. -/
def HalfTorus : Type := FlatTorus 3

namespace HalfTorus

instance : TopologicalSpace HalfTorus := inferInstanceAs (TopologicalSpace (FlatTorus 3))

instance : T2Space HalfTorus := inferInstanceAs (T2Space (FlatTorus 3))

instance : CompactSpace HalfTorus := inferInstanceAs (CompactSpace (FlatTorus 3))

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) HalfTorus :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3))

instance (m : WithTop ℕ∞) : IsManifold (𝓡 3) m HalfTorus :=
  inferInstanceAs (IsManifold (𝓡 3) m (FlatTorus 3))

/-- The point of the torus with given coordinates. -/
def mk (x : Fin 3 → ℝ) : HalfTorus := FlatTorus.proj (WithLp.toLp 2 x)

theorem mk_eq_iff {x y : Fin 3 → ℝ} : mk x = mk y ↔ ∀ i, ∃ m : ℤ, y i - x i = m :=
  Manifold.FlatTorus.proj_eq_proj_iff

instance : AddCommGroup HalfTorus := inferInstanceAs (AddCommGroup (FlatTorus 3))

theorem mk_add (x y : Fin 3 → ℝ) : mk (x + y) = mk x + mk y := Manifold.FlatTorus.proj_add _ _

theorem exists_mk_eq (q : HalfTorus) : ∃ x, mk x = q := by
  obtain ⟨x, hx⟩ := Manifold.FlatTorus.proj_surjective q
  exact ⟨fun i => x i, hx⟩

theorem exists_int_halfShift (g h : Fin 2 → ℤˣ) (i : Fin 3) :
    ∃ m : ℤ, halfShift g i + halfShift h i - halfShift (g * h) i = m := by
  have key : ∀ a b : ℤˣ, ∃ m : ℤ, (if a = 1 then (0 : ℝ) else 1 / 2) +
      (if b = 1 then 0 else 1 / 2) - (if a * b = 1 then 0 else 1 / 2) = m := fun a b => by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by norm_num⟩
  fin_cases i
  · exact key (g 0) (h 0)
  · exact key (g 1) (h 1)
  · exact ⟨0, by simp [halfShift]⟩

/-- The group of the changes of two signs acts by half translations. -/
instance : MulAction (Fin 2 → ℤˣ) HalfTorus where
  smul g q := q + mk (halfShift g)
  one_smul q := by
    have h : mk (halfShift 1) = 0 := mk_eq_iff.2 fun i => ⟨0, by
      fin_cases i <;> simp [halfShift]⟩
    exact (congrArg (q + ·) h).trans (add_zero q)
  mul_smul g h q := by
    have h1 : mk (halfShift (g * h)) = mk (halfShift h) + mk (halfShift g) := by
      rw [← mk_add, add_comm]
      exact mk_eq_iff.2 (exists_int_halfShift g h)
    exact (congrArg (q + ·) h1).trans (add_assoc q _ _).symm

theorem smul_mk (g : Fin 2 → ℤˣ) (x : Fin 3 → ℝ) : g • mk x = mk (x + halfShift g) :=
  (mk_add _ _).symm

/-- The coordinate fields. -/
def frame (i : Fin 3) (q : HalfTorus) : TangentSpace (𝓡 3) q := torusFrame (d := 3) i q

theorem isLocalFrameOn_frame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ :=
  Manifold.FlatTorus.isLocalFrameOn_torusFrame

end HalfTorus

/-- The slices of the end: a torus for each root of one. -/
abbrev HalfTori (k : ℕ) : Type := Sheets (rootsOfUnity k ℂ) HalfTorus

variable (k : ℕ)

/-- The coordinate fields of the slices. -/
def slicesFrame (i : Fin 3) (y : HalfTori k) : TangentSpace (𝓡 3) y :=
  VectorField.mpullback (𝓡 3) (𝓡 3) Sheets.proj (HalfTorus.frame i) y

theorem isLocalFrameOn_slicesFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (slicesFrame k) univ :=
  isLocalFrameOn_mpullback Sheets.isLocalDiffeomorph_proj HalfTorus.isLocalFrameOn_frame

variable {k}

/-- The coordinates of the slices. -/
def slicePoint (ζ : rootsOfUnity k ℂ) (x : Fin 3 → ℝ) : HalfTori k :=
  Sheets.mk ζ (HalfTorus.mk (-x))

theorem isTorusUnion_slicePoint : IsTorusUnion (𝓡 3) (slicePoint (k := k)) :=
  isTorusUnion_sheets.neg

theorem mfderiv_slicePoint (ζ : rootsOfUnity k ℂ) (x : Fin 3 → ℝ) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (slicePoint ζ) x (Pi.single i (1 : ℝ) : Fin 3 → ℝ) =
      -slicesFrame k i (slicePoint ζ x) := by
  have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sheets.proj : HalfTori k → HalfTorus) :=
    Sheets.isLocalDiffeomorph_proj
  refine ((h1 _).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_comp_apply x ((h1 _).contMDiffAt.mdifferentiableAt (by simp))
    (((isTorusUnion_slicePoint.isLocalDiffeomorph ζ x).contMDiffAt).mdifferentiableAt
      (by simp)) _).symm.trans ?_
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) FlatTorus.proj (WithLp.toLp 2 (-x))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [← Manifold.FlatTorus.mfderiv_proj]
    exact ((Manifold.FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp x (-(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    ).hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun h3.mfderiv (Pi.single i 1)).trans ?_
  refine Eq.trans ?_ (map_neg (mfderiv (𝓡 3) (𝓡 3) Sheets.proj (slicePoint ζ x)) _).symm
  exact congrArg Neg.neg (mfderiv_mpullback h1 (HalfTorus.frame i) _).symm

theorem smul_slicePoint (g : Fin 2 → ℤˣ) (ζ : rootsOfUnity k ℂ) (x : Fin 3 → ℝ) :
    g • slicePoint ζ x = slicePoint ζ fun i => x i + halfShift g i := by
  refine congrArg (Sheets.mk ζ) ((HalfTorus.smul_mk g _).trans (HalfTorus.mk_eq_iff.2 fun i => ?_))
  obtain ⟨m, hm⟩ := HalfTorus.exists_int_halfShift g g i
  have h : halfShift (g * g) i = 0 := by
    have : g * g = 1 := funext fun i => Int.units_mul_self (g i)
    rw [this]
    fin_cases i <;> simp [halfShift]
  refine ⟨-m, ?_⟩
  rw [h] at hm
  push_cast
  rw [← hm]
  simp only [Pi.neg_apply, Pi.add_apply]
  ring

/-- The rotation of the frame on the end. -/
def slicesTurn (n : Fin 2 → ℤ) (y : HalfTori k) : Matrix (Fin 4) (Fin 4) ℝ :=
  -ringTurn (torusPhase (d := 3) ![0, 0, -1] (Sheets.proj y))
    (torusPhase (d := 3) ![-2 * n 0, -2 * n 1, 0] (Sheets.proj y))

variable [NeZero k] (Z : PuncturedPlane k) (n : Fin 2 → ℤ)

/-- The ends far out are one end. -/
theorem exists_isProductEnd_torus :
    ∃ j : OpenPartialHomeomorph (ℝ × HalfTori k) (torusPiece n (Z.isLocalFrameOn_frame)),
      IsProductEnd (Fin 2 → ℤˣ) (fun i y => -slicesFrame k i y)
        (torusPiece n (Z.isLocalFrameOn_frame)).frame
        (fun x => PuncturedPlane.outerTime (torusBase n (Z.isLocalFrameOn_frame) x).1.proj)
        (fun y => -slicesTurn n y) j ∧
      ∀ ζ t x, 0 < t → j (t, slicePoint ζ x) =
        ((Z.outerEnd ζ).torusEnd n (Z.isLocalFrameOn_frame)).toFun (t, x) := by
  refine IsTorusTime.exists_isProductEnd (torusPiece n (Z.isLocalFrameOn_frame)).isLocalFrameOn
    ((Z.isSurfaceTime_outerTime).isTorusTime n _) isTorusUnion_slicePoint (fun ζ x i => ?_)
    (fun ζ x => ?_) fun ζ g x => smul_slicePoint g ζ x
  · exact (mfderiv_slicePoint ζ x i).trans (one_smul ℝ _).symm
  · rw [slicesTurn, neg_neg]
    refine congrArg₂ ringTurn ((Manifold.FlatTorus.torusPhase_proj (d := 3) _ _).trans ?_)
      ((Manifold.FlatTorus.torusPhase_proj (d := 3) _ _).trans
        ((Manifold.FlatTorus.torusPhase_proj n _).trans ?_).symm)
    · show _ = Complex.exp (2 * Real.pi * x 2 * Complex.I)
      congr 1
      simp [Fin.sum_univ_three]
      ring
    · congr 1
      simp [Fin.sum_univ_three, endTorus_apply]
      ring

/-! ### The half -/

section Base

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P] [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} (n : Fin 2 → ℤ)
  (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- Times on the surface. -/
theorem isNeckTimeFunction_torusBase {τ : P → ℝ} (hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ τ)
    (h : ∀ i p, |frameDeriv v i τ p| ≤ 1) :
    IsNeckTimeFunction (Fin 2 → ℤˣ) (torusPiece n hv).frame fun x => τ (torusBase n hv x).1 where
  contMDiff := hτ.comp (contMDiff_fst.comp RootData.contMDiff_base)
  smul g x := congrArg (fun w : P × FlatTorus 2 => τ w.1) (RootData.base_smul g x)
  abs_frameDeriv_le i x := by
    have h1 : frameDeriv (torusPiece n hv).frame i (fun x => τ (torusBase n hv x).1) x =
        frameDeriv (stableFrame v torusNormal (torusTangent n)) i (fun w => τ w.1)
          (torusBase n hv x) :=
      frameDeriv_eq_of_mfderiv (f := fun w : P × FlatTorus 2 => τ w.1)
        ((RootData.contMDiff_base x).mdifferentiableAt (by simp)) (RootData.mfderiv_base_frame i x)
        (((hτ.comp contMDiff_fst) _).mdifferentiableAt (by simp))
    rw [h1, frameDeriv_stableFrame_comp_fst ((hτ _).mdifferentiableAt (by simp))]
    refine Fin.cases (h 0 _) (fun i => ?_) i
    rw [Fin.cons_succ]
    fin_cases i <;> simp [torusNormal, h]

/-- The normal of the torus gives a complex structure without torsion. -/
theorem leftCommutator_torusPiece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ φ)
    (hφ' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) φ p)) (x : torusPiece n hv) :
    leftCommutator (torusPiece n hv).isLocalFrameOn (fun _ => unitI) x = 0 := by
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := FlatTorus 2)
  refine (leftCommutator_eq_of_mfderiv
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n))
    (torusPiece n hv).isLocalFrameOn RootData.contMDiff_base RootData.mfderiv_base_frame
    (s := fun w => normalField torusNormal w.2)
    ((isStableFrame_torusTangent n).contMDiff_normalField.comp contMDiff_snd) x).trans ?_
  exact congrFun (leftCommutator_normalField hv (isStableFrame_torusTangent n) hφ hφ' hψ hψ') _

end Base

/-- **The product of a torus and a covering of the plane** as a half. -/
def torusHalf : TwistedHalf (fun i y => -slicesFrame k i y) (fun y => -slicesTurn n y)
    fun _ => unitI where
  toPiece := torusPiece n (Z.isLocalFrameOn_frame)
  time x := Z.innerTime (torusBase n (Z.isLocalFrameOn_frame) x).1
  card := Z.card
  ends l := (Z.innerEnd l).torusEnd n (Z.isLocalFrameOn_frame)
  neckTime x := PuncturedPlane.outerTime (torusBase n (Z.isLocalFrameOn_frame) x).1.proj
  neck := (exists_isProductEnd_torus Z n).choose
  complexField _ := unitI
  isProductEnd := (exists_isProductEnd_torus Z n).choose_spec.1
  isNeckTimeFunction := isNeckTimeFunction_torusBase n _ (Z.isSurfaceTime_outerTime).contMDiff
    (Z.abs_frameDeriv_outerTime_le)
  contMDiff_time := ((Z.isSurfaceTime_innerTime).isTorusTime n _).contMDiff
  time_smul := ((Z.isSurfaceTime_innerTime).isTorusTime n _).smul
  time_toFun := ((Z.isSurfaceTime_innerTime).isTorusTime n _).height
  exists_toFun_eq := ((Z.isSurfaceTime_innerTime).isTorusTime n _).exists_eq
  eq_of_toFun_eq := ((Z.isSurfaceTime_innerTime).isTorusTime n _).disjoint
  time_eq_of_neckTime x h := PuncturedPlane.innerTime_eq_of_outerTime h
  neckTime_eq_of_time x h := PuncturedPlane.outerTime_eq_of_innerTime h
  isCompact_le r := by
    have h1 : IsCompact (torusBase n (Z.isLocalFrameOn_frame) ⁻¹' _) :=
      RootData.isCompact_preimage_base ((PuncturedPlane.isCompact_time_le (Z := Z)
        r).prod isCompact_univ)
    convert h1 using 1
    exact Set.ext fun x => (and_iff_left (mem_univ _)).symm
  contMDiff_complexField := contMDiff_const
  complexField_mul_self x := unitI_mul_self
  complexField_smul g x := rfl
  complexField_neck t y ht := rfl
  exists_bound :=
    ⟨0, fun i x => ((congrArg norm (frameDeriv_fun_const _ i _ x)).trans norm_zero).le⟩
  exists_leftCommutator_eq_zero := ⟨0, fun x _ => leftCommutator_torusPiece n _
    (φ := RootSpace.proj) RootSpace.contMDiff_proj (fun p =>
      ((RootSpace.isLocalDiffeomorph_proj 𝓘(ℝ, ℂ) ∞ p).mfderivToContinuousLinearEquiv
        (by simp)).injective) x⟩

/-- The coordinates of the neck. -/
theorem torusHalf_neck (ζ : rootsOfUnity k ℂ) {t : ℝ} (ht : 0 < t) (x : Fin 3 → ℝ) :
    (torusHalf Z n).neck (t, slicePoint ζ x) =
      ((Z.outerEnd ζ).torusEnd n (Z.isLocalFrameOn_frame)).toFun (t, x) :=
  (exists_isProductEnd_torus Z n).choose_spec.2 ζ t x ht

/-- **The neck does not depend on the zeros**: its coordinates are those of the product of the torus
and the plane, and the root is a given one. -/
theorem torusBase_torusHalf_neck (ζ : rootsOfUnity k ℂ) {t : ℝ} (ht : 0 < t) (x : Fin 3 → ℝ) :
    let w := torusBase n (Z.isLocalFrameOn_frame) ((torusHalf Z n).neck (t, slicePoint ζ x))
    w.1.proj = PuncturedPlane.outerPoint ⟨t, x 2⟩ ∧
      w.1.root = (ζ : ℂˣ) * Z.outerRoot (PuncturedPlane.outerPoint ⟨t, x 2⟩) ∧
      w.2 = FlatTorus.proj (endTorus (t, x)) := by
  intro w
  have h : w = ((Z.outerEnd ζ).toFun (endPlane (t, x)), FlatTorus.proj (endTorus (t, x))) := by
    rw [← SurfaceEnd.torusBase_torusEnd _ n (Z.isLocalFrameOn_frame), ← torusHalf_neck Z n ζ ht]
  rw [h]
  exact ⟨Z.proj_outerEnd ht ζ, Z.root_outerEnd ht ζ, rfl⟩

end FurtherProofs.PropertyP
