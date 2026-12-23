/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.KTheory.Twisted
import Canon.Lemmas.KTheory.Transgression.ClassUnique
import Canon.Lemmas.KTheory.Transgression.ConnectingClass
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The class of a twisting of finite rank

The unitary operators between local frames with values in `ℂⁿ` are lifts of the transition functions
of a projective bundle, and their scalars are the obstruction to lifting it to a vector bundle.  So
the class of a twisting with the fibre `ℂⁿ` is the Dixmier–Douady class of a projective bundle.

## Main results

* `Supplements.FrameAtlas.exists_projectiveBundleCocycle`: the projective bundle of an atlas.
* `Supplements.exists_isFrameCocycle_obstruction`: the scalars of the frames represent the
  obstruction.
* `Supplements.hasTwistingClass_iff_ddClass`: the class of a twisting of finite rank.
-/

open AlgebraicTopology CechCohomology KTheory Matrix Set TopGSpace TopologicalSpace

noncomputable section

namespace Supplements

variable {n : ℕ}

/-- A unitary operator of `ℂⁿ` as an invertible matrix. -/
def StrongUnitary.toGL (u : StrongUnitary (EuclideanSpace ℂ (Fin n))) : GL (Fin n) ℂ :=
  Units.map (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toMonoidHom (Unitary.toUnits u.out)

theorem StrongUnitary.toEuclideanCLM_toGL (u : StrongUnitary (EuclideanSpace ℂ (Fin n))) :
    toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (u.toGL : Matrix (Fin n) (Fin n) ℂ) = u.out :=
  (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

theorem StrongUnitary.toGL_apply (u : StrongUnitary (EuclideanSpace ℂ (Fin n))) (i j : Fin n) :
    (u.toGL : Matrix (Fin n) (Fin n) ℂ) i j =
      (u.out : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
        (EuclideanSpace.single j 1) i := by
  rw [← toEuclideanCLM_toGL, ofLp_toEuclideanCLM]
  simp

variable [NeZero n] {Q Y : Type} [TopologicalSpace Q] [TopologicalSpace Y] {q : C(Q, Y)}
  {a : C(Q × StrongUnitary (EuclideanSpace ℂ (Fin n)), Q)}

/-- **The projective bundle of an atlas** of frames with values in `ℂⁿ`: its transition functions
lift to the matrices of the operators between the frames. -/
theorem FrameAtlas.exists_projectiveBundleCocycle {U : (y : Y) → OpenNhdsOf y}
    (F : FrameAtlas q a fun y => (U y : Set Y)) :
    ∃ E : ProjectiveBundleCocycle Y Y (fun y => (U y : Set Y)) n,
      ∀ i j y, E.g i j y = (F.transition i j y).toGL := by
  let c (i j k y : Y) : ℂˣ := (expHom (F.phase i j k y)).toMul
  have hc (i j k : Y) : ContinuousOn (c i j k) (U i ∩ U j ∩ U k) :=
    continuous_toMul.comp_continuousOn (continuous_expHom.comp_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn (F.continuousOn_phase i j k)))
  have hc' (i j k l y : Y) (hy : y ∈ (U i ∩ U j ∩ U k ∩ U l : Set Y)) :
      c i j k y * c i k l y = c j k l y * c i j l y := by
    refine congrArg Additive.toMul (a₁ := expHom _ + expHom _) (a₂ := expHom _ + expHom _) ?_
    rw [← sub_eq_zero, ← map_add, ← map_add, ← map_sub, expHom_eq_zero_iff]
    refine ⟨-F.number i j k l y, ?_⟩
    have h := congrArg (fun x : ℝ => (x : ℂ)) (F.coe_number hy.1.1.1 hy.1.1.2 hy.1.2 hy.2)
    push_cast at h ⊢
    rw [h]
    ring
  exact ⟨{
      isOpen i := (U i).isOpen
      iUnion_eq := eq_univ_of_forall fun y => mem_iUnion.2 ⟨y, (U y).mem⟩
      g i j y := (F.transition i j y).toGL
      continuousOn_g i j := continuousOn_pi.2 fun k => continuousOn_pi.2 fun l =>
        ((EuclideanSpace.proj k).continuous.comp_continuousOn
          (StrongUnitary.continuousOn_iff.1 (F.continuousOn_transition i j)
            (EuclideanSpace.single l 1))).congr fun y _ => StrongUnitary.toGL_apply _ _ _
      cocycle := ⟨c, hc, hc'⟩
      g_mul_g i j k y hy := EquivLike.injective (toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (by
        rw [map_mul, map_smul, StrongUnitary.toEuclideanCLM_toGL, StrongUnitary.toEuclideanCLM_toGL,
          StrongUnitary.toEuclideanCLM_toGL, ← Submonoid.coe_mul, ← StrongUnitary.out_mul,
          F.transition_mul hy.1.1 hy.1.2 hy.2, out_scalar_mul]) }, fun _ _ _ => rfl⟩

/-- If the transition functions of a projective bundle lift to the matrices of the operators between
local frames, **the scalars of these represent the obstruction** to a lift to a vector bundle. -/
theorem exists_isFrameCocycle_obstruction {ι : Type} {U : ι → Set Y}
    (E : ProjectiveBundleCocycle Y ι U n) {s : ι → Y → Q}
    {u : ι → ι → Y → StrongUnitary (EuclideanSpace ℂ (Fin n))} (hs : ∀ i, ContinuousOn (s i) (U i))
    (hq : ∀ i, ∀ y ∈ U i, q (s i y) = y) (hu : ∀ i j, ∀ y ∈ U i ∩ U j, a (s i y, u i j y) = s j y)
    (hE : ∀ i j, ∀ y ∈ U i ∩ U j, E.g i j y = (u i j y).toGL) :
    ∃ V s u z, IsFrameCocycle q a V s u z ∧ E.obstruction = z := by
  let r (y : Y) : ι := (E.exists_mem y).choose
  obtain ⟨z, hz, hP⟩ : ∃ z : cocycles Y (Additive ℂˣ) 2, (z.1 = fun i => E.scalar (r ∘ i)) ∧
      E.obstruction = z := ⟨⟨_, _⟩, rfl, rfl⟩
  refine ⟨fun y => ⟨⟨U (r y), E.isOpen _⟩, (E.exists_mem y).choose_spec⟩, fun i => s (r i),
    fun i j => u (r i) (r j), z, ⟨fun i => hs _, hq _ _,
      fun i j => StrongUnitary.continuousOn_iff.2 fun v => ?_, fun hi hj => hu _ _ _ ⟨hi, hj⟩,
        fun {i j k y} hi hj hk => ?_⟩, hP⟩
  · have h : Continuous fun A : Matrix (Fin n) (Fin n) ℂ =>
        toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A v :=
      (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)
    refine (h.comp_continuousOn (E.continuousOn_g (r i) (r j))).congr fun y hy => ?_
    simp only [Function.comp_apply, hE _ _ _ hy, StrongUnitary.toEuclideanCLM_toGL]
  · rw [StrongUnitary.out_mul, Submonoid.coe_mul, ← StrongUnitary.toEuclideanCLM_toGL,
      ← StrongUnitary.toEuclideanCLM_toGL, ← StrongUnitary.toEuclideanCLM_toGL, ← map_mul,
      ← hE _ _ _ ⟨hi, hj⟩, ← hE _ _ _ ⟨hj, hk⟩, ← hE _ _ _ ⟨hi, hk⟩,
      E.g_mul_g _ _ _ y ⟨⟨hi, hj⟩, hk⟩, map_smul, hz]
    rfl

variable {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X (EuclideanSpace ℂ (Fin n)) P} {EG : TopGSpace G}

/-- **The class of a twisting with the fibre `ℂⁿ` is the Dixmier–Douady class** of the projective
bundle over `EG ×_G X` whose transition functions lift to the matrices of the unitary operators
between local frames. -/
theorem hasTwistingClass_iff_ddClass (hEG : IsUniversalFree G EG)
    [T2Space ((borelConstruction EG).obj (gSpace G X continuous_smul))]
    [ParacompactSpace ((borelConstruction EG).obj (gSpace G X continuous_smul))]
    {c : singularCohomologyB ℤ ((borelConstruction EG).obj (gSpace G X continuous_smul)) ℤ 3} :
    HasTwistingClass τ EG c ↔ ∃ (U : ∀ y, OpenNhdsOf y)
      (E : ProjectiveBundleCocycle _ _ (fun y => (U y : Set _)) n) (s : _ → _ → _)
      (u : _ → _ → _ → StrongUnitary (EuclideanSpace ℂ (Fin n))),
      (∀ i, ContinuousOn (s i) (U i) ∧ ∀ y ∈ U i, borelProjection τ EG (s i y) = y) ∧
      (∀ i j, ∀ y ∈ (U i ∩ U j : Set _), borelAct τ EG (s i y, u i j y) = s j y ∧
        E.g i j y = (u i j y).toGL) ∧
      c = toSingular _ 3 E.ddClass := by
  have hq := isFrameBundle_borelProjection τ hEG
  have hF := exists_frameAtlas_borelProjection τ hEG
  have key {c} := hq.isLiftingClass_iff_expConnecting hF (c := c)
  refine ⟨fun hc => ?_, fun ⟨U, E, s, u, hs, hu, hc⟩ => ⟨hEG, key.2 ?_⟩⟩
  · obtain ⟨U, ⟨F⟩⟩ := hF
    obtain ⟨E, hE⟩ := F.exists_projectiveBundleCocycle
    obtain ⟨V, s, u, z, hz, hEz⟩ := exists_isFrameCocycle_obstruction E F.continuousOn_frame
      (fun _ _ => F.proj_frame) (fun _ _ _ hy => F.act_transition hy.1 hy.2) fun _ _ _ _ => hE _ _ _
    refine ⟨U, E, F.frame, F.transition, fun i => ⟨F.continuousOn_frame i, fun _ => F.proj_frame⟩,
      fun i j y hy => ⟨F.act_transition hy.1 hy.2, hE _ _ _⟩,
      hc.isLiftingClass.unique hq (key.2 ⟨V, s, u, z, hz, ?_⟩)⟩
    rw [ProjectiveBundleCocycle.ddClass, hEz]
  · obtain ⟨V, s, u, z, hz, hEz⟩ := exists_isFrameCocycle_obstruction E (fun i => (hs i).1)
      (fun i => (hs i).2) (fun i j y hy => (hu i j y hy).1) fun i j y hy => (hu i j y hy).2
    exact ⟨V, s, u, z, hz, by rw [hc, ProjectiveBundleCocycle.ddClass, hEz]⟩

end Supplements
