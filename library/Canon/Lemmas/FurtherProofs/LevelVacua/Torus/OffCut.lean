/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.CutBeside
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TurnedCut

/-!
# Components of the torus along a circle off a disc

The torus with marked points in a disc is glued from the torus with the centre of the disc and a
sphere.  Along a circle which misses the disc, the components of its vectors are those of the torus
with the centre.

## Main results

* `LevelVacua.cutComponent_pairEmbedding_eq_zero_iff`: components of embedded tensors.
* `LevelVacua.cutComponent_rTensor_pairComponent`: components of components along the disc.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct ContDiff Manifold

namespace LevelVacua

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {L : ℝ} {φ : CapChart (circleTorus ∅)}

/-- The differential of the disc keeps the first direction. -/
theorem exists_mfderiv_circleDisc (hL : 0 < L)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x)) (x : E2) :
    ∃ D : E2 ≃ₗ[ℝ] E2, (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) φ.toFun x v) ∧
      Module.Ray.map D (planeRay 0) = planeRay 0 := by
  obtain ⟨D, hD, hDr, -⟩ := exists_mfderiv_squareChart one_pos hL x
  refine ⟨D, fun v => ?_, hDr⟩
  rw [show φ.toFun = FlatTorus.proj ∘ squareChart 0 1 L from funext hφ]
  refine Eq.trans ?_ (mfderiv_comp_apply x
    ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
    ((isLocalDiffeomorphAt_squareChart one_pos hL x).1.mdifferentiableAt (by simp)) v).symm
  rw [FlatTorus.mfderiv_proj]
  exact hD v

/-- The disc of the turned torus. -/
theorem exists_turnedDisc (hL : 0 < L)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x)) :
    ∃ ψ : CapChart (markedTorusWith ∅ (turnedRay A⁻¹)),
      ψ.toFun = FlatTorus.matrixDiffeo A⁻¹ ∘ φ.toFun ∧
      ∀ x, ‖x‖ < 1 → ∃ D : E2 ≃ₗ[ℝ] E2, (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) ψ.toFun x v) ∧
        Module.Ray.map D (planeRay 0) = turnedRay A⁻¹ (ψ.toFun x) := by
  have he : ∀ z, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (FlatTorus.matrixDiffeo A⁻¹) z :=
    (FlatTorus.matrixDiffeo A⁻¹).isLocalDiffeomorph
  refine ⟨φ.carry (FlatTorus.matrixDiffeo A⁻¹)
    (fun x _ => ⟨he _, FlatTorus.preserves_matrixDiffeo A⁻¹ _⟩)
    (FlatTorus.matrixDiffeo A⁻¹).injective.injOn fun x _ h => Finset.notMem_empty _ h, rfl,
    fun x hx => ?_⟩
  obtain ⟨D, hD, hDr⟩ := exists_mfderiv_circleDisc hL hφ x
  let z : FlatTorus 2 := φ.toFun x
  let E : E2 ≃ₗ[ℝ] E2 := ((FlatTorus.matrixDiffeo A⁻¹).mfderivToContinuousLinearEquiv (by simp)
    z).toLinearEquiv
  refine ⟨D.trans E, fun v => ?_, ?_⟩
  · refine Eq.trans ?_ (mfderiv_comp_apply x ((he _).mdifferentiableAt (by simp))
      ((φ.isLocalDiffeomorphAt x (mem_ball_zero_iff.2 (hx.trans (by norm_num)))).mdifferentiableAt
        (by simp)) v).symm
    exact congrArg E (hD v)
  · refine Eq.trans ?_ (turnedRay_matrixDiffeo A⁻¹ (φ.toFun x)).symm
    refine Eq.trans ?_ (congrArg (Module.Ray.map E) hDr)
    induction planeRay 0 using Module.Ray.ind with
    | h v hv => rfl

/-- The directions of the sphere which is cut from the turned torus, off the poles. -/
def turnedSphereRay (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Module.RaySpace E2 :=
  Module.Ray.map (collapseFrame (Function.invFunOn collapse (Set.range seam)ᶜ y))
    (turnedRay A⁻¹ (Function.invFunOn collapse (Set.range seam)ᶜ y))

/-- The directions of this sphere at all points. -/
def turnedPoleRay (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Module.RaySpace E2 :=
  (markedPoleSphere 0 {y} (turnedSphereRay A)).ray
    ⟨y, (mem_points_markedPoleSphere _ _ _).2 (Or.inr (Finset.mem_singleton_self y))⟩

/-- Its value off the seam. -/
theorem turnedPoleRay_collapse {y : FlatTorus 2} (hy : y ∉ Set.range seam) :
    turnedPoleRay A (collapse y) = Module.Ray.map (collapseFrame y) (turnedRay A⁻¹ y) := by
  refine (ray_markedPoleSphere_of_notMem_poles _ _ _ _ (collapse_notMem_poles hy)).trans ?_
  rw [turnedSphereRay, bijOn_collapse_compl_range_seam.injOn.leftInvOn_invFunOn hy]

/-- The disc of the sphere which is cut from the turned torus. -/
theorem exists_turnedSphereDisc {ψ : CapChart (markedTorusWith ∅ (turnedRay A⁻¹))}
    (hA : ∀ x, ψ.toFun x ∉ Set.range seam)
    (hψ : ∀ x, ‖x‖ < 1 → ∃ D : E2 ≃ₗ[ℝ] E2, (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) ψ.toFun x v) ∧
      Module.Ray.map D (planeRay 0) = turnedRay A⁻¹ (ψ.toFun x)) {r} :
    ∃ χ : CapChart (markedPoleSphere 0 ∅ r), χ.toFun = collapse ∘ ψ.toFun ∧
      ∀ x, ‖x‖ < 1 → ∃ D : E2 ≃ₗ[ℝ] E2, (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) χ.toFun x v) ∧
        Module.Ray.map D (planeRay 0) = turnedPoleRay A (χ.toFun x) := by
  let G := torusGlueing 0 ∅ r ∅ (turnedRay A⁻¹) rfl (fun y => by simp)
    fun y hy => absurd hy (Finset.notMem_empty y)
  have hl : ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ collapse (ψ.toFun x) := fun x =>
    isLocalDiffeomorphAt_collapse G (hA x)
  refine ⟨ψ.carry collapse (fun x _ => ⟨hl x, preservesAt_collapse_of_notMem_range_seam (hA x)⟩)
    (bijOn_collapse_compl_range_seam.injOn.mono ?_) fun x _ h => ?_, rfl, fun x hx => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact hA x
  · exact collapse_notMem_poles (hA x)
      (((mem_points_markedPoleSphere _ _ _).1 h).resolve_right (Finset.notMem_empty _))
  · obtain ⟨D, hD, hDr⟩ := hψ x hx
    refine ⟨D.trans (collapseFrame (ψ.toFun x)), fun v => ?_, ?_⟩
    · refine Eq.trans ?_ (mfderiv_comp_apply x ((hl x).mdifferentiableAt (by simp))
        ((ψ.isLocalDiffeomorphAt x (mem_ball_zero_iff.2 (hx.trans (by norm_num)))
          ).mdifferentiableAt (by simp)) v).symm
      exact (collapseFrame_apply (hA x) _).trans (congrArg _ (hD v))
    · refine Eq.trans ?_ (turnedPoleRay_collapse (hA x)).symm
      refine Eq.trans ?_ (congrArg (Module.Ray.map (collapseFrame (ψ.toFun x))) hDr)
      induction planeRay 0 using Module.Ray.ind with
      | h v hv => rfl

variable {κ : CapModel} {P : Finset E2} {M : Finset ℝ}

/-- The marked points of the turned torus. -/
theorem mem_points_turnedCut {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {M : Finset ℝ} {hM}
    {s : Set E2} (hs : ∀ y, y ∈ (circleTorus M).points ↔ ∃ x ∈ s, φ.toFun x = y) (y : FlatTorus 2) :
    y ∈ (turnedCut A M hM).target.points ↔
      ∃ x ∈ s, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) = y := by
  obtain ⟨z, rfl⟩ := (FlatTorus.matrixDiffeo A⁻¹).surjective y
  refine ((turnedCut A M hM).diffeo.2.apply_mem_points_iff z).trans ((hs z).trans ?_)
  exact exists_congr fun x => and_congr_right fun _ =>
    (FlatTorus.matrixDiffeo A⁻¹).injective.eq_iff.symm

/-- The marked points of the sphere which is cut from it. -/
theorem mem_points_source_turnedCut {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {M : Finset ℝ} {hM}
    {s : Set E2} (hs : ∀ y, y ∈ (circleTorus M).points ↔ ∃ x ∈ s, φ.toFun x = y)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    y ∈ (turnedCut A M hM).source.points ↔
      y ∈ poles ∨ ∃ x ∈ s, collapse (FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x)) = y := by
  refine (mem_points_markedPoleSphere _ _ _).trans (or_congr_right (Finset.mem_image.trans ?_))
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_points_turnedCut (hM := hM) hs z).1 hz
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (mem_points_turnedCut (hM := hM) hs _).2 ⟨x, hx, rfl⟩, rfl⟩

/-- **The cut beside a disc**: the torus and the sphere of the cut with the points of the disc are
glued from those with its centre and the sphere which caps the disc. -/
theorem exists_turnedGlueings (κ : CapModel) (hL : 0 < L)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x))
    (hA : ∀ x, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) ∉ Set.range seam) (hP : ∀ x ∈ P, ‖x‖ < 1)
    (hM : ∀ y, y ∈ (circleTorus M).points ↔ ∃ x ∈ P, φ.toFun x = y) (h₁ h₂) :
    ∃ (r : (turnedCut A {1 / 2} h₁).target.points) (r₀ : (turnedCut A {1 / 2} h₁).source.points)
      (cT : _) (HT : ((turnedCut A {1 / 2} h₁).target.union (κ.sphere P)).Glueing (sumInl _ _ r)
        (sumInr _ _ (κ.point P)) cT (turnedCut A M h₂).target)
      (cS : _) (HS : ((turnedCut A {1 / 2} h₁).source.union (κ.sphere P)).Glueing (sumInl _ _ r₀)
        (sumInr _ _ (κ.point P)) cS (turnedCut A M h₂).source),
      (∀ p : (circleTorus {1 / 2}).points, FlatTorus.matrixDiffeo A⁻¹ p.1 = r.1) ∧
      collapse r.1 = r₀.1 ∧
      (∀ y, HT.collapse (FlatTorus.matrixDiffeo A⁻¹ y) =
        Sum.map (FlatTorus.matrixDiffeo A⁻¹) id (φ.collapse κ y)) ∧
      (∀ y ∈ poles, HS.collapse y = Sum.inl y) ∧
      ∀ y, HT.collapse y ∉ Sum.inl '' Set.range seam →
        Sum.map collapse id (HT.collapse y) = HS.collapse (collapse y) := by
  obtain ⟨ψ, hψ, hψr⟩ := exists_turnedDisc (A := A) hL hφ
  have hoff : ∀ x, ψ.toFun x ∉ Set.range seam := fun x => hψ ▸ hA x
  obtain ⟨χ, hχ, hχr⟩ := exists_turnedSphereDisc (r := turnedSphereRay A) hoff hψr
  have h0 : φ.toFun 0 = FlatTorus.proj !₂[1 / 2, 1 / 2] :=
    (hφ 0).trans (congrArg FlatTorus.proj ((squareChart_zero 0 1 L).trans (by norm_num)))
  have hB : ∀ y, y ∈ (circleTorus {1 / 2}).points ↔ ∃ x ∈ ({0} : Set E2), φ.toFun x = y :=
    fun y => by
      refine mem_points_circleTorus.trans ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨0, rfl, h0.trans (by rw [Finset.mem_singleton.1 ht])⟩
      · rintro ⟨_, rfl, rfl⟩
        exact ⟨_, Finset.mem_singleton_self _, h0.symm⟩
  have hψ' : ∀ x, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) = ψ.toFun x := fun x =>
    (congrFun hψ x).symm
  have hχ' : ∀ x, collapse (FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x)) = χ.toFun x := fun x =>
    (congrArg collapse (hψ' x)).trans (congrFun hχ x).symm
  have hpole : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      y ∈ (markedPoleSphere 0 ∅ (turnedSphereRay A)).points ↔ y ∈ poles :=
    fun y => (mem_points_markedPoleSphere _ _ _).trans (or_iff_left (Finset.notMem_empty y))
  let r : (turnedCut A {1 / 2} h₁).target.points :=
    ⟨ψ.toFun 0, (mem_points_turnedCut hB _).2 ⟨0, rfl, hψ' 0⟩⟩
  let r₀ : (turnedCut A {1 / 2} h₁).source.points :=
    ⟨χ.toFun 0, (mem_points_source_turnedCut hB _).2 (Or.inr ⟨0, rfl, hχ' 0⟩)⟩
  obtain ⟨cT, HT, hHT, -⟩ := ψ.exists_glueing_withPoints κ hP (r := turnedRay A⁻¹)
    (fun y => (Finset.notMem_empty _ y.2).elim) hψr
    (B := (turnedCut A {1 / 2} h₁).target.points) (Y := (turnedCut A M h₂).target.points)
    (fun y => (mem_points_turnedCut hB y).trans ((exists_eq_left.trans (hψ' 0 ▸ eq_comm)).trans
      (or_iff_left (Finset.notMem_empty y)).symm))
    (fun y => (mem_points_turnedCut hM y).trans ((exists_congr fun x => and_congr_right fun _ =>
      hψ' x ▸ Iff.rfl).trans (or_iff_left (Finset.notMem_empty y)).symm))
    r rfl
  obtain ⟨cS, HS, hHS, -⟩ := χ.exists_glueing_withPoints κ hP (r := turnedPoleRay A)
    (fun y => rfl) hχr
    (B := (turnedCut A {1 / 2} h₁).source.points) (Y := (turnedCut A M h₂).source.points)
    (fun y => (mem_points_source_turnedCut hB y).trans (or_comm.trans (or_congr
      (exists_eq_left.trans (hχ' 0 ▸ eq_comm)) (hpole y).symm)))
    (fun y => (mem_points_source_turnedCut hM y).trans (or_comm.trans (or_congr
      (exists_congr fun x => and_congr_right fun _ => hχ' x ▸ Iff.rfl) (hpole y).symm)))
    r₀ rfl
  refine ⟨r, r₀, cT, HT, cS, HS, fun p => ?_, (congrFun hχ 0).symm, fun y => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨_, rfl, hp⟩ := (hB p).1 p.2
    exact hp ▸ hψ' 0
  · rw [hHT]
    exact φ.collapse_carry κ hψ (Set.subset_univ _) (FlatTorus.matrixDiffeo A⁻¹).injective.injOn
      (Set.mem_univ y)
  · rw [hHS]
    refine χ.collapse_of_notMem κ ?_
    rintro ⟨x, hx, rfl⟩
    exact χ.notMem_points x hx ((hpole _).2 hy)
  · rw [hHT] at hy ⊢
    rw [hHS]
    have hsub : ψ.toFun '' Metric.ball 0 4 ⊆ (Set.range seam)ᶜ := by
      rintro _ ⟨x, -, rfl⟩
      exact hoff x
    refine (ψ.collapse_carry κ hχ hsub bijOn_collapse_compl_range_seam.injOn fun h => hy ?_).symm
    exact ⟨y, h, (ψ.collapse_of_notMem κ fun h' => hsub h' h).symm⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)
  {p : (circleTorus {1 / 2}).points} {c : _}
  {H : ((circleTorus {1 / 2}).union (κ.sphere P)).Glueing (sumInl _ _ p)
    (sumInr _ _ (κ.point P)) c (circleTorus M)}
  {l : (circleTorus {1 / 2}).points → Λ} {m : (κ.sphere P).points → Λ}
  {l' : (circleTorus M).points → Λ}

/-- **Components of embedded tensors** along a circle off the disc. -/
theorem cutComponent_pairEmbedding_eq_zero_iff (hL : 0 < L)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x))
    (hA : ∀ x, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) ∉ Set.range seam)
    (hH : H.collapse = φ.collapse κ) (hP : ∀ x ∈ P, ‖x‖ < 1)
    (hM : ∀ y, y ∈ (circleTorus M).points ↔ ∃ x ∈ P, φ.toFun x = y)
    (h : IsPairLabelling (A := Labeled.mk (circleTorus {1 / 2}) l)
      (B := Labeled.mk (κ.sphere P) m) (Z := Labeled.mk (circleTorus M) l') H)
    (h₁ h₂) (ν : Λ) (y : V.obj (Labeled.mk (circleTorus {1 / 2}) l))
    {t : V.obj (Labeled.mk (κ.sphere P) m)} (ht : t ≠ 0) :
    cutComponent V (turnedCut A M h₂) l' ν (pairEmbedding V h (y ⊗ₜ t)) = 0 ↔
      cutComponent V (turnedCut A {1 / 2} h₁) l ν y = 0 := by
  obtain ⟨r, r₀, cT, HT, cS, HS, hr, hr₀, hT, hpole, hcomm⟩ :=
    exists_turnedGlueings κ hL hφ hA hP hM h₁ h₂
  obtain ⟨hS, h3, -⟩ := exists_pairComponent_cutComponent (A := Labeled.mk _ l)
    (K := Labeled.mk _ m) (Z := Labeled.mk _ l') (turnedCut A {1 / 2} h₁) (turnedCut A M h₂) V h
    (hr p) (fun y _ => hH ▸ hT y) hr₀ (hpole _ (mem_poles.2 (Or.inl rfl)))
    (hpole _ (mem_poles.2 (Or.inr rfl))) (fun y _ hy => hcomm y hy) ν
  exact (iff_of_eq (congrArg (· = 0) (h3 y t))).trans (pairEmbedding_tmul_eq_zero_iff hS _ ht)

/-- **Components along the disc** of a vector without the component along a circle off it. -/
theorem cutComponent_rTensor_pairComponent (hL : 0 < L)
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x))
    (hA : ∀ x, FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) ∉ Set.range seam)
    (hH : H.collapse = φ.collapse κ) (hP : ∀ x ∈ P, ‖x‖ < 1)
    (hM : ∀ y, y ∈ (circleTorus M).points ↔ ∃ x ∈ P, φ.toFun x = y)
    (h : IsPairLabelling (A := Labeled.mk (circleTorus {1 / 2}) l)
      (B := Labeled.mk (κ.sphere P) m) (Z := Labeled.mk (circleTorus M) l') H)
    (h₁ h₂) {ν : Λ} {z : V.obj (Labeled.mk (circleTorus M) l')}
    (hz : cutComponent V (turnedCut A M h₂) l' ν z = 0) :
    (cutComponent V (turnedCut A {1 / 2} h₁) l ν).rTensor _ (pairComponent V h z) = 0 := by
  obtain ⟨r, r₀, cT, HT, cS, HS, hr, hr₀, hT, hpole, hcomm⟩ :=
    exists_turnedGlueings κ hL hφ hA hP hM h₁ h₂
  obtain ⟨hS, -, h3⟩ := exists_pairComponent_cutComponent (A := Labeled.mk _ l)
    (K := Labeled.mk _ m) (Z := Labeled.mk _ l') (turnedCut A {1 / 2} h₁) (turnedCut A M h₂) V h
    (hr p) (fun y _ => hH ▸ hT y) hr₀ (hpole _ (mem_poles.2 (Or.inl rfl)))
    (hpole _ (mem_poles.2 (Or.inr rfl))) (fun y _ hy => hcomm y hy) ν
  exact (h3 z).symm.trans ((congrArg (pairComponent V hS) hz).trans (map_zero _))

end LevelVacua

end
