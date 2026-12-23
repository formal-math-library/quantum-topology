/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.Coordinates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Kernel.Theory

/-!
# The graph HQFT of a state sum extends the state sum HQFT

If marks of surfaces without marked points are frames, in which cobordisms without graph have the
values of fillings as matrices, then the coordinates of a state sum theory on the colourings of
marks are coordinates of the graph HQFT.

## Main definitions

* `FurtherTheorems.GraphHQFT.MarkFrames`: frames given by marks.

## Main results

* `FurtherTheorems.GraphHQFT.MarkFrames.extends_theory`: the graph HQFT extends the state sum HQFT.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT Matrix
open scoped TensorProduct

universe w w' v' v u v₁ u₁ s t

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [RightRigidCategory B] {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C}

/-- A cylinder over an X-surface, as a coloured cobordism, is a cylinder. -/
theorem isCylinder_ofXCobordism (M : XManifold.{0} X x 2) :
    (GraphCobordism.ofXCobordism (S := S) (φ := φ) M.cylinderCobordism
      (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl M)).IsCylinder := by
  let W := GraphCobordism.ofXCobordism (S := S) (φ := φ) M.cylinderCobordism
    (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl M)
  refine ⟨⟨M.cylinderData.toDiffeomorph, W.source.toIso, W.target.toIso, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => rfl⟩, ⟨⟨M.cylinderCobordism.charMap.comp
      ⟨Subtype.val, continuous_subtype_val⟩, ?_⟩, rfl⟩, fun _ => rfl, fun _ => rfl, rfl,
    fun r => r.elim0, fun _ _ _ => rfl, fun {a} => a.elim0⟩
  rintro ⟨p, hp'⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | hp)
  exacts [M.charMap_basepoint m hm, M.charMap_basepoint m hm, hp.elim]

set_option linter.checkUnivs false in
/-- **Frames given by marks**, in which cobordisms without graph have the values of fillings as
matrices. -/
structure MarkFrames (Z : GraphKernel.{w, w', v', v, u, s, t} S φ) (R : Reps k γ) where
  /-- The frame of a mark. -/
  frame {M : XManifold.{0} X x 2} (m : Mark x M) : (Z.framed (.ofXManifold S φ M)).Frame
  /-- Its states are the colourings. -/
  state {M : XManifold.{0} X x 2} (m : Mark x M) :
    (Z.framed (.ofXManifold S φ M)).State (frame m) ≃ m.Col φ R
  mat_eq {W : XCobordism.{0} X x 2} {M N : XManifold.{0} X x 2} (e₀ : M.XHomeomorph W.xBase₀)
    (e₁ : N.XHomeomorph W.xBase₁) (a : Mark x M) (b : Mark x N)
    (F : Filling W (a.push e₀) (b.push e₁)) :
    (Z.hom (.ofXCobordism W e₀ e₁)).mat (frame a) (frame b) = (F.value φ R).submatrix
      ((Mark.pushIso e₁ b).colEquiv φ R ∘ state b) ((Mark.pushIso e₀ a).colEquiv φ R ∘ state a)
  isRenamed_union {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) (a : Mark x M)
    (b : Mark x N) : (Z.framed (.ofXManifold S φ L)).IsRenamed (frame (a.union D b))
      ((Z.product (.ofXManifold D)).frame (frame a) (frame b)) fun i =>
        (state (a.union D b)).symm ((a.unionColEquiv D b φ R).symm
          (((Z.product (.ofXManifold D)).state _ _ i).map (state a) (state b)))

namespace MarkFrames

variable {Z : GraphKernel.{w, w', v', v, u, s, t} S φ} {R : Reps k γ} (E : MarkFrames Z R)
  (L : TransportLaws.{0} φ R) {H : HQFT.{0} X x 2 k} (Co : MarkCoordinates φ R H)
  {M N P : XManifold.{0} X x 2}

include E in
/-- Two fillings have one value. -/
theorem value_eq {W : XCobordism.{0} X x 2} (e₀ : M.XHomeomorph W.xBase₀)
    (e₁ : N.XHomeomorph W.xBase₁) {a : Mark x M} {b : Mark x N}
    (F F' : Filling W (a.push e₀) (b.push e₁)) : F.value φ R = F'.value φ R := by
  have h := (E.mat_eq e₀ e₁ a b F).symm.trans (E.mat_eq e₀ e₁ a b F')
  ext j i
  obtain ⟨j, rfl⟩ := ((E.state b).trans ((Mark.pushIso e₁ b).colEquiv φ R)).surjective j
  obtain ⟨i, rfl⟩ := ((E.state a).trans ((Mark.pushIso e₀ a).colEquiv φ R)).surjective i
  exact congrFun₂ h j i

include E L in
/-- The projector of the coordinates of a mark is the value of its collar. -/
theorem proj_eq (m : Mark x M) : Co.proj m = m.collarValue φ R := by
  classical
  obtain ⟨W, Cy, F, hF⟩ := Co.exists_filling m
  obtain ⟨F', hF'⟩ := L.cylinder Cy m
  rw [hF, ← hF', E.value_eq Cy.base₀ Cy.base₁ F F']

/-- The matrix of a cylinder is the change of frames. -/
theorem _root_.FurtherTheorems.GraphHQFT.GraphKernel.mat_of_isCylinder {M : LabelledSurface S φ}
    {W : GraphCobordism M M} (hW : W.IsCylinder) (a b : (Z.framed M).Frame) :
    (Z.hom W).mat a b = (Z.framed M).change a b := by
  obtain ⟨a', b', h⟩ := Z.hom_cylinder W hW
  rw [← (Z.hom W).mat_change a a' b, ← (Z.hom W).change_mat a' b' b, h, (Z.framed M).change_mul,
    (Z.framed M).change_mul]

include L in
/-- The change from the frame of a mark to itself is the projector of its coordinates. -/
theorem change_self (m : Mark x M) :
    (Z.framed (.ofXManifold S φ M)).change (E.frame m) (E.frame m) =
      (Co.proj m).submatrix (E.state m) (E.state m) := by
  classical
  obtain ⟨F, hF⟩ := L.cylinder M.cylinderData m
  rw [← Z.mat_of_isCylinder (isCylinder_ofXCobordism M), E.proj_eq L Co, ← hF]
  exact E.mat_eq (W := M.cylinderCobordism) _ _ m m F

include L in
/-- **Cobordisms without graph act on the coordinates of a state sum theory by their matrices.** -/
theorem coord_comp_state {W : XCobordism.{0} X x 2} (e₀ : M.XHomeomorph W.xBase₀)
    (e₁ : N.XHomeomorph W.xBase₁) (a : Mark x M) (b : Mark x N) (y : H.space M) :
    Co.coord b ((H.act e₁).symm (H.τ W (H.act e₀ y))) ∘ E.state b =
      (Z.hom (.ofXCobordism W e₀ e₁)).mat (E.frame a) (E.frame b) *ᵥ
        (Co.coord a y ∘ E.state a) := by
  classical
  obtain ⟨F⟩ := L.nonempty W (a.push e₀) (b.push e₁)
  have h₁ := Co.coord_act e₁ b ((H.act e₁).symm (H.τ W (H.act e₀ y)))
  rw [LinearEquiv.apply_symm_apply, Co.coord_τ F, Co.coord_act e₀ a y] at h₁
  let sa := (E.state a).trans ((Mark.pushIso e₀ a).colEquiv φ R)
  let sb := (E.state b).trans ((Mark.pushIso e₁ b).colEquiv φ R)
  have h₂ : (Z.framed (.ofXManifold S φ N)).change (E.frame b) (E.frame b) =
      (Co.proj (b.push e₁)).submatrix sb sb := by
    rw [E.change_self L Co, E.proj_eq L Co, E.proj_eq L Co,
      ← L.collar_natural e₁ (Mark.pushIso e₁ b)]
    rfl
  have h₃ : (Z.hom (.ofXCobordism W e₀ e₁)).mat (E.frame a) (E.frame b) =
      (Co.proj (b.push e₁) * F.value φ R).submatrix sb sa := by
    rw [← (Z.hom _).change_mat (E.frame a) (E.frame b), h₂, E.mat_eq e₀ e₁ a b F]
    exact Matrix.submatrix_mul_equiv _ _ _ sb _
  have h₄ : (Co.coord a y ∘ E.state a) ∘ sa.symm =
      Co.coord a y ∘ ((Mark.pushIso e₀ a).colEquiv φ R).symm := funext fun i => by simp [sa]
  rw [h₃, Matrix.submatrix_mulVec_equiv, h₄, h₁]
  exact funext fun j => by simp [sb]

include L in
/-- The coordinates of a cylinder in another mark. -/
theorem change_mulVec_coord (a b : Mark x M) (y : H.space M) :
    (Z.framed (.ofXManifold S φ M)).change (E.frame a) (E.frame b) *ᵥ (Co.coord a y ∘ E.state a) =
      Co.coord b y ∘ E.state b := by
  have h := E.coord_comp_state L Co M.cylinderData.base₀ M.cylinderData.base₁ a b y
  have h' : H.τ M.cylinderCobordism (H.act M.cylinderData.base₀ y) =
    H.act M.cylinderData.base₁ y := LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y
  rw [h', LinearEquiv.symm_apply_apply] at h
  rw [h, ← Z.mat_of_isCylinder (isCylinder_ofXCobordism M)]
  rfl

/-- The vector of the graph HQFT with the coordinates of a vector of the state sum theory. -/
def app (M : XManifold.{0} X x 2) : H.space M →ₗ[k] (Z.framed (.ofXManifold S φ M)).space :=
  ((Z.framed _).ofCoord (E.frame (nonempty_mark M).some)).comp
    ((LinearMap.funLeft k k (E.state _)).comp (Co.coord (nonempty_mark M).some))

include L in
theorem coord_app (m : Mark x M) (y : H.space M) :
    (Z.framed (.ofXManifold S φ M)).coord (E.frame m) (E.app Co M y) = Co.coord m y ∘ E.state m :=
  ((Z.framed _).coord_ofCoord _ _ _).trans (E.change_mulVec_coord L Co _ m y)

include L in
theorem bijective_app (M : XManifold.{0} X x 2) : Function.Bijective (E.app Co M) := by
  classical
  obtain ⟨m⟩ := nonempty_mark M
  constructor
  · intro y y' h
    refine Co.injective m (funext fun c => ?_)
    have := congrArg ((Z.framed (.ofXManifold S φ M)).coord (E.frame m)) h
    rw [E.coord_app L, E.coord_app L] at this
    simpa using congrFun this ((E.state m).symm c)
  · intro z
    obtain ⟨y, hy⟩ := Co.exists_coord_eq m
      ((Z.framed (.ofXManifold S φ M)).coord (E.frame m) z ∘ (E.state m).symm)
    refine ⟨y, (Z.framed (.ofXManifold S φ M)).coord_injective (E.frame m) (Eq.trans ?_
      ((Z.framed _).change_mulVec_coord (E.frame m) (E.frame m) z))⟩
    rw [E.coord_app L, hy, E.change_self L Co, Matrix.submatrix_mulVec_equiv]

include L in
theorem equiv_app (D : M.DisjointUnion N P) (t : H.space M ⊗[k] H.space N) :
    (Z.product (.ofXManifold D)).equiv (E.app Co P ((H.tensorIso D).symm t)) =
      TensorProduct.map (E.app Co M) (E.app Co N) t := by
  classical
  obtain ⟨a⟩ := nonempty_mark M
  obtain ⟨b⟩ := nonempty_mark N
  refine LinearMap.congr_fun (f := ((Z.product (.ofXManifold D)).equiv.toLinearMap.comp
    (E.app Co P)).comp (H.tensorIso D).symm.toLinearMap) (g := TensorProduct.map (E.app Co M)
      (E.app Co N)) (TensorProduct.ext' fun y z => ?_) t
  refine FramedSpace.pairCoord_injective _ _ (E.frame a) (E.frame b) ?_
  refine ((Z.product (.ofXManifold D)).pairCoord_equiv (E.frame a) (E.frame b) _).trans ?_
  funext ⟨i, j⟩
  refine (congrFun ((E.isRenamed_union D a b).coord _) _).trans ?_
  refine (congrFun (E.coord_app L Co (a.union D b) _) _).trans ?_
  refine (congrFun (Co.coord_union D a b y z) _).trans ?_
  simp only [Equiv.apply_symm_apply, Prod.map]
  exact (congrArg₂ (· * ·) (congrFun (E.coord_app L Co a y) i)
    (congrFun (E.coord_app L Co b z) j)).symm

include E L Co in
/-- **The graph HQFT extends the state sum HQFT.** -/
theorem extends_theory : Z.theory.Extends H := by
  classical
  refine ⟨fun M => LinearEquiv.ofBijective (E.app Co M) (E.bijective_app L Co M), ?_, ?_, ?_⟩
  · intro W M N e₀ e₁ y
    obtain ⟨a⟩ := nonempty_mark M
    obtain ⟨b⟩ := nonempty_mark N
    refine (Z.framed (.ofXManifold S φ N)).coord_injective (E.frame b) ?_
    refine ((Z.hom _).coord_toLinear (E.frame a) (E.frame b) _).trans ?_
    exact (congrArg _ (E.coord_app L Co a y)).trans
      ((E.coord_comp_state L Co e₀ e₁ a b y).symm.trans (E.coord_app L Co b _).symm)
  · intro M N P D y
    refine Eq.trans ?_ (E.equiv_app L Co D (H.tensorIso D y))
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · intro M hM y
    obtain ⟨m⟩ := nonempty_mark M
    refine ((Z.isUnit hM).equiv_apply (E.frame m) ((Z.isUnit hM).unique _).some.default _).trans ?_
    exact (congrFun (E.coord_app L Co m y) _).trans (Co.coord_empty hM m y _)

end MarkFrames

/-- **The graph HQFT extends every state sum theory** of the given representatives. -/
theorem MarkFrames.extends_of_isStateSumTheory {hγ : γ.IsGFusion k} {n : G → ℕ}
    {I : ∀ a, Fin (n a) → C} {hI : ∀ a, γ.IsRepresentativeSimples k a (I a)}
    {Z : GraphKernel.{w, w', v', v, u, s, t} S φ} (E : MarkFrames Z (Reps.ofFamily hγ n I hI))
    {H : HQFT.{0} X x 2 k} (hH : IsStateSumTheory (gradedSimples hI) γ φ H) :
    Z.theory.Extends H := by
  obtain ⟨Co⟩ := hH.nonempty_markCoordinates (hγ := hγ)
  obtain ⟨⟨_, -⟩, -, hD, -⟩ := hH
  have hc : PivotalCategoryB.categoryDim k (I 1) =
      ∑ i, StateSum.sphericalTrace k (I 1 i) (𝟙 _) ^ 2 :=
    (Reps.ofFamily hγ n I hI).categoryDim_eq_sum 1
  exact E.extends_theory (transportLaws_ofFamily φ hγ n I hI fun m J hJ =>
    sum_sphericalTrace_sq_eq (hI 1) hJ ▸ hc ▸ hD) Co

end FurtherTheorems.GraphHQFT

end
