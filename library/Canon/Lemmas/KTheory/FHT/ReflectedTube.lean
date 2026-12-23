/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.KTheory.PushForward.Opposite

/-!
# Push-forwards of a point along reflected tubes

A reflection of a plane takes its Thom class to the opposite one.  So the push-forward of a class of
a point into a plane changes its sign when the tube is reflected.

## Main definitions

* `KTheory.reflectedCoordinate`: the coordinate of a plane after a reflection.

## Main results

* `KTheory.thomClass_planeSpinors_reflected`: the opposite Thom class.
* `KTheory.eq_neg_of_reflected`: a class with the same Thom image for a plane and its reflection is
  its opposite.
* `KTheory.rankAt_eq_zero_of_reflected`: a class with the same push-forward along a tube and its
  reflection has rank zero.
-/

noncomputable section

open Matrix Topology

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

open CompactOperatorBundle

section thomClass

variable {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ}

/-- Isomorphic modules of spinors have the same Thom class. -/
theorem SpinorModule.thomClass_eq_of_reindex (S S' : SpinorModule K V q)
    (s : Fin (2 ^ S.m) ≃ Fin (2 ^ S'.m)) (hr : ∀ g, S'.rep g = reindex s s (S.rep g))
    (he : ∀ i, S'.even (s i) = S.even i) (hc : ∀ v, S'.clifford v = reindex s s (S.clifford v)) :
    S.thomClass = S'.thomClass := by
  have he' : ∀ i, S'.even i = S.even (s.symm i) := fun i => by rw [← he, s.apply_symm_apply]
  have h₀ : S'.evenProj = reindex s s S.evenProj := by
    rw [evenProj, evenProj, reindex_apply, submatrix_diagonal_equiv]
    exact congrArg diagonal (funext fun i => by rw [he']; rfl)
  have h₁ : S'.oddProj = reindex s s S.oddProj := by
    rw [oddProj, oddProj, reindex_apply, submatrix_diagonal_equiv]
    exact congrArg diagonal (funext fun i => by rw [he']; rfl)
  have hm : S'.graphMatrix = reindex s s S.graphMatrix := by
    refine matrix_ext ?_ fun r => ?_
    · rw [S'.graphMatrix_map_fst, reindex_apply, ← submatrix_map, S.graphMatrix_map_fst]
      exact h₁
    · rw [S'.graphMatrix_map_evalAt, reindex_apply, ← submatrix_map, S.graphMatrix_map_evalAt,
        graphProj, h₀, h₁, hc]
      rfl
  exact congrArg₂ (· - ·)
    (equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex s hm hr))
    (equivariantK0.of_eq_of_equivalent
      (EquivariantIdempotent.equivalent_of_reindex s (congrArg (Matrix.map · _) h₁) hr))

/-- The coordinate of a plane after a reflection. -/
def reflectedCoordinate (e : V ≃L[ℝ] ℂ) : V ≃L[ℝ] ℂ :=
  e.trans (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))

/-- The square length after the reflection. -/
theorem normSq_reflectedCoordinate (e : V ≃L[ℝ] ℂ) (v : V) :
    Complex.normSq (reflectedCoordinate e v) = Complex.normSq (e v) :=
  (Complex.normSq_neg _).trans (Complex.normSq_conj _)

/-- A reflection of a plane gives it the opposite Thom class. -/
theorem thomClass_planeSpinors_reflected (e : V ≃L[ℝ] ℂ) (hG : ∀ (g : K) (v : V), g • v = v)
    (hq : ∀ v, q v = Complex.normSq (e v))
    (hq' : ∀ v, q v = Complex.normSq (reflectedCoordinate e v)) :
    (planeSpinors (reflectedCoordinate e) hG hq').thomClass =
      -(planeSpinors e hG hq).thomClass := by
  rw [← SpinorModule.thomClass_opposite]
  refine SpinorModule.thomClass_eq_of_reindex _ _ (Equiv.swap 0 1) (fun g => ?_) (fun i => ?_)
    fun v => ?_
  · exact (submatrix_one_equiv _).symm
  · fin_cases i <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [neg_zero, rfl, ((map_neg (starRingEnd ℂ) _).trans
      (congrArg Neg.neg (Complex.conj_conj (e v)))).symm, neg_zero]

end thomClass

section scalarFrames

variable {K X P : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction K X]
  [ContinuousSMul K X] [TopologicalSpace P] [MulAction K P]
  (τ : CompactOperatorBundle K X ℂ P)

/-- A twisting with Hilbert space `ℂ` has one frame over each point. -/
theorem eq_of_proj_eq {p p' : P} (h : τ.proj p = τ.proj p') : p = p' := by
  have := subsingleton_frame_complex
  obtain ⟨U, -, hx, φ, hφ, -⟩ := τ.exists_trivialization (τ.proj p)
  have hx' : p' ∈ τ.proj ⁻¹' U := by rwa [Set.mem_preimage, ← h]
  exact congrArg Subtype.val (φ.injective (a₁ := ⟨p, hx⟩) (a₂ := ⟨p', hx'⟩)
    (Prod.ext (Subtype.ext ((hφ _).trans (h.trans (hφ ⟨p', hx'⟩).symm))) (Subsingleton.elim _ _)))

variable [Subsingleton K] [Subsingleton X] {Z Y Q : Type*} [TopologicalSpace Z] [MulAction K Z]
  [ContinuousSMul K Z] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [TopologicalSpace Q] [MulAction K Q]

/-- Into a twisting pulled back from a point every continuous map of the bases has a map of
twistings. -/
theorem isBundleMap_pullback_point (σ : CompactOperatorBundle K Y ℂ Q)
    (b : EquivariantMap K Z X) (p₀ : P) {k : Y → Z} (hk : Continuous k) :
    IsBundleMap σ (τ.pullback b) k
      fun q => ⟨(k (σ.proj q), p₀), Subsingleton.elim _ _⟩ where
  continuous_map := ((hk.comp σ.continuous_proj).prodMk continuous_const).subtype_mk _
  proj_map _ := rfl
  map_act q u := eq_of_proj_eq _ <| by
    rw [(τ.pullback b).proj_act]
    exact congrArg k (σ.proj_act q u)
  map_smul g q := by
    rw [Subsingleton.elim g 1, one_smul, one_smul]

variable [IsTopologicalGroup K] [CompactSpace K]

omit [Subsingleton K] in
/-- The rank of a push-forward over the image. -/
theorem rankAt_push {X' P' : Type*} [TopologicalSpace X'] [MulAction K X']
    [ContinuousSMul K X'] [T2Space X'] [TopologicalSpace P'] [MulAction K P']
    {τ' : CompactOperatorBundle K X' ℂ P'} {σ : CompactOperatorBundle K Y ℂ Q} {f : Y → X'}
    {F : Q → P'} (hF : IsBundleMap σ τ' f F) (hf : IsOpenEmbedding f)
    (x : equivariantK0 σ.action) (q : Q) :
    τ'.rankAt (F q) (hF.push hf x) = σ.rankAt q x := by
  rw [rankAt, rankAt, IsBundleMap.push, equivariantK0.rankHom_map]
  congr 1
  refine congrArg _ (Unitization.algHom_ext'' fun s => ?_)
  simp only [AlgHom.comp_apply, valueAt_apply]
  simp [sectionUnitMap, Unitization.lift_apply, IsBundleMap.extendSection_val,
    (hF.isOpenEmbedding hf).injective.extend_apply]

end scalarFrames

section plane

variable {K V W : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction K V]
  [ContinuousSMul K V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction K W]
  [ContinuousSMul K W]
  {q : V → ℝ} {q' : W → ℝ} (e : V ≃L[ℝ] ℂ) (e' : W ≃L[ℝ] ℂ)
  (hG : ∀ (g : K) (v : V), g • v = v) (hq : ∀ v, q v = Complex.normSq (e v))
  (hG' : ∀ (g : K) (w : W), g • w = w) (hq' : ∀ w, q' w = Complex.normSq (e' w))

include hG hG' in
omit [IsTopologicalGroup K] [CompactSpace K] [T2Space V] [T2Space W] in
/-- Two planes with coordinates are identified with each other, frame by frame. -/
theorem isBundleMap_plane :
    IsBundleMap (trivialTwisting K V ℂ) (trivialTwisting K W ℂ) (fun v => e'.symm (e v))
      fun r => (e'.symm (e r.1), r.2) where
  continuous_map := ((e'.symm.continuous.comp e.continuous).comp continuous_fst).prodMk
    continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g r := by
    have := subsingleton_frame_complex
    refine Prod.ext ?_ (Subsingleton.elim _ _)
    show e'.symm (e (g • r.1)) = g • e'.symm (e r.1)
    rw [hG, hG']

omit [T2Space V] in
/-- The identification takes one Thom class to the other. -/
theorem push_thomClass_plane :
    (isBundleMap_plane e e' hG hG').push (e.trans e'.symm).toHomeomorph.isOpenEmbedding
        (planeSpinors e hG hq).thomClass =
      (planeSpinors e' hG' hq').thomClass := by
  set hb := isBundleMap_plane e e' hG hG'
  have ho : IsOpenEmbedding fun v => e'.symm (e v) :=
    (e.trans e'.symm).toHomeomorph.isOpenEmbedding
  have hcl : ∀ u, (planeSpinors e hG hq).clifford (e.symm u) = planeClifford u := fun u =>
    congrArg planeClifford (e.apply_symm_apply u)
  have hcl' : ∀ w, (planeSpinors e' hG' hq').clifford w = planeClifford (e' w) := fun _ => rfl
  have hval : ∀ (w : W) (i j : Fin (2 ^ 1)),
      (planeSpinors e hG hq).graphProj (e.symm (e' w)) i j =
        (planeSpinors e' hG' hq').graphProj w i j := fun w i j => by
    simp only [SpinorModule.graphProj, hcl, hcl', hq, hq', e.apply_symm_apply]
    rfl
  have hgraph : ∀ i j : Fin (2 ^ 1), (planeSpinors e' hG' hq').graphMatrix i j =
      sectionUnitMap (hb.extendSection ho) ((planeSpinors e hG hq).graphMatrix i j) := fun i j => by
    have key : ∀ (c : ℂ) (t : (trivialTwisting K V ℂ).sectionAlgebra)
        (t' : (trivialTwisting K W ℂ).sectionAlgebra), t' = hb.extendSection ho t →
        algebraMap ℂ _ c + (t' : Unitization ℂ _) =
          sectionUnitMap (hb.extendSection ho) (algebraMap ℂ _ c + (t : Unitization ℂ _)) :=
      fun c t t' h => by
        rw [map_add, AlgHom.commutes, h]
        simp [sectionUnitMap, Unitization.lift_apply]
    simp only [SpinorModule.graphMatrix]
    refine key _ _ _ (Subtype.ext (funext fun r => ?_))
    refine Eq.trans ?_ (congrFun (hb.extendSection_val ho _) r).symm
    have hr : r = (e'.symm (e (e.symm (e' r.1))), r.2) :=
      Prod.ext (by rw [e.apply_symm_apply, e'.symm_apply_apply]) rfl
    conv_rhs => rw [hr]
    refine Eq.trans ?_ ((hb.isOpenEmbedding ho).injective.extend_apply _ _
      (e.symm (e' r.1), r.2)).symm
    change ((planeSpinors e' hG' hq').graphProj r.1 i j - _) • (1 : ℂ →L[ℂ] ℂ) =
      ((planeSpinors e hG hq).graphProj (e.symm (e' r.1)) i j - _) • (1 : ℂ →L[ℂ] ℂ)
    rw [hval]
    rfl
  rw [SpinorModule.thomClass, SpinorModule.thomClass, map_sub]
  refine congrArg₂ (· - ·) ?_ ?_ <;> refine (equivariantK0.map_of _ _ _).trans ?_ <;>
    refine equivariantK0.of_eq_of_equivalent
      (EquivariantIdempotent.equivalent_of_reindex (Equiv.refl _) ?_ fun _ => rfl) <;>
    refine Matrix.ext fun i j => ?_
  · exact hgraph i j
  · change algebraMap ℂ _ _ = sectionUnitMap (hb.extendSection ho) (algebraMap ℂ _ _)
    rw [AlgHom.commutes]
    rfl

section thomImage

variable {X Y P : Type*} [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [TopologicalSpace P] [MulAction K P]
  {τ : CompactOperatorBundle K X ℂ P} {f : EquivariantMap K Y X}
  {x : equivariantK0 (τ.pullback f).action}
  {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}

/-- A class with the same Thom image for a plane and its reflection is its opposite. -/
theorem eq_neg_of_reflected (hr : ∀ v, q v = Complex.normSq (reflectedCoordinate e v))
    (h : τ.IsThomImage f (planeSpinors e hG hq) x z)
    (h' : τ.IsThomImage f (planeSpinors (reflectedCoordinate e) hG hr) x z) : x = -x := by
  rw [IsThomImage, thomClass_planeSpinors_reflected e hG hq] at h'
  have h' := (h'.zsmul_snd (-1)).zsmul_fst (-1)
  rw [smul_smul, neg_one_mul, neg_neg, one_smul, neg_smul, one_smul, neg_smul, one_smul,
    neg_neg] at h'
  exact isThomImage_left_unique τ f (planeSpinors e hG hq) (χ := fun _ => 1)
    (e.trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm) (fun g w i => by rw [hG]; simp)
    (fun w => by rw [hq]; simp [linesNorm, Complex.normSq_eq_norm_sq]) h h'

end thomImage

variable {X Y Z P Q : Type*} [Subsingleton K] [TopologicalSpace X] [MulAction K X]
  [ContinuousSMul K X] [Subsingleton X]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [Unique Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z] [Unique Z] [T2Space Z]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace Q] [MulAction K Q]
  {τ : CompactOperatorBundle K X ℂ P} {σ : CompactOperatorBundle K Y ℂ Q}
  {a : EquivariantMap K Z X}

/-- **A tube that is the identity in the coordinates of two planes pushes forward to the Thom
image.** -/
theorem isThomImage_of_isTubularPushforward (p₀ : P)
    {j : EquivariantMap K (Y × V) (Z × W)} {hj : IsOpenEmbedding j.1}
    {c : equivariantK0 σ.action} (hc : σ.augmentation c = 0)
    {z : equivariantK0 (τ.pullback (compFst (V := W) a)).action}
    (h : ∃ κ, τ.IsTubularPushforward (compFst (V := W) a) j hj κ (planeSpinors e hG hq) c z)
    (hj₁ : ∀ y, (j.1 y).2 = e'.symm (e y.2)) :
    τ.IsThomImage a (planeSpinors e' hG' hq')
      ((isBundleMap_pullback_point τ σ a p₀ (continuous_const (y := default))).push
        (Homeomorph.homeomorphOfUnique Y Z).isOpenEmbedding c) z := by
  set S := planeSpinors e hG hq
  obtain ⟨w, hw, -⟩ := (σ.prodPairing V).existsUnique_isProduct IsHomeomorph.id hc
    S.augmentation_thomClass_eq_zero
  obtain ⟨E, hE, rfl⟩ := exists_isBundleMap_of_isTubularPushforward τ σ S h hw
  have hj₂ : ∀ y, j.1 y = (default, e'.symm (e y.2)) := fun y =>
    Prod.ext (Subsingleton.elim _ _) (hj₁ y)
  have key := Pairing.IsProduct.push (μ := σ.prodPairing V) (μ' := τ.scalarPairing a (V := W))
    (isBundleMap_pullback_point τ σ a p₀ (continuous_const (y := default)))
    (isBundleMap_plane e e' hG hG') hE (Homeomorph.homeomorphOfUnique Y Z).isOpenEmbedding
    (e.trans e'.symm).toHomeomorph.isOpenEmbedding hj rfl rfl
    (fun p r => eq_of_proj_eq _ (((τ.scalarPairing a).proj_frame _ _).trans
      ((hj₂ (σ.proj p, r.1)).symm.trans (hE.proj_map (p, r.1)).symm)))
    IsHomeomorph.id (fun y => (hj₂ y).symm) hw
  rw [push_thomClass_plane e e' hG hq hG' hq'] at key
  exact key

/-- **A class of a point that has the same push-forward along a tube and its reflection has rank
zero.** -/
theorem rankAt_eq_zero_of_reflected {j j' : EquivariantMap K (Y × V) (Z × W)}
    {hj : IsOpenEmbedding j.1} {hj' : IsOpenEmbedding j'.1} {c : equivariantK0 σ.action}
    (hc : σ.augmentation c = 0) {z : equivariantK0 (τ.pullback (compFst (V := W) a)).action}
    (h : ∃ κ, τ.IsTubularPushforward (compFst (V := W) a) j hj κ (planeSpinors e hG hq) c z)
    (h' : ∃ κ, τ.IsTubularPushforward (compFst (V := W) a) j' hj' κ (planeSpinors e hG hq) c z)
    (hj₁ : ∀ y, (j.1 y).2 = e'.symm (e y.2))
    (hj₂ : ∀ y, (j'.1 y).2 = (reflectedCoordinate e').symm (e y.2)) (r : Q) :
    σ.rankAt r c = 0 := by
  let p₀ : P := Function.surjInv τ.surjective_proj (a.1 default)
  have hG' : ∀ (g : K) (w : W), g • w = w := fun g w => by rw [Subsingleton.elim g 1, one_smul]
  have hq' : ∀ w, Complex.normSq (e' w) = Complex.normSq (reflectedCoordinate e' w) :=
    fun w => (normSq_reflectedCoordinate e' w).symm
  have h₁ := isThomImage_of_isTubularPushforward e e' hG hq hG' (fun _ => rfl) p₀ hc h hj₁
  have h₂ := isThomImage_of_isTubularPushforward e (reflectedCoordinate e') hG hq hG' hq' p₀ hc h'
    hj₂
  set b := isBundleMap_pullback_point τ σ a p₀ (continuous_const (y := (default : Z)))
  set x := b.push (Homeomorph.homeomorphOfUnique Y Z).isOpenEmbedding c
  have h₅ := eq_neg_of_reflected e' hG' (fun _ => rfl) hq' h₁ h₂
  have h₆ := congrArg ((τ.pullback a).rankAt ⟨(default, p₀), Subsingleton.elim _ _⟩) h₅
  have h₇ := rankAt_push b (Homeomorph.homeomorphOfUnique Y Z).isOpenEmbedding c r
  exact self_eq_neg.1 (h₇.symm.trans (h₆.trans ((map_neg _ _).trans (congrArg Neg.neg h₇))))

end plane

end KTheory
