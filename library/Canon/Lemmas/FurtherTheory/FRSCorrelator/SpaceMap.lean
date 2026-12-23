/-
Space over a chart of a world sheet.
-/
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Space over a chart

A chart of a world sheet and the height along the first axis map space to the world sheet times the
line, keeping the orientation.

## Main definitions

* `FurtherTheory.FRSCorrelator.spaceMap`: the map.
-/

open CategoryTheory MonoidalCategory Set Filter Function DefectTQFT.FRS Manifold Module
open RibbonGraphB (spaceOrientation spaceCoord)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {Γ : ColumnChart X}

/-- Space over a chart of the world sheet: the first axis is the height. -/
def spaceMap (Γ : ColumnChart X) (δ : ℝ) (p : ℝ × ℝ × ℝ) : X.carrier × ℝ :=
  (Γ p.2, δ * (2 * p.1 - 1))

theorem hasMFDerivAt_spaceMap {δ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ Γ.dom) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ δ) p
      (((Γ.diff p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (δ • ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) :=
  ((Γ.mdifferentiableAt hp).hasMFDerivAt.comp p hasFDerivAt_snd.hasMFDerivAt).prodMk
    (((hasFDerivAt_fst.const_mul (2 : ℝ)).sub_const 1).const_mul δ).hasMFDerivAt

theorem mfderiv_spaceMap {δ : ℝ} {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ Γ.dom) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ δ) p v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (Γ.diff p.2 v.2, δ * (2 * v.1)) := by
  rw [(hasMFDerivAt_spaceMap hp).mfderiv]
  rfl

/-- A positive basis of the surface and the upward direction are a positive basis of the
product. -/
theorem exists_basis_prod {o : Manifold.Orientation (𝓡∂ 2) X.carrier} {x : X.carrier} {t : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2)} (huv : IsPositivePair o x u v) :
    ∃ B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ), B 0 = (u, 0) ∧ B 1 = (v, 0) ∧
      B 2 = (0, 1) ∧ (o.prod realLine).toFun (x, t) =
        (B.reindex (finCongr
          (by simp : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)))).orientation := by
  obtain ⟨bE', hbE, hbo⟩ := huv
  let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := bE'
  set b₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    bE.reindex (finCongr finrank_euclideanSpace_fin) with hb₂
  have hv : ∀ i, b₂ i = ![u, v] i := fun i => by
    rw [hb₂, Basis.reindex_apply]
    show bE' _ = _
    exact (hbE _).trans (congrArg ![u, v] (by simp))
  set B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (b₂.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv with hB
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (0 : Fin 3) =
      Sum.inl (0 : Fin 2) from rfl)]
    simp [Basis.prod_apply, hv]
  · rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (1 : Fin 3) =
      Sum.inl (1 : Fin 2) from rfl)]
    simp [Basis.prod_apply, hv]
  · rw [hB, Basis.reindex_apply, (show (finSumFinEquiv (m := 2) (n := 1)).symm (2 : Fin 3) =
      Sum.inr (0 : Fin 1) from rfl)]
    simp [Basis.prod_apply]
  · rw [Orientation.prod_toFun]
    refine Eq.trans (congrArg (fun w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) => _root_.Orientation.prod w
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (show _ = bE.orientation from hbo.symm)) ?_
    refine (_root_.Orientation.prod_basis_orientation bE _).trans (congrArg Basis.orientation
      (Basis.eq_of_apply_eq fun i => ?_))
    obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ
      (EuclideanSpace ℝ (Fin 2)) ℝ).surjective i
    have key : ∀ s' : Fin 2 ⊕ Fin 1, ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)),
        (i : ℕ) = finSumFinEquiv (m := 2) (n := 1) s' →
          B.reindex (finCongr (by simp)) i = b₂.prod (Basis.singleton (Fin 1) ℝ) s' :=
      fun s' i hi => by
      rw [Basis.reindex_apply, show (finCongr _).symm i = finSumFinEquiv (m := 2) (n := 1) s' from
        Fin.ext hi, hB, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases s with j | j
    · rw [key (Sum.inl (finCongr finrank_euclideanSpace_fin j)) _
        (by simp [_root_.Orientation.finSumFinrankEquiv]; rfl), Basis.reindex_apply,
        Equiv.symm_apply_apply]
      simp [Basis.prod_apply, hb₂]
    · have hj : (j : ℕ) = 0 := by have := j.isLt; simp at this; omega
      rw [key (Sum.inr 0) _ (by simp [_root_.Orientation.finSumFinrankEquiv, hj]; rfl),
        Basis.reindex_apply, Equiv.symm_apply_apply]
      simp [Basis.prod_apply]

/-- **Space over a chart keeps its orientation.** -/
theorem preservesAt_spaceMap {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ × ℝ} (hp : p.2 ∈ Γ.dom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (X.orientation.prod realLine) (spaceMap Γ δ) p := by
  obtain ⟨B, h0, h1, h2, ho⟩ := exists_basis_prod (t := δ * (2 * p.1 - 1)) (Γ.positive p.2 hp)
  refine Orientation.preservesAt_of_basis_det_pos (n := 3) RibbonGraphB.finrank_space (by simp)
    (Basis.ofEquivFun spaceCoord) B rfl ho ?_
  obtain ⟨e₀, e₁, e₂⟩ := CGP.UnitBall.ofEquivFun_spaceCoord_apply
  set M : (ℝ × ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun x => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ δ) p x with hM
  have k₀ : M ((Basis.ofEquivFun spaceCoord) 0) = (2 * δ) • B 2 := by
    rw [e₀, h2]
    refine (mfderiv_spaceMap hp _).trans ?_
    rw [Prod.mk_zero_zero, map_zero]
    exact Prod.ext (by simp) (by simp [mul_comm])
  have k₁ : M ((Basis.ofEquivFun spaceCoord) 1) = B 0 := by
    rw [e₁, h0]
    refine (mfderiv_spaceMap hp _).trans ?_
    simp
    rfl
  have k₂ : M ((Basis.ofEquivFun spaceCoord) 2) = B 1 := by
    rw [e₂, h1]
    refine (mfderiv_spaceMap hp _).trans ?_
    simp
    rfl
  show 0 < B.det fun i => M ((Basis.ofEquivFun spaceCoord) i)
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, k₀, k₁, k₂, map_smul, Basis.repr_self]
  simp [hδ]

end FurtherTheory.FRSCorrelator

end
