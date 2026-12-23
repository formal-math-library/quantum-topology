/-
The first Betti number of the manifolds of the windings of a frame.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CountingFrame
import Canon.Lemmas.FloerAnalysis.INV.FirstBetti

/-!
# The first Betti number of a winding

The first homology of the manifold of a diagram is presented by the intersection numbers of its
circles. For the winding of a set of indices the columns of the wound circles lie in the span of the
others, and those are columns of the winding of none, whose determinant is not zero. So the first
Betti number is the number of wound circles.

## Main results

* `FloerTheory.GradingAgreement.bettiNumber_one_add_rank`: the first Betti number of the manifold of a
  diagram.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.bettiNumber_one_eq`: the windings of a frame.
-/

open scoped Manifold ContDiff
open Set Function Matrix HeegaardFloer Manifold3 FloerAnalysis FloerTheory.GradingAgreement

noncomputable section

namespace FloerTheory

/-- The rank of the quotient by the columns of an integer matrix. -/
private theorem finrank_quotient_add_rank {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Module.finrank ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (range M.col)) + M.rank = Fintype.card ι := by
  rw [Matrix.rank, range_mulVecLin, Submodule.finrank_quotient_add_finrank, Module.finrank_pi]

/-- The rank of an integer matrix, if the columns with indices off the set `K` span all columns,
and are those of a matrix whose determinant is not zero. -/
private theorem rank_add_card {ι : Type*} [Fintype ι] [DecidableEq ι] {M C : Matrix ι ι ℤ}
    {K : Finset ι} (hC : C.det ≠ 0) (hCM : ∀ i, ∀ j ∉ K, C i j = M i j)
    (hM : ∀ w, ∃ w', (∀ k ∈ K, w' k = 0) ∧ M *ᵥ w' = M *ᵥ w) :
    M.rank + K.card = Fintype.card ι := by
  let e := Function.ExtendByZero.linearMap ℤ (Subtype.val : {j // j ∉ K} → ι)
  have he (u : {j // j ∉ K} → ℤ) (j : ι) (hj : j ∈ K) : e u j = 0 :=
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => a.2 (ha ▸ hj)
  have he' (u : {j // j ∉ K} → ℤ) (j : {j // j ∉ K}) : e u j = u j :=
    Subtype.val_injective.extend_apply _ _ _
  have hr : LinearMap.range (M.mulVecLin ∘ₗ e) = LinearMap.range M.mulVecLin := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', h0, h1⟩ := hM w
    refine ⟨fun j => w' j, Eq.trans (congrArg (M *ᵥ ·) (funext fun j => ?_)) h1⟩
    by_cases hj : j ∈ K
    · rw [he _ _ hj, h0 j hj]
    · exact he' _ ⟨j, hj⟩
  have hi : Injective (M.mulVecLin ∘ₗ e) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : C *ᵥ e u = 0 := by
      refine Eq.trans (funext fun i => Finset.sum_congr rfl fun j _ => ?_) hu
      by_cases hj : j ∈ K
      · rw [he _ _ hj, mul_zero, mul_zero]
      · exact congrArg (· * e u j) (hCM i j hj)
    exact funext fun j => (he' u j).symm.trans (congrFun (eq_zero_of_mulVec_eq_zero hC h1) _)
  rw [Matrix.rank, ← hr, LinearMap.finrank_range_of_inj hi, Module.finrank_pi,
    Fintype.card_subtype_compl, Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ K)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **The first Betti number of the manifold of a diagram** is the nullity of its intersection
numbers. -/
theorem GradingAgreement.bettiNumber_one_add_rank (D : AnalyticDiagram o) :
    AlgebraicTopology.bettiNumber 1 Y + (intersectionMatrix D.lower D.upper).rank = D.genus := by
  have h : IsHeegaardDiagram (D.genus + 1 - 1) D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) :=
    D.isDiagram.isPointed.isHeegaardDiagram
  have : ConnectedSpace Y := h.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ : Nonempty Y := ConnectedSpace.toNonempty
  obtain ⟨-, ha, hb, hab⟩ := isAttachingFamily_diagram D
  obtain ⟨F⟩ := nonempty_abelianization_equiv_quotient_span h
    D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.range_eq ha hb hab
    (fun _ => rfl) (fun _ => rfl) y
  have h1 := finrank_quotient_add_rank (intersectionMatrix D.lower D.upper)
  rw [Fintype.card_fin] at h1
  rw [INV.bettiNumber_one_eq_rank_abelianization y, F.toIntLinearEquiv.rank_eq,
    ← Module.finrank_eq_rank]
  exact_mod_cast h1

namespace TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ} {A : Finset (Fin k)}

/-- The rank of the intersection numbers of a winding. -/
theorem IsWinding.rank_intersectionMatrix_add_card (hw : F.IsWinding n h) :
    (intersectionMatrix F.lower (F.family A n h)).rank + A.card = d := by
  classical
  have hh := hw.isSmallTranslate
  have h0 (B : Finset (Fin k)) : intersectionMatrix F.lower (F.family B n h) =
    intersectionMatrix F.lower (F.family B 0 0) := Matrix.ext (F.intersectionMatrix_family hh B)
  have h1 := rank_add_card (K := A.map F.idx) hw.det_intersectionMatrix_ne_zero (fun i j hj => ?_)
    (M := intersectionMatrix F.lower (F.family A n h)) fun w => ?_
  · rwa [Finset.card_map, Fintype.card_fin] at h1
  · rw [h0, h0, intersectionMatrix_apply, intersectionMatrix_apply,
      F.family_zero_of_notMem (A := A) fun q hq e => hj (Finset.mem_map.2 ⟨q, hq, e⟩)]
  · rw [h0]
    obtain ⟨w', h1, h2⟩ := F.exists_mulVec_family_eq A w
    exact ⟨w', fun k hk => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hk
      exact h1 q hq, h2⟩

/-- **The first Betti number of the manifold of a winding** is the number of wound directions. -/
theorem IsWinding.bettiNumber_one_eq (hw : F.IsWinding n h) {p : X} {D : AnalyticDiagram o}
    (hD : GradingAgreement.IsRealisedBy F.lower (F.family A n h) p 1 D) :
    AlgebraicTopology.bettiNumber 1 Y = A.card := by
  have hh := hw.isSmallTranslate
  obtain ⟨rfl, e, he, hl, hu, -⟩ := hD
  obtain ⟨-, ha, hb, -⟩ := isAttachingFamily_diagram D
  obtain ⟨σ, τ, εa, εb, hread⟩ := exists_units_intersectionMatrix_read
    (fun x => by simpa using he x) F.lower_isSmoothEmbedding (fun j =>
      F.isSmoothEmbedding_family A n (hh.contDiff j) (hh.periodic j) (hh.abs_lt j))
    ha.1 hb.1 ha.2.1 hb.2.1 hl hu
  have h1 := bettiNumber_one_add_rank D
  have h2 := hw.rank_intersectionMatrix_add_card (A := A)
  have h3 (ε : Fin D.genus → ℤˣ) : IsUnit (diagonal fun i => (ε i : ℤ)).det := by
    rw [det_diagonal, ← Units.coe_prod]
    exact Units.isUnit _
  have h4 : (intersectionMatrix D.lower D.upper).submatrix σ τ = diagonal (fun i => (εa i : ℤ)) *
      intersectionMatrix F.lower (F.family A n h) * diagonal fun j => (εb j : ℤ) := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, submatrix_apply]
    exact (hread i j).trans (mul_right_comm _ _ _)
  rw [← rank_submatrix _ σ τ, h4, rank_mul_eq_left_of_isUnit_det _ _ (h3 εb),
    rank_mul_eq_right_of_isUnit_det _ _ (h3 εa)] at h1
  refine (Cardinal.add_nat_inj _).1 (h1.trans ?_)
  rw [add_comm]
  exact_mod_cast h2.symm

end TorsionNonvanishing.WindFrame

end FloerTheory
