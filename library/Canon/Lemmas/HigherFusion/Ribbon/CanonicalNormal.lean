import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.RowPairs
import Canon.Lemmas.HigherFusion.Ribbon.TangleRows

/-!
# Canonical trivialisations

A trivialisation of the normal planes of a family of tangles is canonical at a point when its first
row is a unit vector and its second row is orthogonal to the first: it is then determined by the
orientation and the normal vector that it sends to `(0, -1)`.  The Gram–Schmidt process makes a
trivialisation canonical through lower triangular changes with positive first entry, so along
straight paths that keep its kernel and fix canonical trivialisations.

## Main definitions

* `HigherFusion.Ribbon.IsCanonicalRows r`: canonical pairs of rows.
* `HigherFusion.OrientedTangSimplex.straightened σ β`: the family on the way to canonical
  trivialisations.

## Main results

* `HigherFusion.OrientedTangSimplex.straightened_normal_of_canonical`,
  `HigherFusion.OrientedTangSimplex.isCanonicalRows_straightened`,
  `HigherFusion.OrientedTangSimplex.straightened_spatial`.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped Matrix

noncomputable section

namespace HigherFusion

namespace Ribbon

/-- A pair of rows is canonical when the first is a unit vector and the second is orthogonal to
it. -/
def IsCanonicalRows (r : Fin 2 → Fin 3 → ℝ) : Prop :=
  r 0 ⬝ᵥ r 0 = 1 ∧ r 0 ⬝ᵥ r 1 = 0

/-- The change of the plane with matrix `!![a, 0; b, 1]`. -/
def lowerChange (a b : ℝ) : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi ![a • ContinuousLinearMap.proj 0,
    b • ContinuousLinearMap.proj 0 + ContinuousLinearMap.proj 1]

/-- The first value of a lower triangular change. -/
theorem lowerChange_zero (a b : ℝ) (w : Fin 2 → ℝ) : lowerChange a b w 0 = a * w 0 := rfl

/-- The second value of a lower triangular change. -/
theorem lowerChange_one (a b : ℝ) (w : Fin 2 → ℝ) : lowerChange a b w 1 = b * w 0 + w 1 := rfl

/-- The trivial change. -/
theorem lowerChange_id : lowerChange 1 0 = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  ext w i
  fin_cases i
  · exact one_mul _
  · exact (lowerChange_one 1 0 w).trans (by simp)

/-- A change with non-zero first entry is injective. -/
theorem lowerChange_eq_zero_iff {a b : ℝ} (ha : a ≠ 0) {w : Fin 2 → ℝ} :
    lowerChange a b w = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h0 : w 0 = 0 := by simpa [lowerChange_zero, ha] using congrFun h 0
  have h1 : w 1 = 0 := by simpa [lowerChange_one, h0] using congrFun h 1
  funext i
  fin_cases i
  exacts [h0, h1]

/-- The first entry on the way to the canonical rows. -/
def straightScale (c : ℝ) (r : Fin 2 → Fin 3 → ℝ) : ℝ :=
  (1 - c) + c / √(r 0 ⬝ᵥ r 0)

/-- The second entry on the way to the canonical rows. -/
def straightShear (c : ℝ) (r : Fin 2 → Fin 3 → ℝ) : ℝ :=
  -(c * ((r 0 ⬝ᵥ r 1) / (r 0 ⬝ᵥ r 0)))

/-- The first entry is positive. -/
theorem straightScale_pos {c : ℝ} (h₀ : 0 ≤ c) (h₁ : c ≤ 1) {r : Fin 2 → Fin 3 → ℝ}
    (hr : r 0 ≠ 0) : 0 < straightScale c r := by
  have hs : 0 < √(r 0 ⬝ᵥ r 0) := Real.sqrt_pos.2 (dotProduct_self_pos hr)
  rcases h₁.eq_or_lt with rfl | h
  · simp [straightScale, hs]
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (div_nonneg h₀ hs.le)

/-- At canonical rows nothing changes. -/
theorem straight_of_canonical (c : ℝ) {r : Fin 2 → Fin 3 → ℝ} (h : IsCanonicalRows r) :
    lowerChange (straightScale c r) (straightShear c r) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  rw [straightScale, straightShear, h.1, h.2, Real.sqrt_one, ← lowerChange_id]
  congr 1 <;> simp

/-- At the start nothing changes. -/
theorem straight_zero (r : Fin 2 → Fin 3 → ℝ) :
    lowerChange (straightScale 0 r) (straightShear 0 r) =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
  rw [← lowerChange_id]
  congr 1 <;> simp [straightScale, straightShear]

end Ribbon

open Ribbon

namespace OrientedTangSimplex

variable {k : Fin 3 → ℕ} {l m : ℕ}

/-- The first row does not vanish. -/
theorem tangleRows_zero_ne (σ : OrientedTangSimplex k l) {x : Total 0 3 l} (hx : x ∈ σ.M) :
    tangleRows σ x 0 ≠ 0 := fun h =>
  (isNormalRows_tangleRows σ).independent x hx (by rw [h]; simp)

/-- The trivialisation on the way to the canonical one. -/
def straightNormal (σ : OrientedTangSimplex k l) (β : (Δ[1] : SSet.{0}) _⦋l⦌)
    (x : Total 0 3 l) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  (lowerChange (straightScale (clock β x.2.2) (tangleRows σ x))
    (straightShear (clock β x.2.2) (tangleRows σ x))).comp (σ.normal x)

/-- The trivialisations on the way are continuous. -/
theorem continuousOn_straightNormal (σ : OrientedTangSimplex k l)
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) : ContinuousOn (σ.straightNormal β) σ.M := by
  have hc : ContinuousOn (fun x : Total 0 3 l => clock β x.2.2) σ.M :=
    ((continuous_clock β).comp (continuous_snd.comp continuous_snd)).continuousOn
  have hr := (isNormalRows_tangleRows σ).continuousOn
  have hd : ∀ i j, ContinuousOn (fun x => tangleRows σ x i ⬝ᵥ tangleRows σ x j) σ.M := fun i j =>
    continuousOn_finsetSum _ fun a _ =>
      ((continuous_apply a).comp_continuousOn ((continuous_apply i).comp_continuousOn hr)).mul
        ((continuous_apply a).comp_continuousOn ((continuous_apply j).comp_continuousOn hr))
  have hpos : ∀ x ∈ σ.M, 0 < tangleRows σ x 0 ⬝ᵥ tangleRows σ x 0 := fun x hx =>
    dotProduct_self_pos (σ.tangleRows_zero_ne hx)
  have ha : ContinuousOn (fun x => straightScale (clock β x.2.2) (tangleRows σ x)) σ.M :=
    (continuousOn_const.sub hc).add
      (hc.div (hd 0 0).sqrt fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne')
  have hb : ContinuousOn (fun x => straightShear (clock β x.2.2) (tangleRows σ x)) σ.M :=
    (hc.mul ((hd 0 1).div (hd 0 0) fun x hx => (hpos x hx).ne')).neg
  have hL : Continuous fun p : ℝ × ℝ => lowerChange p.1 p.2 :=
    continuous_clm_apply.2 fun w => continuous_pi fun i => by
      fin_cases i
      · exact (continuous_fst.mul continuous_const).congr fun p => (lowerChange_zero _ _ w).symm
      · exact ((continuous_snd.mul continuous_const).add continuous_const).congr fun p =>
          (lowerChange_one _ _ w).symm
  exact (hL.comp_continuousOn (ha.prodMk hb)).clm_comp σ.continuousOn_normal

/-- The family with its trivialisations on the way to the canonical ones. -/
def straightened (σ : OrientedTangSimplex k l) (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    OrientedTangSimplex k l where
  toPBordSimplex := σ.toPBordSimplex
  normal := σ.M.indicator (σ.straightNormal β)
  normal_eq_zero _ hx := indicator_of_notMem hx _
  continuousOn_normal :=
    (σ.continuousOn_straightNormal β).congr fun _ hx => indicator_of_mem hx _
  surjective_normal x hx := by
    rw [indicator_of_mem hx]
    exact (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun w hw =>
      (lowerChange_eq_zero_iff (straightScale_pos (clock_nonneg _ _) (clock_le_one _ _)
        (σ.tangleRows_zero_ne hx)).ne').1 hw)).comp (σ.surjective_normal x hx)
  normal_eq_zero_iff x hx v := by
    rw [indicator_of_mem hx]
    exact (lowerChange_eq_zero_iff (straightScale_pos (clock_nonneg _ _) (clock_le_one _ _)
      (σ.tangleRows_zero_ne hx)).ne').trans (σ.normal_eq_zero_iff x hx v)

/-- The trivialisation of a straightened family. -/
theorem straightened_normal (σ : OrientedTangSimplex k l) (β : (Δ[1] : SSet.{0}) _⦋l⦌)
    {x : Total 0 3 l} (hx : x ∈ σ.M) : (σ.straightened β).normal x = σ.straightNormal β x :=
  indicator_of_mem hx _

/-- Straightening does not move canonical trivialisations. -/
theorem straightened_normal_of_canonical (σ : OrientedTangSimplex k l)
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) {x : Total 0 3 l} (hx : x ∈ σ.M)
    (h : IsCanonicalRows (tangleRows σ x)) : (σ.straightened β).normal x = σ.normal x := by
  rw [straightened_normal σ β hx, straightNormal, straight_of_canonical _ h,
    ContinuousLinearMap.id_comp]

/-- Straightening at time zero changes nothing. -/
theorem straightened_const_zero (σ : OrientedTangSimplex k l) :
    σ.straightened (SSet.stdSimplex.const 1 0 (op ⦋l⦌)) = σ :=
  ext_normal rfl fun x hx => by
    rw [straightened_normal σ _ hx, straightNormal, clock_const_zero, straight_zero,
      ContinuousLinearMap.id_comp]

/-- At time one the trivialisations are canonical. -/
theorem isCanonicalRows_straightened (σ : OrientedTangSimplex k l) {x : Total 0 3 l}
    (hx : x ∈ σ.M) :
    IsCanonicalRows (tangleRows (σ.straightened (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) x) := by
  have hpos := dotProduct_self_pos (σ.tangleRows_zero_ne hx)
  set r := tangleRows σ x with hr
  have h0 : tangleRows (σ.straightened (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) x 0 =
      (√(r 0 ⬝ᵥ r 0))⁻¹ • r 0 := by
    funext i
    rw [tangleRows, straightened_normal σ _ hx, straightNormal, clock_const_one]
    refine (lowerChange_zero _ (straightShear 1 r) _).trans ?_
    simp [straightScale, hr, tangleRows]
  have h1 : tangleRows (σ.straightened (SSet.stdSimplex.const 1 1 (op ⦋l⦌))) x 1 =
      r 1 - ((r 0 ⬝ᵥ r 1) / (r 0 ⬝ᵥ r 0)) • r 0 := by
    funext i
    rw [tangleRows, straightened_normal σ _ hx, straightNormal, clock_const_one]
    refine (lowerChange_one (straightScale 1 r) _ _).trans ?_
    simp [straightShear, hr, tangleRows]
    ring
  refine ⟨?_, ?_⟩
  · rw [h0, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [h0, h1, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      div_mul_cancel₀ _ hpos.ne', sub_self, mul_zero]

/-- Straightening commutes with restriction of the parameters. -/
theorem straightened_spatial (α : Fin (m + 1) →o Fin (l + 1)) (σ : OrientedTangSimplex k l)
    (β : (Δ[1] : SSet.{0}) _⦋l⦌) :
    (σ.straightened β).spatial α =
      (σ.spatial α).straightened
        ((Δ[1] : SSet.{0}).map (SimplexCategory.mkHom α).op β) :=
  ext_normal rfl fun x hx => by
    rw [spatial_normal α (σ.straightened β) hx, straightened_normal σ β hx,
      straightened_normal (σ.spatial α) _ hx, straightNormal, straightNormal,
      tangleRows_spatial α σ hx, spatial_normal α σ hx, clock_map]
    rfl

end OrientedTangSimplex

end HigherFusion

end
