/-
The prism of a periodic homotopy on twisted cochains.
-/
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# The prism of a periodic homotopy on twisted cochains

A homotopy from the identity moves every point along a path.  If all these paths have the monomial
`w` for the cocycle `a` and the end of the homotopy fixes the twisted cocycle `φ`, for instance
because it is the identity, the prism of the homotopy turns `φ` into a cochain whose twisted
coboundary is `(w - 1) φ`.

## Main results

* `Knot.IsTwistedIntersectionMatrix.twistedCoboundary_prismCochain`.
-/

open scoped LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Knot

namespace IsTwistedIntersectionMatrix

variable {X : Type} [TopologicalSpace X]

/-- The cochain `σ ↦ φ (prism over σ)`. -/
def prismCochain (H : C(unitInterval × X, X)) {k : ℕ}
    (φ : singularCochain X ℂ[T;T⁻¹] (k + 1)) : singularCochain X ℂ[T;T⁻¹] k := fun σ =>
  ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • φ (prismSimplex H σ i)

/-- The path of a point under a homotopy, as a singular simplex. -/
def trackSimplex (H : C(unitInterval × X, X)) (x : X) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  SingularSimplex.ofMap
    ⟨fun s => H (⟨s 1, SingularSimplex.coord_one_mem s⟩, x),
      H.continuous.comp ((Continuous.subtype_mk
        ((continuous_apply 1).comp continuous_subtype_val) _).prodMk continuous_const)⟩

/-- The front edge of a later prism simplex is the front edge of the simplex itself. -/
theorem map_frontFace_prismSimplex_succ (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x)
    {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) (i : Fin (k + 1)) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 2)).op (prismSimplex H σ i.succ) =
      (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 1)).op σ := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [Manifold.IntersectionForm.toMap_map, Manifold.IntersectionForm.toMap_map, prismSimplex,
    SingularSimplex.toMap_ofMap]
  change H (coordSum _ (stdSimplex.map _ s), SingularSimplex.toMap σ
    (stdSimplex.map i.succ.predAbove (stdSimplex.map _ s))) = _
  have ht : coordSum (Finset.univ.filter fun l : Fin (k + 3) => i.succ.castSucc < l)
      (stdSimplex.map (frontFace 1 (k + 2)).toOrderHom s) = 0 := by
    have he : (Finset.univ.filter fun j : Fin (1 + 1) => (frontFace 1 (k + 2)).toOrderHom j ∈
        Finset.univ.filter fun l : Fin (k + 3) => i.succ.castSucc < l) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      change min (j : ℕ) (k + 2) ≤ _
      omega
    rw [coordSum_map]
    refine Subtype.ext ?_
    rw [coe_coordSum, he, Finset.sum_empty]
    rfl
  rw [ht, h0, stdSimplex.map_comp_apply]
  refine congrArg (SingularSimplex.toMap σ) (congrArg (fun f => stdSimplex.map f s)
    (funext fun j => Fin.ext ?_))
  change ((i.succ.predAbove ⟨min (j : ℕ) (k + 2), _⟩ : Fin (k + 2)) : ℕ) = min (j : ℕ) (k + 1)
  rw [Fin.predAbove_of_le_castSucc _ _ (by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega)]
  simp only [Fin.coe_castPred]
  omega

/-- The front edge of the first prism simplex is the track of the first vertex. -/
theorem map_frontFace_prismSimplex_zero (H : C(unitInterval × X, X)) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 1)).op (prismSimplex H σ 0) =
      trackSimplex H (SingularSimplex.toMap σ (stdSimplex.vertex 0)) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [Manifold.IntersectionForm.toMap_map, prismSimplex, trackSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.toMap_ofMap]
  change H (coordSum _ (stdSimplex.map _ s), SingularSimplex.toMap σ
    (stdSimplex.map (0 : Fin (k + 1)).predAbove (stdSimplex.map _ s))) = _
  have ht : coordSum (Finset.univ.filter fun l : Fin (k + 2) => (0 : Fin (k + 1)).castSucc < l)
      (stdSimplex.map (frontFace 1 (k + 1)).toOrderHom s) =
        ⟨s 1, SingularSimplex.coord_one_mem s⟩ := by
    have he : (Finset.univ.filter fun j : Fin (1 + 1) => (frontFace 1 (k + 1)).toOrderHom j ∈
        Finset.univ.filter fun l : Fin (k + 2) => (0 : Fin (k + 1)).castSucc < l) = {1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.lt_def,
        Fin.val_castSucc, Fin.val_zero, Fin.ext_iff]
      change 0 < min (j : ℕ) (k + 1) ↔ _
      have := j.isLt
      simp only [Fin.val_one]
      omega
    rw [coordSum_map]
    refine Subtype.ext ?_
    rw [coe_coordSum, he, Finset.sum_singleton]
  rw [ht, stdSimplex.map_comp_apply]
  have hc : ((0 : Fin (k + 1)).predAbove ∘ (frontFace 1 (k + 1)).toOrderHom :
      Fin (1 + 1) → Fin (k + 1)) = fun _ => 0 := funext fun j => Fin.ext (by
    change (((0 : Fin (k + 1)).predAbove ⟨min (j : ℕ) (k + 1), _⟩ : Fin (k + 1)) : ℕ) = 0
    have := j.isLt
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simp [hj]))]
      simp [hj]
    · rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega))]
      simp only [Fin.val_pred]
      omega)
  rw [hc]
  refine congrArg (fun q => H (_, SingularSimplex.toMap σ q)) (Subtype.ext (funext fun l => ?_))
  have hsum := stdSimplex.sum_eq_one s
  change stdSimplex.map (fun _ => (0 : Fin (k + 1))) s l = _
  rw [stdSimplex_map_apply]
  rcases eq_or_ne l 0 with rfl | hl
  · rw [Finset.filter_true_of_mem fun _ _ => rfl, hsum]
    simp
  · rw [Finset.filter_false_of_mem fun _ _ => hl.symm, Finset.sum_empty]
    simp [hl]

/-- **The prism of a periodic homotopy.**  If every point runs along a path with the monomial `w`
under a deformation of the identity into a map that fixes the twisted cocycle `φ`, then
`(w - 1) φ` is the twisted coboundary of the prism of `φ`. -/
theorem twistedCoboundary_prismCochain {m k : ℕ} {a : singularCochain X (ZMod m × ℤ) 1}
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x)
    {w : ℂ[T;T⁻¹]} (hw : ∀ x, monomial (a (trackSimplex H x)) = w)
    {φ : singularCochain X ℂ[T;T⁻¹] (k + 1)} (hφ : twistedCoboundary a φ = 0)
    (h1 : ∀ σ, φ (singularSimplexMap (k + 1) (homotopySlice H 1) σ) = φ σ) :
    twistedCoboundary a (prismCochain H φ) = fun σ => (w - 1) * φ σ := by
  funext σ
  let F : Fin (k + 2) → Fin (k + 3) → ℂ[T;T⁻¹] := fun i j =>
    (if j = 0 then monomial (a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 2)).op
      (prismSimplex H σ i))) else 1) *
      φ ((TopCat.toSSet.obj (TopCat.of X)).δ j (prismSimplex H σ i))
  let Q : Fin (k + 2) → Fin (k + 1) → ℂ[T;T⁻¹] := fun l i =>
    (if l = 0 then monomial (a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 (k + 1)).op σ))
      else 1) * φ (prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).δ l σ) i)
  let ρ : ℕ → ℂ[T;T⁻¹] := fun l => (if l = 0 then w else 1) * φ (prismLevelSimplex H σ l)
  have hF : ∀ i, ∑ j : Fin (k + 3), ((-1 : ℤ) ^ (j : ℕ)) • F i j = 0 := fun i => by
    have h := congrFun hφ (prismSimplex H σ i)
    rw [Pi.zero_apply, twistedCoboundary] at h
    rw [Fin.sum_univ_succ, ← h]
    simp [F, Fin.succ_ne_zero]
  have key := sum_prism_faces k F Q ρ (fun i => ?_) (fun i => ?_) (fun i l hl => ?_)
    (fun i l hl => ?_)
  · simp only [hF, smul_zero, Finset.sum_const_zero] at key
    have hid : ∀ t, (∀ x, H (t, x) = x) →
        singularSimplexMap (k + 1) (homotopySlice H t) σ = σ := fun t ht =>
      SingularSimplex.ext_toMap fun s => by
        rw [toMap_singularSimplexMap]
        exact ht _
    have e0 : ρ 0 = w * φ σ := by
      simp only [ρ, if_pos, prismLevelSimplex_zero, h1]
    have e2 : ρ (k + 2) = φ σ := by
      simp only [ρ, if_neg (Nat.succ_ne_zero (k + 1)), one_mul]
      exact congrArg φ ((prismLevelSimplex_succ H σ).trans (hid 0 h0))
    rw [e0, e2] at key
    have hP : twistedCoboundary a (prismCochain H φ) σ =
        ∑ l : Fin (k + 2), ((-1 : ℤ) ^ (l : ℕ)) • ∑ i : Fin (k + 1),
          ((-1 : ℤ) ^ (i : ℕ)) • Q l i := by
      refine Eq.trans ?_ (Fin.sum_univ_succ (f := fun l : Fin (k + 2) =>
        ((-1 : ℤ) ^ (l : ℕ)) • ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • Q l i)).symm
      rw [twistedCoboundary]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_)
      · rw [Fin.val_zero, pow_zero, one_smul, prismCochain, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Q, if_pos, mul_smul_comm]
      · simp only [Q, if_neg (Fin.succ_ne_zero l), one_mul]
        rfl
    rw [hP, sub_mul, one_mul]
    exact (sub_eq_zero.1 key.symm).symm
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp only [F, ρ, Fin.castSucc_zero, if_pos, Fin.val_zero, map_frontFace_prismSimplex_zero, hw]
      rw [show (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc from rfl, δ_castSucc_prismSimplex]
      rfl
    · simp only [F, ρ]
      rw [if_neg (Fin.castSucc_ne_zero_iff.2 (Fin.succ_ne_zero i)), if_neg (Fin.val_ne_zero_iff.2 (Fin.succ_ne_zero i)),
        δ_castSucc_prismSimplex]
  · simp only [F, ρ]
    rw [if_neg (Fin.succ_ne_zero i), if_neg (Nat.succ_ne_zero _), δ_succ_prismSimplex]
  · simp only [F, Q]
    rw [δ_castSucc_prismSimplex_succ H σ hl, map_frontFace_prismSimplex_succ H h0]
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [if_pos Fin.castSucc_zero, if_pos rfl]
    · rw [if_neg (Fin.castSucc_ne_zero_iff.2 hl0), if_neg hl0]
  · simp only [F, Q]
    have hl0 : l ≠ 0 := fun h => by simp [h] at hl
    rw [if_neg (Fin.succ_ne_zero l), if_neg hl0, δ_succ_prismSimplex_castSucc H σ hl]

end IsTwistedIntersectionMatrix

end Knot
