/-
The Euler characteristic of the boundary of a sutured manifold without tori.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Sutured.SideSurface
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The Euler characteristic of the boundary of a sutured manifold

If a sutured manifold has no tori, its boundary is glued from `R₊`, `R₋` and the annuli along
circles.  So the boundary has Euler characteristic `χ(R₊) + χ(R₋)`.

## Main results

* `Sutured.SuturedManifold.eulerCharacteristic_boundary`: the formula.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

/-- The point `σ / (1 + s)` of `[-1, 1]` for a point of the half line with coordinate `s` and a
sign `σ`. -/
private def intervalEnd {σ : ℝ} (hσ : σ * σ = 1) (p : EuclideanHalfSpace 1) : Icc (-1 : ℝ) 1 :=
  ⟨σ / (1 + halfLineCoord p), by
    have h := halfLineCoord_nonneg p
    have h1 : (0 : ℝ) < 1 + halfLineCoord p := by linarith
    rw [mem_Icc, le_div_iff₀ h1, div_le_iff₀ h1]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> constructor <;> linarith⟩

private theorem intervalEnd_mem {σ : ℝ} (hσ : σ * σ = 1) (p : EuclideanHalfSpace 1) :
    0 < σ * (intervalEnd hσ p : ℝ) := by
  show 0 < σ * (σ / (1 + halfLineCoord p))
  rw [← mul_div_assoc, hσ]
  exact div_pos one_pos (add_pos_of_pos_of_nonneg zero_lt_one (halfLineCoord_nonneg p))

/-- The ends of `[-1, 1]` have open collars, the points on one side of `0`. -/
private theorem isOpenEmbedding_intervalEnd {σ : ℝ} (hσ : σ * σ = 1) :
    IsOpenEmbedding (intervalEnd hσ) := by
  let U : Set (Icc (-1 : ℝ) 1) := {q | 0 < σ * (q : ℝ)}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hpos : ∀ q : U, (0 : ℝ) < σ * (q.1 : ℝ) := fun q => q.2
  have hle : ∀ q : U, σ * (q.1 : ℝ) ≤ 1 := fun q => by
    have h := q.1.2
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> linarith [h.1, h.2]
  let e : EuclideanHalfSpace 1 ≃ₜ U :=
    { toFun := fun p => ⟨intervalEnd hσ p, intervalEnd_mem hσ p⟩
      invFun := fun q => halfLineMk ((σ * (q.1 : ℝ))⁻¹ - 1)
      left_inv := fun p => by
        refine halfLine_ext ?_
        show halfLineCoord (halfLineMk ((σ * (σ / (1 + halfLineCoord p)))⁻¹ - 1)) = _
        rw [← mul_div_assoc, hσ, one_div, inv_inv, add_sub_cancel_left, halfLineMk_coord]
      right_inv := fun q => by
        refine Subtype.ext (Subtype.ext ?_)
        show σ / (1 + halfLineCoord (halfLineMk ((σ * (q.1 : ℝ))⁻¹ - 1))) = q.1
        rw [halfLineCoord_mk_of_nonneg (sub_nonneg.2 ((one_le_inv₀ (hpos q)).2 (hle q))),
          add_sub_cancel, div_inv_eq_mul, ← mul_assoc, hσ, one_mul]
      continuous_toFun := ((continuous_const.div (continuous_const.add continuous_halfLineCoord)
        fun p => ne_of_gt (show (0 : ℝ) < 1 + halfLineCoord p from add_pos_of_pos_of_nonneg
            zero_lt_one (halfLineCoord_nonneg p))).subtype_mk _).subtype_mk _
      continuous_invFun := continuous_halfLineMk.comp
        (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          fun q => ne_of_gt (hpos q)).sub continuous_const) }
  exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private theorem intervalEnd_zero {σ : ℝ} (hσ : σ * σ = 1) :
    (intervalEnd hσ (halfLineMk 0) : ℝ) = σ := by
  show σ / (1 + halfLineCoord (halfLineMk 0)) = σ
  rw [halfLineCoord_mk_of_nonneg le_rfl, add_zero, div_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- **The Euler characteristic of the boundary** of a sutured manifold without tori is
`χ(R₊) + χ(R₋)`, as the annuli and their edges count for nothing. -/
theorem eulerCharacteristic_boundary (ht : γ.tori = ∅) :
    eulerCharacteristic ((𝓡∂ 3).boundary M) =
      eulerCharacteristic γ.rPlus + eulerCharacteristic γ.rMinus := by
  have hσ₁ : (1 : ℝ) * 1 = 1 := one_mul 1
  have hσ₂ : (-1 : ℝ) * -1 = 1 := by norm_num
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have : CompactSpace γ.rMinus := isCompact_iff_compactSpace.1 γ.isClosed_rMinus.isCompact
  obtain ⟨cP, hcP, hcP0⟩ := γ.isSide_rPlus.exists_collar
  obtain ⟨cM, hcM, hcM0⟩ := γ.isSide_rMinus.exists_collar
  obtain ⟨nP, fP⟩ := γ.isSide_rPlus.exists_isHomologyFinite
  obtain ⟨nM, fM⟩ := γ.isSide_rMinus.exists_isHomologyFinite
  obtain ⟨fA, hA⟩ := (fP.mono (le_max_left nP nM)).sum (fM.mono (le_max_right nP nM))
  -- the annuli and their edges
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨-1, left_mem_Icc.2 (by norm_num)⟩
  obtain ⟨fI, hI⟩ := eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Icc (-1 : ℝ) 1))
  obtain ⟨fB, hB⟩ := fI.fin_prod γ.numAnnuli
  obtain ⟨fC, hC⟩ := eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  obtain ⟨fE, hE⟩ := (fC.of_homeomorph (Homeomorph.prodPUnit Circle)).fin_prod γ.numAnnuli
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle), hC, mul_zero] at hE
  rw [hI, mul_zero] at hB
  obtain ⟨fF, hF⟩ := fE.sum fE
  -- the two collars
  let d : EuclideanHalfSpace 1 × ((Fin γ.numAnnuli × Circle) ⊕ (Fin γ.numAnnuli × Circle)) ≃ₜ
      (EuclideanHalfSpace 1 × (Fin γ.numAnnuli × Circle)) ⊕
        (EuclideanHalfSpace 1 × (Fin γ.numAnnuli × Circle)) :=
    Homeomorph.prodSumDistrib
  let c₁ := Sum.map cP cM ∘ d
  have hc₁ : IsOpenEmbedding c₁ :=
    ((IsOpenEmbedding.inl.comp hcP).sumElim (IsOpenEmbedding.inr.comp hcM) (by
      rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, comp_apply] at h
      · exact congrArg Sum.inl (hcP.injective (Sum.inl_injective h))
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · exact congrArg Sum.inr (hcM.injective (Sum.inr_injective h)))).comp d.isOpenEmbedding
  let band : ∀ {σ : ℝ}, σ * σ = 1 → EuclideanHalfSpace 1 × (Fin γ.numAnnuli × Circle) →
      Fin γ.numAnnuli × (Circle × Icc (-1 : ℝ) 1) :=
    fun hσ p => (p.2.1, (p.2.2, intervalEnd hσ p.1))
  have hband : ∀ {σ : ℝ} (hσ : σ * σ = 1), IsOpenEmbedding (band hσ) := fun hσ =>
    (((Homeomorph.prodComm (Icc (-1 : ℝ) 1) (Fin γ.numAnnuli × Circle)).trans
      (Homeomorph.prodAssoc (Fin γ.numAnnuli) Circle (Icc (-1 : ℝ) 1))).isOpenEmbedding.comp
      ((isOpenEmbedding_intervalEnd hσ).prodMap
        (Homeomorph.refl (Fin γ.numAnnuli × Circle)).isOpenEmbedding) :)
  let c₂ := Sum.elim (band hσ₁) (band hσ₂) ∘ d
  have hc₂ : IsOpenEmbedding c₂ := by
    refine ((hband hσ₁).sumElim (hband hσ₂) ?_).comp d.isOpenEmbedding
    rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl ((hband hσ₁).injective h)
    · have h' := congrArg (fun q : Fin γ.numAnnuli × (Circle × Icc (-1 : ℝ) 1) => (q.2.2 : ℝ)) h
      have h1 := intervalEnd_mem hσ₁ a.1
      have h2 := intervalEnd_mem hσ₂ b.1
      simp only [band] at h'
      linarith
    · have h' := congrArg (fun q : Fin γ.numAnnuli × (Circle × Icc (-1 : ℝ) 1) => (q.2.2 : ℝ)) h
      have h1 := intervalEnd_mem hσ₂ a.1
      have h2 := intervalEnd_mem hσ₁ b.1
      simp only [band] at h'
      linarith
    · exact congrArg Sum.inr ((hband hσ₂).injective h)
  -- the two maps to the boundary
  let j₁ : γ.rPlus ⊕ γ.rMinus → (𝓡∂ 3).boundary M :=
    Sum.elim (fun x => ⟨x, γ.isSide_rPlus.subset_boundary x.2⟩)
      fun x => ⟨x, γ.isSide_rMinus.subset_boundary x.2⟩
  let j₂ : Fin γ.numAnnuli × (Circle × Icc (-1 : ℝ) 1) → (𝓡∂ 3).boundary M := fun q =>
    ⟨γ.collar q.1 (q.2.1, q.2.2), γ.collar_subset _ (mem_range_self _)⟩
  have hj₂ : Continuous j₂ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_prod_of_discrete_left
      (f := fun q : Fin γ.numAnnuli × (Circle × Icc (-1 : ℝ) 1) =>
        γ.collar q.1 (q.2.1, q.2.2))).2 fun i =>
      (γ.collar i).contMDiff.continuous.comp (by fun_prop)
  have hcollar : ∀ {i k : Fin γ.numAnnuli} {p q : Circle × ℝ},
      γ.collar i p = γ.collar k q → i = k ∧ p = q := fun {i k p q} h => by
    obtain rfl : i = k := by_contra fun hik =>
      disjoint_left.1 (γ.collar_disjoint hik) (mem_range_self p) ⟨q, h.symm⟩
    exact ⟨rfl, (γ.collar_isEmbedding i).injective h⟩
  have hcov : range j₁ ∪ range j₂ = univ := by
    refine eq_univ_of_forall fun ⟨x, hx⟩ => ?_
    by_cases ha : x ∈ γ.annuli
    · obtain ⟨i, ⟨z, t⟩, ht', rfl⟩ := mem_iUnion.1 ha
      exact .inr ⟨(i, (z, ⟨t, ht'⟩)), rfl⟩
    · rcases γ.mem_or_mem_of_mem_boundary hx ha (by simp [ht]) with h | h
      · exact .inl ⟨.inl ⟨x, h⟩, rfl⟩
      · exact .inl ⟨.inr ⟨x, h⟩, rfl⟩
  have hi₁ : Injective j₁ := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
      obtain rfl : a = b := congrArg Subtype.val h
    · rfl
    · exact (disjoint_left.1 γ.disjoint_rPlus_rMinus ha hb).elim
    · exact (disjoint_left.1 γ.disjoint_rPlus_rMinus hb ha).elim
    · rfl
  have hi₂ : Injective j₂ := by
    rintro ⟨i, z, t⟩ ⟨k, w, s⟩ h
    obtain ⟨rfl, h'⟩ := hcollar (congrArg Subtype.val h)
    obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 h'
    obtain rfl : t = s := Subtype.ext h''
    rfl
  have heq : ∀ a b, j₁ a = j₂ b ↔
      ∃ y, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y) := by
    rintro a ⟨i, z, t⟩
    constructor
    · intro h
      rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
        obtain rfl : x = γ.collar i (z, (t : ℝ)) := congrArg Subtype.val h
      · obtain ⟨k, w, hk⟩ := γ.isSide_rPlus.exists_eq_collar_of_mem_annuli hx
          (mem_iUnion.2 ⟨i, _, t.2, rfl⟩)
        obtain ⟨rfl, h'⟩ := hcollar hk
        obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 h'
        refine ⟨.inl (i, z), congrArg Sum.inl (Subtype.ext (hk.trans (hcP0 i z).symm)),
          Prod.ext rfl (Prod.ext rfl (Subtype.ext (h''.trans (intervalEnd_zero hσ₁).symm)))⟩
      · obtain ⟨k, w, hk⟩ := γ.isSide_rMinus.exists_eq_collar_of_mem_annuli hx
          (mem_iUnion.2 ⟨i, _, t.2, rfl⟩)
        obtain ⟨rfl, h'⟩ := hcollar hk
        obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 h'
        refine ⟨.inr (i, z), congrArg Sum.inr (Subtype.ext (hk.trans (hcM0 i z).symm)),
          Prod.ext rfl (Prod.ext rfl (Subtype.ext (h''.trans (intervalEnd_zero hσ₂).symm)))⟩
    · rintro ⟨y, ha, hb⟩
      rw [ha, hb]
      rcases y with ⟨k, w⟩ | ⟨k, w⟩ <;> apply Subtype.ext
      · show (cP (halfLineMk 0, (k, w)) : M) = γ.collar k (w, intervalEnd hσ₁ (halfLineMk 0))
        rw [hcP0, intervalEnd_zero]
      · show (cM (halfLineMk 0, (k, w)) : M) = γ.collar k (w, intervalEnd hσ₂ (halfLineMk 0))
        rw [hcM0, intervalEnd_zero]
  have h := eulerCharacteristic_add_of_collars hc₁ hc₂ (j₁ := j₁) (j₂ := j₂)
    ((continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _)) hj₂
    hi₁ hi₂ hcov heq fA fB fF
  rw [hA, hB, hF, hE] at h
  linarith

end Sutured.SuturedManifold
