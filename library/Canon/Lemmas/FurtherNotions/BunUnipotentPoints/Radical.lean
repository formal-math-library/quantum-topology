import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalCospan
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# Gluing data for the unipotent radical of `GL₂`

The unipotent radical of the upper triangular matrices of `GL₂` is the additive group, on which the
diagonal torus acts through the root `(1, -1)`. So the double cosets that glue its torsors on two
charts are the classes of a linear map.

## Main results

* `FurtherNotions.BunUnipotent.upperEntry_act`: the torus acts through the root.
* `FurtherNotions.BunUnipotent.carries_iff_chartEntry`: the arrows between gluing data over `k`.
-/

noncomputable section

open CategoryTheory HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent PositiveGradedBialgebra
open HopfPoint GLTwoBorelTorus
open scoped TensorProduct

namespace FurtherNotions.BunUnipotent

section Radical

variable {k : Type} [Field k] [IsAlgClosed k] {R : Type} [CommRing R] [Algebra k R]

/-- The entry at `(0, 1)` of a point of the upper unitriangular matrices. -/
def upperEntry (g : Points k (G k ⧸ (glTwo k).radical) R) : R :=
  g.val.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] GLTwo.x 0 1))

/-- The matrix of a point of the upper unitriangular matrices. -/
theorem matrixEquiv_subgroupPoints (g : Points k (G k ⧸ (glTwo k).radical) R) :
    (GLTwo.matrixEquiv (subgroupPoints (glTwo k).radical g)).val = !![1, upperEntry g; 0, 1] := by
  obtain ⟨h10, h00, h11⟩ := (GLTwo.forall_mem_map_span_unipotent_iff 1 0
    (subgroupPoints (glTwo k).radical g).val.ofConv).1 fun a ha => subgroupPoints_vanish _ g ha
  ext i j
  rw [GLTwo.matrixEquiv_apply]
  fin_cases i <;> fin_cases j
  · exact h00
  · rfl
  · exact h10
  · exact h11

/-- The entries add. -/
theorem upperEntry_mul (g h : Points k (G k ⧸ (glTwo k).radical) R) :
    upperEntry (g * h) = upperEntry g + upperEntry h := by
  have e := matrixEquiv_subgroupPoints (g * h)
  rw [map_mul, map_mul, Units.val_mul, matrixEquiv_subgroupPoints, matrixEquiv_subgroupPoints] at e
  have e' := congrFun (congrFun e 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e'
  rw [← e', add_comm]

/-- A point is determined by its entry, which may be any element. -/
theorem upperEntry_bijective :
    Function.Bijective (upperEntry : Points k (G k ⧸ (glTwo k).radical) R → R) := by
  refine ⟨fun g h e => subgroupPoints_injective _ (GLTwo.matrixEquiv.injective (Units.ext ?_)),
    fun a => ?_⟩
  · rw [matrixEquiv_subgroupPoints, matrixEquiv_subgroupPoints, e]
  · let M : (Matrix (Fin 2) (Fin 2) R)ˣ :=
      ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
    have hM : ∀ i j, (GLTwo.matrixEquiv.symm M : Points k (G k) R).val.ofConv
        ((1 : k) ⊗ₜ[k] GLTwo.x i j) = M.val i j := fun i j => by
      rw [← GLTwo.matrixEquiv_apply, MulEquiv.apply_symm_apply]
    obtain ⟨g, hg⟩ := exists_subgroupPoints_eq (glTwo k).radical
      (g := (GLTwo.matrixEquiv.symm M : Points k (G k) R))
      ((GLTwo.forall_mem_map_span_unipotent_iff 1 0 _).2 ⟨hM 1 0, hM 0 0, hM 1 1⟩)
    refine ⟨g, ?_⟩
    change (subgroupPoints (glTwo k).radical g).val.ofConv _ = a
    rw [hg]
    exact hM 0 1

/-- The torus multiplies the entry by its root `(1, -1)`. -/
theorem upperEntry_act (t : Multiplicative (ℤ × ℤ) →* R)
    (g : Points k (G k ⧸ (glTwo k).radical) R) :
    upperEntry ((CharacterAction.conjugation (glTwo k).isNormalised_radical).act t g) =
      t (Multiplicative.ofAdd (1, -1)) * upperEntry g := by
  let τ : Points k (G k) R :=
    HopfAlgebra.torusPoint ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) t
  have hτ : ∀ i j, (GLTwo.matrixEquiv τ).val i j =
      if i = j then t (Multiplicative.ofAdd (e i)) else 0 := fun i j => by
    change AddMonoidAlgebra.lift k R (ℤ × ℤ) t (diagAlgHom k ((1 : k) ⊗ₜ[k] GLTwo.x i j)) = _
    rw [diagAlgHom_x, diagEntry]
    split_ifs <;> simp
  have h := congrArg (GLTwo.matrixEquiv (k := k) (K := k) (R := R))
    (eq_mul_inv_iff_mul_eq.1
      (CharacterAction.subgroupPoints_act (glTwo k).isNormalised_radical t g))
  have h' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) R)ˣ => M.val 0 1) h
  simp only [map_mul, Units.val_mul, matrixEquiv_subgroupPoints, Matrix.mul_apply,
    Fin.sum_univ_two] at h'
  rw [show HopfAlgebra.torusPoint ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) t = τ
    from rfl] at h'
  simp [hτ, e] at h'
  have h₁ : t (Multiplicative.ofAdd (0, 1)) * t (Multiplicative.ofAdd (0, -1)) = 1 := by
    rw [← map_mul, ← ofAdd_add, show ((0, 1) : ℤ × ℤ) + (0, -1) = 0 from rfl, ofAdd_zero, map_one]
  have h₂ : t (Multiplicative.ofAdd (1, 0)) * t (Multiplicative.ofAdd (0, -1)) =
      t (Multiplicative.ofAdd (1, -1)) := by
    rw [← map_mul, ← ofAdd_add, show ((1, 0) : ℤ × ℤ) + (0, -1) = (1, -1) from rfl]
  rw [← h₂]
  linear_combination t (Multiplicative.ofAdd (0, -1)) * h' -
    upperEntry ((CharacterAction.conjugation (glTwo k).isNormalised_radical).act t g) * h₁

end Radical

section Arrows

variable {k : Type} [Field k] [IsAlgClosed k] {R₀ R₁ R : CommAlgCat.{0} k} (a₀ : R₀ ⟶ R)
  (a₁ : R₁ ⟶ R) (t : Multiplicative (ℤ × ℤ) →* R)

/-- The arrows between gluing data, read in the entries. -/
theorem carries_iff_upperEntry {A : CommAlgCat.{0} k}
    (g' g : ((glTwo k).radicalCospan a₀ a₁ t).M.obj A)
    (q : ((glTwo k).radicalCospan a₀ a₁ t).L.obj A × ((glTwo k).radicalCospan a₀ a₁ t).R.obj A) :
    ((glTwo k).radicalCospan a₀ a₁ t).Carries g' g q ↔
      (chartMap a₀).app A (upperEntry (R := R₀ ⊗[k] A) q.1) + upperEntry (R := R ⊗[k] A) g' =
        upperEntry (R := R ⊗[k] A) g + (t (Multiplicative.ofAdd (1, -1)) ⊗ₜ[k] (1 : A)) *
          (chartMap a₁).app A (upperEntry (R := R₁ ⊗[k] A) q.2) := by
  refine (upperEntry_bijective (R := R ⊗[k] A)).injective.eq_iff.symm.trans ?_
  refine Eq.congr ((upperEntry_mul _ _).trans rfl) ((upperEntry_mul _ _).trans ?_)
  exact congrArg (upperEntry (R := R ⊗[k] A) g + ·)
    (upperEntry_act (chartCharacter t A) (pointsMap k _ ((chartMap a₁).app A).hom q.2))

/-- The entry of a point over a chart, an element of the algebra of the chart. -/
def chartEntry (R : CommAlgCat.{0} k)
    (g : Points k (G k ⧸ (glTwo k).radical) (R ⊗[k] (CommAlgCat.of k k : CommAlgCat.{0} k))) : R :=
  Algebra.TensorProduct.rid k k R (upperEntry g)

/-- A point over a chart is determined by its entry, which may be any element. -/
theorem chartEntry_bijective (R : CommAlgCat.{0} k) :
    Function.Bijective (chartEntry R) :=
  (Algebra.TensorProduct.rid k k R).bijective.comp upperEntry_bijective

/-- The entries of points over a chart add. -/
theorem chartEntry_mul (R : CommAlgCat.{0} k)
    (g h : Points k (G k ⧸ (glTwo k).radical) (R ⊗[k] (CommAlgCat.of k k : CommAlgCat.{0} k))) :
    chartEntry R (g * h) = chartEntry R g + chartEntry R h :=
  (congrArg _ (upperEntry_mul g h)).trans (map_add _ _ _)

/-- The arrows between gluing data over `k` are the solutions of a linear equation. -/
theorem carries_iff_chartEntry (g' g : ((glTwo k).radicalCospan a₀ a₁ t).M.obj (CommAlgCat.of k k))
    (q : ((glTwo k).radicalCospan a₀ a₁ t).L.obj (CommAlgCat.of k k) ×
      ((glTwo k).radicalCospan a₀ a₁ t).R.obj (CommAlgCat.of k k)) :
    ((glTwo k).radicalCospan a₀ a₁ t).Carries g' g q ↔
      lineDifference a₀ a₁ (t (Multiplicative.ofAdd (1, -1)))
        (chartEntry R₀ q.1, chartEntry R₁ q.2) = chartEntry R g - chartEntry R g' := by
  rw [carries_iff_upperEntry]
  have hm : ∀ {R' : CommAlgCat.{0} k} (a : R' ⟶ R) (x : R' ⊗[k] k),
      Algebra.TensorProduct.rid k k R ((chartMap a).app (CommAlgCat.of k k) x) =
        a (Algebra.TensorProduct.rid k k R' x) := fun a x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [chartMap]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [← (Algebra.TensorProduct.rid k k R).injective.eq_iff]
  refine (Eq.congr ((map_add _ _ _).trans (congrArg (· + chartEntry R g') (hm a₀ _)))
    ((map_add _ _ _).trans (congrArg (chartEntry R g + ·) ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) ((Algebra.TensorProduct.rid_tmul _ _ _).trans (one_smul k _))
        (hm a₁ _)))))).trans ?_
  change a₀ (chartEntry R₀ q.1) + _ = _ + _ * a₁ (chartEntry R₁ q.2) ↔
    a₀ (chartEntry R₀ q.1) + -(_ * a₁ (chartEntry R₁ q.2)) = _
  constructor <;> intro h <;> linear_combination h

end Arrows

end FurtherNotions.BunUnipotent

end
