import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.OpenCover
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The points of a product of groups of block diagonal matrices

Over an infinite field they are dense.

## Main results

* `WebsterWilliamson.blockSubgroup.exists_productMap_ne_zero`
-/

open TensorProduct MvPolynomial

noncomputable section

namespace WebsterWilliamson.blockSubgroup

variable {N : ℕ} {ι : Type} [Fintype ι] (b : ι → Fin N → Fin N)

/-- The points of a product of groups of block diagonal matrices over an infinite field are
dense. -/
theorem exists_productMap_ne_zero {k F L : Type} [Field k] [Field F] [Infinite F] [Algebra k F]
    [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] {z : L ⊗[k] CoordinateRing b k}
    (hz : z ≠ 0) : ∃ t : CoordinateRing b k →ₐ[k] F,
      Algebra.TensorProduct.productMap (.id k L) ((IsScalarTower.toAlgHom k F L).comp t) z ≠ 0 := by
  have hu (K : Type) [Field K] (i : Place b) :
      (universal b K i.1.1).1.1 i.1.2.1 i.1.2.2 = coordinate K i := dif_pos i.2
  -- the base change of the coordinate ring
  obtain ⟨v, hv, -⟩ := existsUnique_map_universal (k := k) b (universal b L)
  let μ : L ⊗[k] CoordinateRing b k →ₐ[k] CoordinateRing b L :=
    Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k L _) v
  obtain ⟨e, he, -⟩ := existsUnique_map_universal (k := L) b (B := L ⊗[k] CoordinateRing b k)
    fun a ↦ map (b a) (Algebra.TensorProduct.includeRight (R := k) (A := L)).toRingHom
      (universal b k a)
  rw [map_universal_eq_iff] at hv he
  have he' (i) : e (coordinate L i) = 1 ⊗ₜ coordinate k i :=
    (he i).trans (congrArg (1 ⊗ₜ ·) (hu k i))
  have hμ : (e.restrictScalars k).comp μ = .id k _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun l ↦ ?_)
      (Localization.algHom_ext _ (algHom_ext fun i ↦ ?_))
    · simp [μ]
    · have h : μ (1 ⊗ₜ coordinate k i) = v (coordinate k i) := by simp [μ]
      exact (congrArg e (h.trans ((hv i).trans (hu L i)))).trans (he' i)
  have h₀ : μ z ≠ 0 := fun h ↦ hz (congr($hμ z).symm.trans ((congrArg e h).trans (map_zero e)))
  obtain ⟨⟨p, _, n, rfl⟩, hp⟩ := IsLocalization.surj (Submonoid.powers (determinant b L)) (μ z)
  have : Nontrivial (CoordinateRing b L) := ⟨_, _, h₀⟩
  have hd : IsUnit (algebraMap _ (CoordinateRing b L) (determinant b L)) :=
    IsLocalization.Away.algebraMap_isUnit (determinant b L)
  have hp₀ : p * determinant b L ≠ 0 := by
    refine mul_ne_zero (fun h ↦ h₀ ((hd.pow n).mul_left_eq_zero.1 ?_)) fun h ↦
      hd.ne_zero ((congrArg _ h).trans (map_zero _))
    rw [← map_pow, hp, h, map_zero]
  obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ Set.pi .univ fun _ : Place b ↦ Set.range (algebraMap F L),
      eval x (p * determinant b L) ≠ 0 := by
    by_contra! h
    exact hp₀ (funext_set _
      (fun _ ↦ Set.infinite_range_of_injective (algebraMap F L).injective) fun x hx ↦
        (h x hx).trans (map_zero _).symm)
  choose y hy using fun i ↦ hx i trivial
  rw [map_mul] at hx₀
  -- the point with the coordinates `y`
  have hy' : IsUnit ((aeval y : MvPolynomial (Place b) k →ₐ[k] F) (determinant b k)) := by
    refine (isUnit_map_determinant (aeval y).toRingHom).2 fun a ↦ ?_
    have h := (isUnit_map_determinant (eval x)).1 (right_ne_zero_of_mul hx₀).isUnit a
    have h' : (ofEntries y a).map (algebraMap F L) = ofEntries x a :=
      (map_ofEntries _ _ a).trans (congrArg (ofEntries · a) (funext hy))
    refine (isUnit_map_iff (algebraMap F L) _).1 ?_
    rw [RingHom.map_det]
    refine Eq.subst (motive := IsUnit) (congrArg Matrix.det ?_) h
    simpa using h'.symm
  obtain ⟨t, ht, -⟩ := QuotientStack.existsUnique_comp_away (determinant b k) (aeval y) hy'
  refine ⟨t, fun h ↦ left_ne_zero_of_mul hx₀ ?_⟩
  let π := Algebra.TensorProduct.productMap (.id k L) ((IsScalarTower.toAlgHom k F L).comp t)
  have hν : (π.toRingHom.comp e.toRingHom).comp (algebraMap _ (CoordinateRing b L)) = eval x := by
    refine ringHom_ext (fun l ↦ ?_) fun i ↦ ?_
    · refine (congrArg π (e.commutes l)).trans ?_
      simp [π]
    · refine (congrArg π (he' i)).trans (Eq.trans ?_ ((hy i).trans (eval_X i).symm))
      have h₁ : t (coordinate k i) = y i := congr($ht (X i)).trans (aeval_X y i)
      simp [π, h₁]
  have h₁ := congrArg (fun c ↦ π (e c)) hp
  have h₂ : π (e (μ z)) = 0 := (congrArg π congr($hμ z)).trans h
  rw [map_mul, map_mul, h₂, zero_mul] at h₁
  exact congr($hν p).symm.trans h₁.symm

end WebsterWilliamson.blockSubgroup
