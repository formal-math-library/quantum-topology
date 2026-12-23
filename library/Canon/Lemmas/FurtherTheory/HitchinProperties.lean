/-
The elementary properties of the representations of the Hitchin component.
-/
import Canon.Lemmas.FurtherTheory.HitchinSurface
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveRep
import Mathlib.Data.Set.Finite.List

/-!
# Positive representations of closed surface groups

A positive representation of a closed surface group is faithful with discrete image, and it carries
each non-trivial element to the class of a diagonalisable matrix with distinct positive eigenvalues.
The first part holds for all Anosov representations of torsion-free groups: near the identity of
`PGL_m(ℝ)` the singular values have bounded ratios, so only finitely many elements come there.

## Main statements

* `FurtherTheory.isDiscreteFaithful_of_isBorelAnosov`
* `FurtherTheory.isDiscreteFaithful_of_isPositiveRep_of_surface`
* `FurtherTheory.exists_diagonal_of_isPositiveRep_of_surface`
-/

open Matrix FockGoncharov GarsideBaxter GarsideBaxter.HigherTeichmuller GarsideBaxter.Anosov
open scoped MatrixGroups

namespace FurtherTheory

/-- A finitely generated group has finitely many elements of bounded word length. -/
theorem finite_setOf_wordLength_le {Γ : Type*} [Group Γ] {S : Set Γ} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) (n : ℕ) : {γ | wordLength S γ ≤ n}.Finite := by
  have : Finite ↥(S ∪ S⁻¹) := (hS.union hS.inv).to_subtype
  refine ((List.finite_length_le ↥(S ∪ S⁻¹) n).image fun l => (l.map Subtype.val).prod).subset
    fun γ hγ => ?_
  obtain ⟨l, hl, hmem, hp⟩ := Nat.sInf_mem (s := {k | ∃ l : List Γ, l.length = k ∧
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = γ}) <| by
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure
      (show γ ∈ Submonoid.closure (S ∪ S⁻¹) by
        rw [← Subgroup.closure_toSubmonoid, hgen]; exact Submonoid.mem_top γ)
    exact ⟨_, l, rfl, fun x hx => by simpa using hl x hx, hp⟩
  lift l to List ↥(S ∪ S⁻¹) using fun x hx => hmem x hx
  exact ⟨l, by rw [List.length_map] at hl; exact hl.trans_le hγ, hp⟩

/-- For a matrix near the identity the ratios of the singular values are at most three. -/
theorem log_singularValue_div_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : sumSq (A - 1) ≤ 1 / 9) {i : ℕ} (hi : i + 1 < m) :
    Real.log (singularValue A i / singularValue A (i + 1)) ≤ 2 := by
  obtain ⟨V, hV, hAV⟩ := exists_orthogonal_transpose_mul_eq_diagonal A
  have key : ∀ j : Fin m, 1 / 3 ≤ singularValue A j ^ 2 ∧ singularValue A j ^ 2 ≤ 2 := fun j => by
    set v : Fin m → ℝ := fun k => V k j
    have hv : v ⬝ᵥ v = 1 := by
      have := congrFun (congrFun hV j) j
      rw [one_apply_eq, Matrix.mul_apply] at this
      exact this
    have hσ : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = singularValue A j ^ 2 := by
      have := congrFun (congrFun hAV j) j
      rw [diagonal_apply_eq, Matrix.mul_apply] at this
      exact this
    set w : Fin m → ℝ := (A - 1) *ᵥ v
    have hw : w ⬝ᵥ w ≤ 1 / 9 := (dotProduct_mulVec_self_le (A - 1) v).trans (by rwa [hv, mul_one])
    have hAv : A *ᵥ v = v + w := by simp [w, Matrix.sub_mulVec]
    have hw0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun k _ => mul_self_nonneg (w k)
    have h1 : 0 ≤ (v + (3 : ℝ) • w) ⬝ᵥ (v + (3 : ℝ) • w) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h2 : 0 ≤ (v - (3 : ℝ) • w) ⬝ᵥ (v - (3 : ℝ) • w) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hvw : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm w v
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hv, hvw] at h1 h2
    rw [← hσ, hAv]
    simp only [add_dotProduct, dotProduct_add, hv, hvw]
    constructor <;> linarith
  have h0 := key ⟨i, by omega⟩
  have h1 := key ⟨i + 1, hi⟩
  have hpos : ∀ j, 0 ≤ singularValue A j := fun j => (toEuclideanLin A).singularValues_nonneg j
  simp only at h0 h1
  have hb : 0 < singularValue A (i + 1) := (hpos _).lt_of_ne' fun h => by
    rw [h] at h1; norm_num at h1
  have ha : 0 < singularValue A i := (hpos _).lt_of_ne' fun h => by
    rw [h] at h0; norm_num at h0
  have hle : singularValue A i / singularValue A (i + 1) ≤ 3 := by
    rw [div_le_iff₀ hb]
    nlinarith [h0.2, h1.1]
  linarith [Real.log_le_sub_one_of_pos (div_pos ha hb)]

/-- **An Anosov representation of a torsion-free group is faithful with discrete image.** -/
theorem isDiscreteFaithful_of_isBorelAnosov {Γ : Type*} [Group Γ] [IsMulTorsionFree Γ] {m : ℕ}
    (hm : 2 ≤ m) {S : Set Γ} {ρ : Γ →* RealPGL m} (h : IsBorelAnosov S ρ) :
    IsDiscreteFaithful ρ := by
  obtain ⟨hS, hgen, c, C, hc, hC, hgap⟩ := h
  set U : Set (RealPGL m) := (↑) '' {A : GL (Fin m) ℝ | sumSq (A.val - 1) < 1 / 9}
  have hcont : Continuous fun A : GL (Fin m) ℝ => sumSq (A.val - 1) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((Units.continuous_val.matrix_elem i j).sub continuous_const).pow 2
  have hU : IsOpen U := QuotientGroup.isOpenMap_coe _ (isOpen_lt hcont continuous_const)
  have h1 : (1 : RealPGL m) ∈ U := ⟨1, by simp [sumSq], rfl⟩
  have hfin : {γ | ρ γ ∈ U}.Finite := by
    refine (finite_setOf_wordLength_le hS hgen ⌊(C + 2) / c⌋₊).subset fun γ ⟨A, hA, e⟩ => ?_
    refine Nat.le_floor ((le_div_iff₀ hc).2 ?_)
    linarith [hgap γ A e 0 (by omega), log_singularValue_div_le (le_of_lt hA) (i := 0) (by omega)]
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun γ hγ => by
    refine (isOfFinOrder_iff_eq_one γ).1 (finite_zpowers.1 (hfin.subset ?_))
    rintro _ ⟨k, rfl⟩
    show ρ (γ ^ k) ∈ U
    rwa [map_zpow, hγ, _root_.one_zpow]
  have hclosed : IsClosed (Subgroup.center (GL (Fin m) ℝ) : Set (GL (Fin m) ℝ)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  refine ⟨hinj, discreteTopology_iff_isOpen_singleton_one.2 ?_⟩
  set V : Set ρ.range := Subtype.val ⁻¹' U
  have hV : V.Finite := (hfin.image ρ.rangeRestrict).subset fun ⟨_, γ, rfl⟩ hx => ⟨γ, hx, rfl⟩
  have hV' : V \ (V \ {1}) = {1} := by
    rw [Set.sdiff_sdiff_cancel_left]
    exact Set.singleton_subset_iff.2 h1
  rw [← hV']
  exact (hU.preimage continuous_subtype_val).sdiff (hV.subset Set.sdiff_subset).isClosed

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {x₀ : S} {m : ℕ}
  {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} {ρ : FundamentalGroup S x₀ →* RealPGL m}

/-- **A positive representation of a closed surface group is faithful with discrete image.** -/
theorem isDiscreteFaithful_of_isPositiveRep_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hm : 2 ≤ m) (h₀ : IsDiscreteFaithful ρ₀) (hρ : IsPositiveRep ρ₀ ρ) :
    IsDiscreteFaithful ρ := by
  have := isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_surface hS (by omega) h₀
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x₀
  have : Group.FG (Surface.surfaceGroup g) :=
    Group.fg_iff.2 ⟨_, PresentedGroup.closure_range_of _, Set.finite_range _⟩
  have : Group.FG (FundamentalGroup S x₀) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  obtain ⟨T, hT, hfin⟩ := Group.fg_iff.1 (inferInstance : Group.FG (FundamentalGroup S x₀))
  exact isDiscreteFaithful_of_isBorelAnosov hm (isBorelAnosov_of_isPositiveRep h₀ hC hcov hfin hT hρ)

/-- **A positive representation of a closed surface group is positive hyperbolic**: each element
other than `1` goes to a conjugate of a diagonal class with distinct positive eigenvalues. -/
theorem exists_diagonal_of_isPositiveRep_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (h₀ : IsDiscreteFaithful ρ₀) (hρ : IsPositiveRep ρ₀ ρ) {γ : FundamentalGroup S x₀}
    (hγ : γ ≠ 1) :
    ∃ (G D : GL (Fin m) ℝ) (d : Fin m → ℝ), (∀ i, 0 < d i) ∧ StrictAnti d ∧ D.val = diagonal d ∧
      ρ γ = ((G * D * G⁻¹ : GL (Fin m) ℝ) : RealPGL m) := by
  have := isMulTorsionFree_of_surface hS hg x₀
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_surface hS (by omega) h₀
  obtain ⟨Ψ, hequiv, hpos⟩ := isPositiveRep_iff.1 hρ
  obtain ⟨N, p, q, y, hN, hp, hq, hy, hNp, hNq, -, -, hord⟩ :=
    exists_axis_of_ne_one h₀ hC hcov (fun _ h => (isOfFinOrder_iff_eq_one _).1 h) hγ
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
  obtain ⟨G, d, -, -, hd, hsign, hanti, -⟩ := exists_arcFrame hequiv hpos hN hA
    ⟨γ, hγ, hp⟩ ⟨γ⁻¹, inv_ne_one.2 hγ, hq⟩ hy hNp hNq hord
  obtain ⟨u, hu⟩ : ∃ u : ℝˣ, ∀ i, 0 < d i * u ∧ |d i| = d i * u := by
    by_cases h : ∀ i, 0 < d i
    · exact ⟨1, fun i => by simp [h i, abs_of_pos]⟩
    · obtain ⟨j, hj⟩ := not_forall.1 h
      have hneg : ∀ i, d i < 0 := fun i => by nlinarith [hsign i j, hsign j j]
      exact ⟨-1, fun i => by simp [hneg i, abs_of_neg]⟩
  have hz : (GeneralLinearGroup.scalar (Fin m) u : RealPGL m) = 1 := by
    rw [QuotientGroup.eq_one_iff, GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u, rfl⟩
  refine ⟨G⁻¹, G * A * G⁻¹ * GeneralLinearGroup.scalar (Fin m) u, fun i => d i * u,
    fun i => (hu i).1, fun i j hij => ?_, ?_, ?_⟩
  · simpa only [(hu _).2] using hanti hij
  · rw [Units.val_mul, hd, GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_mul_diagonal]
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hz, mul_one, hA]
    group

end FurtherTheory
