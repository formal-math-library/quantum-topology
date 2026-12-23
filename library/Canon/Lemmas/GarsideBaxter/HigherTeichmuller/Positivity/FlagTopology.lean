/-
The topology of the space of real flags and the openness of positivity.
-/
import Canon.Lemmas.FockGoncharov.Atlas.GenericApproximation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Flags.Standard
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# The topology of real flags

The space of complete flags of `ℝ^m` is compact and Hausdorff.  Two flags are transverse when one
invertible matrix moves them to the standard and the opposite flag.  The flags transverse to the
standard one are the translates of the opposite flag by unitriangular matrices, which depend
continuously on the flag; hence positive tuples form an open set.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.IsTransverse`: transverse flags.
* `GarsideBaxter.HigherTeichmuller.flagChart`: the unitriangular matrix of a transverse flag.

## Main statements

* `GarsideBaxter.HigherTeichmuller.continuousAt_flagChart`: the chart is continuous.
* `GarsideBaxter.HigherTeichmuller.tendsto_flagChart`: the chart of a limit.
* `GarsideBaxter.HigherTeichmuller.exists_normalisation`: continuous normalisation of pairs.
* `GarsideBaxter.HigherTeichmuller.isOpen_setOf_isPositiveTuple`: openness.
-/

open scoped MatrixGroups
open Matrix Filter Topology FockGoncharov

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-! ### The space of flags -/

/-- The group `GL_m(ℝ)` carries the topology of the entries. -/
theorem isInducing_coe : IsInducing ((↑) : GL (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) :=
  (Units.isEmbedding_val_mk' (f := fun A : Matrix (Fin m) (Fin m) ℝ => A⁻¹)
    (fun A hA => (continuousAt_matrix_inv A (continuousAt_inv₀
        ((isUnit_iff_isUnit_det A).1 hA).ne_zero |>.congr (Eventually.of_forall fun x =>
          (Ring.inverse_eq_inv x).symm))).continuousWithinAt)
    fun u => (coe_units_inv u).symm).isInducing

/-- The upper triangular matrices form a closed subgroup. -/
theorem isClosed_borelUpper :
    IsClosed (_root_.HigherTeichmuller.borelUpper m ℝ : Set (GL (Fin m) ℝ)) := by
  have h : (_root_.HigherTeichmuller.borelUpper m ℝ : Set (GL (Fin m) ℝ)) =
      ⋂ (i : Fin m) (j : Fin m) (_ : j < i),
        {g : GL (Fin m) ℝ | (g : Matrix (Fin m) (Fin m) ℝ) i j = 0} := by
    ext g
    simp only [Set.mem_iInter]
    exact ⟨fun hg i j hij => hg hij, fun hg i j hij => hg i j hij⟩
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

/-- The flag space is Hausdorff, the upper Borel subgroup being closed. -/
instance instT2SpaceRealFlag : T2Space (RealFlag m) :=
  have := isClosed_borelUpper (m := m)
  QuotientGroup.instT2Space

/-- Every flag has an orthogonal frame. -/
theorem exists_orthogonal_frame (F : RealFlag m) :
    ∃ Q : GL (Fin m) ℝ,
      (Q : Matrix (Fin m) (Fin m) ℝ)ᵀ * (Q : Matrix (Fin m) (Fin m) ℝ) = 1 ∧
        (Q : RealFlag m) = F := by
  induction F using QuotientGroup.induction_on with
  | H g =>
  set f : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun j => WithLp.toLp 2 fun i => (g : Matrix (Fin m) (Fin m) ℝ) i j
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℝ)) f
  set R : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => b.repr (f j) i
  set Q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k => b k i
  have hQR : Q * R = g := by
    ext i j
    have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) (b.sum_repr (f j))
    simpa [Q, R, f, Matrix.mul_apply, Matrix.of_apply, mul_comm] using this
  have hQ : Qᵀ * Q = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 b.orthonormal i k]
    simp [Q, PiLp.inner_apply, mul_comm]
  have hR : R.IsUpperTriangular := fun i j hji =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' _ f hji
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  refine ⟨⟨Q, Qᵀ, hQ', hQ⟩, hQ, QuotientGroup.eq.2 ?_⟩
  show Matrix.BlockTriangular (Qᵀ * (g : Matrix (Fin m) (Fin m) ℝ)) id
  rwa [← hQR, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The flag space is compact, being the image of the orthogonal group. -/
instance instCompactSpaceRealFlag : CompactSpace (RealFlag m) := by
  set S : Set (Matrix (Fin m) (Fin m) ℝ) := {Q | Qᵀ * Q = 1}
  have hS : IsCompact S := by
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
        (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const)
        fun (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Qᵀ * Q = 1) i _ j _ => ?_
    rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
    have h := congrFun (congrFun hQ j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [← h, sq]
    exact Finset.single_le_sum (f := fun x => Qᵀ j x * Q x j)
      (fun x _ => mul_self_nonneg (Q x j)) (Finset.mem_univ i)
  have := isCompact_iff_compactSpace.1 hS
  let e : S → GL (Fin m) ℝ := fun Q => ⟨Q, Qᵀ, mul_eq_one_comm.1 Q.2, Q.2⟩
  have he : Continuous e := isInducing_coe.continuous_iff.2 continuous_subtype_val
  refine ⟨?_⟩
  rw [show (Set.univ : Set (RealFlag m)) = Set.range fun Q => (e Q : RealFlag m) from
    (Set.eq_univ_of_forall fun F => ?_).symm]
  · exact isCompact_range (QuotientGroup.continuous_mk.comp he)
  · obtain ⟨Q, hQ, rfl⟩ := exists_orthogonal_frame F
    exact ⟨⟨Q, hQ⟩, congrArg _ (Units.ext rfl)⟩

/-! ### Transverse flags and the chart -/

/-- Two flags are **transverse** when one invertible matrix moves them to the standard flag and to
the opposite flag. -/
def IsTransverse (F G : RealFlag m) : Prop :=
  ∃ g : GL (Fin m) ℝ, g • F = plusFlag m ∧ g • G = minusFlag m

/-- The class of a product is the translate of the class. -/
theorem smul_mk (g x : GL (Fin m) ℝ) :
    g • (x : RealFlag m) = ((g * x : GL (Fin m) ℝ) : RealFlag m) :=
  rfl

/-- The reversal exchanges the two standard flags. -/
theorem revFrame_smul_minusFlag : (revFrame : GL (Fin m) ℝ) • minusFlag m = plusFlag m := by
  rw [minusFlag_eq, smul_mk, revFrame_mul_self]
  rfl

/-- Transversality is invariant under the group. -/
theorem IsTransverse.smul {F G : RealFlag m} (h : IsTransverse F G) (a : GL (Fin m) ℝ) :
    IsTransverse (a • F) (a • G) := by
  obtain ⟨g, hF, hG⟩ := h
  exact ⟨g * a⁻¹, by rw [mul_smul, inv_smul_smul, hF], by rw [mul_smul, inv_smul_smul, hG]⟩

/-- Transversality is symmetric. -/
theorem IsTransverse.symm {F G : RealFlag m} (h : IsTransverse F G) : IsTransverse G F := by
  obtain ⟨g, hF, hG⟩ := h
  refine ⟨revFrame * g, by rw [mul_smul, hG, revFrame_smul_minusFlag], ?_⟩
  rw [mul_smul, hF, ← revFrame_smul_minusFlag, smul_smul, revFrame_mul_self, one_smul]

/-- The unitriangular matrix whose translate of the opposite flag is `F`, for `F` transverse to the
standard flag; in coordinates it consists of quotients of minors. -/
def flagChartMatrix (F : RealFlag m) : Matrix (Fin m) (Fin m) ℝ :=
  (lowerFactor (((Quotient.out F : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
    Fin.rev id)).submatrix Fin.rev Fin.rev

/-- The chart as an invertible matrix. -/
def flagChart (F : RealFlag m) : GL (Fin m) ℝ :=
  if h : (flagChartMatrix F).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

/-- The leading minors of the reversed frame of a flag transverse to the standard one. -/
theorem leadingMinor_ne_zero_of_isTransverse {x : GL (Fin m) ℝ}
    (h : IsTransverse (plusFlag m) (x : RealFlag m)) (n : ℕ) (hn : n ≤ m) :
    leadingMinor ((x : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) n hn ≠ 0 := by
  obtain ⟨g, hg, hx⟩ := h
  rw [plusFlag, smul_mk, mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff] at hg
  rw [minusFlag_eq, smul_mk, QuotientGroup.eq] at hx
  set b := (g * x)⁻¹ * revFrame
  set L : Matrix (Fin m) (Fin m) ℝ :=
    ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev
  have hL : L.IsLowerTriangular := fun i j hij => inv_mem hg (by simpa using hij)
  have hxeq : x = g⁻¹ * revFrame * b⁻¹ := by
    simp only [b, _root_.mul_inv_rev, inv_inv]
    simp [mul_assoc]
  have hLrev : (x : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id =
      L * ((b⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← coe_revFrame_mul, hxeq, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, coe_revFrame_mul, mul_coe_revFrame]
    rfl
  have hu : ((b⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular := inv_mem hx
  have hLdet : L.det ≠ 0 := by
    rw [show L = ((g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.revPerm
      Fin.revPerm from rfl, det_submatrix_equiv_self]
    exact ((isUnit_iff_isUnit_det _).1 (g⁻¹).isUnit).ne_zero
  rw [det_of_isLowerTriangular _ hL, Finset.prod_ne_zero_iff] at hLdet
  have hudet := ((isUnit_iff_isUnit_det _).1 (b⁻¹).isUnit).ne_zero
  rw [det_of_isUpperTriangular hu, Finset.prod_ne_zero_iff] at hudet
  rw [hLrev, leadingMinor, submatrix_castLE_mul_upper L hu, det_mul,
    det_of_isLowerTriangular (L.submatrix (Fin.castLE hn) (Fin.castLE hn)) fun a b hab => hL hab,
    det_of_isUpperTriangular (M := ((b⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix
      (Fin.castLE hn) (Fin.castLE hn)) fun a b hab => hu hab]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hLdet _ (Finset.mem_univ _))
    (Finset.prod_ne_zero_iff.2 fun i _ => hudet _ (Finset.mem_univ _))

/-- The minors of any frame of a translate of the opposite flag by a unitriangular matrix give the
matrix. -/
theorem lowerFactor_of_eq_smul_minusFlag {u y : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular)
    (hu₁ : ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1)
    (hy : (y : RealFlag m) = u • minusFlag m) :
    (lowerFactor ((y : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id)).submatrix Fin.rev
      Fin.rev = u := by
  rw [minusFlag_eq, smul_mk, eq_comm, QuotientGroup.eq] at hy
  set c := (u * revFrame)⁻¹ * y
  have hc : y = u * revFrame * c := (mul_inv_cancel_left _ _).symm
  have hprod : (y : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id =
      ((u : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev) *
        (c : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← coe_revFrame_mul, hc, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, coe_revFrame_mul, mul_coe_revFrame]
    rfl
  have hl : ((u : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev).IsLowerTriangular :=
    fun i j hij => hu (show i.rev > j.rev from Fin.rev_lt_rev.2 hij)
  rw [hprod, lowerFactor_mul_upper hl (fun i => hu₁ _) hy
    ((isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero]
  ext i j
  simp

/-- The chart of a translate of the opposite flag by a unitriangular matrix. -/
theorem flagChartMatrix_smul_minusFlag {u : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular)
    (hu₁ : ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) :
    flagChartMatrix (u • minusFlag m) = u :=
  lowerFactor_of_eq_smul_minusFlag hu hu₁ (QuotientGroup.out_eq' _)

/-- The flags transverse to the standard flag are the translates of the opposite flag by upper
unitriangular matrices, and the chart gives the matrix. -/
theorem exists_eq_smul_minusFlag {x : GL (Fin m) ℝ} (h : ∀ n (hn : n ≤ m),
    leadingMinor ((x : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) n hn ≠ 0) :
    ∃ u : GL (Fin m) ℝ, (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      (∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) ∧ (x : RealFlag m) = u • minusFlag m := by
  obtain ⟨L, U, hL, hL₁, hU, hU₀, hx⟩ := exists_lower_mul_upper h
  let c : GL (Fin m) ℝ := GeneralLinearGroup.mkOfDetNeZero U hU₀
  have he : (x * c⁻¹ * revFrame : GL (Fin m) ℝ).val = L.submatrix Fin.rev Fin.rev := by
    have h1 : (x : Matrix (Fin m) (Fin m) ℝ) = L.submatrix Fin.rev id * U := by
      rw [← coe_revFrame_mul L, Matrix.mul_assoc, ← hx, coe_revFrame_mul]
      ext i j
      simp
    have h2 : (c : Matrix (Fin m) (Fin m) ℝ) * ((c⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
        = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Units.val_mul, Units.val_mul, h1, show U = (c : Matrix (Fin m) (Fin m) ℝ) from rfl,
      Matrix.mul_assoc (L.submatrix Fin.rev id), h2, Matrix.mul_one, mul_coe_revFrame]
    rfl
  refine ⟨x * c⁻¹ * revFrame, ?_, ?_, ?_⟩
  · intro i j hij
    rw [he]
    exact hL (show j.rev > i.rev from Fin.rev_lt_rev.2 hij)
  · intro i
    rw [he]
    exact hL₁ _
  · rw [minusFlag_eq, smul_mk, mul_assoc (x * c⁻¹), revFrame_mul_self, mul_one, QuotientGroup.eq,
      inv_mul_cancel_left]
    exact inv_mem (show c ∈ _root_.HigherTeichmuller.borelUpper m ℝ from hU)

/-- Transversality to the standard flag in terms of the chart. -/
theorem isTransverse_plusFlag_iff {F : RealFlag m} :
    IsTransverse (plusFlag m) F ↔ ∃ u : GL (Fin m) ℝ,
      (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      (∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) ∧ F = u • minusFlag m := by
  refine ⟨fun h => ?_, ?_⟩
  · induction F using QuotientGroup.induction_on with
    | H x => exact exists_eq_smul_minusFlag (leadingMinor_ne_zero_of_isTransverse h)
  · rintro ⟨u, hu, -, rfl⟩
    refine ⟨u⁻¹, ?_, inv_smul_smul u _⟩
    rw [inv_smul_eq_iff, (smul_plusFlag_eq_self_iff u).2 hu]

/-- The chart gives a unitriangular matrix that moves the opposite flag to the given one. -/
theorem flagChart_spec {F : RealFlag m} (h : IsTransverse (plusFlag m) F) :
    (flagChart F : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      (∀ i, (flagChart F : Matrix (Fin m) (Fin m) ℝ) i i = 1) ∧
        flagChart F • minusFlag m = F ∧
          (flagChart F : Matrix (Fin m) (Fin m) ℝ) = flagChartMatrix F := by
  obtain ⟨u, hu, hu₁, rfl⟩ := isTransverse_plusFlag_iff.1 h
  have he : flagChart (u • minusFlag m) = u := by
    rw [flagChart, dif_pos (by
      rw [flagChartMatrix_smul_minusFlag hu hu₁]
      exact ((isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero)]
    exact Units.ext (flagChartMatrix_smul_minusFlag hu hu₁)
  rw [he]
  exact ⟨hu, hu₁, rfl, (flagChartMatrix_smul_minusFlag hu hu₁).symm⟩

/-- The chart of a translate of the opposite flag by a unitriangular matrix. -/
theorem flagChart_smul_minusFlag {u : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular)
    (hu₁ : ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1) :
    flagChart (u • minusFlag m) = u :=
  Units.ext ((flagChart_spec (isTransverse_plusFlag_iff.2 ⟨u, hu, hu₁, rfl⟩)).2.2.2.trans
    (flagChartMatrix_smul_minusFlag hu hu₁))

/-- The chart of the opposite flag is one. -/
theorem flagChart_minusFlag : flagChart (minusFlag m) = (1 : GL (Fin m) ℝ) := by
  have h := flagChart_smul_minusFlag (m := m) (u := 1) (by simp [blockTriangular_one]) (by simp)
  rwa [one_smul] at h

/-- The flags transverse to the standard flag form an open set. -/
theorem isOpen_setOf_isTransverse_plusFlag :
    IsOpen {F : RealFlag m | IsTransverse (plusFlag m) F} := by
  rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
  have h : QuotientGroup.mk ⁻¹' {F : RealFlag m | IsTransverse (plusFlag m) F} =
      ⋂ k : Fin (m + 1), {x : GL (Fin m) ℝ | leadingMinor
        ((x : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id) k (Nat.lt_succ_iff.1 k.2) ≠ 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter]
    exact ⟨fun hx k => leadingMinor_ne_zero_of_isTransverse hx _ _, fun hx =>
      isTransverse_plusFlag_iff.2 (exists_eq_smul_minusFlag fun n hn =>
        hx ⟨n, Nat.lt_succ_iff.2 hn⟩)⟩
  rw [h]
  exact isOpen_iInter_of_finite fun k => isOpen_ne_fun
    ((Units.continuous_val.matrix_submatrix _ _).matrix_submatrix _ _).matrix_det continuous_const

/-- **The chart is continuous** on the flags transverse to the standard flag. -/
theorem continuousAt_flagChart {F : RealFlag m} (h : IsTransverse (plusFlag m) F) :
    ContinuousAt flagChart F := by
  induction F using QuotientGroup.induction_on with
  | H x =>
  let φ : GL (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ := fun y =>
    (lowerFactor ((y : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev id)).submatrix Fin.rev Fin.rev
  rw [ContinuousAt, QuotientGroup.nhds_eq, tendsto_map'_iff, isInducing_coe.tendsto_nhds_iff]
  have hφ : ContinuousAt φ x := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    simp only [φ, submatrix_apply, lowerFactor_apply, leadingMinor]
    refine ContinuousAt.div₀ ?_ ?_ (leadingMinor_ne_zero_of_isTransverse h _ _)
    all_goals exact (((Units.continuous_val.matrix_submatrix Fin.rev id).matrix_submatrix
      _ _).matrix_det).continuousAt
  have heq : ∀ᶠ y in 𝓝 x, φ y = (flagChart (y : RealFlag m) : Matrix (Fin m) (Fin m) ℝ) := by
    filter_upwards [(isOpen_setOf_isTransverse_plusFlag.preimage
      QuotientGroup.continuous_mk).mem_nhds h] with y hy
    obtain ⟨u, hu, hu₁, hy'⟩ := isTransverse_plusFlag_iff.1 hy
    rw [hy', flagChart_smul_minusFlag hu hu₁]
    exact lowerFactor_of_eq_smul_minusFlag hu hu₁ hy'
  have hval := hφ.tendsto.congr' heq
  rw [heq.self_of_nhds] at hval
  exact hval

/-- Flags that tend to a translate of the opposite flag by a unitriangular matrix are eventually
such translates, by matrices that tend to this one. -/
theorem tendsto_flagChart {ι : Type*} {l : Filter ι} {F : ι → RealFlag m} {u : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular)
    (hu₁ : ∀ i, (u : Matrix (Fin m) (Fin m) ℝ) i i = 1)
    (hF : Tendsto F l (𝓝 (u • minusFlag m))) :
    Tendsto (fun i => flagChart (F i)) l (𝓝 u) ∧ ∀ᶠ i in l,
      (flagChart (F i) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      (∀ j, (flagChart (F i) : Matrix (Fin m) (Fin m) ℝ) j j = 1) ∧
        F i = flagChart (F i) • minusFlag m := by
  have h : IsTransverse (plusFlag m) (u • minusFlag m) :=
    isTransverse_plusFlag_iff.2 ⟨u, hu, hu₁, rfl⟩
  refine ⟨?_, (hF.eventually (isOpen_setOf_isTransverse_plusFlag.mem_nhds h)).mono fun i hi =>
    ⟨(flagChart_spec hi).1, (flagChart_spec hi).2.1, (flagChart_spec hi).2.2.1.symm⟩⟩
  have := (continuousAt_flagChart h).tendsto.comp hF
  rwa [flagChart_smul_minusFlag hu hu₁] at this

/-- **Continuous normalisation** of the pairs near a transverse pair. -/
theorem exists_normalisation {F G : RealFlag m} {g : GL (Fin m) ℝ} (hF : g • F = plusFlag m)
    (hG : g • G = minusFlag m) :
    ∃ N : RealFlag m × RealFlag m → GL (Fin m) ℝ, ContinuousAt N (F, G) ∧ N (F, G) = g ∧
      ∀ᶠ q in 𝓝 (F, G), N q • q.1 = plusFlag m ∧ N q • q.2 = minusFlag m := by
  set w : GL (Fin m) ℝ := revFrame
  set s : RealFlag m × RealFlag m → GL (Fin m) ℝ :=
    fun q => w⁻¹ * flagChart (w • g • q.1) * w
  set t : RealFlag m × RealFlag m → RealFlag m := fun q => (s q)⁻¹ • g • q.2
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_left revFrame_mul_self
  have hwF : w • g • (F, G).1 = minusFlag m := by
    rw [hF, ← revFrame_smul_minusFlag, smul_smul, revFrame_mul_self, one_smul]
  have hsF : s (F, G) = 1 := by
    simp only [s]
    rw [hwF, flagChart_minusFlag, mul_one, inv_mul_cancel]
  have htF : t (F, G) = minusFlag m := by simp only [t, hsF, inv_one, one_smul, hG]
  have hminus : IsTransverse (plusFlag m) (minusFlag m) := ⟨1, one_smul _ _, one_smul _ _⟩
  have hs : ContinuousAt s (F, G) := by
    have h1 : ContinuousAt (fun q : RealFlag m × RealFlag m => flagChart (w • g • q.1)) (F, G) :=
      ContinuousAt.comp' (by rw [hwF]; exact continuousAt_flagChart hminus)
        (by fun_prop : Continuous fun q : RealFlag m × RealFlag m => w • g • q.1).continuousAt
    exact (continuousAt_const.mul h1).mul continuousAt_const
  have ht : ContinuousAt t (F, G) :=
    hs.inv.smul (by fun_prop : Continuous fun q : RealFlag m × RealFlag m => g • q.2).continuousAt
  refine ⟨fun q => (flagChart (t q))⁻¹ * (s q)⁻¹ * g, ?_, ?_, ?_⟩
  · exact (((ContinuousAt.comp' (by rw [htF]; exact continuousAt_flagChart hminus) ht).inv).mul
      hs.inv).mul continuousAt_const
  · simp only [htF, hsF, flagChart_minusFlag, inv_one, one_mul]
  have h1 : ∀ᶠ q in 𝓝 (F, G), IsTransverse (plusFlag m) (w • g • q.1) :=
    (by fun_prop : Continuous fun q : RealFlag m × RealFlag m => w • g • q.1).continuousAt
      |>.eventually_mem (isOpen_setOf_isTransverse_plusFlag.mem_nhds (by rw [hwF]; exact hminus))
  have h2 : ∀ᶠ q in 𝓝 (F, G), IsTransverse (plusFlag m) (t q) :=
    ht.eventually_mem (isOpen_setOf_isTransverse_plusFlag.mem_nhds (by rw [htF]; exact hminus))
  filter_upwards [h1, h2] with q hq1 hq2
  obtain ⟨-, -, hc1, -⟩ := flagChart_spec hq1
  obtain ⟨hu, -, hc2, -⟩ := flagChart_spec hq2
  have hs1 : (s q)⁻¹ • g • q.1 = plusFlag m := by
    simp only [s]
    rw [inv_smul_eq_iff, ← revFrame_smul_minusFlag, smul_smul,
      show w⁻¹ * flagChart (w • g • q.1) * w * revFrame = w⁻¹ * flagChart (w • g • q.1) by
        rw [mul_assoc, revFrame_mul_self, mul_one], mul_smul, hc1, inv_smul_smul]
  refine ⟨?_, ?_⟩
  · rw [mul_smul, mul_smul, hs1, inv_smul_eq_iff, (smul_plusFlag_eq_self_iff _).2 hu]
  · rw [mul_smul, mul_smul, inv_smul_eq_iff, hc2]

/-! ### Positive tuples -/

/-- The flags `g F₀, g F₁, …` of the definition of positivity, from the translates. -/
theorem isPositiveTuple_of_prefix {n : ℕ} {F : Fin n → RealFlag m} (g : GL (Fin m) ℝ)
    (P : ℕ → GL (Fin m) ℝ) (hP : P 0 = 1)
    (hu : ∀ k, IsTotallyPositiveUnipotent ((P k)⁻¹ * P (k + 1)))
    (hF : ∀ k : Fin n, g • F k =
      if (k : ℕ) = 0 then plusFlag m else P (k - 1) • minusFlag m) : IsPositiveTuple F := by
  refine ⟨g, fun k => (P k)⁻¹ * P (k + 1), hu, fun k => ?_⟩
  have h : ∀ j, ((List.range j).map fun k => (P k)⁻¹ * P (k + 1)).prod = P j := by
    intro j
    induction j with
    | zero => simp [hP]
    | succ j ih => simp [List.range_succ, ih]
  rw [hF k]
  simp only [h]

/-- Products of totally positive unitriangular matrices are upper unitriangular. -/
theorem isUpperTriangular_prod {u : ℕ → GL (Fin m) ℝ}
    (hu : ∀ k, IsTotallyPositiveUnipotent (u k)) (j : ℕ) :
    (((List.range j).map u).prod : GL (Fin m) ℝ).val.IsUpperTriangular ∧
      ∀ i, (((List.range j).map u).prod : GL (Fin m) ℝ).val i i = 1 := by
  induction j with
  | zero => simp [blockTriangular_one, IsUpperTriangular]
  | succ j ih =>
    rw [List.prod_range_succ, Units.val_mul]
    exact ⟨ih.1.mul (hu j).2.1, fun i => by
      rw [mul_apply_self_of_isUpperTriangular ih.1 (hu j).2.1, ih.2, (hu j).1, one_mul]⟩

/-- Positive minors at all allowed places: an open condition on matrices. -/
theorem isOpen_setOf_minors_pos :
    IsOpen {A : Matrix (Fin m) (Fin m) ℝ | ∀ (k : Fin (m + 1)) (r c : Fin k → Fin m),
      StrictMono r → StrictMono c →
      (∃ B : Matrix (Fin m) (Fin m) ℝ, B.IsUpperTriangular ∧ (B.submatrix r c).det ≠ 0) →
        0 < (A.submatrix r c).det} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun r =>
    isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (continuous_id.matrix_submatrix r c).matrix_det

/-- Total positivity is stable near a totally positive matrix, among unitriangular matrices. -/
theorem eventually_isTotallyPositiveUnipotent {X : Type*} [TopologicalSpace X] {x : X}
    {f : X → GL (Fin m) ℝ} (hf : ContinuousAt f x) (hx : IsTotallyPositiveUnipotent (f x))
    (hU : ∀ᶠ y in 𝓝 x, (f y : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular ∧
      ∀ i, (f y : Matrix (Fin m) (Fin m) ℝ) i i = 1) :
    ∀ᶠ y in 𝓝 x, IsTotallyPositiveUnipotent (f y) := by
  filter_upwards [hU, (Units.continuous_val.continuousAt.comp hf).eventually_mem
    (isOpen_setOf_minors_pos.mem_nhds fun k r c hr hc hB => hx.2.2 k r c hr hc hB)] with y hy hy'
  refine ⟨hy.2, hy.1, fun k r c hr hc hB => ?_⟩
  have hk : k ≤ m := by simpa using Fintype.card_le_of_injective r hr.injective
  exact hy' ⟨k, Nat.lt_succ_iff.2 hk⟩ r c hr hc hB

/-- **Positivity is open.** -/
theorem isOpen_setOf_isPositiveTuple (n : ℕ) :
    IsOpen {F : Fin n → RealFlag m | IsPositiveTuple F} := by
  refine isOpen_iff_mem_nhds.2 fun F hF => ?_
  obtain ⟨g, u, hu, hFk⟩ := hF
  obtain hn | hn := lt_or_ge n 2
  · refine univ_mem' fun F' => ?_
    obtain ⟨x, hx⟩ : ∃ x : GL (Fin m) ℝ, ∀ k : Fin n, F' k = (x : RealFlag m) := by
      rcases n with _ | n
      · exact ⟨1, fun k => k.elim0⟩
      · obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (F' 0)
        refine ⟨x, fun k => ?_⟩
        rw [show k = 0 from Fin.ext (by simp; omega), hx]
    refine ⟨x⁻¹, u, hu, fun k => ?_⟩
    rw [if_pos (by omega), hx, smul_mk, inv_mul_cancel]
    rfl
  set k₀ : Fin n := ⟨0, by omega⟩
  set k₁ : Fin n := ⟨1, by omega⟩
  have h0 : g • F k₀ = plusFlag m := by rw [hFk, if_pos rfl]
  have h1 : g • F k₁ = minusFlag m := by
    rw [hFk, if_neg one_ne_zero]
    exact one_smul _ _
  obtain ⟨N, hN, hNF, hev⟩ := exists_normalisation h0 h1
  have hpair : Continuous fun F' : Fin n → RealFlag m => (F' k₀, F' k₁) :=
    (continuous_apply k₀).prodMk (continuous_apply k₁)
  set N' : (Fin n → RealFlag m) → GL (Fin m) ℝ := fun F' => N (F' k₀, F' k₁)
  have hN' : ContinuousAt N' F :=
    ContinuousAt.comp' (f := fun F' : Fin n → RealFlag m => (F' k₀, F' k₁)) hN
    hpair.continuousAt
  set prod : ℕ → GL (Fin m) ℝ := fun j => ((List.range j).map u).prod
  set P : (Fin n → RealFlag m) → ℕ → GL (Fin m) ℝ := fun F' j =>
    if h : j + 1 < n then flagChart (N' F' • F' ⟨j + 1, h⟩)
    else flagChart (N' F' • F' ⟨n - 1, by omega⟩) * ((prod (n - 2))⁻¹ * prod j)
  have hchart : ∀ k : Fin n, (k : ℕ) ≠ 0 → N' F • F k = prod (k - 1) • minusFlag m ∧
      IsTransverse (plusFlag m) (N' F • F k) ∧ flagChart (N' F • F k) = prod (k - 1) := by
    intro k hk
    have e : N' F • F k = prod (k - 1) • minusFlag m := by
      simp only [N', hNF]
      rw [hFk, if_neg hk]
    obtain ⟨hp1, hp2⟩ := isUpperTriangular_prod hu ((k : ℕ) - 1)
    exact ⟨e, e ▸ isTransverse_plusFlag_iff.2 ⟨_, hp1, hp2, rfl⟩,
      e ▸ flagChart_smul_minusFlag hp1 hp2⟩
  have hPF : ∀ j, P F j = prod j := by
    intro j
    simp only [P]
    split_ifs with h
    · simpa using (hchart ⟨j + 1, h⟩ (Nat.succ_ne_zero j)).2.2
    · rw [(hchart ⟨n - 1, by omega⟩ (by simp; omega)).2.2, show n - 1 - 1 = n - 2 by omega,
        mul_inv_cancel_left]
  have hPc : ∀ j, ContinuousAt (fun F' => P F' j) F := by
    intro j
    have hc : ∀ k : Fin n, (k : ℕ) ≠ 0 →
        ContinuousAt (fun F' => flagChart (N' F' • F' k)) F := fun k hk =>
      ContinuousAt.comp' (g := flagChart) (f := fun F' => N' F' • F' k)
        (continuousAt_flagChart (hchart k hk).2.1) (hN'.smul (continuous_apply k).continuousAt)
    simp only [P]
    split_ifs with h
    · exact hc _ (Nat.succ_ne_zero j)
    · exact (hc _ (by simp; omega)).mul continuousAt_const
  have htr : ∀ᶠ F' in 𝓝 F, ∀ k : Fin n, (k : ℕ) ≠ 0 →
      IsTransverse (plusFlag m) (N' F' • F' k) :=
    eventually_all.2 fun k => by
      rcases eq_or_ne (k : ℕ) 0 with hk | hk
      · exact Eventually.of_forall fun _ h => absurd hk h
      · exact ((hN'.smul (continuous_apply k).continuousAt).eventually_mem
          (isOpen_setOf_isTransverse_plusFlag.mem_nhds (hchart k hk).2.1)).mono fun F' h _ => h
  have hnorm := hpair.continuousAt.eventually hev
  have hTP : ∀ᶠ F' in 𝓝 F, ∀ j < n - 2,
      IsTotallyPositiveUnipotent ((P F' j)⁻¹ * P F' (j + 1)) := by
    refine (Set.finite_Iio (n - 2)).eventually_all.2 fun j (hj : j < n - 2) => ?_
    have e : (P F j)⁻¹ * P F (j + 1) = u j := by
      rw [hPF, hPF, show prod (j + 1) = prod j * u j by simp [prod, List.range_succ],
        inv_mul_cancel_left]
    refine eventually_isTotallyPositiveUnipotent ((hPc j).inv.mul (hPc (j + 1))) (e ▸ hu j) ?_
    filter_upwards [htr] with F' hF'
    simp only [P, dif_pos (show j + 1 < n by omega), dif_pos (show j + 1 + 1 < n by omega)]
    obtain ⟨ha, ha1, -, -⟩ := flagChart_spec (hF' ⟨j + 1, by omega⟩ (Nat.succ_ne_zero j))
    obtain ⟨hb, hb1, -, -⟩ := flagChart_spec (hF' ⟨j + 1 + 1, by omega⟩ (Nat.succ_ne_zero _))
    set a := flagChart (N' F' • F' ⟨j + 1, by omega⟩)
    have hai : ((a⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).IsUpperTriangular :=
      inv_mem (show a ∈ _root_.HigherTeichmuller.borelUpper m ℝ from ha)
    refine ⟨by rw [Units.val_mul]; exact hai.mul hb, fun i => ?_⟩
    rw [Units.val_mul, mul_apply_self_of_isUpperTriangular hai hb, hb1, mul_one]
    have := mul_apply_self_of_isUpperTriangular hai ha i
    rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq, ha1, mul_one,
      eq_comm] at this
  filter_upwards [hnorm, htr, hTP] with F' hnorm hF' hTP
  refine isPositiveTuple_of_prefix (N' F') (P F') ?_ (fun j => ?_) fun k => ?_
  · simp only [P, dif_pos (show 0 + 1 < n by omega)]
    rw [show (⟨0 + 1, _⟩ : Fin n) = k₁ from rfl, hnorm.2, flagChart_minusFlag]
  · rcases lt_or_ge j (n - 2) with hj | hj
    · exact hTP j hj
    · have e : ∀ i, n - 2 ≤ i → P F' i =
          flagChart (N' F' • F' ⟨n - 1, by omega⟩) * ((prod (n - 2))⁻¹ * prod i) := fun i hi => by
        simp only [P]
        split_ifs with h
        · obtain rfl : i = n - 2 := by omega
          rw [inv_mul_cancel, mul_one]
          exact congrArg flagChart (congrArg _ (congrArg F' (Fin.ext (by simp; omega))))
        · rfl
      rw [e j hj, e (j + 1) (by omega), show prod (j + 1) = prod j * u j by
        simp [prod, List.range_succ]]
      simpa [mul_assoc] using hu j
  · rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · rw [if_pos hk, show k = k₀ from Fin.ext hk]
      exact hnorm.1
    · rw [if_neg hk]
      simp only [P, dif_pos (show (k : ℕ) - 1 + 1 < n by omega)]
      obtain ⟨-, -, hc, -⟩ := flagChart_spec (hF' k hk)
      rw [show (⟨(k : ℕ) - 1 + 1, _⟩ : Fin n) = k from Fin.ext (by simp; omega), hc]

end GarsideBaxter.HigherTeichmuller
