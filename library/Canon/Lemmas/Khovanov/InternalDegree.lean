import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The internal degree under merges and splits

The two degrees of the rank two algebra and of its tensor powers: spanning monomials, the
direct sum decomposition, and the fall of the degree by one under a merge or a split.
-/

namespace Khovanov

open scoped TensorProduct

variable (R : Type*) [CommRing R]

/-- `v₊ = 1` has internal degree `1`, over any commutative ring. -/
theorem one_mem_grading_one : (1 : DualNumber R) ∈ grading R 1 := by
  simp [grading, Submodule.mem_span_singleton_self]

/-- `v₋ = ε` has internal degree `-1`, over any commutative ring. -/
theorem eps_mem_grading_neg_one : (DualNumber.eps : DualNumber R) ∈ grading R (-1) := by
  simp [grading, Submodule.mem_span_singleton_self]

/-- Degree `1` of `A` is the line spanned by `v₊ = 1`. -/
theorem grading_one : grading R 1 = Submodule.span R {(1 : DualNumber R)} := by
  simp [grading]

/-- Degree `-1` of `A` is the line spanned by `v₋ = ε`. -/
theorem grading_neg_one : grading R (-1) = Submodule.span R {(DualNumber.eps : DualNumber R)} := by
  simp [grading]

/-- The internal grading of `A` vanishes in every degree other than `1` and `-1`. -/
theorem grading_eq_bot {j : ℤ} (h₁ : j ≠ 1) (h₂ : j ≠ -1) : grading R j = ⊥ := by
  simp [grading, h₁, h₂]

/-- The internal grading `p` is an internal `ℤ`-grading of `A = DualNumber R`: `A` is the
internal direct sum of its degrees. -/
theorem grading_isInternal : DirectSum.IsInternal (grading R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hdisj : Disjoint (grading R 1) (grading R (-1)) := by
    rw [Submodule.disjoint_def, grading_one, grading_neg_one]
    intro a h₁ h₂
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h₁
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h₂
    have h := congrArg TrivSqZeroExt.fst hs
    simp only [TrivSqZeroExt.fst_smul, DualNumber.fst_eps, TrivSqZeroExt.fst_one, smul_eq_mul,
      mul_zero, mul_one] at h
    simp [← h]
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi₁ : i = 1
    · subst hi₁
      refine hdisj.mono_right (iSup₂_le fun j hj => ?_)
      by_cases hj' : j = -1
      · rw [hj']
      · rw [grading_eq_bot R hj hj']
        exact bot_le
    · by_cases hi₂ : i = -1
      · subst hi₂
        refine hdisj.symm.mono_right (iSup₂_le fun j hj => ?_)
        by_cases hj' : j = 1
        · rw [hj']
        · rw [grading_eq_bot R hj' hj]
          exact bot_le
      · rw [grading_eq_bot R hi₁ hi₂]
        exact disjoint_bot_left
  · rw [eq_top_iff]
    intro a _
    have ha : a = a.fst • (1 : DualNumber R) + a.snd • DualNumber.eps := by
      ext <;> simp
    rw [ha]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (one_mem_grading_one R)))
      (Submodule.mem_iSup_of_mem (-1) (Submodule.smul_mem _ _ (eps_mem_grading_neg_one R)))

/-- The internal grading `p` of `A = DualNumber R` is a direct-sum decomposition of `A`. -/
theorem nonempty_decomposition_grading : Nonempty (DirectSum.Decomposition (grading R)) :=
  ⟨(grading_isInternal R).chooseDecomposition⟩

/-- The two units of `ℤ`, the signs `±1` of the monomials below, are distinct. -/
theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by
  decide

/-- Degree `j` of `A^{⊗ι}` is spanned by the monomials `⨂ᵢ v_{s i}` (`v₊ = 1`, `v₋ = ε`) with
`s : ι → {±1}` and `∑ᵢ s i = j`, i.e. (number of `1`'s) − (number of `ε`'s) `= j`. -/
theorem tensorGrading_eq_span_monomials (ι : Type*) [Fintype ι] (j : ℤ) :
    tensorGrading R ι j = Submodule.span R {t | ∃ s : ι → ℤˣ, ∑ i, (s i : ℤ) = j ∧
      t = ⨂ₜ[R] i, if s i = 1 then (1 : DualNumber R) else DualNumber.eps} := by
  apply le_antisymm
  · rw [tensorGrading, Submodule.span_le]
    rintro t ⟨w, d, hw, hd, rfl⟩
    by_cases h : ∀ i, d i = 1 ∨ d i = -1
    · have hc : ∀ i, ∃ c : R,
          w i = c • (if d i = 1 then (1 : DualNumber R) else DualNumber.eps) := by
        intro i
        rcases h i with hi | hi
        · have hwi := hw i
          rw [hi, grading_one] at hwi
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hwi
          exact ⟨c, by simp [hi, hc]⟩
        · have hwi := hw i
          rw [hi, grading_neg_one] at hwi
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hwi
          exact ⟨c, by simp [hi, hc]⟩
      choose c hc using hc
      let s : ι → ℤˣ := fun i => if d i = 1 then 1 else -1
      have hs : ∀ i, (s i : ℤ) = d i := by
        intro i
        rcases h i with hi | hi <;> simp [s, hi]
      have hv : ∀ i, (if d i = 1 then (1 : DualNumber R) else DualNumber.eps) =
          if s i = 1 then (1 : DualNumber R) else DualNumber.eps := by
        intro i
        rcases h i with hi | hi <;> simp [s, hi]
      have hw' : w = fun i => c i • (if s i = 1 then (1 : DualNumber R) else DualNumber.eps) :=
        funext fun i => (hc i).trans (by rw [hv i])
      rw [hw', MultilinearMap.map_smul_univ]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩)
      simpa only [hs] using hd
    · simp only [not_forall, not_or] at h
      obtain ⟨i, h₁, h₂⟩ := h
      have hwi : w i = 0 := by
        have := hw i
        rwa [grading_eq_bot R h₁ h₂, Submodule.mem_bot] at this
      rw [SetLike.mem_coe, MultilinearMap.map_coord_zero _ i hwi]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro t ⟨s, hs, rfl⟩
    refine Submodule.subset_span ⟨_, fun i => (s i : ℤ), fun i => ?_, hs, rfl⟩
    rcases Int.units_eq_one_or (s i) with h | h
    · simpa [h] using one_mem_grading_one R
    · simpa [h, neg_one_ne_one_units] using eps_mem_grading_neg_one R

/-- The basis `(v₊, v₋) = (1, ε)` of `A = DualNumber R`, indexed by `Fin 2`. -/
noncomputable def dualNumberBasis : Module.Basis (Fin 2) R (DualNumber R) :=
  Module.Basis.finTwoProd R

/-- The signed count of a monomial: `+1` for each factor `v₊ = 1`, `-1` for each `v₋ = ε`. -/
def signOfIndex (x : Fin 2) : ℤ := if x = 0 then 1 else -1

/-- Degree `j` of `A^{⊗ι}` is spanned by the basis tensors `⨂ᵢ b (p i)` of the basis `(1, ε)`
whose signed count is `j`. -/
theorem tensorGrading_eq_span_basis (ι : Type*) [Fintype ι] (j : ℤ) :
    tensorGrading R ι j = Submodule.span R
      (Basis.piTensorProduct (fun _ : ι => dualNumberBasis R) ''
        {p | ∑ i, signOfIndex (p i) = j}) := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hb0 : dualNumberBasis R 0 = 1 := Module.Basis.finTwoProd_zero R
  have hb1 : dualNumberBasis R 1 = DualNumber.eps := Module.Basis.finTwoProd_one R
  rw [tensorGrading_eq_span_monomials]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, Basis.piTensorProduct_apply]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun i => if s i = 1 then 0 else 1, ?_, ?_⟩
    · rw [← hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, signOfIndex]
    · congr 1
      funext i
      by_cases h : s i = 1 <;> simp [h, hb0, hb1]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun i => if p i = 0 then 1 else -1, ?_, ?_⟩
    · rw [← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases h01 (p i) with h | h <;> simp [h, signOfIndex]
    · congr 1
      funext i
      rcases h01 (p i) with h | h <;> simp [h, hb0, hb1]

/-- The degrees `tensorGrading R ι j` form an internal direct-sum decomposition of `A^{⊗ι}`. -/
theorem tensorGrading_isInternal (ι : Type*) [Fintype ι] :
    DirectSum.IsInternal (tensorGrading R ι) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  set B := Basis.piTensorProduct (fun _ : ι => dualNumberBasis R)
  have hT : tensorGrading R ι =
      fun j => Submodule.span R (B '' {p | ∑ i, signOfIndex (p i) = j}) :=
    funext (tensorGrading_eq_span_basis R ι)
  rw [hT]
  refine ⟨fun j => ?_, ?_⟩
  · rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
    refine B.linearIndependent.disjoint_span_image (Set.disjoint_left.2 ?_)
    intro p hp hp'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨k, hk, hpk⟩ := hp'
    exact hk (hpk.symm.trans hp)
  · rw [← Submodule.span_iUnion, ← Set.image_iUnion, eq_top_iff, ← B.span_eq, ← Set.image_univ]
    refine Submodule.span_mono (Set.image_mono fun p _ => ?_)
    exact Set.mem_iUnion.2 ⟨_, rfl⟩

/-- The degrees `tensorGrading R ι j` of `A^{⊗ι}` form a direct-sum decomposition. -/
theorem nonempty_decomposition_tensorGrading (ι : Type*) [Fintype ι] :
    Nonempty (DirectSum.Decomposition (tensorGrading R ι)) :=
  ⟨(tensorGrading_isInternal R ι).chooseDecomposition⟩

/-- The multiplication `m : A ⊗ A → A` (`⨂ᵢ wᵢ ↦ w₀ w₁` on `A^{⊗2}`) sends degree `j` into
degree `j - 1`: `p(m(v)) = p(v) - 1`. -/
theorem map_mul_tensorGrading_le (j : ℤ) :
    (tensorGrading R (Fin 2) j).map
        (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 2) (DualNumber R))) ≤
      grading R (j - 1) := by
  rw [tensorGrading_eq_span_monomials, Submodule.map_span_le]
  rintro t ⟨s, hs, rfl⟩
  rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, ← hs,
    Fin.sum_univ_two]
  rcases Int.units_eq_one_or (s 0) with h₀ | h₀ <;>
    rcases Int.units_eq_one_or (s 1) with h₁ | h₁ <;>
    simp [h₀, h₁, grading, Submodule.mem_span_singleton_self]

/-- The product of homogeneous elements of degrees `a` and `b` of `A` has degree `a + b - 1`. -/
theorem mul_mem_grading {x y : DualNumber R} {a b : ℤ} (hx : x ∈ grading R a)
    (hy : y ∈ grading R b) : x * y ∈ grading R (a + b - 1) := by
  by_cases ha : a = 1 ∨ a = -1
  · by_cases hb : b = 1 ∨ b = -1
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [grading_one, grading_neg_one] at hx hy <;>
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx <;>
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy <;>
        rw [smul_mul_smul_comm] <;> refine Submodule.smul_mem _ _ ?_
      · simpa using one_mem_grading_one R
      · simpa using eps_mem_grading_neg_one R
      · simpa using eps_mem_grading_neg_one R
      · rw [DualNumber.eps_mul_eps]
        exact Submodule.zero_mem _
    · simp only [not_or] at hb
      rw [grading_eq_bot R hb.1 hb.2, Submodule.mem_bot] at hy
      rw [hy, mul_zero]
      exact Submodule.zero_mem _
  · simp only [not_or] at ha
    rw [grading_eq_bot R ha.1 ha.2, Submodule.mem_bot] at hx
    rw [hx, zero_mul]
    exact Submodule.zero_mem _

/-- A product of `n` homogeneous elements of `A` of degrees `dᵢ` has degree `∑ dᵢ - (n - 1)`. -/
theorem prod_mem_grading {ι : Type*} (F : Finset ι) (w : ι → DualNumber R) (d : ι → ℤ)
    (hw : ∀ i ∈ F, w i ∈ grading R (d i)) :
    ∏ i ∈ F, w i ∈ grading R (∑ i ∈ F, d i - ((F.card : ℤ) - 1)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using one_mem_grading_one R
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h := mul_mem_grading R (hw a (Finset.mem_insert_self a F))
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))
    convert h using 2
    push_cast
    ring

/-- The merge map along `f : ι → κ` on a pure tensor: `⨂ᵢ wᵢ ↦ ⨂ₖ ∏_{f i = k} wᵢ`. -/
theorem mulAlong_tprod_w {ι κ : Type*} [Fintype ι] [DecidableEq κ] (f : ι → κ)
    (w : ι → DualNumber R) :
    mulAlong R f (⨂ₜ[R] i, w i) = ⨂ₜ[R] k, ∏ i ∈ Finset.univ.filter (fun i => f i = k), w i := by
  rw [mulAlong, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]
  simp only [AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext k
  rw [Finset.prod_apply, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [MonoidHom.mulSingle_apply, Pi.mulSingle_apply, eq_comm]

/-- The merge map along any `f : ι → κ` sends degree `j` of `A^{⊗ι}` into degree
`j - |ι| + |κ|` of `A^{⊗κ}`. -/
theorem map_mulAlong_tensorGrading_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (j : ℤ) :
    (tensorGrading R ι j).map (mulAlong R f) ≤
      tensorGrading R κ (j - Fintype.card ι + Fintype.card κ) := by
  rw [tensorGrading, Submodule.map_span_le]
  rintro _ ⟨w, d, hw, hd, rfl⟩
  rw [mulAlong_tprod_w]
  refine Submodule.subset_span ⟨_, fun k => ∑ i ∈ Finset.univ.filter (fun i => f i = k), d i -
    (((Finset.univ.filter (fun i => f i = k)).card : ℤ) - 1),
    fun k => prod_mem_grading R _ w d fun i _ => hw i, ?_, rfl⟩
  have hcard : ∑ k, (((Finset.univ.filter (fun i => f i = k)).card : ℕ) : ℤ) =
      Fintype.card ι := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      Finset.card_univ]
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, hd, Finset.sum_sub_distrib, hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The merge map of a saddle (along `f : ι → κ` with `|ι| = |κ| + 1`) lowers the degree by one:
`p(S_e(v)) = p(v) - 1`. -/
theorem map_mulAlong_tensorGrading_le_sub_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (f : ι → κ) (hcard : Fintype.card ι = Fintype.card κ + 1) (j : ℤ) :
    (tensorGrading R ι j).map (mulAlong R f) ≤ tensorGrading R κ (j - 1) := by
  have h := map_mulAlong_tensorGrading_le R f j
  rwa [hcard, Nat.cast_add, Nat.cast_one, show j - (↑(Fintype.card κ) + 1) + ↑(Fintype.card κ) =
    j - 1 by ring] at h

/-- The slotwise product on `A^{⊗κ}` sends degrees `a` and `b` into degree `a + b - |κ|`. -/
theorem mul_mem_tensorGrading_w {κ : Type*} [Fintype κ] {a b : ℤ}
    {x y : ⨂[R] _ : κ, DualNumber R} (hx : x ∈ tensorGrading R κ a)
    (hy : y ∈ tensorGrading R κ b) :
    PiTensorProduct.mul x y ∈ tensorGrading R κ (a + b - Fintype.card κ) := by
  unfold tensorGrading at hx hy
  refine (Submodule.span_le (p := (tensorGrading R κ (a + b - Fintype.card κ)).comap
    (PiTensorProduct.mul.flip y))).2 ?_ hx
  rintro _ ⟨w, d, hw, hd, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply]
  refine (Submodule.span_le (p := (tensorGrading R κ (a + b - Fintype.card κ)).comap
    (PiTensorProduct.mul (⨂ₜ[R] i, w i)))).2 ?_ hy
  rintro _ ⟨w', d', hw', hd', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, PiTensorProduct.mul_tprod_tprod]
  refine Submodule.subset_span ⟨w * w', fun k => d k + d' k - 1,
    fun k => mul_mem_grading R (hw k) (hw' k), ?_, rfl⟩
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hd, hd']

/-- The element `1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` (`x` in the slot `k`) of `A^{⊗κ}`, for `x` of degree `d`,
has degree `d + |κ| - 1`. -/
theorem singleAlgHom_mem_tensorGrading_w {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ)
    {x : DualNumber R} {d : ℤ} (hx : x ∈ grading R d) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) k x ∈
      tensorGrading R κ (d + Fintype.card κ - 1) := by
  rw [PiTensorProduct.singleAlgHom_apply]
  refine Submodule.subset_span ⟨_, fun k' => if k' = k then d else 1, fun k' => ?_, ?_, rfl⟩
  · by_cases h : k' = k
    · subst h
      simpa using hx
    · simpa [h, MonoidHom.mulSingle_apply, Pi.mulSingle_apply] using one_mem_grading_one R
  · have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨k⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl]
    have he : ∑ x ∈ Finset.univ.erase k, (if x = k then d else 1) =
        ((Fintype.card κ - 1 : ℕ) : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)]
      simp [Finset.card_erase_of_mem]
    rw [he]
    omega

/-- `Δ(1) = 1 ⊗ ε + ε ⊗ 1`. -/
theorem comul_one : comul R 1 =
    (1 : DualNumber R) ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ (1 : DualNumber R) := by
  simp [comul]

/-- `Δ(ε) = ε ⊗ ε`. -/
theorem comul_eps : comul R DualNumber.eps =
    (DualNumber.eps : DualNumber R) ⊗ₜ (DualNumber.eps : DualNumber R) := by
  simp [comul]

/-- The comultiplication `Δ : A → A ⊗ A` sends degree `j` into degree `j - 1` of `A ⊗ A`, the
span of the tensors `x ⊗ y` with `x`, `y` homogeneous and `p(x) + p(y) = j - 1`. -/
theorem comul_mem_of_mem_grading {j : ℤ} {a : DualNumber R} (ha : a ∈ grading R j) :
    comul R a ∈ Submodule.span R {t : DualNumber R ⊗[R] DualNumber R | ∃ (x y : DualNumber R)
      (d e : ℤ), x ∈ grading R d ∧ y ∈ grading R e ∧ d + e = j - 1 ∧ t = x ⊗ₜ y} := by
  by_cases h₁ : j = 1
  · subst h₁
    rw [grading_one] at ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_smul, comul_one]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ?_)
      (Submodule.subset_span ?_))
    · exact ⟨1, DualNumber.eps, 1, -1, one_mem_grading_one R, eps_mem_grading_neg_one R,
        by norm_num, rfl⟩
    · exact ⟨DualNumber.eps, 1, -1, 1, eps_mem_grading_neg_one R, one_mem_grading_one R,
        by norm_num, rfl⟩
  · by_cases h₂ : j = -1
    · subst h₂
      rw [grading_neg_one] at ha
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [map_smul, comul_eps]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨DualNumber.eps, DualNumber.eps, -1,
        -1, eps_mem_grading_neg_one R, eps_mem_grading_neg_one R, by norm_num, rfl⟩)
    · rw [grading_eq_bot R h₁ h₂, Submodule.mem_bot] at ha
      rw [ha, map_zero]
      exact Submodule.zero_mem _

/-- The split map of a saddle (along `f : κ → ι` with a section `σ` and `|κ| = |ι| + 1`) lowers
the degree by one: `p(S_e(v)) = p(v) - 1`. -/
theorem map_comulAlong_tensorGrading_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : κ → ι) (σ : ι → κ) (hcard : Fintype.card κ = Fintype.card ι + 1) (j : ℤ) :
    (tensorGrading R ι j).map (comulAlong R f σ) ≤ tensorGrading R κ (j - 1) := by
  rintro _ ⟨t, ht, rfl⟩
  have hm := map_mulAlong_tensorGrading_le R σ j ⟨t, ht, rfl⟩
  have key : ∀ e, e ∈ tensorGrading R κ (Fintype.card κ - 2) →
      PiTensorProduct.mul e (mulAlong R σ t) ∈ tensorGrading R κ (j - 1) := fun e he => by
    have h := mul_mem_tensorGrading_w R he hm
    convert h using 2
    omega
  rw [comulAlong, LinearMap.comp_apply]
  refine key _ (Submodule.sum_mem _ fun k _ => ?_)
  rw [comul_one, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply]
  refine Submodule.add_mem _ ?_ ?_
  · have h := mul_mem_tensorGrading_w R
      (singleAlgHom_mem_tensorGrading_w R (σ (f k)) (one_mem_grading_one R))
      (singleAlgHom_mem_tensorGrading_w R k (eps_mem_grading_neg_one R))
    convert h using 2
    ring
  · have h := mul_mem_tensorGrading_w R
      (singleAlgHom_mem_tensorGrading_w R (σ (f k)) (eps_mem_grading_neg_one R))
      (singleAlgHom_mem_tensorGrading_w R k (one_mem_grading_one R))
    convert h using 2
    ring

end Khovanov
