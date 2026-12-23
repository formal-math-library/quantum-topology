/-
The classical Yang-Baxter equation of the standard r-matrix.
-/
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lie.StandardRMatrix

/-!
# The standard r-matrix solves the classical Yang-Baxter equation

When the Lie algebra is the sum of the spans `𝔫₊`, `𝔫₋` of the positive and negative root vectors
and of an abelian subalgebra `H`, and an invariant form is zero on `𝔫₊`, on `𝔫₋` and between
them and `H`, the operator of the standard r-matrix is `0` on `𝔫₊`, `1` on `𝔫₋` and `½` on `H`.
It satisfies the Cayley equations, so the tensor solves the classical Yang-Baxter equation.

## Main results

* `LieSubalgebra.IsStandardRMatrix.isClassicalYangBaxter`: the equation.
* `LieSubalgebra.IsStandardRMatrix.lie_add_comm`: the symmetric part is invariant.
-/

open TensorProduct

noncomputable section

namespace LieSubalgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual K H}

/-- The span of the positive root vectors is closed under the bracket. -/
theorem lie_mem_positiveRootSpan {x y : L} (hx : x ∈ H.positiveRootSpan α)
    (hy : y ∈ H.positiveRootSpan α) : ⁅x, y⁆ ∈ H.positiveRootSpan α := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add b b' _ _ hb hb' => rw [lie_add]; exact add_mem hb hb'
    | smul t b _ hb => rw [lie_smul]; exact Submodule.smul_mem _ t hb
    | mem b hb =>
      obtain ⟨c, hc, ha⟩ := ha
      obtain ⟨d, -, hb⟩ := hb
      refine Submodule.subset_span ⟨c + d, fun e => hc ?_, fun h => ?_⟩
      · funext i
        have := congrFun e i
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        omega
      · rw [leibniz_lie, ha h, hb h, smul_lie, lie_smul, ← add_smul, ← Finset.sum_add_distrib]
        simp [add_smul]

/-- The subalgebra keeps the span of the positive root vectors. -/
theorem lie_coe_mem_positiveRootSpan (h : H) {x : L} (hx : x ∈ H.positiveRootSpan α) :
    ⁅x, (h : L)⁆ ∈ H.positiveRootSpan α := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨c, hc, hb⟩ := ha
    rw [← lie_skew, hb h]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, hb⟩))

variable [FiniteDimensional K L] {κ : LinearMap.BilinForm K L} {r : L ⊗[K] L}

/-- The symmetric part of the standard r-matrix of an invariant form is invariant. -/
theorem IsStandardRMatrix.lie_add_comm (hr : H.IsStandardRMatrix κ α r) (hB : κ.Nondegenerate)
    (hinv : κ.lieInvariant L) (x : L) :
    ⁅x, r + TensorProduct.comm K L L r⁆ = 0 := by
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hB).bijective
  rw [hr.1]
  refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective
    (LinearMap.ext fun z => ?_)
  have key : ∀ s : L ⊗[K] L, κ.tensorOperator ⁅x, s⁆ z =
      ⁅x, κ.tensorOperator s z⁆ - κ.tensorOperator s ⁅x, z⁆ := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h1 : κ ⁅x, a⁆ z = -κ a ⁅x, z⁆ := hinv x a z
      simp [TensorProduct.LieModule.lie_tmul_right, h1]
      abel
    | add a b ha hb => simp only [lie_add, map_add, LinearMap.add_apply, ha, hb]; abel
  simp [key, LinearMap.BilinForm.tensorOperator_casimirTensor hbij]

/-- **The standard r-matrix solves the classical Yang-Baxter equation.** -/
theorem IsStandardRMatrix.isClassicalYangBaxter (hr : H.IsStandardRMatrix κ α r)
    (hB : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L)
    (habel : ∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0)
    (hspan : ∀ x, ∃ p ∈ H.positiveRootSpan α, ∃ m ∈ H.positiveRootSpan (-α), ∃ h : H,
      x = p + m + (h : L))
    (hPP : ∀ x ∈ H.positiveRootSpan α, ∀ y ∈ H.positiveRootSpan α, κ x y = 0)
    (hNN : ∀ x ∈ H.positiveRootSpan (-α), ∀ y ∈ H.positiveRootSpan (-α), κ x y = 0)
    (hPH : ∀ x ∈ H.positiveRootSpan α, ∀ h : H, κ x h = 0)
    (hNH : ∀ x ∈ H.positiveRootSpan (-α), ∀ h : H, κ x h = 0) :
    LieAlgebra.IsClassicalYangBaxter K r := by
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hB).bijective
  obtain ⟨z, hz⟩ := hr.2
  have : FiniteDimensional K H := inferInstanceAs (Module.Finite K H.toSubmodule)
  set t : L ⊗[K] L := TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
    (LieAlgebra.casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) with ht
  set F := κ.tensorOperator r with hF
  have hsplit : F = (2 : K)⁻¹ • κ.tensorOperator t + κ.tensorOperator
      (TensorProduct.map (H.positiveRootSpan α).subtype (H.positiveRootSpan (-α)).subtype z) := by
    rw [hz, map_sub, map_smul, hF]
    abel
  have hzval : ∀ x, (∀ p ∈ H.positiveRootSpan α, κ p x = 0) → κ.tensorOperator
      (TensorProduct.map (H.positiveRootSpan α).subtype (H.positiveRootSpan (-α)).subtype z) x =
          0 :=
    fun x hx => by
    clear hz hsplit
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hx a.1 a.2]
    | add a b ha hb => simp [ha, hb]
  have hzmem : ∀ x, κ.tensorOperator (TensorProduct.map (H.positiveRootSpan α).subtype
      (H.positiveRootSpan (-α)).subtype z) x ∈ H.positiveRootSpan (-α) := fun x => by
    clear hz hsplit hzval
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using Submodule.smul_mem _ _ b.2
    | add a b ha hb => simpa using add_mem ha hb
  have htzero : ∀ x, (∀ h : H, κ h x = 0) → κ.tensorOperator t x = 0 := fun x hx => by
    rw [ht]
    generalize LieAlgebra.casimirTensor
      (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hx a]
    | add a b ha hb => simp [ha, hb]
  have hform := (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).1 hr.1
  have hFP : ∀ p ∈ H.positiveRootSpan α, F p = 0 := fun p hp => by
    rw [hsplit, LinearMap.add_apply, LinearMap.smul_apply,
      htzero p fun h => by rw [hs.eq]; exact hPH p hp h,
      hzval p fun a ha => hPP a ha p hp]
    simp
  have hFH : ∀ h : H, F h = (2 : K)⁻¹ • (h : L) := fun h => by
    have : FiniteDimensional K H := inferInstanceAs (Module.Finite K H.toSubmodule)
    set κH : LinearMap.BilinForm K H :=
      κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) with hκH
    have hinj : Function.Injective κH := (injective_iff_map_eq_zero κH).2 fun a ha => by
      refine Subtype.ext (hbij.injective (LinearMap.ext fun y => ?_))
      obtain ⟨p, hp, m, hm, h', rfl⟩ := hspan y
      have h1 : κ (a : L) (h' : L) = 0 := LinearMap.congr_fun ha h'
      simp only [map_add, hs.eq (a : L) p, hs.eq (a : L) m, hPH p hp a, hNH m hm a, h1,
        ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, add_zero]
    have hbijH : Function.Bijective κH := ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).1 hinj⟩
    have hsub : ∀ s : H ⊗[K] H, κ.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] L)
        (H.incl : H →ₗ[K] L) s) h = (κH.tensorOperator s h : L) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | tmul a b => simp [hκH]
    rw [hsplit, LinearMap.add_apply, hzval h fun a ha => hPH a ha h, add_zero,
      LinearMap.smul_apply, ht, hsub, LinearMap.BilinForm.tensorOperator_casimirTensor hbijH]
    rfl
  have hFN : ∀ m ∈ H.positiveRootSpan (-α), F m = m := fun m hm => by
    refine hbij.injective (LinearMap.ext fun y => ?_)
    obtain ⟨p, hp, m', hm', h', rfl⟩ := hspan y
    have hmem : F m ∈ H.positiveRootSpan (-α) := by
      rw [hsplit, LinearMap.add_apply, LinearMap.smul_apply,
        htzero m fun h => by rw [hs.eq]; exact hNH m hm h, smul_zero, zero_add]
      exact hzmem m
    have h1 : κ (F m) p + κ m (F p) = κ m p := hform m p
    rw [hFP p hp, map_zero, add_zero] at h1
    simp only [map_add, h1, hNN _ hmem m' hm', hNH _ hmem h', hNN m hm m' hm', hNH m hm h']
  refine ((LieAlgebra.BelavinDrinfeld.isClassicalYangBaxter_and_iff hB hs hinv r).2
    ⟨fun x y => ?_, hform⟩).1
  obtain ⟨p, hp, m, hm, h, rfl⟩ := hspan x
  obtain ⟨q, hq, n, hn, k, rfl⟩ := hspan y
  simp only [← hF]
  have a1 := hFP _ (lie_mem_positiveRootSpan hp hq)
  have a2 := hFN _ (lie_mem_positiveRootSpan hm hn)
  have a3 := hFP _ (lie_coe_mem_positiveRootSpan k hp)
  have a4 := hFN _ (lie_coe_mem_positiveRootSpan k hm)
  have a5 := hFP _ (lie_coe_mem_positiveRootSpan h hq)
  have a6 := hFN _ (lie_coe_mem_positiveRootSpan h hn)
  simp only [map_add, hFP p hp, hFP q hq, hFN m hm, hFN n hn, hFH, zero_add]
  simp only [add_lie, lie_add, smul_lie, lie_smul, habel, smul_zero,
    map_sub, map_add, map_smul, map_zero, ← lie_skew (h : L) q, ← lie_skew (h : L) n, map_neg,
    a1, a2, a3, a4, a5, a6]
  module

end LieSubalgebra
