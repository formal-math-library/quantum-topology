/-
The standard r-matrix of a reductive Lie algebra.
-/
import Canon.Lemmas.FurtherTheory.StandardRMatrix.RootDecomposition
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lie.Root

/-!
# The standard r-matrix of a reductive Lie algebra

Let `L` be a reductive Lie algebra over a field of characteristic zero with a splitting Cartan
subalgebra `H`, a base `α` of the roots and a nondegenerate invariant symmetric form `κ`.  With `P`
and `N` the spans of the positive and of the negative root vectors, a tensor `r` is considered for
which `r + r₂₁` is the Casimir tensor of `κ` and `r - ½ t₀` lies in `P ⊗ N`, where `t₀` is the
Casimir tensor of `κ` on `H`.

## Main results

* `FurtherTheory.StandardRMatrix.tensorOperator_apply`: the operator of `r`.
* `FurtherTheory.StandardRMatrix.isClassicalYangBaxter`: `r` solves the classical Yang–Baxter
  equation.
-/

open TensorProduct LieAlgebra

noncomputable section

namespace FurtherTheory.StandardRMatrix

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L} [Fintype ι]
  {α : ι → Module.Dual K H} {κ : LinearMap.BilinForm K L} {P N : Submodule K L}

/-- An invariant form pairs root vectors only when the roots add up to zero. -/
theorem form_eq_zero (hinv : κ.lieInvariant L) {β γ : H → K} {x y : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = β h • x) (hy : ∀ h : H, ⁅(h : L), y⁆ = γ h • y) {h : H}
    (hne : β h + γ h ≠ 0) : κ x y = 0 := by
  have h1 : κ ⁅(h : L), x⁆ y = -κ x ⁅(h : L), y⁆ := hinv _ _ _
  rw [hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  exact (mul_eq_zero.1 (by linear_combination h1 : (β h + γ h) * κ x y = 0)).resolve_left hne

/-- A combination of independent forms with natural coefficients, not all zero, is not zero. -/
theorem exists_sum_ne_zero [CharZero K] (hα : LinearIndependent K α) {c : ι → ℕ} (hc : c ≠ 0) :
    ∃ h : H, ∑ i, c i • α i h ≠ 0 := by
  by_contra! h
  refine hc (funext fun i => ?_)
  have := Fintype.linearIndependent_iff.1 hα (fun i => (c i : K))
    (LinearMap.ext fun t => by simpa [nsmul_eq_mul] using h t) i
  exact_mod_cast this

/-- The Lie algebra is the sum of the spans of the positive and negative root vectors and of the
Cartan subalgebra. -/
theorem exists_add_add [CharZero K] [FiniteDimensional K L] (hL : radical K L = center K L)
    [LieModule.IsTriangularizable K H L] (hα : H.IsRootBase α)
    (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x})
    (hN : N = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • (-α) i h) • x}) (x : L) :
    ∃ p ∈ P, ∃ m ∈ N, ∃ h : H, x = p + m + (h : L) := by
  have := hα.1
  obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 (Reductive.mem_sup_span hL H x)
  suffices hPN : Submodule.span K {y | ∃ β : Module.Dual K H, β ≠ 0 ∧ ∀ h : H, ⁅(h : L), y⁆ =
      β h • y} ≤ P ⊔ N by
    obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.1 (hPN hy)
    exact ⟨p, hp, m, hm, ⟨h, hh⟩, add_comm h (p + m)⟩
  refine Submodule.span_le.2 fun y hy => ?_
  obtain ⟨β, hβ, hy⟩ := hy
  by_cases hy0 : y = 0
  · exact hy0 ▸ zero_mem _
  obtain ⟨c, hc, hc'⟩ := hα.2.2.2 β ⟨hβ, y, LieSubmodule.mem_top y, hy0, hy⟩
  have hc0 : c ≠ 0 := fun e => hβ (by simp [hc', e])
  rcases hc with hc | hc
  · refine Submodule.mem_sup_left (hP ▸ Submodule.subset_span ⟨fun i => (c i).toNat, fun e =>
      hc0 (funext fun i => ?_), fun h => ?_⟩)
    · have := congrFun e i
      have := hc i
      simp only [Pi.zero_apply] at *
      omega
    · rw [hy h, hc']
      congr 1
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← natCast_zsmul, Int.toNat_of_nonneg (hc i)]
  · refine Submodule.mem_sup_right (hN ▸ Submodule.subset_span ⟨fun i => (-c i).toNat, fun e =>
      hc0 (funext fun i => ?_), fun h => ?_⟩)
    · have := congrFun e i
      have := hc i
      simp only [Pi.zero_apply] at *
      omega
    · rw [hy h, hc']
      congr 1
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.neg_apply,
        LinearMap.neg_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.2 (hc i)), neg_smul_neg]

/-- A form that is zero on two sets is zero on their spans. -/
theorem form_eq_zero_of_mem_span {S T : Set L} (h : ∀ x ∈ S, ∀ y ∈ T, κ x y = 0) {x y : L}
    (hx : x ∈ Submodule.span K S) (hy : y ∈ Submodule.span K T) : κ x y = 0 := by
  have h1 : Submodule.span K T ≤ LinearMap.ker (κ x) := by
    refine Submodule.span_le.2 fun z hz => ?_
    have h2 : Submodule.span K S ≤ LinearMap.ker (κ.flip z) :=
      Submodule.span_le.2 fun w hw => h w hw z hz
    exact h2 hx
  exact h1 hy

/-- The span of the positive root vectors is isotropic. -/
theorem form_positive_positive [CharZero K] (hα : LinearIndependent K α) (hinv : κ.lieInvariant L)
    (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x}) {x y : L} (hx : x ∈ P) (hy : y ∈ P) :
    κ x y = 0 := by
  rw [hP] at hx hy
  refine form_eq_zero_of_mem_span ?_ hx hy
  rintro a ⟨c, hc, ha⟩ b ⟨d, -, hb⟩
  obtain ⟨h, hh⟩ := exists_sum_ne_zero hα (c := c + d) fun e => hc (funext fun i => by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega)
  exact form_eq_zero hinv ha hb (h := h) (by simpa [add_smul, Finset.sum_add_distrib] using hh)

/-- Positive root vectors are orthogonal to an abelian subalgebra. -/
theorem form_positive_cartan [CharZero K] (hα : LinearIndependent K α) (hinv : κ.lieInvariant L)
    (habel : ∀ h h' : H, ⁅(h : L), (h' : L)⁆ = 0)
    (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x}) {x : L} (hx : x ∈ P) (h' : H) :
    κ x h' = 0 := by
  rw [hP] at hx
  refine form_eq_zero_of_mem_span ?_ hx (Submodule.mem_span_singleton_self (h' : L))
  rintro a ⟨c, hc, ha⟩ b rfl
  obtain ⟨h, hh⟩ := exists_sum_ne_zero hα hc
  exact form_eq_zero hinv ha (γ := 0) (fun t => by rw [habel, Pi.zero_apply, zero_smul]) (h := h)
    (by simpa using hh)

/-- The span of the positive root vectors is closed under the bracket. -/
theorem lie_positive_positive (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
    ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x}) {x y : L} (hx : x ∈ P) (hy : y ∈ P) : ⁅x, y⁆ ∈ P := by
  rw [hP] at hx hy
  induction hx using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add b b' _ _ hb hb' => rw [lie_add]; exact add_mem hb hb'
    | smul t b _ hb => rw [lie_smul]; exact Submodule.smul_mem _ t hb
    | mem b hb =>
      obtain ⟨c, hc, ha⟩ := ha
      obtain ⟨d, -, hb⟩ := hb
      rw [hP]
      refine Submodule.subset_span ⟨c + d, fun e => hc (funext fun i => ?_), fun h => ?_⟩
      · have := congrFun e i
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        omega
      · rw [leibniz_lie, ha h, hb h, smul_lie, lie_smul, ← add_smul, ← Finset.sum_add_distrib]
        simp [add_smul]

/-- The subalgebra keeps the span of the positive root vectors. -/
theorem lie_positive_cartan (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
    ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x}) {x : L} (hx : x ∈ P) (h' : H) : ⁅x, (h' : L)⁆ ∈ P := by
  rw [hP] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨c, hc, hb⟩ := id ha
    rw [← lie_skew, hb h', hP]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ha))

variable [FiniteDimensional K L]

/-- The operator of the Casimir tensor of `κ` on `H` is the orthogonal projection onto `H`. -/
theorem tensorOperator_cartan (hB : κ.Nondegenerate) (hs : κ.IsSymm)
    (hspan : ∀ x, ∃ p ∈ P, ∃ m ∈ N, ∃ h : H, x = p + m + (h : L))
    (hPH : ∀ x ∈ P, ∀ h : H, κ x h = 0) (hNH : ∀ x ∈ N, ∀ h : H, κ x h = 0) {p m : L}
    (hp : p ∈ P) (hm : m ∈ N) (h : H) :
    κ.tensorOperator (TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
      (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)))) (p + m + h) = h := by
  have hfin : FiniteDimensional K H := inferInstanceAs (Module.Finite K H.toSubmodule)
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hB).bijective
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
      (H.incl : H →ₗ[K] L) s) (p + m + h) = (κH.tensorOperator s h : L) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [(TensorProduct.map _ _).map_add, κ.tensorOperator.map_add, κH.tensorOperator.map_add,
        LinearMap.add_apply, LinearMap.add_apply, ha, hb]
      rfl
    | tmul a b =>
      simp [hκH, hs.eq (a : L) p, hs.eq (a : L) m, hPH p hp a, hNH m hm a]
  rw [hsub, LinearMap.BilinForm.tensorOperator_casimirTensor hbijH]
  rfl

variable [CharZero K]

/-- The operator of a standard r-matrix is `0` on the positive root vectors, `1` on the negative
ones and `½` on the Cartan subalgebra. -/
theorem tensorOperator_apply (hL : radical K L = center K L) [LieModule.IsTriangularizable K H L]
    (hα : H.IsRootBase α) (hB : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L)
    (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x})
    (hN : N = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • (-α) i h) • x}) {r : L ⊗[K] L}
    (hr : r + TensorProduct.comm K L L r = casimirTensor κ)
    (hr' : r - (2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
        (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) ∈
      LinearMap.range (TensorProduct.map P.subtype N.subtype)) {p m : L} (hp : p ∈ P) (hm : m ∈ N)
    (h : H) : κ.tensorOperator r (p + m + h) = m + (2 : K)⁻¹ • (h : L) := by
  have := hα.1
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hB).bijective
  have hα' : LinearIndependent K (-α) := by
    simpa using hα.2.2.1.units_smul fun _ => (-1 : Kˣ)
  have habel := Reductive.lie_eq_zero hL H
  have hspan := exists_add_add hL hα hP hN
  have hPP : ∀ x ∈ P, ∀ y ∈ P, κ x y = 0 := fun x hx y hy =>
    form_positive_positive hα.2.2.1 hinv hP hx hy
  have hNN : ∀ x ∈ N, ∀ y ∈ N, κ x y = 0 := fun x hx y hy =>
    form_positive_positive hα' hinv hN hx hy
  have hPH : ∀ x ∈ P, ∀ h : H, κ x h = 0 := fun x hx =>
    form_positive_cartan hα.2.2.1 hinv habel hP hx
  have hNH : ∀ x ∈ N, ∀ h : H, κ x h = 0 := fun x hx =>
    form_positive_cartan hα' hinv habel hN hx
  obtain ⟨z, hz⟩ := hr'
  set F := κ.tensorOperator r with hF
  set Z := κ.tensorOperator (TensorProduct.map P.subtype N.subtype z) with hZ
  have hsplit : ∀ p ∈ P, ∀ m ∈ N, ∀ h : H, F (p + m + h) = (2 : K)⁻¹ • (h : L) +
      Z (p + m + h) := by
    intro p hp m hm h
    have h1 := tensorOperator_cartan hB hs hspan hPH hNH hp hm h
    rw [hZ, hz, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, add_sub_cancel]
  have hzval : ∀ x, (∀ p ∈ P, κ p x = 0) → Z x = 0 := fun x hx => by
    rw [hZ]
    clear hz hsplit hZ Z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hx a.1 a.2]
    | add a b ha hb => simp [ha, hb]
  have hzmem : ∀ x, Z x ∈ N := fun x => by
    rw [hZ]
    clear hz hsplit hzval hZ Z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using Submodule.smul_mem _ _ b.2
    | add a b ha hb => simpa using add_mem ha hb
  have hFP : ∀ p ∈ P, F p = 0 := fun p hp => by
    have := hsplit p hp 0 N.zero_mem 0
    rwa [add_zero, ZeroMemClass.coe_zero, add_zero, smul_zero, zero_add,
      hzval p fun a ha => hPP a ha p hp] at this
  have hFN : F m = m := by
    refine hbij.injective (LinearMap.ext fun y => ?_)
    obtain ⟨q, hq, m', hm', h', rfl⟩ := hspan y
    have hmem : F m ∈ N := by
      have := hsplit 0 P.zero_mem m hm 0
      rw [zero_add, ZeroMemClass.coe_zero, add_zero, smul_zero, zero_add] at this
      exact this ▸ hzmem m
    have h1 : κ (F m) q + κ m (F q) = κ m q :=
      (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).1 hr m q
    rw [hFP q hq, map_zero, add_zero] at h1
    simp only [map_add, h1, hNN _ hmem m' hm', hNH _ hmem h', hNN m hm m' hm', hNH m hm h']
  have hFH : F h = (2 : K)⁻¹ • (h : L) := by
    have := hsplit 0 P.zero_mem 0 N.zero_mem h
    rwa [add_zero, zero_add, hzval h fun a ha => hPH a ha h, add_zero] at this
  rw [map_add, map_add, hFP p hp, hFN, hFH, zero_add]

/-- **The standard r-matrix of a reductive Lie algebra solves the classical Yang–Baxter
equation.** -/
theorem isClassicalYangBaxter (hL : radical K L = center K L) [LieModule.IsTriangularizable K H L]
    (hα : H.IsRootBase α) (hB : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L)
    (hP : P = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • α i h) • x})
    (hN : N = Submodule.span K {x | ∃ c : ι → ℕ, c ≠ 0 ∧ ∀ h : H,
      ⁅(h : L), x⁆ = (∑ i, c i • (-α) i h) • x}) {r : L ⊗[K] L}
    (hr : r + TensorProduct.comm K L L r = casimirTensor κ)
    (hr' : r - (2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)
        (casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) ∈
      LinearMap.range (TensorProduct.map P.subtype N.subtype)) :
    IsClassicalYangBaxter K r := by
  have := hα.1
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hB).bijective
  have habel := Reductive.lie_eq_zero hL H
  have hspan := exists_add_add hL hα hP hN
  have key := fun {p m : L} (hp : p ∈ P) (hm : m ∈ N) (h : H) =>
    tensorOperator_apply hL hα hB hs hinv hP hN hr hr' hp hm h
  have hFP : ∀ p ∈ P, κ.tensorOperator r p = 0 := fun p hp => by
    simpa using key hp N.zero_mem 0
  have hFN : ∀ m ∈ N, κ.tensorOperator r m = m := fun m hm => by
    simpa using key P.zero_mem hm 0
  have hFH : ∀ h : H, κ.tensorOperator r h = (2 : K)⁻¹ • (h : L) := fun h => by
    simpa using key P.zero_mem N.zero_mem h
  refine ((BelavinDrinfeld.isClassicalYangBaxter_and_iff hB hs hinv r).2
    ⟨fun x y => ?_, (LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hs r).1 hr⟩).1
  obtain ⟨p, hp, m, hm, h, rfl⟩ := hspan x
  obtain ⟨q, hq, n, hn, k, rfl⟩ := hspan y
  have a1 := hFP _ (lie_positive_positive hP hp hq)
  have a2 := hFN _ (lie_positive_positive hN hm hn)
  have a3 := hFP _ (lie_positive_cartan hP hp k)
  have a4 := hFN _ (lie_positive_cartan hN hm k)
  have a5 := hFP _ (lie_positive_cartan hP hq h)
  have a6 := hFN _ (lie_positive_cartan hN hn h)
  simp only [map_add, hFP p hp, hFP q hq, hFN m hm, hFN n hn, hFH, zero_add]
  simp only [add_lie, lie_add, smul_lie, lie_smul, habel, smul_zero,
    map_sub, map_add, map_smul, map_zero, ← lie_skew (h : L) q, ← lie_skew (h : L) n, map_neg,
    a1, a2, a3, a4, a5, a6]
  module

end FurtherTheory.StandardRMatrix
