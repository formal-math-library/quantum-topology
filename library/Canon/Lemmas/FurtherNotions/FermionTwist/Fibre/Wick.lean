import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Contractions of an exterior algebra

An alternating form `B` on `M` is an element of degree two of the exterior algebra of the dual of
`M`, and its exponential acts on the exterior algebra of `M` by contractions.

## Main definitions

* `FurtherNotions.wick B`: the exponential of the contraction with `B`.
* `FurtherNotions.contractions W`: the sums of contractions with functionals that vanish on `W`.

## Main results

* `FurtherNotions.wick_sub_self_mem`: if `B` vanishes on `W`, the exponential changes an element by
  contractions with functionals that vanish on `W`.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open LinearMap (BilinForm)
open Module (Dual)

variable {K : Type*} [Field K] {M N N' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [AddCommGroup N'] [Module K N']

/-- Contraction of a product. -/
theorem contractLeft_mul (d : Dual K M) (x y : ExteriorAlgebra K M) :
    contractLeft d (x * y) = contractLeft d x * y + involute x * contractLeft d y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_algebraMap,
      zero_mul, zero_add, AlgHom.commutes]
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, map_add, add_mul, add_mul]; abel
  | ι_mul x m hx =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, hx, CliffordAlgebra.contractLeft_ι_mul,
      map_mul, CliffordAlgebra.involute_ι, mul_add, sub_mul, smul_mul_assoc, neg_mul, neg_mul]
    rw [mul_assoc, mul_assoc]
    abel

/-- Contraction after a map of exterior algebras. -/
theorem contractLeft_map (f : M →ₗ[K] N) (d : Dual K N) (x : ExteriorAlgebra K M) :
    contractLeft d (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (contractLeft (d ∘ₗ f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | ι_mul x m hx =>
    have e : ExteriorAlgebra.map f (CliffordAlgebra.ι _ m) = CliffordAlgebra.ι _ (f m) :=
      ExteriorAlgebra.map_apply_ι f m
    rw [map_mul, e, CliffordAlgebra.contractLeft_ι_mul, hx, CliffordAlgebra.contractLeft_ι_mul,
      map_sub, map_smul, map_mul, e]
    rfl

/-- Contraction with a functional changes the parity. -/
theorem involute_contractLeft (d : Dual K M) (x : ExteriorAlgebra K M) :
    involute (contractLeft d x) = -contractLeft d (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero, neg_zero]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add, neg_add]
  | ι_mul x m hx =>
    rw [map_mul involute, CliffordAlgebra.involute_ι, CliffordAlgebra.contractLeft_ι_mul, neg_mul,
      map_neg, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul, hx,
      CliffordAlgebra.involute_ι, neg_mul_neg, neg_neg]

/-- The exponential of the contraction with an alternating form. -/
def wick (B : BilinForm K M) (hB : B.IsAlt) : ExteriorAlgebra K M →ₗ[K] ExteriorAlgebra K M :=
  CliffordAlgebra.changeForm (Q := 0) (Q' := 0) (B := B)
    (QuadraticMap.ext fun m => (hB m).trans (sub_self 0).symm)

section

variable {B B' : BilinForm K M} (hB : B.IsAlt) (hB' : B'.IsAlt)

theorem wick_congr (h : B = B') (x : ExteriorAlgebra K M) : wick B hB x = wick B' hB' x := by
  subst h
  rfl

theorem wick_one : wick B hB 1 = 1 :=
  CliffordAlgebra.changeForm_one _

theorem wick_algebraMap (r : K) : wick B hB (algebraMap K _ r) = algebraMap K _ r :=
  CliffordAlgebra.changeForm_algebraMap _ r

theorem wick_ι_mul (m : M) (x : ExteriorAlgebra K M) : wick B hB (ExteriorAlgebra.ι K m * x) =
    ExteriorAlgebra.ι K m * wick B hB x - contractLeft (B m) (wick B hB x) :=
  CliffordAlgebra.changeForm_ι_mul _ m x

theorem wick_contractLeft (d : Dual K M) (x : ExteriorAlgebra K M) :
    wick B hB (contractLeft d x) = contractLeft d (wick B hB x) :=
  CliffordAlgebra.changeForm_contractLeft _ d x

theorem wick_zero (x : ExteriorAlgebra K M) : wick (0 : BilinForm K M) (fun _ => rfl) x = x :=
  CliffordAlgebra.changeForm_self_apply x

theorem isAlt_add {B B' : BilinForm K M} (hB : B.IsAlt) (hB' : B'.IsAlt) : (B + B').IsAlt :=
  fun m => (congrArg₂ (· + ·) (hB m) (hB' m)).trans (add_zero 0)

theorem wick_wick (x : ExteriorAlgebra K M) :
    wick B' hB' (wick B hB x) = wick (B + B') (isAlt_add hB hB') x :=
  CliffordAlgebra.changeForm_changeForm _ _ x

/-- An induction on products of vectors. -/
theorem exterior_induction {C : ExteriorAlgebra K M → Prop} (algebraMap : ∀ r, C (algebraMap K _ r))
    (add : ∀ x y, C x → C y → C (x + y)) (ι_mul : ∀ m x, C x → C (ExteriorAlgebra.ι K m * x))
    (x : ExteriorAlgebra K M) : C x :=
  CliffordAlgebra.left_induction 0 algebraMap add (fun x m => ι_mul m x) x

theorem involute_ι_mul (m : M) (x : ExteriorAlgebra K M) :
    involute (ExteriorAlgebra.ι K m * x) = -(ExteriorAlgebra.ι K m * involute x) := by
  rw [map_mul, show involute (ExteriorAlgebra.ι K m) = -ExteriorAlgebra.ι K m from
    CliffordAlgebra.involute_ι m, neg_mul]

theorem isAlt_neg {B : BilinForm K M} (hB : B.IsAlt) : (-B).IsAlt :=
  fun m => (congrArg Neg.neg (hB m)).trans neg_zero

theorem wick_neg_wick (x : ExteriorAlgebra K M) : wick (-B) (isAlt_neg hB) (wick B hB x) = x := by
  rw [wick_wick]
  exact (wick_congr _ _ (add_neg_cancel B) x).trans (wick_zero x)

theorem wick_wick_neg (x : ExteriorAlgebra K M) : wick B hB (wick (-B) (isAlt_neg hB) x) = x := by
  rw [wick_wick]
  exact (wick_congr _ _ (neg_add_cancel B) x).trans (wick_zero x)

theorem wick_surjective : Function.Surjective (wick B hB) := fun x => ⟨_, wick_wick_neg hB x⟩

theorem involute_map (f : M →ₗ[K] N) (x : ExteriorAlgebra K M) :
    involute (ExteriorAlgebra.map f x) = ExteriorAlgebra.map f (involute x) := by
  induction x using exterior_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | ι_mul m x hx =>
    rw [involute_ι_mul, map_neg, map_mul (ExteriorAlgebra.map f), map_mul (ExteriorAlgebra.map f),
      ExteriorAlgebra.map_apply_ι, involute_ι_mul, hx]

theorem involute_wick (x : ExteriorAlgebra K M) :
    involute (wick B hB x) = wick B hB (involute x) := by
  induction x using exterior_induction with
  | algebraMap r => rw [AlgHom.commutes, wick_algebraMap, AlgHom.commutes]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | ι_mul m x hx =>
    rw [wick_ι_mul, involute_ι_mul, map_neg, wick_ι_mul, map_sub, involute_ι_mul,
      involute_contractLeft, hx, neg_sub]
    abel

theorem isAlt_comp {B : BilinForm K M} (hB : B.IsAlt) (f : N →ₗ[K] M) :
    LinearMap.IsAlt (B.compl₁₂ f f) :=
  fun n => hB (f n)

/-- A linear map intertwines the contractions with a form and with its pullback. -/
theorem wick_map (f : N →ₗ[K] M) (x : ExteriorAlgebra K N) : wick B hB (ExteriorAlgebra.map f x) =
    ExteriorAlgebra.map f (wick (B.compl₁₂ f f) (isAlt_comp hB f) x) := by
  induction x using exterior_induction with
  | algebraMap r => rw [AlgHom.commutes, wick_algebraMap, wick_algebraMap, AlgHom.commutes]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  | ι_mul n x hx =>
    rw [map_mul (ExteriorAlgebra.map f), ExteriorAlgebra.map_apply_ι, wick_ι_mul, hx, wick_ι_mul,
      map_sub, map_mul, ExteriorAlgebra.map_apply_ι, contractLeft_map]
    rfl

/-- The exponential of a product whose factors are orthogonal to each other. -/
theorem wick_mul {i : N →ₗ[K] M} {j : N' →ₗ[K] M} (h : ∀ n n', B (i n) (j n') = 0)
    (x : ExteriorAlgebra K N)
    (y : ExteriorAlgebra K N') : wick B hB (ExteriorAlgebra.map i x * ExteriorAlgebra.map j y) =
      wick B hB (ExteriorAlgebra.map i x) * wick B hB (ExteriorAlgebra.map j y) := by
  induction x using exterior_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, wick_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', map_add, add_mul]
  | ι_mul n x hx =>
    have h0 : contractLeft (B (i n)) (wick B hB (ExteriorAlgebra.map j y)) = 0 := by
      rw [wick_map, contractLeft_map, show B (i n) ∘ₗ j = 0 from LinearMap.ext (h n), map_zero,
        LinearMap.zero_apply, map_zero]
    rw [map_mul (ExteriorAlgebra.map i), ExteriorAlgebra.map_apply_ι, mul_assoc, wick_ι_mul, hx,
      wick_ι_mul,
      contractLeft_mul, h0, mul_zero, add_zero, sub_mul, mul_assoc]

end

/-- Modulo the multiples of the kernel of a linear map, an element of the exterior algebra is
determined by its image. -/
theorem sub_map_mem_map₂ {q : M →ₗ[K] N} {s : N →ₗ[K] M} (hs : q ∘ₗ s = .id)
    (x : ExteriorAlgebra K M) : x - ExteriorAlgebra.map (s ∘ₗ q) x ∈
      Submodule.map₂ (LinearMap.mul K (ExteriorAlgebra K M) ∘ₗ ExteriorAlgebra.ι K)
        (LinearMap.ker q) ⊤ := by
  let C := Submodule.map₂ (LinearMap.mul K (ExteriorAlgebra K M) ∘ₗ ExteriorAlgebra.ι K)
    (LinearMap.ker q) ⊤
  have hC : ∀ m, C ≤ C.comap (LinearMap.mulLeft K (ExteriorAlgebra.ι K m)) := fun m =>
    Submodule.map₂_le.2 fun k hk y _ => by
      have e : ExteriorAlgebra.ι K m * (ExteriorAlgebra.ι K k * y) =
          -(ExteriorAlgebra.ι K k * (ExteriorAlgebra.ι K m * y)) := by
        rw [← mul_assoc, ← mul_assoc, ← neg_mul, eq_neg_of_add_eq_zero_left
          (ExteriorAlgebra.ι_add_mul_swap m k)]
      exact (congrArg (· ∈ C) e).mpr (neg_mem (Submodule.apply_mem_map₂ _ hk trivial))
  induction x using exterior_induction with
  | algebraMap r => rw [AlgHom.commutes, sub_self]; exact zero_mem _
  | add x y hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
  | ι_mul m x hx =>
    have hm : m - s (q m) ∈ LinearMap.ker q := LinearMap.mem_ker.2 (by
      rw [map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hs (q m)).symm)
    have e : ExteriorAlgebra.ι K m * x - ExteriorAlgebra.map (s ∘ₗ q) (ExteriorAlgebra.ι K m * x) =
        ExteriorAlgebra.ι K (m - s (q m)) * x +
          ExteriorAlgebra.ι K (s (q m)) * (x - ExteriorAlgebra.map (s ∘ₗ q) x) := by
      rw [map_mul, ExteriorAlgebra.map_apply_ι, map_sub, sub_mul, mul_sub, LinearMap.comp_apply]
      abel
    rw [e]
    exact add_mem (Submodule.apply_mem_map₂ _ hm trivial) (hC _ hx)

/-- The kernel of a surjective map of exterior algebras consists of the multiples of the kernel of
the linear map. -/
theorem mem_map₂_of_map_eq_zero {q : M →ₗ[K] N} (hq : Function.Surjective q)
    {x : ExteriorAlgebra K M} (hx : ExteriorAlgebra.map q x = 0) : x ∈
      Submodule.map₂ (LinearMap.mul K (ExteriorAlgebra K M) ∘ₗ ExteriorAlgebra.ι K)
        (LinearMap.ker q) ⊤ := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have h := sub_map_mem_map₂ hs x
  rwa [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hx, map_zero, sub_zero] at h

/-- The sums of contractions with functionals that vanish on `W`. -/
def contractions (W : Submodule K M) : Submodule K (ExteriorAlgebra K M) :=
  Submodule.map₂ contractLeft W.dualAnnihilator ⊤

section

variable {W W' : Submodule K M} {x : ExteriorAlgebra K M}

theorem contractLeft_mem_contractions {d : Dual K M} (hd : ∀ w ∈ W, d w = 0)
    (x : ExteriorAlgebra K M) :
    contractLeft d x ∈ contractions W :=
  Submodule.apply_mem_map₂ _ ((Submodule.mem_dualAnnihilator d).2 hd) trivial

theorem contractions_le {C : Submodule K (ExteriorAlgebra K M)}
    (h : ∀ d : Dual K M, (∀ w ∈ W, d w = 0) → ∀ x, contractLeft d x ∈ C) : contractions W ≤ C :=
  Submodule.map₂_le.2 fun d hd x _ => h d ((Submodule.mem_dualAnnihilator d).1 hd) x

theorem contractions_anti (h : W ≤ W') : contractions W' ≤ contractions W :=
  contractions_le fun _ hd x => contractLeft_mem_contractions (fun w hw => hd w (h hw)) x

theorem wick_mem_contractions {B : BilinForm K M} (hB : B.IsAlt) (hx : x ∈ contractions W) :
    wick B hB x ∈ contractions W := by
  have : contractions W ≤ (contractions W).comap (wick B hB) := contractions_le fun d hd x => by
    rw [Submodule.mem_comap, wick_contractLeft]
    exact contractLeft_mem_contractions hd _
  exact this hx

theorem isAlt_linMulLin (n h : Dual K M) :
    LinearMap.IsAlt (BilinForm.linMulLin n h - BilinForm.linMulLin h n) := fun m => by
  simp [mul_comm]

/-- The exponential of the contraction with a product of two functionals. -/
theorem wick_linMulLin (n h : Dual K M) (x : ExteriorAlgebra K M) :
    wick _ (isAlt_linMulLin n h) x = x + contractLeft n (contractLeft h x) := by
  have e : ∀ (d : Dual K M) (m : M) (y : ExteriorAlgebra K M),
      contractLeft d (ExteriorAlgebra.ι K m * y) =
        d m • y - ExteriorAlgebra.ι K m * contractLeft d y :=
    fun d m y => CliffordAlgebra.contractLeft_ι_mul d m y
  induction x using exterior_induction with
  | algebraMap r =>
    rw [wick_algebraMap, CliffordAlgebra.contractLeft_algebraMap, map_zero, add_zero]
  | add x x' hx hx' => rw [map_add, hx, hx', map_add, map_add]; abel
  | ι_mul m x hx =>
    have hb : (BilinForm.linMulLin n h - BilinForm.linMulLin h n) m = n m • h - h m • n :=
      LinearMap.ext fun _ => rfl
    rw [wick_ι_mul, hx, hb, e h, map_sub (contractLeft n), map_smul (contractLeft n), e n,
      map_sub contractLeft, LinearMap.sub_apply, map_smul contractLeft, map_smul contractLeft,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_add,
      CliffordAlgebra.contractLeft_comm h n, CliffordAlgebra.contractLeft_contractLeft,
      CliffordAlgebra.contractLeft_contractLeft, map_zero, mul_add]
    simp only [neg_zero, add_zero]
    abel

/-- If an alternating form vanishes on `W`, the exponential of the contraction with it changes an
element only by contractions with functionals that vanish on `W`. -/
theorem wick_sub_self_mem [FiniteDimensional K M] {B : BilinForm K M} (hB : B.IsAlt)
    (h : ∀ w ∈ W, ∀ w' ∈ W, B w w' = 0) (x : ExteriorAlgebra K M) :
    wick B hB x - x ∈ contractions W := by
  induction W using WellFoundedGT.induction generalizing B with
  | ind W ih =>
  by_cases hW : W = ⊤
  · subst hW
    obtain rfl : B = 0 := LinearMap.ext₂ fun m m' => h m trivial m' trivial
    rw [wick_zero, sub_self]
    exact zero_mem _
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 hW)
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hf
  let n : Dual K M := (f u)⁻¹ • f
  have hnu : n u = 1 := inv_mul_cancel₀ hu
  have hnW : ∀ w ∈ W, n w = 0 := fun w hw => (congrArg _ (hWf hw)).trans (mul_zero _)
  let C : BilinForm K M := BilinForm.linMulLin n (B u) - BilinForm.linMulLin (B u) n
  have hC : C.IsAlt := isAlt_linMulLin n (B u)
  have hlt : W < W ⊔ K ∙ u := lt_of_le_of_ne le_sup_left fun e => by
    have := hnW u (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    exact one_ne_zero (hnu.symm.trans this)
  have hBC : LinearMap.IsAlt (B - C) := fun m =>
    (congrArg₂ (· - ·) (hB m) (hC m)).trans (sub_self 0)
  have hCW : ∀ w ∈ W ⊔ K ∙ u, ∀ w' ∈ W ⊔ K ∙ u, (B - C) w w' = 0 := by
    have hs : ∀ m m', B m m' = -B m' m := fun m m' => (hB.neg m' m).symm
    have hc : ∀ m m', C m m' = n m * B u m' - B u m * n m' := fun _ _ => rfl
    intro w hw w' hw'
    obtain ⟨v, hv, _, hc', rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc'
    obtain ⟨v', hv', _, hc'', rfl⟩ := Submodule.mem_sup.1 hw'
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hc''
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB u, hnW v hv,
      hnW v' hv', hnu, h v hv v' hv', hs v u, smul_eq_mul]
    ring
  have e : wick B hB x = wick C hC (wick (B - C) hBC x) := by
    rw [wick_wick]
    exact wick_congr _ _ (sub_add_cancel B C).symm x
  have hle : contractions (W ⊔ K ∙ u) ≤ contractions W := contractions_anti le_sup_left
  rw [e, wick_linMulLin, add_sub_right_comm]
  exact add_mem (hle (ih _ hlt hBC hCW)) (contractLeft_mem_contractions hnW _)

end

end FurtherNotions

end
