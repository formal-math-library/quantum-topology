/-
The root decomposition of the Lie algebra of a Cartan datum of finite type.
-/
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.FiniteType
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreAutomorphism
import Canon.Lemmas.RootSystem.RootSum
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Root decomposition in finite type

For a Cartan datum of finite type the Lie algebra of the Cartan matrix is the sum of its parts of
given degree in the root lattice, the nonzero degrees with a nonzero part are roots, and so there
are finitely many. The proof is by reflections: the adjoint action of a simple root vector is
locally nilpotent, so a part and its reflection vanish together.

* `FurtherTheory.DualPoissonRoots.rootPart`: the part of a given degree.
* `FurtherTheory.DualPoissonRoots.mem_roots`: its degree is a root, or zero.
* `FurtherTheory.DualPoissonRoots.exists_height_lt`: the heights are bounded.
-/

noncomputable section

open CartanMatrix QuantumGroup FurtherTheory.DualPoissonFiniteType

namespace FurtherTheory.DualPoissonRoots

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The part of degree `β` in the root lattice. -/
def rootPart (β : I → ℤ) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  ⨅ j, Module.End.eigenspace (LieAlgebra.ad ℂ _ (serreH C.cartan j)) (C.toWeight β j : ℂ)

/-- The sum of the parts with degrees in a set. -/
def rootSum (S : Set (I → ℤ)) : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  ⨆ β : S, rootPart C β.1

variable {C}

/-- Membership in a part. -/
theorem mem_rootPart {β : I → ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan} :
    x ∈ rootPart C β ↔ ∀ j, ⁅serreH C.cartan j, x⁆ = (C.toWeight β j : ℂ) • x := by
  simp [rootPart]

/-- A part lies in the sums over the sets that contain its degree. -/
theorem mem_rootSum {S : Set (I → ℤ)} {β : I → ℤ} (hβ : β ∈ S)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ rootPart C β) : x ∈ rootSum C S :=
  Submodule.mem_iSup_of_mem ⟨β, hβ⟩ hx

/-- A sum of parts grows with the set. -/
theorem rootSum_mono {S T : Set (I → ℤ)} (h : S ⊆ T) : rootSum C S ≤ rootSum C T :=
  iSup_le fun β _ hx => mem_rootSum (h β.2) hx

/-- The bracket adds degrees. -/
theorem lie_mem_rootPart {β γ : I → ℤ} {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ rootPart C β) (hy : y ∈ rootPart C γ) : ⁅x, y⁆ ∈ rootPart C (β + γ) := by
  rw [mem_rootPart] at hx hy ⊢
  intro j
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, C.toWeight_add, Pi.add_apply,
    Int.cast_add]

/-- Brackets of two sums of parts. -/
theorem lie_mem_rootSum {S T U : Set (I → ℤ)} (h : ∀ a ∈ S, ∀ b ∈ T, a + b ∈ U)
    {x y : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ rootSum C S) (hy : y ∈ rootSum C T) :
    ⁅x, y⁆ ∈ rootSum C U := by
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy => exact mem_rootSum (h _ a.2 _ b.2) (lie_mem_rootPart hx hy)
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact add_mem hu hv
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv

/-- `E i` has degree `α_i`. -/
theorem serreE_mem_rootPart (i : I) : serreE C.cartan i ∈ rootPart C (Pi.single i 1) :=
  mem_rootPart.2 fun j => by
    rw [serre_lie_H_E, C.toWeight_single, ← Int.cast_smul_eq_zsmul ℂ]
    rfl

/-- `F i` has degree `-α_i`. -/
theorem serreF_mem_rootPart (i : I) : serreF C.cartan i ∈ rootPart C (-Pi.single i 1) :=
  mem_rootPart.2 fun j => by
    rw [serre_lie_H_F, ← neg_one_smul ℤ (Pi.single i 1 : I → ℤ), C.toWeight_smul,
      C.toWeight_single, ← Int.cast_smul_eq_zsmul ℂ, Pi.smul_apply, neg_one_smul, Int.cast_neg,
      neg_smul]
    rfl

/-- The Cartan span has degree zero. -/
theorem cartanSpan_le_rootPart : cartanSpan C.cartan ≤ rootPart C 0 :=
  Submodule.span_le.2 (Set.range_subset_iff.2 fun i => mem_rootPart.2 fun j => by
    rw [serre_lie_H_H, C.toWeight_zero, Pi.zero_apply, Int.cast_zero, zero_smul])

/-- `𝔫₊` has positive degrees. -/
theorem posNilradical_le_rootSum :
    (posNilradical C.cartan).toSubmodule ≤ rootSum C {β | 0 < β} := by
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact mem_rootSum (Pi.single_pos.2 one_pos : (0 : I → ℤ) < Pi.single i 1)
      (serreE_mem_rootPart i)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu
  | lie u v _ _ hu hv => exact lie_mem_rootSum (fun _ ha _ hb => add_pos (α := I → ℤ) ha hb) hu hv

/-- `𝔫₋` has negative degrees. -/
theorem negNilradical_le_rootSum :
    (negNilradical C.cartan).toSubmodule ≤ rootSum C {β | β < 0} := by
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have h : (-Pi.single i 1 : I → ℤ) < 0 := neg_lt_zero.2 (Pi.single_pos.2 one_pos)
    exact mem_rootSum h (serreF_mem_rootPart i)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu
  | lie u v _ _ hu hv => exact lie_mem_rootSum (fun _ ha _ hb => add_neg (α := I → ℤ) ha hb) hu hv

/-- The degrees are nonnegative or nonpositive. -/
theorem rootSum_eq_top : rootSum C {β | 0 ≤ β ∨ β ≤ 0} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition (C := C) x
  exact add_mem (add_mem (rootSum_mono (fun β hβ => Or.inl (le_of_lt hβ))
      (posNilradical_le_rootSum hp)) (mem_rootSum (Or.inl le_rfl) (cartanSpan_le_rootPart hh)))
    (rootSum_mono (fun β hβ => Or.inr (le_of_lt hβ)) (negNilradical_le_rootSum hm))

/-- Sums over disjoint sets meet in zero, in finite type. -/
theorem eq_zero_of_mem_rootSum (hC : C.IsFiniteType) {S T : Set (I → ℤ)} (hST : Disjoint S T)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hS : x ∈ rootSum C S) (hT : x ∈ rootSum C T) :
    x = 0 := by
  have hw : Function.Injective fun β : I → ℤ => fun j => (C.toWeight β j : ℂ) := fun β γ e =>
    hC.toWeight_injective (funext fun j => Int.cast_injective (congrFun e j))
  have hind : iSupIndep (rootPart C) := by
    refine iSupIndep.mono ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
      (fun j => LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (serreH C.cartan j))
      fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm ?_ φ).comp hw)
      fun β => iInf_mono fun j => Module.End.eigenspace_le_maxGenEigenspace
    refine LinearMap.ext fun x => ?_
    change ⁅serreH C.cartan j, ⁅serreH C.cartan i, x⁆⁆ = ⁅serreH C.cartan i, ⁅serreH C.cartan j, x⁆⁆
    rw [leibniz_lie, serre_lie_H_H, zero_lie, zero_add]
  rw [rootSum, iSup_subtype] at hS hT
  exact Submodule.disjoint_def.1 (hind.disjoint_biSup_biSup hST) x hS hT

/-- A nonzero vector has a nonnegative or a nonpositive degree. -/
theorem nonneg_or_nonpos (hC : C.IsFiniteType) {β : I → ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ rootPart C β) (h0 : x ≠ 0) : 0 ≤ β ∨ β ≤ 0 := by
  by_contra h
  have hS : x ∈ rootSum C {β} := mem_rootSum (Set.mem_singleton β) hx
  have hT : x ∈ rootSum C {β | 0 ≤ β ∨ β ≤ 0} := rootSum_eq_top.ge Submodule.mem_top
  exact h0 (eq_zero_of_mem_rootSum hC (Set.disjoint_singleton_left.2 h) hS hT)

/-- The part of degree zero is the Cartan span. -/
theorem rootPart_zero_le (hC : C.IsFiniteType) : rootPart C 0 ≤ cartanSpan C.cartan := by
  intro x hx
  obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition (C := C) x
  have h1 : p + m ∈ rootPart C 0 := by
    have := sub_mem hx (cartanSpan_le_rootPart hh)
    rwa [add_right_comm, add_sub_cancel_right] at this
  have h2 : p + m ∈ rootSum C {β | β ≠ 0} :=
    add_mem (rootSum_mono (fun β hβ => ne_of_gt hβ) (posNilradical_le_rootSum hp))
      (rootSum_mono (fun β hβ => ne_of_lt hβ) (negNilradical_le_rootSum hm))
  have h0 : p + m = 0 := eq_zero_of_mem_rootSum hC
    (Set.disjoint_singleton_left.2 (by simp)) (mem_rootSum (Set.mem_singleton 0) h1) h2
  rwa [add_right_comm, h0, zero_add]

omit [Fintype I] in
/-- The adjoint action of `E i` is locally nilpotent. -/
theorem exists_ad_serreE_pow_eq_zero (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ n : ℕ, (LieAlgebra.ad ℂ _ (serreE C.cartan i) ^ n) x = 0 := by
  rw [← LieSubalgebra.mem_engel_iff]
  have hE : ∀ j, serreE C.cartan j ∈ LieSubalgebra.engel ℂ (serreE C.cartan i) := fun j => by
    have h := serreMk_eq_zero_of_mem C.cartan (x := CartanMatrix.Relations.adE ℂ C.cartan (i, j))
      (Or.inl (Or.inr ⟨(i, j), rfl⟩))
    have hp : ∀ (n : ℕ) y, serreMk C.cartan ((LieAlgebra.ad ℂ _ (FreeLieAlgebra.of ℂ
        (CartanMatrix.Generators.E i)) ^ n) y) =
          (LieAlgebra.ad ℂ _ (serreE C.cartan i) ^ n) (serreMk C.cartan y) := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun y => (ih _).trans (by rw [LieAlgebra.ad_apply, serreMk_lie]; rfl)
    refine (LieSubalgebra.mem_engel_iff ℂ _ _).2 ⟨(-C.cartan i j).toNat + 1, ?_⟩
    exact ((hp _ _).symm.trans h :)
  have hH : ∀ j, serreH C.cartan j ∈ LieSubalgebra.engel ℂ (serreE C.cartan i) := fun j => by
    refine (LieSubalgebra.mem_engel_iff ℂ _ _).2 ⟨2, ?_⟩
    rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      ← lie_skew _ (serreH C.cartan j), serre_lie_H_E, lie_neg, lie_zsmul, lie_self, smul_zero,
      neg_zero]
  have htop := serre_eq_top C.cartan (LieSubalgebra.engel ℂ (serreE C.cartan i)).toSubmodule hH hE
    (fun j => ?_) fun a ha b hb => LieSubalgebra.lie_mem _ ha hb
  · exact (htop.ge Submodule.mem_top :)
  · refine (LieSubalgebra.mem_engel_iff ℂ _ _).2 ?_
    by_cases hij : i = j
    · obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ _ _).1 (hH i)
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply, serre_lie_E_F, if_pos hij, hn]
    · exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply, serre_lie_E_F, if_neg hij]⟩

/-- Powers of `ad (F i)` lower the degree by multiples of `α_i`. -/
theorem ad_serreF_pow_mem (i : I) {β : I → ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ rootPart C β) (m : ℕ) : (LieAlgebra.ad ℂ _ (serreF C.cartan i) ^ m) x ∈
      rootPart C (β - (m : ℤ) • Pi.single i 1) := by
  induction m with
  | zero => rwa [Nat.cast_zero, zero_smul, sub_zero, pow_zero]
  | succ m ih =>
    have e : β - ((m + 1 : ℕ) : ℤ) • (Pi.single i 1 : I → ℤ) =
        -Pi.single i 1 + (β - (m : ℤ) • Pi.single i 1) := by
      rw [Nat.cast_succ, add_smul, one_smul]
      abel
    rw [e, pow_succ', Module.End.mul_apply]
    exact lie_mem_rootPart (serreF_mem_rootPart i) ih

omit [Fintype I] in
/-- `ad (F i) ^ 2` kills the Cartan span. -/
theorem ad_serreF_sq (i : I) {h : Matrix.ToLieAlgebra ℂ C.cartan} (hh : h ∈ cartanSpan C.cartan) :
    (LieAlgebra.ad ℂ _ (serreF C.cartan i) ^ 2) h = 0 := by
  induction hh using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      ← lie_skew _ (serreH C.cartan j), serre_lie_H_F, neg_neg, lie_zsmul, lie_self, smul_zero]
  | zero => rw [map_zero]
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]

/-- A nonnegative degree with a nonzero vector is zero or a root. -/
theorem mem_roots_of_nonneg (hC : C.IsFiniteType) {β : I → ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ rootPart C β) (h0 : x ≠ 0) : β ∈ C.roots := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hβ i)
  induction n using Nat.strong_induction_on generalizing β x with
  | _ n ih =>
  obtain ⟨i, hi, hw⟩ : ∃ i, 0 < β i ∧ 0 < C.toWeight β i := by
    by_contra! h
    refine absurd (hC β hβ0) (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
    rcases (hβ i).eq_or_lt with h' | h'
    · rw [← h', Pi.zero_apply, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hβ i)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h i h'))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hw.le
  have hH : ⁅serreH C.cartan i, x⁆ = (m : ℂ) • x := by
    rw [mem_rootPart.1 hx i, hm, Int.cast_natCast]
  have hm0 : (m : ℂ) ≠ 0 := by
    rw [hm] at hw
    exact_mod_cast hw.ne'
  have t : IsSl2Triple (serreH C.cartan i) (serreE C.cartan i) (serreF C.cartan i) :=
    { h_ne_zero := fun h => smul_ne_zero hm0 h0 (by rw [← hH, h, zero_lie])
      lie_e_f := by rw [serre_lie_E_F, if_pos rfl]
      lie_h_e_nsmul := by rw [serre_lie_H_E, C.cartan_diag]; exact ofNat_zsmul _ 2
      lie_h_f_nsmul := by rw [serre_lie_H_F, C.cartan_diag]; exact congrArg _ (ofNat_zsmul _ 2) }
  have hy := t.pow_toEnd_f_ne_zero_of_pow_toEnd_e_eq_zero (exists_ad_serreE_pow_eq_zero i x) h0 hH
  have hmem := ad_serreF_pow_mem i hx m
  by_cases hsing : ∀ j, j ≠ i → β j = 0
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hi.le
    have hβb : β = (b : ℤ) • (Pi.single i 1 : I → ℤ) := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp [hb]
      · simp [hsing j hj, Pi.single_eq_of_ne hj]
    have hmb : m = 2 * b := by
      rw [hβb, C.toWeight_smul, C.toWeight_single, Pi.smul_apply, CartanDatum.simpleRoot,
        C.cartan_diag, smul_eq_mul] at hm
      omega
    have hkill : (LieAlgebra.ad ℂ _ (serreF C.cartan i) ^ (b + 2)) x = 0 := by
      rw [add_comm, pow_add, Module.End.mul_apply]
      exact ad_serreF_sq i (rootPart_zero_le hC (by simpa [← hβb] using ad_serreF_pow_mem i hx b))
    have hb1 : b = 1 := by
      by_contra hb1
      refine hy (Module.End.pow_map_zero_of_le (k := b + 2) ?_ hkill)
      omega
    rw [hβb, hb1, Nat.cast_one, one_smul]
    exact C.single_mem_roots i
  · push Not at hsing
    obtain ⟨j, hji, hj⟩ := hsing
    have hr : C.rootReflection i β = β - (m : ℤ) • Pi.single i 1 := by
      rw [CartanDatum.rootReflection, hm]
    rw [← hr] at hmem
    have hrj : C.rootReflection i β j = β j := by
      simp [hr, Pi.single_eq_of_ne hji]
    have hpos : 0 < C.rootReflection i β j := hrj ▸ (hβ j).lt_of_ne hj.symm
    have hge : 0 ≤ C.rootReflection i β := (nonneg_or_nonpos hC hmem hy).resolve_right fun h =>
      absurd (h j) (not_le.2 hpos)
    have hsum : ∑ k, C.rootReflection i β k = ∑ k, β k - m := by
      simp [hr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← C.rootReflection_rootReflection i β]
    have hle : m ≤ n := by
      have h1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hge k
      rw [hsum, hn] at h1
      exact_mod_cast sub_nonneg.1 h1
    refine C.rootReflection_mem_roots i (ih (n - m) ?_ hge (fun h => ?_) hmem hy ?_)
    · omega
    · rw [h] at hpos
      exact lt_irrefl _ hpos
    · rw [hsum, hn]
      exact (Nat.cast_sub hle).symm

/-- A degree with a nonzero vector is zero or a root. -/
theorem mem_roots (hC : C.IsFiniteType) {β : I → ℤ} (hβ0 : β ≠ 0)
    {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx : x ∈ rootPart C β) (h0 : x ≠ 0) : β ∈ C.roots := by
  rcases nonneg_or_nonpos hC hx h0 with h | h
  · exact mem_roots_of_nonneg hC h hβ0 hx h0
  obtain ⟨ω, hω⟩ := C.exists_lieHom_chevalley
  have hE : ∀ i, ω (serreE C.cartan i) = -serreF C.cartan i := fun i => (hω i).1
  have hF : ∀ i, ω (serreF C.cartan i) = -serreE C.cartan i := fun i => (hω i).2.1
  have hH : ∀ i, ω (serreH C.cartan i) = -serreH C.cartan i := fun i => (hω i).2.2
  have hinv : ∀ y, ω (ω y) = y := fun y =>
    (serre_eq_top C.cartan (LinearMap.eqLocus (ω.toLinearMap ∘ₗ ω.toLinearMap) LinearMap.id)
      (fun i => show ω (ω _) = serreH C.cartan i by rw [hH, map_neg, hH, neg_neg])
      (fun i => show ω (ω _) = serreE C.cartan i by rw [hE, map_neg, hF, neg_neg])
      (fun i => show ω (ω _) = serreF C.cartan i by rw [hF, map_neg, hE, neg_neg])
      fun a ha b hb => by
        change ω (ω ⁅a, b⁆) = ⁅a, b⁆
        change ω (ω a) = a at ha
        change ω (ω b) = b at hb
        rw [ω.map_lie, ω.map_lie, ha, hb]).ge Submodule.mem_top (x := y)
  rw [← neg_neg β]
  refine CartanDatum.neg_mem_roots (mem_roots_of_nonneg hC (neg_nonneg.2 h) (neg_ne_zero.2 hβ0)
    (x := ω x) (mem_rootPart.2 fun j => ?_) fun e => h0 (by rw [← hinv x, e, map_zero]))
  have h1 := congrArg ω (mem_rootPart.1 hx j)
  rw [ω.map_lie, map_smul, hH, neg_lie, neg_eq_iff_eq_neg] at h1
  rw [h1, ← neg_one_smul ℤ β, C.toWeight_smul, Pi.smul_apply, neg_one_smul, Int.cast_neg, neg_smul]

/-- The heights of the degrees with a nonzero vector are bounded. -/
theorem exists_height_lt (hC : C.IsFiniteType) : ∃ N : ℕ, ∀ (β : I → ℤ)
    (x : Matrix.ToLieAlgebra ℂ C.cartan), x ∈ rootPart C β → x ≠ 0 → |∑ i, β i| < N := by
  obtain ⟨M, hM⟩ := ((hC.finite_roots.insert 0).image fun β : I → ℤ => |∑ i, β i|).bddAbove
  refine ⟨M.toNat + 1, fun β x hx h0 => ?_⟩
  have h1 : |∑ i, β i| ≤ M := hM ⟨β, or_iff_not_imp_left.2 fun h => mem_roots hC h hx h0, rfl⟩
  have h2 := Int.self_le_toNat M
  push_cast
  omega

end FurtherTheory.DualPoissonRoots

end
