/-
Finite-dimensional modules of the subalgebra of the roots integral at a point.
-/
import Canon.Lemmas.ConformalBlock.Integrable.HighestWeight
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent
import Canon.Lemmas.Lie.CartanWeightSpace
import Canon.Lemmas.Lie.CompactStrata.DominantWeights
import Canon.Lemmas.Lie.CompactStrata.RootCoroots

/-!
# Modules of the subalgebra of integral roots

The Cartan subalgebra and the root spaces of the roots with integral values at a point `w` span a
subalgebra, the complexified Lie algebra of a centraliser.  A linear form on the coordinates that
takes natural numbers at the coroots of its positive roots is the highest weight of a
finite-dimensional module of it; the values need not be integral at the other coroots.

The module is the irreducible quotient of the induced one.  The positive roots that are not sums
of two others give the reflections: they keep the norm of the weights, and a weight on which they
are all non-negative is no longer than the highest one.  So the heights of the weights are
bounded and words of bounded length span the module.

## Main definitions

* `LieStrata.integralSubalgebra b w`: the subalgebra.

## Main results

* `LieStrata.IsCompactFrame.exists_integral_module`: the module.
-/

open Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)

/-- The weights of the subalgebra of the roots integral at `w`. -/
def integralWeights (w : ι → ℝ) : Set (ι → ℤ) :=
  insert 0 (integralRoots b w)

/-- The weights of the subalgebra are closed under sums that are weights. -/
theorem add_mem_integralWeights {w : ι → ℝ} {β γ : ι → ℤ} (hβ : β ∈ integralWeights b w)
    (hγ : γ ∈ integralWeights b w) :
    β + γ ∈ integralWeights b w ∨ b.weightSpace (β + γ) = ⊥ := by
  rcases hβ with rfl | hβ
  · exact Or.inl (by rwa [zero_add])
  rcases hγ with rfl | hγ
  · exact Or.inl (by rw [add_zero]; exact Or.inr hβ)
  rcases add_mem_integralRoots hβ hγ with h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

/-- Brackets of sums of weight spaces. -/
theorem lie_mem_biSup_of_add {T₁ T₂ T₃ : Set (ι → ℤ)}
    (h : ∀ β ∈ T₁, ∀ γ ∈ T₂, β + γ ∈ T₃ ∨ b.weightSpace (β + γ) = ⊥) {x y : L}
    (hx : x ∈ ⨆ β ∈ T₁, b.weightSpace β) (hy : y ∈ ⨆ β ∈ T₂, b.weightSpace β) :
    ⁅x, y⁆ ∈ ⨆ β ∈ T₃, b.weightSpace β := by
  rw [← iSup_subtype''] at hx hy ⊢
  induction hx using Submodule.iSup_induction' with
  | mem β x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem γ y hy =>
      rcases h β β.2 γ γ.2 with h' | h'
      · exact Submodule.mem_iSup_of_mem ⟨_, h'⟩ (b.lie_mem_weightSpace hx hy)
      · have h'' := b.lie_mem_weightSpace hx hy
        rw [h', Submodule.mem_bot] at h''
        rw [h'']
        exact zero_mem _
    | zero => rw [lie_zero]; exact zero_mem _
    | add y y' _ _ ih ih' => rw [lie_add]; exact add_mem ih ih'
  | zero => rw [zero_lie]; exact zero_mem _
  | add x x' _ _ ih ih' => rw [add_lie]; exact add_mem ih ih'

/-- The subalgebra of the Cartan subalgebra and the roots with integral values at `w`. -/
def integralSubalgebra (w : ι → ℝ) : LieSubalgebra ℂ L where
  toSubmodule := ⨆ β ∈ integralWeights b w, b.weightSpace β
  lie_mem' hx hy :=
    lie_mem_biSup_of_add b (fun _ hβ _ hγ => add_mem_integralWeights b hβ hγ) hx hy

/-- A root vector of an integral root is in the subalgebra. -/
theorem mem_integralSubalgebra {w : ι → ℝ} {β : ι → ℤ} (hβ : β ∈ integralWeights b w) {x : L}
    (hx : x ∈ b.weightSpace β) : x ∈ integralSubalgebra b w :=
  Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ hx)

/-- The real Cartan subalgebra is in the subalgebra. -/
theorem cartanVec_mem_integralSubalgebra (w x : ι → ℝ) :
    cartanVec b x ∈ integralSubalgebra b w := by
  refine mem_integralSubalgebra b (Set.mem_insert 0 _) ?_
  rw [b.weightSpace_zero, LieSubalgebra.mem_toSubmodule]
  exact sum_mem fun j _ => H.smul_mem _ (b.h' j).2

/-- The sum of the coefficients in the simple roots. -/
def rootDegree : (ι → ℤ) →+ ℤ where
  toFun β := ∑ i, β i
  map_zero' := by simp
  map_add' β γ := Finset.sum_add_distrib

/-- The weight vectors of the subalgebra. -/
def subWeightSpace (w : ι → ℝ) (β : ι → ℤ) : Submodule ℂ (integralSubalgebra b w) :=
  (b.weightSpace β).comap (integralSubalgebra b w).toSubmodule.subtype

/-- The sum of some weight spaces in the subalgebra. -/
def sector (w : ι → ℝ) (T : Set (ι → ℤ)) : Submodule ℂ (integralSubalgebra b w) :=
  ⨆ β ∈ T, subWeightSpace b w β

variable {b}

/-- A weight vector lies in the sectors of its weight. -/
theorem mem_sector {w : ι → ℝ} {T : Set (ι → ℤ)} {β : ι → ℤ} (hβ : β ∈ T)
    {x : integralSubalgebra b w} (hx : x ∈ subWeightSpace b w β) : x ∈ sector b w T :=
  Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ hx)

/-- Sectors increase. -/
theorem sector_mono {w : ι → ℝ} {T T' : Set (ι → ℤ)} (h : T ⊆ T') :
    sector b w T ≤ sector b w T' :=
  iSup₂_le fun _ hβ _ hx => mem_sector (h hβ) hx

/-- A property closed under sums that holds on the weight vectors of a sector holds on it. -/
theorem sector_induction {w : ι → ℝ} {T : Set (ι → ℤ)} {P : integralSubalgebra b w → Prop}
    (mem : ∀ β ∈ T, ∀ x ∈ subWeightSpace b w β, P x) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) {x : integralSubalgebra b w} (hx : x ∈ sector b w T) :
    P x := by
  rw [sector, ← iSup_subtype''] at hx
  induction hx using Submodule.iSup_induction' with
  | mem β x hx => exact mem β β.2 x hx
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- Brackets of sectors. -/
theorem lie_mem_sector {w : ι → ℝ} {T₁ T₂ T₃ : Set (ι → ℤ)}
    (h : ∀ β ∈ T₁, ∀ γ ∈ T₂, β + γ ∈ T₃ ∨ b.weightSpace (β + γ) = ⊥)
    {x y : integralSubalgebra b w} (hx : x ∈ sector b w T₁) (hy : y ∈ sector b w T₂) :
    ⁅x, y⁆ ∈ sector b w T₃ := by
  refine sector_induction (P := fun x => ⁅x, y⁆ ∈ sector b w T₃) (fun β hβ x hx => ?_)
    (by simp) (fun x x' h h' => by rw [add_lie]; exact add_mem h h') hx
  refine sector_induction (P := fun y => ⁅x, y⁆ ∈ sector b w T₃) (fun γ hγ y hy => ?_)
    (by simp) (fun y y' h h' => by rw [lie_add]; exact add_mem h h') hy
  have hxy : (⁅x, y⁆ : integralSubalgebra b w).1 ∈ b.weightSpace (β + γ) :=
    b.lie_mem_weightSpace hx hy
  rcases h β hβ γ hγ with h' | h'
  · exact mem_sector h' hxy
  · rw [h', Submodule.mem_bot] at hxy
    rw [show (⁅x, y⁆ : integralSubalgebra b w) = 0 from Subtype.ext hxy]
    exact zero_mem _

/-- The weight vectors span the subalgebra. -/
theorem sector_integralWeights (w : ι → ℝ) : sector b w (integralWeights b w) = ⊤ := by
  refine Submodule.map_injective_of_injective
    (f := (integralSubalgebra b w).toSubmodule.subtype) Subtype.val_injective ?_
  rw [Submodule.map_top, Submodule.range_subtype]
  refine le_antisymm (Submodule.map_subtype_le _ _) (iSup₂_le fun β hβ x hx => ?_)
  exact ⟨⟨x, mem_integralSubalgebra b hβ hx⟩, mem_sector hβ hx, rfl⟩

/-- The degree of a root is positive exactly when its coefficients are non-negative. -/
theorem rootDegree_pos_iff {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    0 < rootDegree β ↔ 0 ≤ β := by
  refine ⟨fun h => (b.nonneg_or_nonpos_of_weightSpace_ne_bot hne).resolve_right fun hle => ?_,
    fun h => ?_⟩
  · exact absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => hle i))
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    exact Finset.sum_pos' (fun j _ => h j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) (Ne.symm hi)⟩

/-- The degree of a root is not zero. -/
theorem rootDegree_ne_zero {β : ι → ℤ} (hβ : β ≠ 0) (hne : b.weightSpace β ≠ ⊥) :
    rootDegree β ≠ 0 := by
  rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hne with h | h
  · exact ((rootDegree_pos_iff hβ hne).2 h).ne'
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    exact (Finset.sum_neg' (fun j _ => h j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hi⟩).ne

variable [FiniteDimensional ℂ L]

/-- Bracketing repeatedly with a root vector kills every element of the subalgebra. -/
theorem exists_iterate_lie_eq_zero {w : ι → ℝ} {β : ι → ℤ} (hβ : β ≠ 0)
    {f : integralSubalgebra b w} (hf : f ∈ subWeightSpace b w β) (x : integralSubalgebra b w) :
    ∃ r, (fun y => ⁅f, y⁆)^[r] x = 0 := by
  have hlin : ∀ r, (fun y => ⁅f, y⁆)^[r] =
      ⇑((LieAlgebra.ad ℂ (integralSubalgebra b w) f) ^ r) := fun r => by
    rw [Module.End.coe_pow]
    rfl
  refine sector_induction (P := fun x => ∃ r, (fun y => ⁅f, y⁆)^[r] x = 0)
    (fun γ _ x hx => ?_) ⟨0, rfl⟩ (fun x y => ?_)
    (show x ∈ sector b w (integralWeights b w) by
      rw [sector_integralWeights]
      exact Submodule.mem_top)
  · have hmem : ∀ r : ℕ,
        (((fun y => ⁅f, y⁆)^[r] x : integralSubalgebra b w) : L) ∈
          b.weightSpace (r • β + γ) := fun r => by
      induction r with
      | zero => simpa [subWeightSpace] using (show (x : L) ∈ b.weightSpace γ from hx)
      | succ r ih =>
        rw [Function.iterate_succ_apply', succ_nsmul', add_assoc]
        exact b.lie_mem_weightSpace hf ih
    obtain ⟨r, hr⟩ : ∃ r : ℕ, b.weightSpace (r • β + γ) = ⊥ := by
      by_contra! h
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
      refine Set.infinite_range_of_injective (f := fun r : ℕ => r • β + γ) ?_
        (b.finite_setOf_weightSpace_ne_bot.subset (Set.range_subset_iff.2 h))
      intro r s hrs
      have h' := congrFun hrs i
      simp only [Pi.add_apply, add_left_inj, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h'
      exact_mod_cast mul_right_cancel₀ hi h'
    refine ⟨r, Subtype.ext ?_⟩
    have := hmem r
    rwa [hr, Submodule.mem_bot] at this
  · rintro ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    rw [hlin] at hr hs ⊢
    rw [map_add]
    conv_lhs => enter [1]; rw [add_comm r s, pow_add, Module.End.mul_apply, hr, map_zero]
    rw [pow_add, Module.End.mul_apply, hs, map_zero, add_zero]

variable {w : ι → ℝ} {ν : Dual ℝ (ι → ℝ)} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : integralSubalgebra b w →ₗ⁅ℂ⁆ Module.End ℂ V} {v : V}

/-- The vectors obtained from `v` by negative root vectors, with the sum of their roots. -/
inductive RootWord (ρ : integralSubalgebra b w →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) : (ι → ℤ) → V → Prop
  | gen : RootWord ρ v 0 v
  | act {δ β : ι → ℤ} {x : integralSubalgebra b w} {u : V} : RootWord ρ v δ u →
      β ∈ integralRoots b w → rootDegree β < 0 → x ∈ subWeightSpace b w β →
      RootWord ρ v (δ + β) (ρ x u)

/-- The real Cartan subalgebra inside the subalgebra. -/
def cartanElt (w x : ι → ℝ) : integralSubalgebra b w :=
  ⟨cartanVec b x, cartanVec_mem_integralSubalgebra b w x⟩

omit [FiniteDimensional ℂ L] in
/-- The weight of a word is that of `v` moved by its roots. -/
theorem RootWord.weight (hv : ∀ x, ρ (cartanElt w x) v = (ν x : ℂ) • v) {δ : ι → ℤ} {u : V}
    (hu : RootWord ρ v δ u) (x : ι → ℝ) :
    ρ (cartanElt w x) u = ((ν x + rootForm b δ x : ℝ) : ℂ) • u := by
  induction hu with
  | gen =>
    rw [hv, show rootForm b (0 : ι → ℤ) x = 0 by simp [rootForm_apply], add_zero]
  | @act δ β y u hu hβ _ hy ih =>
    have hlie : ⁅cartanElt (b := b) w x, y⁆ = (rootForm b β x : ℂ) • y :=
      Subtype.ext (lie_cartanVec b (show (y : L) ∈ b.weightSpace β from hy) x :)
    have h := rep_lie_apply ρ (cartanElt w x) y u
    rw [hlie, map_smul, LinearMap.smul_apply, ih, map_smul, eq_sub_iff_add_eq] at h
    rw [← h, show rootForm b (δ + β) x = rootForm b δ x + rootForm b β x by
      simpa [rootHeight_apply] using map_add (rootHeight b x) δ β]
    push_cast
    module

omit [FiniteDimensional ℂ L] in
/-- The roots of a word are negative on every functional that is non-negative on positive roots. -/
theorem RootWord.apply_nonpos {δ : ι → ℤ} {u : V} (hu : RootWord ρ v δ u) (f : (ι → ℤ) →+ ℝ)
    (hf : ∀ β ∈ integralRoots b w, rootDegree β < 0 → f β ≤ 0) : f δ ≤ 0 := by
  induction hu with
  | gen => simp
  | act _ hβ hneg _ ih => rw [map_add]; exact add_nonpos ih (hf _ hβ hneg)

variable (hv : ∀ x, ρ (cartanElt w x) v = (ν x : ℂ) • v)
  (hkill : ∀ β ∈ integralRoots b w, 0 < rootDegree β → ∀ x ∈ subWeightSpace b w β, ρ x v = 0)
include hv hkill

omit [FiniteDimensional ℂ L] in
/-- A weight vector takes the words to the span of those with the moved roots. -/
theorem RootWord.apply_mem_span {δ : ι → ℤ} {u : V} (hu : RootWord ρ v δ u) {η : ι → ℤ}
    (hη : η ∈ integralWeights b w) {x : integralSubalgebra b w}
    (hx : x ∈ subWeightSpace b w η) :
    ρ x u ∈ Submodule.span ℂ {z | RootWord ρ v (δ + η) z} := by
  induction hu generalizing η x with
  | gen =>
    rw [zero_add]
    rcases hη with rfl | hη
    · have hx' : (x : L) ∈ Submodule.span ℂ (Set.range b.h) := by
        rw [← b.coe_cartan_eq_span, ← b.weightSpace_zero]
        exact hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx'
      classical
      obtain rfl : x = ∑ j, c j • cartanElt w (Pi.single j 1) := by
        refine Subtype.ext ?_
        rw [← hc]
        simp [cartanElt, cartanVec, Pi.single_apply]
      rw [map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply, hv]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span RootWord.gen))
    · rcases lt_or_gt_of_ne (rootDegree_ne_zero hη.1 hη.2.1) with h | h
      · refine Submodule.subset_span ?_
        simpa using RootWord.act RootWord.gen hη h hx
      · rw [hkill η hη h x hx]
        exact zero_mem _
  | @act δ β y u hu hβ hneg hy ih =>
    rw [show ρ x (ρ y u) = ρ y (ρ x u) + ρ ⁅x, y⁆ u by rw [rep_lie_apply]; abel]
    refine add_mem ?_ ?_
    · have h := ih hη hx
      have hle : (Submodule.span ℂ {z | RootWord ρ v (δ + η) z}).map (ρ y) ≤
          Submodule.span ℂ {z | RootWord ρ v (δ + β + η) z} := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        refine Submodule.subset_span ?_
        rw [show δ + β + η = δ + η + β by abel]
        exact RootWord.act hz hβ hneg hy
      exact hle ⟨_, h, rfl⟩
    · have hxy : (⁅x, y⁆ : integralSubalgebra b w) ∈ subWeightSpace b w (η + β) :=
        b.lie_mem_weightSpace hx hy
      rw [show δ + β + η = δ + (η + β) by abel]
      rcases add_mem_integralWeights b hη (Or.inr hβ) with h | h
      · exact ih h hxy
      · have h0 : (⁅x, y⁆ : integralSubalgebra b w) = 0 :=
          Subtype.ext ((Submodule.eq_bot_iff _).1 h _ hxy)
        rw [h0, map_zero, LinearMap.zero_apply]
        exact zero_mem _

omit hv hkill in
/-- A root of positive degree that is not a sum of two. -/
def IsIndecomposable (w : ι → ℝ) (β : ι → ℤ) : Prop :=
  β ∈ integralRoots b w ∧ 0 < rootDegree β ∧
    ∀ γ ∈ integralRoots b w, ∀ η ∈ integralRoots b w,
      0 < rootDegree γ → 0 < rootDegree η → γ + η ≠ β

omit [FiniteDimensional ℂ L] hv hkill in
/-- A property additive on roots that holds on the indecomposable ones holds on the positive
ones. -/
theorem forall_pos_of_forall_indecomposable (g : (ι → ℤ) →+ ℝ)
    (h : ∀ β, IsIndecomposable (b := b) w β → 0 ≤ g β) {β : ι → ℤ} (hβ : β ∈ integralRoots b w)
    (hpos : 0 < rootDegree β) : 0 ≤ g β := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, rootDegree β ≤ N := ⟨_, Int.self_le_toNat _⟩
  induction N generalizing β with
  | zero => omega
  | succ N ih =>
    by_cases hd : IsIndecomposable (b := b) w β
    · exact h β hd
    simp only [IsIndecomposable, hβ, hpos, true_and] at hd
    push Not at hd
    obtain ⟨γ, hγ, η, hη, hγ0, hη0, rfl⟩ := hd
    rw [map_add] at hN ⊢
    exact add_nonneg (ih hγ hγ0 (by push_cast at hN; omega)) (ih hη hη0 (by push_cast at hN; omega))

omit [FiniteDimensional ℂ L] in
/-- A power of a root vector takes the span of some words to that of the moved words. -/
theorem pow_apply_mem_span {δ η : ι → ℤ} {u : V}
    (hu : u ∈ Submodule.span ℂ {z | RootWord ρ v δ z}) (hη : η ∈ integralWeights b w)
    {x : integralSubalgebra b w} (hx : x ∈ subWeightSpace b w η) (j : ℕ) :
    (ρ x ^ j) u ∈ Submodule.span ℂ {z | RootWord ρ v (δ + j • η) z} := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    refine (Submodule.map_span_le (ρ x) _ _).2 (fun z hz => ?_) ⟨_, ih, rfl⟩
    exact RootWord.apply_mem_span hv hkill hz hη hx

omit [FiniteDimensional ℂ L] hkill in
/-- A span of words consists of vectors of their weight. -/
theorem apply_cartanElt_of_mem_span {δ : ι → ℤ} {u : V}
    (hu : u ∈ Submodule.span ℂ {z | RootWord ρ v δ z}) (x : ι → ℝ) :
    ρ (cartanElt w x) u = ((ν x + rootForm b δ x : ℝ) : ℂ) • u := by
  induction hu using Submodule.span_induction with
  | mem z hz => exact RootWord.weight hv hz x
  | zero => rw [map_zero, smul_zero]
  | add a c _ _ ha hc => rw [map_add, ha, hc, smul_add]
  | smul t a _ ha => rw [map_smul, ha, smul_comm]

omit [FiniteDimensional ℂ L] hv hkill in
/-- A non-zero span of words has a word. -/
theorem exists_rootWord_of_mem_span {δ : ι → ℤ} {u : V}
    (hu : u ∈ Submodule.span ℂ {z | RootWord ρ v δ z}) (hu0 : u ≠ 0) :
    ∃ z, RootWord ρ v δ z := by
  by_contra! h
  rw [show {z | RootWord ρ v δ z} = ∅ from Set.eq_empty_iff_forall_notMem.2 h,
    Submodule.span_empty, Submodule.mem_bot] at hu
  exact hu0 hu

omit [FiniteDimensional ℂ L] hv hkill in
/-- The degree of a word is not positive. -/
theorem RootWord.rootDegree_nonpos {δ : ι → ℤ} {u : V} (hu : RootWord ρ v δ u) :
    rootDegree δ ≤ 0 := by
  induction hu with
  | gen => simp
  | act _ _ hneg _ ih => rw [map_add]; omega

namespace IsCompactFrame

omit hv hkill

variable [IsKilling ℂ L] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame G φ b τ)

include hF

/-- The triple of an integral root inside the subalgebra. -/
theorem exists_subTriple {β : ι → ℤ} (hβ : β ∈ integralRoots b w) :
    ∃ e f : integralSubalgebra b w, e ∈ subWeightSpace b w β ∧ e ≠ 0 ∧
      f ∈ subWeightSpace b w (-β) ∧
      ⁅e, f⁆ = cartanElt w (hF.alcoveSystem.coroot (rootForm b β)) ∧
      ⁅⁅e, f⁆, f⁆ = -((2 : ℂ) • f) ∧ ⁅⁅f, e⁆, e⁆ = -((2 : ℂ) • e) := by
  obtain ⟨e, f, he, hf, h2, ht⟩ := hF.exists_triple_coroot hβ.1 hβ.2.1
  set γ := corootOf b τ (rootForm b β)
  let e' : integralSubalgebra b w := ⟨e, mem_integralSubalgebra b (Or.inr hβ) he⟩
  let f' : integralSubalgebra b w :=
    ⟨f, mem_integralSubalgebra b (Or.inr (hF.neg_mem_integralRoots hβ)) hf⟩
  refine ⟨e', f', he, fun h => ht.e_ne_zero (congrArg Subtype.val h), hf, Subtype.ext ht.lie_e_f,
    Subtype.ext ?_, Subtype.ext ?_⟩
  · show ⁅⁅e, f⁆, f⁆ = -((2 : ℂ) • f)
    rw [ht.lie_e_f, ht.lie_h_f_nsmul, ofNat_smul_eq_nsmul ℂ 2 f]
  · show ⁅⁅f, e⁆, e⁆ = -((2 : ℂ) • e)
    rw [← lie_skew f e, neg_lie, ht.lie_e_f, ht.lie_h_e_nsmul, ofNat_smul_eq_nsmul ℂ 2 e]

include hv hkill in
/-- **The heights of the weights of the words are bounded.** -/
theorem exists_degree_bound (hν : ∀ β ∈ integralRoots b w, 0 < rootDegree β →
      ∃ m : ℤ, ν (hF.alcoveSystem.coroot (rootForm b β)) = m)
    (hnil : ∀ β, IsIndecomposable (b := b) w β → ∀ f ∈ subWeightSpace b w (-β), ∀ u,
      ∃ r, (ρ f ^ r) u = 0) :
    ∃ C : ℕ, ∀ δ u, RootWord ρ v δ u → u ≠ 0 → -rootDegree δ ≤ C := by
  set S := hF.alcoveSystem
  set N : ι → ℝ := (LinearMap.BilinForm.toDual S.form hF.nondegenerate_form).symm ν with hN
  have hNz : ∀ z, S.form N z = ν z := fun z => by
    rw [hN, ← LinearMap.BilinForm.toDual_def hF.nondegenerate_form, LinearEquiv.apply_symm_apply]
  let D : (ι → ℤ) →+ (ι → ℝ) :=
    AddMonoidHom.mk' (fun δ => hF.weightVec (rootWeight b δ)) fun δ η => by
      rw [rootWeight_add, weightVec_add]
  have hD : ∀ δ z, S.form (D δ) z = rootForm b δ z := fun δ z => by
    rw [← weightForm_rootWeight]
    exact hF.form_weightVec _ _
  set c : ℝ := S.form N N
  have hc : 0 ≤ c := by
    by_cases h : N = 0
    · simp [c, h]
    · exact (S.form_pos N h).le
  have key : ∀ (r : ℕ) δ u, u ∈ Submodule.span ℂ {z | RootWord ρ v δ z} → u ≠ 0 →
      -rootDegree δ ≤ r → S.form (N + D δ) (N + D δ) ≤ c := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro δ u hu hu0 hr
      obtain ⟨z, hz⟩ := exists_rootWord_of_mem_span hu hu0
      by_cases hdom : ∀ β, IsIndecomposable (b := b) w β → 0 ≤ S.form (N + D δ) (D β)
      · let g : (ι → ℤ) →+ ℝ := AddMonoidHom.mk' (fun η => S.form (N + D δ) (D η))
          fun η η' => by rw [map_add D, map_add (S.form (N + D δ))]
        have hg : g δ ≤ 0 := hz.apply_nonpos g fun β hβ hneg => by
          have h := forall_pos_of_forall_indecomposable (b := b) g hdom
            (hF.neg_mem_integralRoots hβ) (by rw [map_neg]; omega)
          rwa [map_neg, Left.nonneg_neg_iff] at h
        have hd : 0 ≤ S.form (D δ) (D δ) := by
          by_cases h : D δ = 0
          · simp [h]
          · exact (S.form_pos _ h).le
        change S.form (N + D δ) (D δ) ≤ 0 at hg
        simp only [map_add, LinearMap.add_apply] at hg ⊢
        linarith [S.form_comm (D δ) N]
      · push Not at hdom
        obtain ⟨β, hβ, hneg⟩ := hdom
        have hroot : rootForm b β ∈ S.roots := rootForm_mem_rootForms_of_mem hβ.1
        set γ := S.coroot (rootForm b β) with hγdef
        obtain ⟨e, f, he, -, hf, hef, hff, hee⟩ := hF.exists_subTriple (w := w) hβ.1
        obtain ⟨m, hm⟩ := hν β hβ.1 hβ.2.1
        obtain ⟨l, hl⟩ : ∃ l : ℤ, rootForm b δ γ = l := by
          choose q hq using S.coroot_integral _ hroot
          exact ⟨∑ j, q j * ∑ i, δ i * b.A i j, by simp [rootForm_apply, hq, γ]⟩
        have hγ : 0 < S.form γ γ := S.form_coroot_pos hroot
        have hDβ : ∀ y, S.form y γ = S.form γ γ / 2 * S.form y (D β) := fun y => by
          rw [S.form_comm y (D β), hD]
          exact S.form_coroot _ hroot y
        have hval : S.form (N + D δ) γ = m + l := by
          rw [map_add, LinearMap.add_apply, hNz, hD, hm, hl]
        have hlt : m + l < 0 := by
          have h := hDβ (N + D δ)
          rw [hval] at h
          have : ((m : ℝ) + l) < 0 := by
            rw [h]
            exact mul_neg_of_pos_of_neg (by linarith) hneg
          exact_mod_cast this
        obtain ⟨k, hk⟩ : ∃ k : ℕ, -(m + l) = k := ⟨(-(m + l)).toNat, by omega⟩
        obtain ⟨p, hp, hp0⟩ : ∃ p, (ρ f ^ p) u ≠ 0 ∧ (ρ f ^ (p + 1)) u = 0 := by
          obtain ⟨r, hr⟩ := hnil β hβ f hf u
          induction r with
          | zero => exact absurd (by simpa using hr) hu0
          | succ r ihr =>
            by_cases h : (ρ f ^ r) u = 0
            · exact ihr h
            · exact ⟨r, h, hr⟩
        have hη : -β ∈ integralWeights b w := Or.inr (hF.neg_mem_integralRoots hβ.1)
        have hw0 := pow_apply_mem_span hv hkill hu hη hf p
        have hwt : ρ ⁅f, e⁆ ((ρ f ^ p) u) = ((k + 2 * p : ℕ) : ℂ) • (ρ f ^ p) u := by
          rw [← lie_skew f e, hef, map_neg, LinearMap.neg_apply,
            apply_cartanElt_of_mem_span hv hw0, ← neg_smul]
          congr 1
          have h1 : rootForm b (δ + p • -β) γ = (l : ℝ) - 2 * p := by
            have h := map_add (rootHeight b γ) δ (p • -β)
            rw [map_nsmul, map_neg, rootHeight_apply, rootHeight_apply, rootHeight_apply,
              S.apply_coroot _ hroot, hl] at h
            rw [h, nsmul_eq_mul]
            ring
          rw [hγdef] at h1
          rw [hm, h1]
          have h2 : ((k : ℤ) : ℝ) = ((-(m + l) : ℤ) : ℝ) := by rw [hk]
          push_cast at h2 ⊢
          exact_mod_cast (show (-((m : ℝ) + (l - 2 * p))) = k + 2 * p by linarith)
        have hne : ∀ j, j ≤ k + 2 * p → (ρ e ^ j) ((ρ f ^ p) u) ≠ 0 := by
          intro j
          induction j with
          | zero => exact fun _ => by simpa using hp
          | succ j ihj =>
            intro hj h0
            have h := lower_apply_pow_succ ρ hee
              (by rw [← Module.End.mul_apply, ← pow_succ']; exact hp0) hwt j
            rw [h0, map_zero] at h
            rcases smul_eq_zero.1 h.symm with h | h
            · rcases mul_eq_zero.1 h with h | h
              · exact Nat.cast_add_one_ne_zero j h
              · rw [sub_eq_zero, Nat.cast_inj] at h
                omega
            · exact ihj (by omega) h
        have hu' := pow_apply_mem_span hv hkill hw0 (Or.inr hβ.1) he (k + p)
        have hne' := hne (k + p) (by omega)
        rw [show δ + p • -β + (k + p) • β = δ + k • β by rw [add_smul, smul_neg]; abel] at hu'
        obtain ⟨z', hz'⟩ := exists_rootWord_of_mem_span hu' hne'
        have hdeg : rootDegree (δ + k • β) ≤ 0 := hz'.rootDegree_nonpos
        rw [map_add, map_nsmul, nsmul_eq_mul] at hdeg
        have hk1 : 1 ≤ k := by omega
        have hkβ : 0 < (k : ℤ) * rootDegree β := mul_pos (by exact_mod_cast hk1) hβ.2.1
        obtain ⟨r', hr'⟩ : ∃ r' : ℕ, -rootDegree (δ + k • β) = r' :=
          ⟨(-rootDegree (δ + k • β)).toNat, by
            rw [map_add, map_nsmul, nsmul_eq_mul]
            omega⟩
        have hlast := ih r' (by rw [map_add, map_nsmul, nsmul_eq_mul] at hr'; omega) _ _ hu' hne'
          hr'.le
        have hab : S.form γ γ / 2 * S.form (N + D δ) (D β) = -(k : ℝ) := by
          rw [← hDβ, hval]
          exact_mod_cast (show (m + l : ℤ) = -(k : ℤ) by omega)
        have hbb : S.form γ γ / 2 * S.form (D β) (D β) = 2 := by
          rw [← hDβ, hD]
          exact S.apply_coroot _ hroot
        have hsame : S.form (N + D (δ + k • β)) (N + D (δ + k • β)) =
            S.form (N + D δ) (N + D δ) := by
          rw [map_add D, map_nsmul D, ← add_assoc, ← Nat.cast_smul_eq_nsmul ℝ]
          set a := N + D δ
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [S.form_comm (D β) a]
          have hγ2 : S.form γ γ / 2 ≠ 0 := by positivity
          have h : S.form γ γ / 2 * (2 * (k : ℝ) * S.form a (D β) +
              (k : ℝ) * k * S.form (D β) (D β)) = 0 := by
            rw [mul_add, show S.form γ γ / 2 * (2 * (k : ℝ) * S.form a (D β)) =
              2 * k * (S.form γ γ / 2 * S.form a (D β)) by ring,
              show S.form γ γ / 2 * ((k : ℝ) * k * S.form (D β) (D β)) =
                k * k * (S.form γ γ / 2 * S.form (D β) (D β)) by ring, hab, hbb]
            ring
          rcases mul_eq_zero.1 h with h | h
          · exact absurd h hγ2
          · linarith
        rwa [hsame] at hlast
  obtain ⟨u₀, hu₀⟩ := S.exists_simple_eq fun _ => 1
  refine ⟨⌈2 * c + S.form u₀ u₀⌉₊, fun δ u hu hu0 => ?_⟩
  have hQ := key _ δ u (Submodule.subset_span hu) hu0 (Int.self_le_toNat _)
  have hdeg : S.form (D δ) u₀ = rootDegree δ := by
    rw [hD, hF.rootForm_eq_sum_simple]
    simp [rootDegree, S, hu₀]
  have hnn : ∀ y, 0 ≤ S.form y y := fun y => by
    by_cases h : y = 0
    · simp [h]
    · exact (S.form_pos _ h).le
  have h1 := hnn (N + D δ + N)
  have h2 := hnn (D δ + u₀)
  have h3 := S.form_comm (D δ) u₀
  have h4 := S.form_comm (D δ) N
  have h5 := hnn u₀
  simp only [map_add, LinearMap.add_apply] at h1 h2 hQ
  have : (-rootDegree δ : ℝ) ≤ ⌈2 * c + S.form u₀ u₀⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
  exact_mod_cast this

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] [DecidableEq ι] hF in
/-- There is a linear form with given real values on the Cartan subalgebra that vanishes on the
root spaces. -/
theorem exists_extend_zero (b : LieAlgebra.Basis ι H) (ν : Dual ℝ (ι → ℝ)) :
    ∃ χ : L →ₗ[ℂ] ℂ, (∀ x, χ (cartanVec b x) = ν x) ∧
      ∀ β ≠ 0, ∀ y ∈ b.weightSpace β, χ y = 0 := by
  classical
  have hc : IsCompl H.toSubmodule (⨆ β, ⨆ (_ : β ≠ 0), b.weightSpace β) := by
    rw [← b.weightSpace_zero]
    refine ⟨b.iSupIndep_weightSpace 0, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    rw [← b.iSup_weightSpace]
    refine iSup_le fun β => ?_
    by_cases h : β = 0
    · exact h ▸ le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le β h le_rfl)
  obtain ⟨μ, hμ⟩ := b.exists_dual fun i => (ν (Pi.single i 1) : ℂ)
  refine ⟨μ.comp (Submodule.projectionOnto _ _ hc), fun x => ?_, fun β hβ y hy => ?_⟩
  · have hx : cartanVec b x ∈ H.toSubmodule := sum_mem fun j _ => H.smul_mem _ (b.h' j).2
    have hsum : (⟨cartanVec b x, hx⟩ : H.toSubmodule) = ∑ j, (x j : ℂ) • b.h' j :=
      Subtype.ext (by simp [cartanVec, LieAlgebra.Basis.h'])
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hc hx]
    show μ (⟨cartanVec b x, hx⟩ : H.toSubmodule) = _
    rw [hsum]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [hμ]
  · rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_right hc
      (Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ hy)), map_zero]

/-- The lowering vectors of an indecomposable root are locally nilpotent. -/
theorem exists_pow_apply_eq_zero_of_indecomposable
    (hv : ∀ x, ρ (cartanElt w x) v = (ν x : ℂ) • v)
    (hkill : ∀ β ∈ integralRoots b w, 0 < rootDegree β → ∀ x ∈ subWeightSpace b w β, ρ x v = 0)
    (hgen : ∀ S : Submodule ℂ V, v ∈ S → (∀ x, ∀ u ∈ S, ρ x u ∈ S) → S = ⊤)
    (hsing : ∀ u, (∀ x ∈ sector b w {β | β ∈ integralRoots b w ∧ 0 < rootDegree β}, ρ x u = 0) →
      ∃ c : ℂ, u = c • v)
    {ψ : V →ₗ[ℂ] ℂ} (hψv : ψ v = 1)
    (hψ : ∀ β ∈ integralRoots b w, rootDegree β < 0 →
      ∀ x ∈ subWeightSpace b w β, ∀ u, ψ (ρ x u) = 0)
    {β : ι → ℤ} (hβ : IsIndecomposable (b := b) w β)
    (hm : ∃ m : ℕ, ν (hF.alcoveSystem.coroot (rootForm b β)) = m)
    {f : integralSubalgebra b w} (hf : f ∈ subWeightSpace b w (-β)) (u : V) :
    ∃ r, (ρ f ^ r) u = 0 := by
  obtain ⟨e, f₀, he, he0, hf₀, hef, hff, hee⟩ := hF.exists_subTriple (w := w) hβ.1
  have hneg := hF.neg_mem_integralRoots hβ.1
  have hdeg : rootDegree (-β) < 0 := by rw [map_neg]; linarith [hβ.2.1]
  have hf₀0 : (f₀ : L) ≠ 0 := fun h => he0 <| by
    have h' : f₀ = 0 := Subtype.ext h
    rw [h', zero_lie, zero_lie, eq_comm, neg_eq_zero] at hee
    exact (smul_eq_zero.1 hee).resolve_left two_ne_zero
  obtain ⟨t, ht⟩ := exists_eq_smul_of_mem_weightSpace (neg_ne_zero.2 hβ.1.1) hf₀ hf₀0 hf
  obtain rfl : f = t • f₀ := Subtype.ext ht
  suffices h : ∃ r, (ρ f₀ ^ r) u = 0 by
    obtain ⟨r, hr⟩ := h
    exact ⟨r, by rw [map_smul, smul_pow, LinearMap.smul_apply, hr, smul_zero]⟩
  obtain ⟨m, hm⟩ := hm
  have hev : ρ e v = 0 := hkill β hβ.1 hβ.2.1 e he
  have hefv : ρ ⁅e, f₀⁆ v = (m : ℂ) • v := by rw [hef, hv, hm, Complex.ofReal_natCast]
  obtain ⟨r, hr⟩ : ∃ r, (ρ f₀ ^ r) v = 0 := by
    refine exists_pow_apply_eq_zero_of_singular ρ hff hev hefv
      (sector b w {γ | (γ ∈ integralRoots b w ∧ 0 < rootDegree γ) ∧ γ ≠ β}) (fun x hx => ?_)
      (fun x hx => ?_) (fun z hz hez => hsing z fun x hx => ?_) hψv
      fun z => hψ _ hneg hdeg f₀ hf₀ z
    · refine lie_mem_sector (T₁ := {-β}) (fun α hα γ hγ => ?_)
        (mem_sector (Set.mem_singleton _) hf₀) hx
      obtain rfl : α = -β := hα
      obtain ⟨⟨hγ, hγ0⟩, hγβ⟩ := hγ
      rcases add_mem_integralRoots hneg hγ with h | h | h
      · exact absurd (neg_add_eq_zero.1 h).symm hγβ
      · refine Or.inl ⟨⟨h, ?_⟩, fun hbad => ?_⟩
        · by_contra hle
          have hlt : rootDegree (-β + γ) < 0 :=
            lt_of_le_of_ne (not_lt.1 hle) (rootDegree_ne_zero h.1 h.2.1)
          refine hβ.2.2 γ hγ _ (hF.neg_mem_integralRoots h) hγ0 ?_ (by abel)
          rw [map_neg]
          linarith
        · refine hγ.2.1 ?_
          rw [show γ = β + β from eq_add_of_neg_add_eq hbad]
          exact weightSpace_add_self_eq_bot hβ.1.1 hβ.1.2.1
      · exact Or.inr h
    · exact sector_induction (P := fun x => ρ x v = 0) (fun γ hγ x hx => hkill γ hγ.1.1 hγ.1.2 x hx)
        (by simp) (fun x y hx hy => by simp [hx, hy]) hx
    · refine sector_induction (P := fun x => ρ x z = 0) (fun γ hγ x hx => ?_) (by simp)
        (fun x y hx hy => by simp [hx, hy]) hx
      by_cases h : γ = β
      · subst h
        obtain ⟨t, ht⟩ := exists_eq_smul_of_mem_weightSpace hβ.1.1 he
          (fun h => he0 (Subtype.ext h)) hx
        obtain rfl : x = t • e := Subtype.ext ht
        rw [map_smul, LinearMap.smul_apply, hez, smul_zero]
      · exact hz x (mem_sector
          (T := {γ | (γ ∈ integralRoots b w ∧ 0 < rootDegree γ) ∧ γ ≠ β}) ⟨hγ, h⟩ hx)
  exact exists_pow_apply_eq_zero_of_cyclic ρ
    (exists_iterate_lie_eq_zero (neg_ne_zero.2 hβ.1.1) hf₀) hr hgen u

/-- **A form dominant and integral for the roots integral at `w` is the highest weight of a
finite-dimensional module of their subalgebra.**  The module is irreducible. -/
theorem exists_integral_module (w : ι → ℝ) (ν : Dual ℝ (ι → ℝ))
    (hν : ∀ β ∈ integralRoots b w, 0 < rootDegree β →
      ∃ m : ℕ, ν (hF.alcoveSystem.coroot (rootForm b β)) = m) :
    ∃ (k : ℕ) (π : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ), 0 < k ∧
      (∀ x ∈ integralSubalgebra b w, ∀ y ∈ integralSubalgebra b w,
        π ⁅x, y⁆ = π x * π y - π y * π x) ∧
      (∀ W : Submodule ℂ (Fin k → ℂ), (∀ x ∈ integralSubalgebra b w, ∀ u ∈ W, π x *ᵥ u ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      Submodule.span ℂ {u : Fin k → ℂ | ∃ δ : ι → ℤ, ∀ x,
        π (cartanVec b x) *ᵥ u = ((ν x + rootForm b δ x : ℝ) : ℂ) • u} = ⊤ := by
  classical
  obtain ⟨χ, hχν, hχ0⟩ := exists_extend_zero b ν
  let low : ℤ → Set (ι → ℤ) := fun q => {β | β ∈ integralWeights b w ∧ -rootDegree β ≤ q}
  let Fil : ℤ → Submodule ℂ (integralSubalgebra b w) := fun q => sector b w (low q)
  let neg : Set (ι → ℤ) := {β | β ∈ integralRoots b w ∧ rootDegree β < 0}
  let pos : Set (ι → ℤ) := {β | β ∈ integralRoots b w ∧ 0 < rootDegree β}
  let A : LieSubalgebra ℂ (integralSubalgebra b w) :=
    { sector b w neg with
      lie_mem' := fun hx hy => lie_mem_sector (fun β hβ γ hγ => by
        rcases add_mem_integralRoots hβ.1 hγ.1 with h | h | h
        · have := congrArg (rootDegree (ι := ι)) h
          rw [map_add, map_zero] at this
          linarith [hβ.2, hγ.2]
        · exact Or.inl ⟨h, by rw [map_add]; linarith [hβ.2, hγ.2]⟩
        · exact Or.inr h) hx hy }
  have hbr : ∀ {p q : ℤ} {x y}, x ∈ Fil p → y ∈ Fil q → ⁅x, y⁆ ∈ Fil (p + q) :=
    fun {p q x y} hx hy => lie_mem_sector (T₁ := low p) (T₂ := low q) (T₃ := low (p + q))
      (fun β hβ γ hγ => (add_mem_integralWeights b hβ.1 hγ.1).imp_left
      fun h => ⟨h, by rw [map_add]; linarith [hβ.2, hγ.2]⟩) hx hy
  let P : LieSubalgebra ℂ (integralSubalgebra b w) :=
    { Fil 0 with lie_mem' := fun hx hy => by simpa using hbr hx hy }
  have hzero : (0 : ι → ℤ) ∈ integralWeights b w := Or.inl rfl
  have hposFil : sector b w pos = Fil (-1) :=
    le_antisymm (sector_mono fun β hβ => ⟨Or.inr hβ.1, by linarith [hβ.2]⟩)
      (sector_mono fun β hβ => by
        rcases hβ.1 with rfl | h
        · have h := hβ.2
          rw [map_zero] at h
          omega
        · exact ⟨h, by linarith [hβ.2]⟩)
  have hall : ∀ x, x ∈ sector b w (integralWeights b w) := fun x => by
    rw [sector_integralWeights]; exact Submodule.mem_top
  let χ' : integralSubalgebra b w →ₗ[ℂ] ℂ := χ.comp (integralSubalgebra b w).toSubmodule.subtype
  have hχ' : ∀ {T : Set (ι → ℤ)}, (∀ β ∈ T, β ≠ 0) → ∀ x ∈ sector b w T, χ' x = 0 :=
    fun hT x hx => sector_induction (P := fun x => χ' x = 0)
      (fun β hβ x hx => hχ0 β (hT β hβ) (x : L) hx) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) hx
  have hexh : ∀ x, ∃ q, x ∈ Fil q := fun x => by
    refine sector_induction (P := fun x => ∃ q, x ∈ Fil q)
      (fun β hβ x hx => ⟨-rootDegree β, mem_sector (T := low _) ⟨hβ, le_rfl⟩ hx⟩)
      ⟨0, zero_mem _⟩ ?_ (hall x)
    rintro x y ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨max p q, add_mem
      (sector_mono (T := low p) (T' := low (max p q))
        (fun β hβ => ⟨hβ.1, hβ.2.trans (le_max_left p q)⟩) hp)
      (sector_mono (T := low q) (T' := low (max p q))
        (fun β hβ => ⟨hβ.1, hβ.2.trans (le_max_right p q)⟩) hq)⟩
  have htop : ∀ x, ∃ a ∈ A, x - a ∈ P := fun x => by
    refine sector_induction (P := fun x => ∃ a ∈ A, x - a ∈ P) (fun β hβ x hx => ?_)
      ⟨0, zero_mem _, by simp⟩ ?_ (hall x)
    · by_cases h : rootDegree β < 0
      · refine ⟨x, mem_sector (T := neg) ⟨?_, h⟩ hx, by simp⟩
        rcases hβ with rfl | hβ
        · simp at h
        · exact hβ
      · refine ⟨0, zero_mem _, ?_⟩
        rw [sub_zero]
        exact mem_sector (T := low 0) ⟨hβ, by linarith⟩ hx
    · rintro x y ⟨a, ha, ha'⟩ ⟨c, hc, hc'⟩
      exact ⟨a + c, add_mem ha hc, by
        rw [show x + y - (a + c) = (x - a) + (y - c) by abel]
        exact add_mem ha' hc'⟩
  have hPdec : ∀ p ∈ P, ∃ h ∈ subWeightSpace b w 0, p - h ∈ sector b w pos := fun p hp => by
    refine sector_induction (P := fun p => ∃ h ∈ subWeightSpace b w 0, p - h ∈ sector b w pos)
      (fun β hβ x hx => ?_) ⟨0, zero_mem _, by simp⟩ ?_ hp
    · rcases hβ.1 with rfl | h
      · exact ⟨x, hx, by simp⟩
      · exact ⟨0, zero_mem _, by
          simpa using mem_sector (T := pos)
            ⟨h, lt_of_le_of_ne (by linarith [hβ.2]) (rootDegree_ne_zero h.1 h.2.1).symm⟩ hx⟩
    · rintro x y ⟨a, ha, ha'⟩ ⟨c, hc, hc'⟩
      exact ⟨a + c, add_mem ha hc, by
        rw [show x + y - (a + c) = (x - a) + (y - c) by abel]
        exact add_mem ha' hc'⟩
  have hposP : ∀ x ∈ sector b w pos, x ∈ P := fun x hx => by
    exact sector_mono (T := pos) (T' := low 0)
      (fun β hβ => ⟨Or.inr hβ.1, by linarith [hβ.2]⟩) hx
  have hχbr : ∀ p ∈ P, ∀ q ∈ P, χ' ⁅p, q⁆ = 0 := by
    intro p hp q hq
    refine sector_induction (P := fun p => χ' ⁅p, q⁆ = 0) (fun β hβ x hx => ?_) (by simp)
      (fun x y hx hy => by rw [add_lie, map_add, hx, hy, add_zero]) hp
    refine sector_induction (P := fun q => χ' ⁅x, q⁆ = 0) (fun γ hγ y hy => ?_) (by simp)
      (fun y z hy hz => by rw [lie_add, map_add, hy, hz, add_zero]) hq
    have hxy : ((⁅x, y⁆ : integralSubalgebra b w) : L) ∈ b.weightSpace (β + γ) :=
      b.lie_mem_weightSpace hx hy
    by_cases h : β + γ = 0
    · have hd : rootDegree β + rootDegree γ = 0 := by rw [← map_add, h, map_zero]
      have hβ0 : β = 0 := by
        rcases hβ.1 with h' | h'
        · exact h'
        · exact absurd (by linarith [hβ.2, hγ.2]) (rootDegree_ne_zero h'.1 h'.2.1)
      subst hβ0
      rw [zero_add] at h
      subst h
      have hxH : (x : L) ∈ H.toSubmodule := by rw [← b.weightSpace_zero]; exact hx
      have hyH : (y : L) ∈ H.toSubmodule := by rw [← b.weightSpace_zero]; exact hy
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
        (show (x : L) ∈ Submodule.span ℂ (Set.range b.h) by rw [← b.coe_cartan_eq_span]; exact hxH)
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
        (show (y : L) ∈ Submodule.span ℂ (Set.range b.h) by rw [← b.coe_cartan_eq_span]; exact hyH)
      show χ ⁅(x : L), (y : L)⁆ = 0
      rw [← hc, ← hd]
      simp [lie_sum, sum_lie, b.lie_h_h]
    · exact hχ0 _ h _ hxy
  obtain ⟨V, _, _, ρ, v, hv, hirr, hgenA, -, hsing, ψ, hψv, hψA⟩ :=
    exists_irreducible_highestWeight Fil hbr hexh A P (subWeightSpace b w 0)
      (sector b w pos) χ' htop hPdec
      (fun h hh => mem_sector (T := low 0) ⟨hzero, by simp⟩ hh) hposP
      (fun h hh a ha => lie_mem_sector (T₁ := {0})
        (fun α hα γ hγ => Or.inl (by rw [show α = 0 from hα, zero_add]; exact hγ))
        (mem_sector (Set.mem_singleton _) hh) ha)
      (fun h hh a ha => lie_mem_sector (T₁ := {0})
        (fun α hα γ hγ => Or.inl (by rw [show α = 0 from hα, zero_add]; exact hγ))
        (mem_sector (Set.mem_singleton _) hh) ha)
      (fun {q x} hq hx =>
        sector_mono (T := low q) (T' := low 0) (fun β hβ => ⟨hβ.1, hβ.2.trans hq⟩) hx)
      (fun {q x} hq hx => hposFil.ge
        (sector_mono (T := low q) (T' := low (-1)) (fun β hβ => ⟨hβ.1, hβ.2.trans hq⟩) hx))
      (fun x hx => hposFil.le hx) (hχ' (T := neg) fun β hβ => hβ.1.1)
      (hχ' (T := pos) fun β hβ => hβ.1.1) hχbr
  have hv' : ∀ x, ρ (cartanElt w x) v = (ν x : ℂ) • v := fun x => by
    rw [hv _ (mem_sector (T := low 0) ⟨hzero, by simp⟩
      (show (cartanElt w x : integralSubalgebra b w) ∈ subWeightSpace b w 0 by
        show cartanVec b x ∈ b.weightSpace 0
        rw [b.weightSpace_zero]
        exact sum_mem fun j _ => H.smul_mem _ (b.h' j).2))]
    congr 1
    exact hχν x
  have hkill : ∀ β ∈ integralRoots b w, 0 < rootDegree β → ∀ x ∈ subWeightSpace b w β,
      ρ x v = 0 := fun β hβ hpos x hx => by
    rw [hv _ (mem_sector (T := low 0) ⟨Or.inr hβ, by linarith⟩ hx),
      show χ' x = 0 from hχ0 β hβ.1 _ hx,
      zero_smul]
  have hgen : ∀ S : Submodule ℂ V, v ∈ S → (∀ x, ∀ u ∈ S, ρ x u ∈ S) → S = ⊤ :=
    fun S hS h => hgenA S hS fun a _ u hu => h a u hu
  obtain ⟨C, hC⟩ := hF.exists_degree_bound hv' hkill
    (fun β hβ hpos => (hν β hβ hpos).elim fun m hm => ⟨m, by rw [hm, Int.cast_natCast]⟩)
    fun β hβ f hf u => hF.exists_pow_apply_eq_zero_of_indecomposable hv' hkill hgen hsing hψv
      (fun γ hγ hneg x hx u => hψA x (mem_sector (T := neg) ⟨hγ, hneg⟩ hx) u) hβ
      (hν β hβ.1 hβ.2.1) hf u
  let step : Submodule ℂ V → Submodule ℂ V :=
    fun W => W ⊔ Submodule.map₂ ρ.toLinearMap ⊤ W
  let M : ℕ → Submodule ℂ V := fun r => step^[r] (Submodule.span ℂ {v})
  have hMsucc : ∀ r, M (r + 1) = M r ⊔ Submodule.map₂ ρ.toLinearMap ⊤ (M r) := fun r =>
    Function.iterate_succ_apply' step r _
  have hMfg : ∀ r, (M r).FG := fun r => by
    induction r with
    | zero => exact Submodule.fg_span_singleton v
    | succ r ih => rw [hMsucc]; exact ih.sup (Submodule.FG.map₂ _ Module.Finite.fg_top ih)
  have hMv : ∀ r, v ∈ M r := fun r => by
    induction r with
    | zero => exact Submodule.mem_span_singleton_self v
    | succ r ih => rw [hMsucc]; exact Submodule.mem_sup_left ih
  have hMword : ∀ δ u, RootWord ρ v δ u → ∀ r : ℕ, -rootDegree δ ≤ r → u ∈ M r := by
    intro δ u hu
    induction hu with
    | gen => exact fun r _ => hMv r
    | @act δ β x u hu hβ hneg hx ih =>
      intro r hr
      have := hu.rootDegree_nonpos
      rw [map_add] at hr
      obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hMsucc]
      exact Submodule.mem_sup_right
        (Submodule.apply_mem_map₂ _ Submodule.mem_top (ih r (by omega)))
  let T : Submodule ℂ V := Submodule.span ℂ {u | ∃ δ, RootWord ρ v δ u}
  have hT : T = ⊤ := hgenA T (Submodule.subset_span ⟨0, RootWord.gen⟩) fun a ha u hu => by
    refine sector_induction (P := fun a => ρ a u ∈ T) (fun β hβ x hx => ?_) (by simp)
      (fun x y hx hy => by rw [map_add, LinearMap.add_apply]; exact add_mem hx hy) ha
    refine (Submodule.map_span_le (ρ x) _ _).2 (fun z hz => ?_) ⟨u, hu, rfl⟩
    obtain ⟨δ, hz⟩ := hz
    exact Submodule.subset_span ⟨δ + β, RootWord.act hz hβ.1 hβ.2 hx⟩
  have : Module.Finite ℂ V := by
    refine ⟨?_⟩
    rw [show (⊤ : Submodule ℂ V) = M C from le_antisymm ?_ le_top]
    · exact hMfg C
    · rw [← hT]
      refine Submodule.span_le.2 fun u ⟨δ, hu⟩ => ?_
      by_cases h0 : u = 0
      · rw [h0]; exact zero_mem _
      · exact hMword δ u hu C (hC δ u hu h0)
  have hv0 : v ≠ 0 := fun h => by simp [h] at hψv
  let bas := Module.finBasis ℂ V
  obtain ⟨π, hπ⟩ := ((LinearMap.toMatrixAlgEquiv bas).toLinearMap ∘ₗ ρ.toLinearMap).exists_extend
    (p := (integralSubalgebra b w).toSubmodule)
  have hπ' : ∀ x : integralSubalgebra b w, π (x : L) = LinearMap.toMatrixAlgEquiv bas (ρ x) :=
    fun x => LinearMap.congr_fun hπ x
  have hk : 0 < Module.finrank ℂ V := Module.finrank_pos_iff_exists_ne_zero.2 ⟨v, hv0⟩
  refine ⟨_, π, hk, fun x hx y hy => ?_, fun Z hZ => ?_, ?_⟩
  · rw [hπ' ⟨x, hx⟩, hπ' ⟨y, hy⟩,
      show ⁅x, y⁆ = ((⁅(⟨x, hx⟩ : integralSubalgebra b w), ⟨y, hy⟩⁆ :
        integralSubalgebra b w) : L) from rfl, hπ', LieHom.map_lie,
      LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
  · have hπu : ∀ (x : integralSubalgebra b w) u,
        π (x : L) *ᵥ bas.equivFun u = bas.equivFun (ρ x u) := fun x u => by
      rw [hπ' x]
      exact LinearMap.toMatrix_mulVec_repr bas bas (ρ x) u
    have hW := hirr (Z.comap bas.equivFun.toLinearMap) fun x u hu => by
      show bas.equivFun (ρ x u) ∈ Z
      rw [← hπu]
      exact hZ x x.2 _ hu
    have hinj := Submodule.comap_injective_of_surjective
      (f := bas.equivFun.toLinearMap) bas.equivFun.surjective
    refine hW.imp (fun h => hinj ?_) fun h => hinj ?_
    · exact h.trans ((Submodule.comap_bot _).trans
        (LinearMap.ker_eq_bot.2 bas.equivFun.injective)).symm
    · exact h.trans (Submodule.comap_top _).symm
  · refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨z, rfl⟩ := bas.equivFun.surjective u
    have hz : z ∈ T := hT ▸ Submodule.mem_top
    refine (Submodule.map_span_le bas.equivFun.toLinearMap _ _).2 (fun z hz => ?_) ⟨z, hz, rfl⟩
    obtain ⟨δ, hz⟩ := hz
    refine Submodule.subset_span ⟨δ, fun x => ?_⟩
    rw [show π (cartanVec b x) = LinearMap.toMatrixAlgEquiv bas (ρ (cartanElt w x)) from
      hπ' (cartanElt w x)]
    show LinearMap.toMatrix bas bas (ρ (cartanElt w x)) *ᵥ bas.repr z = _
    rw [LinearMap.toMatrix_mulVec_repr, RootWord.weight hv' hz, map_smul]
    rfl

/-- An integral form becomes dominant after a weight is added. -/
theorem exists_weight_add_nat (w : ι → ℝ) (ν : Dual ℝ (ι → ℝ))
    (hν : ∀ β ∈ integralRoots b w, ∃ k : ℤ, ν (hF.alcoveSystem.coroot (rootForm b β)) = k) :
    ∃ c : ι → ℤ, ∀ β ∈ integralRoots b w, 0 < rootDegree β →
      ∃ m : ℕ, (ν + weightForm c : Dual ℝ (ι → ℝ)) (hF.alcoveSystem.coroot (rootForm b β)) = m := by
  set S := hF.alcoveSystem
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ α ∈ S.roots, |ν (S.coroot α)| ≤ M :=
    ⟨S.roots.sup fun α => ⌈|ν (S.coroot α)|⌉₊, fun α hα => (Nat.le_ceil _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun α => ⌈|ν (S.coroot α)|⌉₊) hα))⟩
  refine ⟨fun _ => M, fun β hβ hpos => ?_⟩
  have hroot : rootForm b β ∈ S.roots := rootForm_mem_rootForms_of_mem hβ
  set γ := S.coroot (rootForm b β) with hγ
  have hnn := hF.coroot_nonneg hroot ((rootDegree_pos_iff hβ.1 hβ.2.1).1 hpos)
  choose q hq using S.coroot_integral _ hroot
  obtain ⟨k, hk⟩ := hν β hβ
  obtain ⟨j, hj⟩ : ∃ j, γ j ≠ 0 := Function.ne_iff.1 fun h => by
    have h2 := S.apply_coroot _ hroot
    rw [← hγ, show γ = 0 from h, map_zero] at h2
    norm_num at h2
  have hsum : (1 : ℝ) ≤ ∑ i, γ i := by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j))
    have h0 : (0 : ℝ) < q j := (lt_of_le_of_ne (hnn j) (Ne.symm hj)).trans_eq (hq j)
    have h1 : (1 : ℝ) ≤ q j := by exact_mod_cast h0
    exact h1.trans_eq (hq j).symm
  have hval : (ν + weightForm fun _ => (M : ℤ) : Dual ℝ (ι → ℝ)) γ =
      ((k + M * ∑ i, q i : ℤ) : ℝ) := by
    rw [LinearMap.add_apply, weightForm_apply, ← Finset.sum_mul, hk, hγ]
    simp only [hq]
    push_cast
    ring
  have hge : (0 : ℝ) ≤ (ν + weightForm fun _ => (M : ℤ) : Dual ℝ (ι → ℝ)) γ := by
    rw [LinearMap.add_apply, weightForm_apply, ← Finset.sum_mul]
    have h1 := abs_le.1 (hM _ hroot)
    push_cast
    nlinarith [h1.1, hsum, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  rw [hval] at hge ⊢
  refine ⟨(k + M * ∑ i, q i).toNat, ?_⟩
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by exact_mod_cast hge)]

end IsCompactFrame

end LieStrata
