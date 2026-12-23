import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Mathlib.Data.Set.Finite.List
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The lower bound of a skew primitive family

A family of skew primitive elements in a finite-dimensional bialgebra has a finite Nichols algebra
`B(q)`, and `card Γ * dim B(q) ≤ dim A`.  The comultiplication of a word is, up to shorter words on
the left, `u ⊗ 1 + ∑ ∂ i u * g i ⊗ x i`; so a combination of words of one length times group-like
elements that lies in the span of the shorter ones has all its coefficients in the null ideal.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.isNull_of_sum_mem`: the independence.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.moduleFinite_nullQuotient`: finiteness.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.card_mul_finrank_map_le`: the bound.
-/

noncomputable section

open TensorProduct FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]

/-- A right derivation shortens a monomial by one letter. -/
theorem rightD_mem_freeLength [DecidableEq ι] (q : ι → ι → k) (i : ι) {n : ℕ}
    {u : FreeAlgebra k ι} (hu : u ∈ freeLength k (n + 1)) : rightD q i u ∈ freeLength k n := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    change w.length = n + 1 at hw
    induction n generalizing w with
    | zero =>
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hw
      have h1 : (1 : FreeAlgebra k ι) ∈ freeLength k 0 :=
        Submodule.subset_span ⟨[], rfl, wordProd_nil⟩
      rw [wordProd, List.map_singleton, List.prod_singleton, rightD_ι]
      split_ifs
      · exact h1
      · exact zero_mem _
    | succ n ih =>
      match w, hw with
      | j :: w, hw =>
        rw [List.length_cons, add_left_inj] at hw
        rw [wordProd_cons, rightD_mul, rightD_ι, scaleHom_wordProd]
        refine add_mem ?_ ?_
        · split_ifs
          · rw [one_mul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)
          · rw [zero_mul]
            exact zero_mem _
        · have hle : ∀ y ∈ freeLength k n, FreeAlgebra.ι k j * y ∈ freeLength k (n + 1) := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨v, hv, rfl⟩ := hx
              exact Submodule.subset_span ⟨j :: v, by simpa using hv, wordProd_cons j v⟩
            | zero => simp
            | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
            | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
          exact hle _ (ih w hw)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- A basis of the image of a subspace lifts to that subspace. -/
theorem exists_linearIndependent_lift {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (S : Submodule k V) [FiniteDimensional k (S.map f)] :
    ∃ v : Fin (Module.finrank k (S.map f)) → V, (∀ j, v j ∈ S) ∧
      LinearIndependent k fun j => f (v j) := by
  set b := Module.finBasis k (S.map f)
  choose v hv hv' using fun j => Submodule.mem_map.1 (b j).2
  refine ⟨v, hv, ?_⟩
  simp only [hv']
  exact b.linearIndependent.map' (S.map f).subtype (Submodule.ker_subtype _)

namespace SkewFamily

variable (F : SkewFamily k A Γ ι)

/-- The evaluation of the free algebra at the family. -/
def lift : FreeAlgebra k ι →ₐ[k] A := FreeAlgebra.lift k F.x

@[simp]
theorem lift_ι (i : ι) : F.lift (FreeAlgebra.ι k i) = F.x i := FreeAlgebra.lift_ι_apply _ _

/-- A group-like element passes a polynomial in the family by scaling it. -/
theorem group_mul_lift (a : Γ) (u : FreeAlgebra k ι) :
    F.group a * F.lift u = F.lift (scaleHom (fun j => (F.χ j a : k)) u) * F.group a := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 j => rw [scaleHom_ι, map_smul, lift_ι, F.group_mul_x, smul_mul_assoc]
  | mul u v hu hv => rw [map_mul, ← mul_assoc, hu, mul_assoc, hv, ← mul_assoc, map_mul, map_mul]
  | add u v hu hv => rw [map_add, mul_add, hu, hv, map_add, map_add, add_mul]

/-- The members have counit zero. -/
theorem counit_x (i : ι) : Coalgebra.counit (R := k) (F.x i) = 0 := by
  have h := congrArg (TensorProduct.lid k A) (Coalgebra.rTensor_counit_comul (R := k) (F.x i))
  rw [F.comul_x, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
    (F.isGroupLikeElem (F.g i)).counit_eq_one] at h
  simp only [map_add, TensorProduct.lid_tmul, one_smul, add_eq_right] at h
  have h' := congrArg (Coalgebra.counit (R := k)) h
  rwa [map_smul, Bialgebra.counit_one, map_zero, smul_eq_mul, mul_one] at h'

/-- The counit of a word in the members is its constant term. -/
theorem counit_lift (u : FreeAlgebra k ι) :
    Coalgebra.counit (R := k) (F.lift u) = algebraMapInv u := by
  refine DFunLike.congr_fun (f := (Bialgebra.counitAlgHom k A).comp F.lift) ?_ u
  exact FreeAlgebra.hom_ext (funext fun i => by simp [algebraMapInv, F.counit_x])

/-- The span of the words shorter than `n` times group-like elements. -/
def wordSpan (n : ℕ) : Submodule k A :=
  Submodule.span k {y | ∃ w : List ι, w.length < n ∧ ∃ a, y = F.lift (wordProd w) * F.group a}

/-- No word is shorter than zero. -/
theorem wordSpan_zero : F.wordSpan 0 = ⊥ := by
  rw [wordSpan, Submodule.span_eq_bot]
  rintro y ⟨w, hw, -⟩
  exact absurd hw (Nat.not_lt_zero _)

/-- Longer bounds give larger spans. -/
theorem wordSpan_mono {m n : ℕ} (h : m ≤ n) : F.wordSpan m ≤ F.wordSpan n :=
  Submodule.span_mono fun _ ⟨w, hw, a, ha⟩ => ⟨w, hw.trans_le h, a, ha⟩

/-- A short word times a group element lies in the span. -/
theorem mem_wordSpan (w : List ι) (a : Γ) {n : ℕ} (h : w.length < n) :
    F.lift (wordProd w) * F.group a ∈ F.wordSpan n :=
  Submodule.subset_span ⟨w, h, a, rfl⟩

/-- A member raises the length by at most one. -/
theorem x_mul_mem {n : ℕ} (j : ι) {y : A} (hy : y ∈ F.wordSpan n) :
    F.x j * y ∈ F.wordSpan (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, a, rfl⟩ := hy
    rw [← lift_ι F j, ← mul_assoc, ← map_mul, ← wordProd_cons]
    exact F.mem_wordSpan _ a (by simpa using hw)
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- The word spans are stable under the group on the left. -/
theorem group_mul_mem {n : ℕ} (b : Γ) {y : A} (hy : y ∈ F.wordSpan n) :
    F.group b * y ∈ F.wordSpan n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, a, rfl⟩ := hy
    rw [← mul_assoc, group_mul_lift, scaleHom_wordProd, map_smul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc, ← map_mul]
    exact Submodule.smul_mem _ _ (F.mem_wordSpan w _ hw)
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- The word spans are stable under the group on the right. -/
theorem mul_group_mem {n : ℕ} (b : Γ) {y : A} (hy : y ∈ F.wordSpan n) :
    y * F.group b ∈ F.wordSpan n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, a, rfl⟩ := hy
    rw [mul_assoc, ← map_mul]
    exact F.mem_wordSpan w _ hw
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

/-- The image of a free element times a group element has bounded length. -/
theorem lift_mem_wordSpan {n : ℕ} {u : FreeAlgebra k ι} (hu : u ∈ freeLength k n) (a : Γ) :
    F.lift u * F.group a ∈ F.wordSpan (n + 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact F.mem_wordSpan w a (Nat.lt_succ_of_le (le_of_eq hw))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- The tensors with a short word on the left. -/
def shortLeft (n : ℕ) : Submodule k (A ⊗[k] A) :=
  Submodule.span k {z | ∃ y ∈ F.wordSpan n, ∃ c, z = y ⊗ₜ c}

/-- A short left factor gives a short tensor. -/
theorem tmul_mem_shortLeft {n : ℕ} {y : A} (hy : y ∈ F.wordSpan n) (c : A) :
    y ⊗ₜ c ∈ F.shortLeft n :=
  Submodule.subset_span ⟨y, hy, c, rfl⟩

variable [DecidableEq ι] [Fintype ι]

/-- **The comultiplication of a word**, up to tensors with shorter words on the left. -/
theorem comul_lift_wordProd (w : List ι) :
    Coalgebra.comul (F.lift (wordProd w)) - F.lift (wordProd w) ⊗ₜ[k] 1 -
      ∑ i, (F.lift (rightD F.braiding i (wordProd w)) * F.group (F.g i)) ⊗ₜ[k] F.x i ∈
        F.shortLeft (w.length - 1) := by
  induction w with
  | nil =>
    rw [wordProd_nil, map_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def, sub_self,
      zero_sub, Finset.sum_eq_zero, neg_zero]
    · exact zero_mem _
    intro i _
    rw [← map_one (algebraMap k (FreeAlgebra k ι)), rightD_algebraMap, map_zero, zero_mul,
      zero_tmul]
  | cons j w ih =>
    set Y := F.lift (wordProd w)
    set S : ι → A := fun i => F.lift (rightD F.braiding i (wordProd w)) * F.group (F.g i) with hSdef
    set r := Coalgebra.comul (R := k) Y - Y ⊗ₜ[k] 1 - ∑ i, S i ⊗ₜ[k] F.x i with hrdef
    have hS : ∀ i, S i ∈ F.wordSpan w.length := by
      intro i
      rcases w with _ | ⟨l, v⟩
      · rw [hSdef]
        simp only [wordProd_nil]
        rw [← map_one (algebraMap k (FreeAlgebra k ι)), rightD_algebraMap, map_zero, zero_mul]
        exact zero_mem _
      · exact F.lift_mem_wordSpan
          (rightD_mem_freeLength _ i (Submodule.subset_span ⟨l :: v, rfl, rfl⟩)) _
    have hY : F.group (F.g j) * Y =
        F.lift (scaleHom (F.braiding j) (wordProd w)) * F.group (F.g j) :=
      F.group_mul_lift _ _
    have hterm : ∀ i, F.lift (rightD F.braiding i (wordProd (j :: w))) * F.group (F.g i) =
        (if i = j then F.group (F.g j) * Y else 0) + F.x j * S i := by
      intro i
      rw [wordProd_cons, rightD_mul, rightD_ι, map_add, add_mul, map_mul, map_mul, lift_ι]
      congr 1
      · by_cases h : i = j
        · subst h
          rw [if_pos rfl, if_pos rfl, map_one, one_mul, hY]
        · rw [if_neg (Ne.symm h), if_neg h, map_zero, zero_mul, zero_mul]
      · rw [mul_assoc, hSdef]
    have key : Coalgebra.comul (R := k) (F.lift (wordProd (j :: w))) -
        F.lift (wordProd (j :: w)) ⊗ₜ[k] 1 -
        ∑ i, (F.lift (rightD F.braiding i (wordProd (j :: w))) * F.group (F.g i)) ⊗ₜ[k] F.x i =
        (∑ i, (F.group (F.g j) * S i) ⊗ₜ[k] (F.x j * F.x i)) +
          ((F.x j ⊗ₜ[k] (1 : A)) * r + (F.group (F.g j) ⊗ₜ[k] F.x j) * r) := by
      have hc : Coalgebra.comul (R := k) Y = Y ⊗ₜ[k] 1 + ∑ i, S i ⊗ₜ[k] F.x i + r := by
        rw [hrdef]; abel
      simp only [hterm, add_tmul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, zero_tmul]) (by simp), if_pos rfl,
        wordProd_cons, map_mul, lift_ι, Bialgebra.comul_mul, F.comul_x, hc]
      simp only [Y, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        Finset.mul_sum, Finset.sum_add_distrib]
      abel
    have hmul : ∀ (e c : A) (N : ℕ), (∀ y ∈ F.wordSpan (w.length - 1), e * y ∈ F.wordSpan N) →
        ∀ t ∈ F.shortLeft (w.length - 1), (e ⊗ₜ[k] c) * t ∈ F.shortLeft N := by
      intro e c N he t ht
      induction ht using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, c', rfl⟩ := hz
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact F.tmul_mem_shortLeft (he y hy) _
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul s y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ s hy
    rw [key, List.length_cons, Nat.add_sub_cancel]
    refine add_mem (sum_mem fun i _ => F.tmul_mem_shortLeft (F.group_mul_mem _ (hS i)) _)
      (add_mem (hmul _ _ _ (fun y hy => ?_) r ih) (hmul _ _ _ (fun y hy =>
        F.wordSpan_mono (Nat.sub_le _ _) (F.group_mul_mem _ hy)) r ih))
    rcases Nat.eq_zero_or_pos w.length with h | h
    · rw [h, Nat.zero_sub, wordSpan_zero, Submodule.mem_bot] at hy
      rw [hy, mul_zero]
      exact zero_mem _
    · have := F.x_mul_mem j hy
      rwa [Nat.sub_add_cancel h] at this

omit [Fintype ι] in
/-- A functional that sees one member of the family times one group-like element. -/
theorem exists_detector (a₀ : Γ) (i₀ : ι) [DecidableEq Γ] :
    ∃ ψ : A →ₗ[k] k, (∀ b, ψ (F.group b) = 0) ∧
      ∀ a i, ψ (F.x i * F.group a) = if a = a₀ ∧ i = i₀ then 1 else 0 := by
  set f := Finsupp.lapply (Sum.inr (a₀, i₀)) ∘ₗ F.linearIndependent.repr
  obtain ⟨ψ₀, hψ₀⟩ := LinearMap.exists_extend f
  have hval : ∀ e, ψ₀ (Sum.elim F.group (fun p : Γ × ι => F.group p.1 * F.x p.2) e) =
      if e = Sum.inr (a₀, i₀) then 1 else 0 := by
    intro e
    have h := DFunLike.congr_fun hψ₀ ⟨_, Submodule.subset_span ⟨e, rfl⟩⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h, LinearMap.comp_apply, F.linearIndependent.repr_eq_single e _ rfl, Finsupp.lapply_apply,
      Finsupp.single_apply]
  refine ⟨(F.χ i₀ a₀ : k) • ψ₀, fun b => ?_, fun a i => ?_⟩
  · have := hval (Sum.inl b)
    simp only [Sum.elim_inl, reduceCtorEq, if_false] at this
    rw [LinearMap.smul_apply, this, smul_zero]
  · have := hval (Sum.inr (a, i))
    simp only [Sum.elim_inr, F.group_mul_x, map_smul, Sum.inr.injEq, Prod.mk.injEq,
      smul_eq_mul] at this
    rw [LinearMap.smul_apply, smul_eq_mul]
    have hne : (F.χ i a : k) ≠ 0 := Units.ne_zero _
    split_ifs at this ⊢ with h
    · obtain ⟨rfl, rfl⟩ := h
      exact this
    · rw [(mul_eq_zero.1 this).resolve_left hne, mul_zero]

/-- The contraction by a detector lowers the length of a word to that of its derivative. -/
theorem contraction_comul_sub_mem {a₀ : Γ} {i₀ : ι} [DecidableEq Γ] {ψ : A →ₗ[k] k}
    (hψ : ∀ b, ψ (F.group b) = 0)
    (hψ' : ∀ a i, ψ (F.x i * F.group a) = if a = a₀ ∧ i = i₀ then 1 else 0)
    (w : List ι) (a : Γ) :
    TensorProduct.rid k A (ψ.lTensor A (Coalgebra.comul (F.lift (wordProd w) * F.group a))) -
      (if a = a₀ then F.lift (rightD F.braiding i₀ (wordProd w)) * F.group (F.g i₀ * a₀) else 0) ∈
        F.wordSpan (w.length - 1) := by
  set T : A ⊗[k] A →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A
  have hT : ∀ y c, T (y ⊗ₜ c) = ψ c • y := fun y c => by simp [T]
  set Y := F.lift (wordProd w)
  set r := Coalgebra.comul (R := k) Y - Y ⊗ₜ[k] 1 -
      ∑ i, (F.lift (rightD F.braiding i (wordProd w)) * F.group (F.g i)) ⊗ₜ[k] F.x i with hrdef
  have hc : Coalgebra.comul (R := k) Y = Y ⊗ₜ[k] 1 +
      ∑ i, (F.lift (rightD F.braiding i (wordProd w)) * F.group (F.g i)) ⊗ₜ[k] F.x i + r := by
    rw [hrdef]; abel
  change T _ - _ ∈ _
  rw [Bialgebra.comul_mul, (F.isGroupLikeElem a).comul_eq_tmul_self, hc, add_mul, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Finset.sum_mul, map_add, map_add, hT, hψ,
    zero_smul, zero_add, map_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, hT, hψ']
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp)]
  have e : (if a = a₀ ∧ i₀ = i₀ then (1 : k) else 0) •
      (F.lift (rightD F.braiding i₀ (wordProd w)) * F.group (F.g i₀) * F.group a) =
      if a = a₀ then F.lift (rightD F.braiding i₀ (wordProd w)) * F.group (F.g i₀ * a₀) else 0 := by
    by_cases h : a = a₀
    · subst h
      simp [mul_assoc]
    · simp [h]
  rw [e, add_sub_cancel_left]
  have hr : r ∈ F.shortLeft (w.length - 1) := F.comul_lift_wordProd w
  clear_value r
  clear hc hrdef
  induction hr using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, c, rfl⟩ := hz
    rw [Algebra.TensorProduct.tmul_mul_tmul, hT]
    exact Submodule.smul_mem _ _ (F.mul_group_mem a hy)
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul, map_add]; exact add_mem hy hz
  | smul s y _ hy => rw [smul_mul_assoc, map_smul]; exact Submodule.smul_mem _ s hy

/-- **Independence**: a combination of words of length `n` times group-like elements that is a
combination of shorter ones has null coefficients. -/
theorem isNull_of_sum_mem [Fintype Γ] (n : ℕ) (u : Γ → FreeAlgebra k ι)
    (hu : ∀ a, u a ∈ freeLength k n) (h : ∑ a, F.lift (u a) * F.group a ∈ F.wordSpan n) (a₀ : Γ) :
    IsNull F.braiding (u a₀) := by
  classical
  induction n generalizing u a₀ with
  | zero =>
    have hconst : ∀ a, ∃ c : k, u a = c • (1 : FreeAlgebra k ι) := fun a => by
      have := hu a
      rw [freeLength, show wordProd '' {w : List ι | w.length = 0} = {(1 : FreeAlgebra k ι)} by
        simp [List.length_eq_zero_iff]] at this
      exact (Submodule.mem_span_singleton.1 this).imp fun c hc => hc.symm
    choose c hc using hconst
    simp only [hc, map_smul, map_one, smul_mul_assoc, one_mul, wordSpan_zero,
      Submodule.mem_bot] at h
    have hind : LinearIndependent k F.group := F.linearIndependent.comp _ Sum.inl_injective
    rw [hc, Fintype.linearIndependent_iff.1 hind c h a₀, zero_smul]
    exact isNull_zero
  | succ n ih =>
    intro v
    induction v using List.reverseRecOn with
    | nil =>
      suffices ∀ x ∈ freeLength k (ι := ι) (n + 1), algebraMapInv x = (0 : k) by
        rw [rightDWord_nil]
        exact this _ (hu a₀)
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        match w, hw with
        | l :: w, _ => simp [wordProd_cons, algebraMapInv]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul s x _ hx => simp [hx]
    | append_singleton v i₀ _ =>
      rw [rightDWord_append, rightDWord_cons, rightDWord_nil]
      obtain ⟨ψ, hψ, hψ'⟩ := F.exists_detector a₀ i₀
      set T : A →ₗ[k] A :=
        (TensorProduct.rid k A).toLinearMap ∘ₗ ψ.lTensor A ∘ₗ Coalgebra.comul
      have hlow : T (∑ a, F.lift (u a) * F.group a) ∈ F.wordSpan n := by
        suffices ∀ z ∈ F.wordSpan (n + 1), T z ∈ F.wordSpan n from this _ h
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨w, hw, a, rfl⟩ := hy
          have h1 := F.contraction_comul_sub_mem hψ hψ' w a
          have h2 : (if a = a₀ then F.lift (rightD F.braiding i₀ (wordProd w)) *
              F.group (F.g i₀ * a₀) else 0) ∈ F.wordSpan n := by
            split_ifs
            · rcases w with _ | ⟨l, w⟩
              · rw [wordProd_nil, ← map_one (algebraMap k (FreeAlgebra k ι)), rightD_algebraMap,
                  map_zero, zero_mul]
                exact zero_mem _
              · exact F.wordSpan_mono (Nat.le_of_lt_succ hw) (F.lift_mem_wordSpan
                  (rightD_mem_freeLength _ i₀ (Submodule.subset_span ⟨l :: w, rfl, rfl⟩)) _)
            · exact zero_mem _
          have h3 := add_mem (F.wordSpan_mono (show w.length - 1 ≤ n by omega) h1) h2
          rwa [sub_add_cancel] at h3
        | zero => simp
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | smul s y _ hy => rw [map_smul]; exact Submodule.smul_mem _ s hy
      have hlead : ∀ a, T (F.lift (u a) * F.group a) - (if a = a₀ then
          F.lift (rightD F.braiding i₀ (u a)) * F.group (F.g i₀ * a₀) else 0) ∈ F.wordSpan n := by
        intro a
        suffices ∀ x ∈ freeLength k (ι := ι) (n + 1), T (F.lift x * F.group a) - (if a = a₀ then
          F.lift (rightD F.braiding i₀ x) * F.group (F.g i₀ * a₀) else 0) ∈ F.wordSpan n from
          this _ (hu a)
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨w, hw, rfl⟩ := hx
          change w.length = n + 1 at hw
          have := F.contraction_comul_sub_mem hψ hψ' w a
          rwa [hw, Nat.add_sub_cancel] at this
        | zero => simp
        | add x y _ _ hx hy =>
          convert add_mem hx hy using 1
          split_ifs
          all_goals simp [add_mul, map_add]
          all_goals abel
        | smul s x _ hx =>
          convert Submodule.smul_mem _ s hx using 1
          split_ifs <;> simp [smul_sub]
      rw [map_sum] at hlow
      have hlead' := sub_mem hlow (sum_mem fun a (_ : a ∈ Finset.univ) => hlead a)
      rw [← Finset.sum_sub_distrib] at hlead'
      simp only [sub_sub_cancel, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hlead'
      have := ih (fun b => if b = F.g i₀ * a₀ then rightD F.braiding i₀ (u a₀) else 0)
        (fun b => by
          split_ifs
          · exact rightD_mem_freeLength _ _ (hu a₀)
          · exact zero_mem _)
        (by simpa [apply_ite F.lift, ite_mul] using hlead') (F.g i₀ * a₀)
      simp only [if_pos] at this
      exact this v

variable [Fintype Γ] [Module.Finite k A]

/-- Independent classes of one length enlarge the span of the words by that many copies of the
group. -/
theorem finrank_wordSpan_add_le {n d : ℕ} (v : Fin d → FreeAlgebra k ι)
    (hv : ∀ j, v j ∈ freeLength k n)
    (hind : LinearIndependent k fun j => nullMk F.braiding (v j)) :
    Module.finrank k (F.wordSpan n) + Fintype.card Γ * d ≤
      Module.finrank k (F.wordSpan (n + 1)) := by
  set Φ : (Γ → Fin d → k) →ₗ[k] A :=
    ∑ a, ((LinearMap.mulRight k (F.group a) ∘ₗ F.lift.toLinearMap) ∘ₗ
      Fintype.linearCombination k v) ∘ₗ LinearMap.proj a
  have hΦ : ∀ c, Φ c = ∑ a, F.lift (∑ j, c a j • v j) * F.group a := fun c => by
    simp [Φ, Fintype.linearCombination_apply, Finset.sum_mul]
  have hnull : ∀ c, Φ c ∈ F.wordSpan n → c = 0 := by
    intro c hc
    rw [hΦ] at hc
    funext a
    have h := nullMk_eq_zero_iff.2 (F.isNull_of_sum_mem n (fun a => ∑ j, c a j • v j)
      (fun a => sum_mem fun j _ => Submodule.smul_mem _ _ (hv j)) hc a)
    simp only [map_sum, map_smul] at h
    exact funext (Fintype.linearIndependent_iff.1 hind (c a) h)
  have hinj : LinearMap.ker Φ = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun c hc => hnull c (hc ▸ zero_mem _)
  have hdisj : LinearMap.range Φ ⊓ F.wordSpan n = ⊥ := eq_bot_iff.2 <| by
    rintro _ ⟨⟨c, rfl⟩, hc⟩
    rw [hnull c hc, map_zero]
    exact zero_mem _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Φ) (F.wordSpan n)
  rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj
    (LinearMap.ker_eq_bot.1 hinj), Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Module.finrank_fin_fun, smul_eq_mul] at hsum
  have hle : LinearMap.range Φ ⊔ F.wordSpan n ≤ F.wordSpan (n + 1) := by
    refine sup_le ?_ (F.wordSpan_mono n.le_succ)
    rintro _ ⟨c, rfl⟩
    rw [hΦ]
    exact sum_mem fun a _ =>
      F.lift_mem_wordSpan (sum_mem fun j _ => Submodule.smul_mem _ _ (hv j)) a
  refine le_trans ?_ (Submodule.finrank_mono hle)
  rw [hsum, add_comm]

/-- The span of the shorter words in the Nichols algebra is no larger than that in `A`. -/
theorem card_mul_finrank_map_le (n : ℕ) :
    Fintype.card Γ * Module.finrank k ((Submodule.span k
        (wordProd '' {w : List ι | w.length < n})).map (nullMk F.braiding).toLinearMap) ≤
      Module.finrank k (F.wordSpan n) := by
  induction n with
  | zero =>
    rw [show {w : List ι | w.length < 0} = ∅ by ext; simp, Set.image_empty, Submodule.span_empty,
      Submodule.map_bot, finrank_bot, mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    set L : ℕ → Submodule k (NullQuotient F.braiding) := fun n => (Submodule.span k
      (wordProd '' {w : List ι | w.length < n})).map (nullMk F.braiding).toLinearMap
    set M := (freeLength k n).map (nullMk F.braiding).toLinearMap
    have hfin : ∀ p : List ι → Prop, (∀ w, p w → w.length ≤ n) → FiniteDimensional k
        ((Submodule.span k (wordProd '' {w | p w})).map (nullMk F.braiding).toLinearMap) := by
      intro p hp
      refine Module.Finite.iff_fg.2 ?_
      rw [Submodule.map_span]
      exact Submodule.fg_span ((((List.finite_length_le ι n).subset hp).image _).image _)
    have : FiniteDimensional k (L n) := hfin _ fun w hw => le_of_lt hw
    have : FiniteDimensional k M := hfin _ fun w hw => le_of_eq hw
    have hsup : L (n + 1) = L n ⊔ M := by
      simp only [L, M, freeLength, ← Submodule.map_sup, ← Submodule.span_union, ← Set.image_union]
      congr 3
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    have hL : Module.finrank k (L (n + 1)) ≤ Module.finrank k (L n) + Module.finrank k M := by
      rw [hsup]
      exact Submodule.finrank_add_le_finrank_add_finrank _ _
    obtain ⟨v, hv, hind⟩ :=
      exists_linearIndependent_lift (nullMk F.braiding).toLinearMap (freeLength k n)
    have h := F.finrank_wordSpan_add_le v hv hind
    calc Fintype.card Γ * Module.finrank k (L (n + 1))
        ≤ Fintype.card Γ * (Module.finrank k (L n) + Module.finrank k M) :=
          Nat.mul_le_mul_left _ hL
      _ ≤ Module.finrank k (F.wordSpan n) + Fintype.card Γ * Module.finrank k M := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right ih _
      _ ≤ Module.finrank k (F.wordSpan (n + 1)) := h

/-- The words shorter than some length span the Nichols algebra. -/
theorem exists_span_eq_top : ∃ n, (Submodule.span k
    (wordProd '' {w : List ι | w.length < n})).map (nullMk F.braiding).toLinearMap = ⊤ := by
  set L : ℕ → Submodule k (NullQuotient F.braiding) := fun n => (Submodule.span k
    (wordProd '' {w : List ι | w.length < n})).map (nullMk F.braiding).toLinearMap
  have hbdd : BddAbove (Set.range fun n => Module.finrank k (L n)) :=
    ⟨Module.finrank k A, by
      rintro _ ⟨n, rfl⟩
      exact ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
        (F.card_mul_finrank_map_le n)).trans (Submodule.finrank_le _)⟩
  obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  refine ⟨n, ?_⟩
  have hmono : ∀ {i j}, i ≤ j → L i ≤ L j := fun hij =>
    Submodule.map_mono (Submodule.span_mono (Set.image_mono fun w hw => lt_of_lt_of_le hw hij))
  rw [eq_top_iff, ← iSup_piece F.braiding]
  refine iSup_le fun d => ?_
  rw [piece, freePiece, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
  have : FiniteDimensional k (L (max n (w.length + 1))) := by
    refine Module.Finite.iff_fg.2 ?_
    simp only [L]
    rw [Submodule.map_span]
    exact Submodule.fg_span (((List.finite_length_lt ι _).image _).image _)
  have heq : L n = L (max n (w.length + 1)) := Submodule.eq_of_le_of_finrank_le
    (hmono (le_max_left _ _)) (by
      have h := le_csSup hbdd ⟨max n (w.length + 1), rfl⟩
      rw [← hn] at h
      exact h)
  change _ ∈ L n
  rw [heq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨w, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _), rfl⟩)

/-- The Nichols algebra of a family in a finite-dimensional bialgebra is finite-dimensional. -/
theorem moduleFinite_nullQuotient : Module.Finite k (NullQuotient F.braiding) := by
  obtain ⟨n, hn⟩ := F.exists_span_eq_top
  refine ⟨?_⟩
  rw [← hn, Submodule.map_span]
  exact Submodule.fg_span (((List.finite_length_lt ι n).image _).image _)

end SkewFamily

end GarsideBaxter.FiniteGeneration.Pointed
