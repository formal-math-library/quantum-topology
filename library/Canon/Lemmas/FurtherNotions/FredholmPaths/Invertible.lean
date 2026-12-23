import Canon.Lemmas.FurtherNotions.FredholmPaths.Exchange
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.Units

/-!
# Kuiper's theorem

The invertible operators of an infinite-dimensional separable real Hilbert space form a contractible
space. Here this is proved for the invertible operators in a finite-dimensional space `F` of
operators: they are contracted to the identity by invertible operators.

There is an infinite-dimensional subspace that all operators in `F` send into the complement of
another one. So the invertible operators in `F` can be moved to operators that are the identity on
this subspace. What is left of them is then spread over infinitely many copies of the space, where
it cancels against its inverse.

## Main results

* `FurtherNotions.joinedIn_extendFamily_one`: the swindle.
* `FurtherNotions.exists_orthonormal_seq`: an orthonormal sequence whose members the operators in `F`
  send into the orthogonal complements of the others.
* `FurtherNotions.exists_contraction`: the invertible operators in `F` are contracted to the identity.
* `FurtherNotions.joinedIn_isUnit_one`: an invertible operator is joined to the identity by invertible
  operators.
-/

open Topology Set

noncomputable section

namespace FurtherNotions

section Families

variable {Y K H : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The operator that is `A` on a complemented copy of `K` in `H` and the identity on the
complement. -/
def extendByOne (i : K →L[ℝ] H) (p : H →L[ℝ] K) (A : K →L[ℝ] K) : H →L[ℝ] H :=
  1 + i ∘L (A - 1) ∘L p

theorem extendByOne_one (i : K →L[ℝ] H) (p : H →L[ℝ] K) : extendByOne i p 1 = 1 := by
  simp [extendByOne]

variable [TopologicalSpace Y]

/-- A family of operators on a complemented copy of `K` in `H`, extended by the identity on the
complement. -/
def extendFamily {i : K →L[ℝ] H} {p : H →L[ℝ] K} (hi : p ∘L i = .id ℝ K) :
    C(Y, K →L[ℝ] K) →* C(Y, H →L[ℝ] H) where
  toFun A := ⟨fun y => extendByOne i p (A y), by unfold extendByOne; fun_prop⟩
  map_one' := ContinuousMap.ext fun _ => extendByOne_one i p
  map_mul' A B := by
    have hi' x : p (i x) = x := congr($hi x)
    ext y x
    simp [extendByOne, hi']
    abel

theorem extendFamily_apply {i : K →L[ℝ] H} {p : H →L[ℝ] K} (hi : p ∘L i = .id ℝ K)
    (A : C(Y, K →L[ℝ] K)) (y : Y) (x : H) :
    extendFamily hi A y x = x + i (A y (p x) - p x) :=
  rfl

variable [LocallyCompactSpace Y]

/-- A family of invertible operators on one copy of a space is joined to the same family on another
copy by invertible families. -/
theorem joinedIn_extendFamily {i j : K →L[ℝ] H} {p q : H →L[ℝ] K} (hi : p ∘L i = .id ℝ K)
    (hj : q ∘L j = .id ℝ K) (hpj : p ∘L j = 0) (hqi : q ∘L i = 0) {A : C(Y, K →L[ℝ] K)}
    (hA : IsUnit A) :
    JoinedIn {u : C(Y, H →L[ℝ] H) | IsUnit u} (extendFamily hi A) (extendFamily hj A) := by
  have hi' x : p (i x) = x := congr($hi x)
  have hj' x : q (j x) = x := congr($hj x)
  have hpj' x : p (j x) = 0 := congr($hpj x)
  have hqi' x : q (i x) = 0 := congr($hqi x)
  have h : IsExchange (ContinuousMap.const Y (j ∘L p)) (ContinuousMap.const Y (i ∘L q)) := by
    constructor <;> ext y x <;> simp [hi', hj', hpj', hqi']
  have e : 1 + ContinuousMap.const Y (j ∘L p) * (extendFamily hi A - 1) *
      ContinuousMap.const Y (i ∘L q) = extendFamily hj A := by
    ext y x
    simp [extendFamily_apply, hi']
  have := h.joinedIn (a := extendFamily hi A - 1) (by simpa using hA.map (extendFamily hi))
    (by ext y x; simp [extendFamily_apply, hi', hj'])
    (by ext y x; simp [extendFamily_apply, hi', hj'])
  rw [e, add_sub_cancel] at this
  exact this

end Families

section Sequences

variable (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The square-summable sequences in `K`. -/
abbrev Sequences : Type _ := lp (fun _ : ℕ => K) 2

variable {K}

theorem norm_apply_le_norm_smul (A : K →L[ℝ] K) (x : Sequences K) (n : ℕ) :
    ‖A (x n)‖ ≤ ‖(‖A‖ • x) n‖ := by
  simpa [norm_smul] using A.le_opNorm (x n)

/-- An operator applied to every entry of a sequence. -/
def onEntries : (K →L[ℝ] K) →L[ℝ] Sequences K →L[ℝ] Sequences K :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun A x => ⟨fun n => A (x n), (lp.memℓp _).mono' (norm_apply_le_norm_smul A x)⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun A _ _ => lp.ext (funext fun _ => map_add A _ _))
    fun _ A _ => lp.ext (funext fun _ => map_smul A _ _)) 1 fun A x => by
    rw [one_mul]
    exact (lp.norm_mono (by norm_num) (norm_apply_le_norm_smul A x)).trans_eq (by simp [norm_smul])

/-- The shift of sequences to the left. -/
def seqTail : Sequences K →L[ℝ] Sequences K :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n => x (n + 1), memℓp_gen ((summable_nat_add_iff 1).mpr
        ((lp.memℓp x).summable (by norm_num)))⟩
      map_add' _ _ := lp.ext (funext fun _ => rfl)
      map_smul' _ _ := lp.ext (funext fun _ => rfl) } 1 fun x => by
    rw [one_mul]
    refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) fun s => ?_
    exact le_of_eq_of_le (Finset.sum_map s (addRightEmbedding 1)
      fun n => ‖x n‖ ^ (2 : ENNReal).toReal).symm (lp.sum_rpow_le_norm_rpow (by norm_num) x _)

/-- A sequence with a zero put before its first entry. -/
def consZeroFun (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => f n

omit [NormedSpace ℝ K] in
/-- A square-summable sequence stays square-summable with a zero put before it. -/
theorem summable_consZeroFun (x : Sequences K) :
    Summable fun n => ‖consZeroFun (fun m => x m) n‖ ^ (2 : ENNReal).toReal :=
  (summable_nat_add_iff (f := fun n => ‖consZeroFun (fun m => x m) n‖ ^ (2 : ENNReal).toReal) 1).mp
    ((lp.memℓp x).summable (by norm_num))

/-- The shift of sequences to the right. -/
def consZero : Sequences K →L[ℝ] Sequences K :=
  LinearMap.mkContinuous
    { toFun x := ⟨consZeroFun fun m => x m, memℓp_gen (summable_consZeroFun x)⟩
      map_add' _ _ := lp.ext (funext fun n => by cases n; exacts [(add_zero 0).symm, rfl])
      map_smul' c _ := lp.ext (funext fun n => by cases n; exacts [(smul_zero c).symm, rfl]) }
      1 fun x => by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num) x]
    exact (summable_consZeroFun x).tsum_eq_zero_add.trans_le (by simp [consZeroFun])

/-- A sequence is its first entry followed by the others. -/
theorem single_add_consZero_seqTail (x : Sequences K) :
    lp.single 2 0 (x 0) + consZero (seqTail x) = x := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply]
  cases n with
  | zero =>
    rw [lp.single_apply_self]
    exact add_zero (x 0)
  | succ n =>
    rw [lp.single_apply_ne _ _ _ n.succ_ne_zero]
    exact zero_add (x (n + 1))

variable {Y H : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The family of operators applied to every entry of a sequence. -/
def entriesFamily : C(Y, K →L[ℝ] K) →* C(Y, Sequences K →L[ℝ] Sequences K) where
  toFun A := ⟨fun y => onEntries (A y), by fun_prop⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **Swindle.** An invertible family `A` on the first of infinitely many copies of `K` in `H` is
joined to the identity by invertible families when there is room for infinitely many more copies:
it is the product of `A` on all copies and its inverse on all but the first. -/
theorem joinedIn_extendFamily_one {e f : Sequences K →L[ℝ] H} {e' f' : H →L[ℝ] Sequences K}
    (he : e' ∘L e = .id ℝ _) (hf : f' ∘L f = .id ℝ _) (hef : e' ∘L f = 0) (hfe : f' ∘L e = 0)
    (h₀ : (lp.evalCLM ℝ (fun _ => K) 2 0 ∘L e') ∘L
      (e ∘L lp.singleContinuousLinearMap ℝ (fun _ => K) 2 0) = .id ℝ K)
    {A : C(Y, K →L[ℝ] K)} (hA : IsUnit A) :
    JoinedIn {u : C(Y, H →L[ℝ] H) | IsUnit u} (extendFamily h₀ A) 1 := by
  obtain ⟨A, rfl⟩ := hA
  have hp : seqTail ∘L consZero = .id ℝ (Sequences K) := by
    ext x n
    rfl
  have he₁ x : e' (e x) = x := congr($he x)
  have hpe : (seqTail ∘L e') ∘L (e ∘L consZero) = .id ℝ (Sequences K) := by
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, he₁]
    exact congr($hp x)
  have key : extendFamily h₀ A = extendFamily he (entriesFamily A) *
      extendFamily hpe (entriesFamily A⁻¹.val) := by
    ext y x : 2
    have hAB (k : K) : A.val y (A⁻¹.val y k) = k := congr($(A.mul_inv) y k)
    have hs (z : Sequences K) : lp.single 2 0 (A.val y (z 0) - z 0) = onEntries (A.val y)
        (z + consZero (onEntries (A⁻¹.val y) (seqTail z) - seqTail z)) - z := by
      ext n
      cases n with
      | zero =>
        rw [lp.single_apply_self]
        exact congr(A.val y $((add_zero (z 0)).symm) - z 0)
      | succ n =>
        rw [lp.single_apply_ne _ _ _ n.succ_ne_zero]
        change 0 = A.val y (z (n + 1) + (A⁻¹.val y (z (n + 1)) - z (n + 1))) - z (n + 1)
        rw [add_sub_cancel, hAB, sub_self]
    change x + e (lp.single 2 0 (A.val y (e' x 0) - e' x 0)) =
      x + e (consZero (onEntries (A⁻¹.val y) (seqTail (e' x)) - seqTail (e' x))) +
        e (onEntries (A.val y) (e' (x + e (consZero (onEntries (A⁻¹.val y) (seqTail (e' x)) -
          seqTail (e' x))))) - e' (x + e (consZero (onEntries (A⁻¹.val y) (seqTail (e' x)) -
            seqTail (e' x)))))
    rw [hs, map_add e', he₁, add_assoc, ← map_add e]
    congr 2
    abel
  rw [key]
  have h₁ := joinedIn_extendFamily he hf hef hfe (A.isUnit.map entriesFamily)
  have h₂ := joinedIn_extendFamily hpe hf (by rw [ContinuousLinearMap.comp_assoc, hef]; simp)
    (by rw [← ContinuousLinearMap.comp_assoc, hfe]; simp) (A⁻¹.isUnit.map entriesFamily)
  have := joinedIn_isUnit_mul h₁ h₂
  rwa [← MonoidHom.map_mul, ← MonoidHom.map_mul, A.mul_inv, MonoidHom.map_one,
    MonoidHom.map_one] at this

/-- An invertible family that is the identity on a subspace with room for twice infinitely many
copies of `H`, and preserves a complement, is joined to the identity by invertible families. -/
theorem joinedIn_one_of_forall_eq_zero {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {u : S →L[ℝ] H} {u' : H →L[ℝ] S} (hu : u' ∘L u = .id ℝ S) {e f : Sequences H →L[ℝ] S}
    {e' f' : S →L[ℝ] Sequences H} (he : e' ∘L e = .id ℝ _) (hf : f' ∘L f = .id ℝ _)
    (hef : e' ∘L f = 0) (hfe : f' ∘L e = 0) {a : C(Y, H →L[ℝ] H)} (ha : IsUnit (1 + a))
    (hu'a : ∀ y x, u' (a y x) = 0) (hau : ∀ y x, a y (u x) = 0) :
    JoinedIn {u : C(Y, H →L[ℝ] H) | IsUnit u} (1 + a) 1 := by
  have hu₁ x : u' (u x) = x := congr($hu x)
  have he₁ x : e' (e x) = x := congr($he x)
  have hf₁ x : f' (f x) = x := congr($hf x)
  have hef₁ x : e' (f x) = 0 := congr($hef x)
  have hfe₁ x : f' (e x) = 0 := congr($hfe x)
  have hs x : lp.evalCLM ℝ (fun _ => H) 2 0 (lp.single 2 0 x) = x :=
    lp.single_apply_self (E := fun _ : ℕ => H) 2 0 x
  let z : H →L[ℝ] H := (u ∘L e) ∘L lp.singleContinuousLinearMap ℝ (fun _ => H) 2 0
  let z' : H →L[ℝ] H := lp.evalCLM ℝ (fun _ => H) 2 0 ∘L e' ∘L u'
  let q : H →L[ℝ] H := 1 - u ∘L u'
  have h : IsExchange (ContinuousMap.const Y (z ∘L q)) (ContinuousMap.const Y (q ∘L z')) := by
    constructor <;> ext y x <;> simp [q, z, z', hu₁, he₁, hs]
  have h₁ := h.joinedIn ha (by ext y x; simp [q, z, z', hu₁, he₁, hs, hu'a])
    (by ext y x; simp [q, z, z', hu₁, he₁, hs, hau])
  have h₂ := joinedIn_extendFamily_one (e := u ∘L e) (f := u ∘L f) (e' := e' ∘L u') (f' := f' ∘L u')
    (by ext x : 1; simp [hu₁, he₁]) (by ext x : 1; simp [hu₁, hf₁]) (by ext x : 1; simp [hu₁, hef₁])
    (by ext x : 1; simp [hu₁, hfe₁]) (by ext x : 1; simp [hu₁, he₁, hs]) ha
  refine h₁.trans ?_
  convert h₂ using 1
  ext y x
  simp [extendFamily_apply, q, z, z', hu'a, hau]

end Sequences

section Room

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open scoped InnerProductSpace

/-- In an infinite-dimensional space there is an orthonormal sequence such that the operators of a
finite-dimensional space `F` send each of its vectors into the orthogonal complement of the
others. -/
theorem exists_orthonormal_seq (hH : ¬ FiniteDimensional ℝ H) (F : Submodule ℝ (H →L[ℝ] H))
    [FiniteDimensional ℝ F] :
    ∃ g : ℕ → H, Orthonormal ℝ g ∧ ∀ T ∈ F, ∀ m n, m ≠ n → ⟪g m, T (g n)⟫_ℝ = 0 := by
  classical
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional F).2 ‹_›
  let s' : Finset (H →L[ℝ] H) := insert 1 (s ∪ s.image fun T => ContinuousLinearMap.adjoint T)
  obtain ⟨g, hg, hr⟩ := exists_seq_of_forall_finset_exists (fun x : H => ‖x‖ = 1)
    (fun x y => ∀ T ∈ s', ⟪T x, y⟫_ℝ = 0) fun t _ => by
      let G : Submodule ℝ H := Submodule.span ℝ ((s' ×ˢ t).image fun p => p.1 p.2 : Finset H)
      have hG : Gᗮ ≠ ⊥ := fun h => hH (by
        rw [Submodule.orthogonal_eq_bot_iff] at h
        exact Module.finite_def.2 (h ▸ Submodule.fg_span (Finset.finite_toSet _)))
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG
      refine ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0], fun x hx T hT => ?_⟩
      rw [inner_smul_right, hy _ (Submodule.subset_span (Finset.mem_image_of_mem _
        (Finset.mk_mem_product hT hx))), mul_zero]
  have h₁ {m n} (h : m ≠ n) : ⟪g m, g n⟫_ℝ = 0 := by
    rcases h.lt_or_gt with h | h
    · exact hr m n h 1 (Finset.mem_insert_self _ _)
    · rw [real_inner_comm]
      exact hr n m h 1 (Finset.mem_insert_self _ _)
  refine ⟨g, ⟨hg, fun m n => h₁⟩, fun T hT m n hmn => ?_⟩
  induction hT using Submodule.span_induction with
  | mem T hT =>
    rcases hmn.lt_or_gt with h | h
    · rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hr m n h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hT)))
    · rw [real_inner_comm]
      exact hr n m h T (Finset.mem_insert_of_mem (Finset.mem_union_left _ hT))
  | zero => exact inner_zero_right _
  | add S T _ _ hS hT => rw [add_apply, inner_add_right, hS, hT, add_zero]
  | smul c T _ hT => rw [smul_apply, inner_smul_right, hT, mul_zero]

omit [CompleteSpace H] in
/-- A vector orthogonal to the members of an orthogonal family is orthogonal to their sums. -/
theorem inner_linearIsometry_eq_zero [CompleteSpace H] {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] {V : ∀ i, G i →ₗᵢ[ℝ] H}
    (hV : OrthogonalFamily ℝ G V) {z : H} (h : ∀ i x, ⟪z, V i x⟫_ℝ = 0) (x : lp G 2) :
    ⟪z, hV.linearIsometry x⟫_ℝ = 0 := by
  have := (hV.hasSum_linearIsometry x).mapL (innerSL ℝ z)
  simp only [innerSL_apply_apply, h] at this
  exact this.unique hasSum_zero

end Room

section Final

open scoped InnerProductSpace
open ContinuousLinearMap (adjoint)

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

/-- The adjoint of an isometry is a left inverse. -/
theorem adjoint_isometry_comp_self (u : S →ₗᵢ[ℝ] H) :
    adjoint u.toContinuousLinearMap ∘L u.toContinuousLinearMap = .id ℝ S :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 u.norm_map

omit [CompleteSpace S] in
/-- The adjoint of an operator vanishes on vectors orthogonal to its range. -/
theorem adjoint_comp_eq_zero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (u : K →L[ℝ] H) (v : S →L[ℝ] H) (h : ∀ x y, ⟪v y, u x⟫_ℝ = 0) :
    adjoint u ∘L v = 0 :=
  ContinuousLinearMap.ext fun y => ext_inner_right ℝ fun x => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, h]
    exact (inner_zero_left x).symm

/-- A space with an orthonormal family indexed by `Bool × ℕ × ℕ` has room for the sequences in a
separable space `K` and for a second, orthogonal copy of them. -/
theorem exists_orthogonal_isometries {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (ρ : K →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) {b : Bool × ℕ × ℕ → S} (hb : Orthonormal ℝ b) :
    ∃ e f : Sequences K →ₗᵢ[ℝ] S, ∀ x y, ⟪e x, f y⟫_ℝ = 0 := by
  have hc (c : Bool) (n : ℕ) : Orthonormal ℝ fun m => b (c, n, m) :=
    hb.comp _ fun m m' h => by simpa using h
  let V (c : Bool) (n : ℕ) : K →ₗᵢ[ℝ] S := (hc c n).orthogonalFamily.linearIsometry.comp ρ
  have hV (c c' : Bool) (n n' : ℕ) (h : (c, n) ≠ (c', n')) (x y : K) :
      ⟪V c n x, V c' n' y⟫_ℝ = 0 := by
    refine inner_linearIsometry_eq_zero (hc c' n').orthogonalFamily (fun m' t' => ?_) _
    rw [real_inner_comm]
    refine inner_linearIsometry_eq_zero (hc c n).orthogonalFamily (fun m t => ?_) _
    have : ⟪b (c', n', m'), b (c, n, m)⟫_ℝ = 0 := hb.2 fun e => h (by simp_all)
    simp [inner_smul_left, inner_smul_right, this]
  have hF (c : Bool) : OrthogonalFamily ℝ (fun _ : ℕ => K) (V c) := fun n n' h x y =>
    hV c c n n' (by simpa using h) x y
  refine ⟨(hF true).linearIsometry, (hF false).linearIsometry, fun x y => ?_⟩
  refine inner_linearIsometry_eq_zero _ (fun n' t' => ?_) _
  rw [real_inner_comm]
  refine inner_linearIsometry_eq_zero _ (fun n t => ?_) _
  exact hV _ _ _ _ (by simp) _ _

open unitInterval in
/-- **Kuiper's theorem.** The invertible operators in a finite-dimensional space `F` of operators of
an infinite-dimensional separable real Hilbert space can be contracted to the identity by invertible
operators. -/
theorem exists_contraction (ρ : H →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) (hH : ¬ FiniteDimensional ℝ H)
    (F : Submodule ℝ (H →L[ℝ] H)) [FiniteDimensional ℝ F] :
    ∃ Φ : C(I × {T : F // IsUnit T.1}, H →L[ℝ] H), (∀ T, Φ (0, T) = T.1) ∧ (∀ T, Φ (1, T) = 1) ∧
      ∀ z, IsUnit (Φ z) := by
  obtain ⟨g, hg, hgT⟩ := exists_orthonormal_seq hH F
  have : LocallyCompactSpace {T : F // IsUnit T.1} :=
    (Units.isOpen.preimage continuous_subtype_val).locallyCompactSpace
  let T : C({T : F // IsUnit T.1}, H →L[ℝ] H) := ⟨fun T => T.1, by fun_prop⟩
  have hT : IsUnit T := (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun T => T.2
  obtain ⟨φ, hφ⟩ : ∃ φ : Bool × Bool × ℕ × ℕ → ℕ, Function.Injective φ :=
    ⟨_, Encodable.encode_injective⟩
  have hv (c : Bool) : Orthonormal ℝ fun i => g (φ (c, i)) :=
    hg.comp _ fun i j h => by simpa using hφ h
  -- two copies `u` and `w` of a space of sequences, the second orthogonal to `u` and to `T ∘ u`
  let u : lp (fun _ : Bool × ℕ × ℕ => ℝ) 2 →ₗᵢ[ℝ] H := (hv true).orthogonalFamily.linearIsometry
  let w : lp (fun _ : Bool × ℕ × ℕ => ℝ) 2 →ₗᵢ[ℝ] H := (hv false).orthogonalFamily.linearIsometry
  have hSuw (S : H →L[ℝ] H) (hS : ∀ m n, m ≠ n → ⟪g m, S (g n)⟫_ℝ = 0) x y :
      ⟪w y, S (u x)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    refine inner_linearIsometry_eq_zero (hv false).orthogonalFamily (fun i t => ?_) _
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    refine inner_linearIsometry_eq_zero (hv true).orthogonalFamily (fun j t' => ?_) _
    have : ⟪g (φ (false, i)), S (g (φ (true, j)))⟫_ℝ = 0 := hS _ _ fun e => by simpa using hφ e
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [inner_smul_left, inner_smul_right, this]
  have hwu' x y : ⟪w y, u x⟫_ℝ = 0 := hSuw 1 (fun _ _ h => hg.2 h) x y
  set u' := adjoint u.toContinuousLinearMap
  set w' := adjoint w.toContinuousLinearMap
  have hu x : u' (u x) = x := congr($(adjoint_isometry_comp_self u) x)
  have hw x : w' (w x) = x := congr($(adjoint_isometry_comp_self w) x)
  have hwu x : w' (u x) = 0 := congr($(adjoint_comp_eq_zero w.toContinuousLinearMap
    u.toContinuousLinearMap fun x y => by rw [real_inner_comm]; exact hwu' y x) x)
  have huw x : u' (w x) = 0 := congr($(adjoint_comp_eq_zero u.toContinuousLinearMap
    w.toContinuousLinearMap fun x y => hwu' x y) x)
  have hwTu (T : {T : F // IsUnit T.1}) x : w' (T.1.1 (u x)) = 0 :=
    congr($(adjoint_comp_eq_zero w.toContinuousLinearMap (T.1.1 ∘L u.toContinuousLinearMap)
      fun x y => by rw [real_inner_comm]; exact hSuw _ (hgT _ T.1.2) y x) x)
  -- the family `T` becomes the identity on the first copy
  let c := ContinuousMap.const {T : F // IsUnit T.1} (β := H →L[ℝ] H)
  have hx : IsExchange (c (w.toContinuousLinearMap ∘L u')) (c (u.toContinuousLinearMap ∘L w')) := by
    constructor <;> ext T x <;> simp [c, hu, hw, hwu, huw]
  obtain ⟨a, ha, h₁, h₂⟩ := hx.exists_joinedIn_one_add hT (by ext S x; simp [c, T, hwTu])
  obtain ⟨e, f, hef⟩ := exists_orthogonal_isometries ρ
    (HilbertBasis.ofRepr (.refl ℝ (lp (fun _ : Bool × ℕ × ℕ => ℝ) 2))).orthonormal
  obtain ⟨γ, hγ⟩ := ha.trans <| joinedIn_one_of_forall_eq_zero (adjoint_isometry_comp_self u)
    (adjoint_isometry_comp_self e) (adjoint_isometry_comp_self f)
    (adjoint_comp_eq_zero _ _ fun x y => by rw [real_inner_comm]; exact hef x y)
    (adjoint_comp_eq_zero _ _ fun x y => hef y x) ha.target_mem
    (fun T x => by simpa [c, hw, hu] using congr(u' ($h₁ T x)))
    fun T x => by simpa [c, hw, hu] using congr($h₂ T (u x))
  refine ⟨γ.toContinuousMap.uncurry, fun S => ?_, fun S => ?_, fun z => ?_⟩
  · exact congr($γ.source S)
  · exact congr($γ.target S)
  · exact (ContinuousMap.isUnit_iff_forall_isUnit _).1 (hγ z.1) z.2

/-- **The invertible operators of an infinite-dimensional separable real Hilbert space form a path
connected set.** -/
theorem joinedIn_isUnit_one (ρ : H →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2) (hH : ¬ FiniteDimensional ℝ H)
    {T : H →L[ℝ] H} (hT : IsUnit T) : JoinedIn {u : H →L[ℝ] H | IsUnit u} T 1 := by
  obtain ⟨Φ, h₀, h₁, hΦ⟩ := exists_contraction ρ hH (ℝ ∙ T)
  exact ⟨⟨⟨fun t => Φ (t, ⟨⟨T, Submodule.mem_span_singleton_self T⟩, hT⟩), by fun_prop⟩, h₀ _,
    h₁ _⟩, fun t => hΦ _⟩

end Final

end FurtherNotions
