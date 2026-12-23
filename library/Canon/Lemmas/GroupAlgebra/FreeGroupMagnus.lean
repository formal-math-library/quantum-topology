import Mathlib
import Canon.Lemmas.GroupAlgebra.Augmentation

/-!
# Separating the elements of a free group by functions of finite type

A function `v : G → ℤ` on a group is of finite type when its linear extension to `ℤ[G]` vanishes
on some power of the augmentation ideal.  We call a group *dimension separated* when every
element other than `1` is told apart from `1` by such a function (its dimension subgroups
intersect trivially, with integer-valued witnesses).

The main result of this file is that free groups are dimension separated.  This is the content
of the injectivity of the Magnus expansion.  Instead of formal power series we use, for each
reduced word with syllables `x₁ ^ e₁ ⋯ x_k ^ e_k`, a unipotent representation on sequences of
integers in which the generator `a` acts by `1 + N_a`, where `N_a` moves the mass from the place
`j` to the place `j + 1` whenever the `j`-th edge of a path of length `k` is labelled `a`; the
coefficient that the word carries from place `0` to place `k` is `e₁ ⋯ e_k ≠ 0`.
-/

open MonoidAlgebra

namespace GroupAlgebra

/-- The additive extension to `ℤ[G]` of a function on `G` with values in an abelian group. -/
noncomputable def linExt {G A : Type*} [AddCommGroup A] (v : G → A) : MonoidAlgebra ℤ G →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ v ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- The linear extension on a basis element. -/
@[simp]
lemma linExt_single {G A : Type*} [AddCommGroup A] (v : G → A) (g : G) (a : ℤ) :
    linExt v (single g a) = a • v g := by
  simp [linExt]

/-- A group is *dimension separated* when every element other than `1` is told apart from `1`
by an integer-valued function whose linear extension kills a power of the augmentation ideal
of the integral group ring. -/
def DimSeparated (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (m : ℕ) (v : G → ℤ), (∀ x ∈ augPow ℤ G m, linExt v x = 0) ∧ v g ≠ v 1

namespace PathRep

variable {α : Type*} (ℓ : ℕ → Option α)

open Classical in
/-- The operator `N_a` on integer sequences attached to a labelling `ℓ` of the edges
`j → j + 1`: it moves the entry at `j` to `j + 1` when the edge is labelled `a`. -/
noncomputable def shift (a : α) : Module.End ℤ (ℕ → ℤ) where
  toFun f := fun j => match j with
    | 0 => 0
    | j + 1 => if ℓ j = some a then f j else 0
  map_add' f g := by
    funext j
    cases j with
    | zero => simp
    | succ j => by_cases h : ℓ j = some a <;> simp [h]
  map_smul' c f := by
    funext j
    cases j with
    | zero => simp
    | succ j => by_cases h : ℓ j = some a <;> simp [h]

/-- The shifted sequence vanishes at `0`. -/
@[simp]
lemma shift_apply_zero (a : α) (f : ℕ → ℤ) : shift ℓ a f 0 = 0 := rfl

open Classical in
/-- The shifted sequence at `j + 1`. -/
lemma shift_apply_succ (a : α) (f : ℕ → ℤ) (j : ℕ) :
    shift ℓ a f (j + 1) = if ℓ j = some a then f j else 0 := rfl

variable {ℓ}

/-- When consecutive edges never carry the same label, `N_a` squares to zero. -/
lemma shift_mul_shift (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (a : α) :
    shift ℓ a * shift ℓ a = 0 := by
  ext f j
  rw [Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply]
  cases j with
  | zero => rfl
  | succ j =>
    rw [shift_apply_succ]
    cases j with
    | zero => simp
    | succ j =>
      rw [shift_apply_succ]
      by_cases h : ℓ j = some a
      · simp [hℓ j a h]
      · simp [h]

/-- The unipotent operator `1 + N_a`, with inverse `1 - N_a`. -/
noncomputable def unit (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (a : α) :
    (Module.End ℤ (ℕ → ℤ))ˣ where
  val := 1 + shift ℓ a
  inv := 1 - shift ℓ a
  val_inv := by
    simp only [add_mul, mul_sub, one_mul, mul_one, shift_mul_shift hℓ a]
    abel
  inv_val := by
    simp only [sub_mul, mul_add, one_mul, mul_one, shift_mul_shift hℓ a]
    abel

/-- The integer powers of `1 + N_a` are `1 + z N_a`. -/
lemma unit_zpow_val (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (a : α) (z : ℤ) :
    ((unit hℓ a ^ z : (Module.End ℤ (ℕ → ℤ))ˣ) : Module.End ℤ (ℕ → ℤ)) = 1 + z • shift ℓ a := by
  have hsq := shift_mul_shift hℓ a
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change (1 + (i : ℤ) • shift ℓ a) * (1 + shift ℓ a) = _
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, hsq, smul_zero, add_smul,
      one_smul]
    abel
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change (1 + (-(i : ℤ)) • shift ℓ a) * (1 - shift ℓ a) = _
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, hsq, smul_zero, sub_smul,
      one_smul]
    abel

/-- The unipotent representation of the free group attached to a labelling of a path:
the generator `a` acts by `1 + N_a`. -/
noncomputable def rep (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) :
    FreeGroup α →* (Module.End ℤ (ℕ → ℤ))ˣ :=
  FreeGroup.lift (unit hℓ)

/-- The sequences vanishing at all places below `j`. -/
def vanishBelow (j : ℕ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {f | ∀ i < j, f i = 0}
  add_mem' := by
    intro f g hf hg i hi
    simp [hf i hi, hg i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c f hf i hi
    simp [hf i hi]

/-- Membership in `vanishBelow`. -/
lemma mem_vanishBelow {j : ℕ} {f : ℕ → ℤ} : f ∈ vanishBelow j ↔ ∀ i < j, f i = 0 := Iff.rfl

/-- The spaces `vanishBelow j` decrease with `j`. -/
lemma vanishBelow_antitone : Antitone vanishBelow := by
  intro j j' hjj' f hf i hi
  exact hf i (lt_of_lt_of_le hi hjj')

/-- `N_a` raises the order of vanishing. -/
lemma shift_mem (a : α) {j : ℕ} {f : ℕ → ℤ} (hf : f ∈ vanishBelow j) :
    shift ℓ a f ∈ vanishBelow (j + 1) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rw [shift_apply_succ, hf i (by omega)]
    simp

/-- Every group element acts unipotently with respect to the order of vanishing. -/
lemma rep_sub_mem (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (g : FreeGroup α) :
    ∀ (j : ℕ) (f : ℕ → ℤ), f ∈ vanishBelow j →
      (rep hℓ g : Module.End ℤ (ℕ → ℤ)) f - f ∈ vanishBelow (j + 1) := by
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro j f _
    simp
  | of x =>
    intro j f hf
    have : (rep hℓ (FreeGroup.of x) : Module.End ℤ (ℕ → ℤ)) f - f = shift ℓ x f := by
      simp [rep, unit]
    rw [this]
    exact shift_mem x hf
  | inv_of x _ =>
    intro j f hf
    have : (rep hℓ (FreeGroup.of x)⁻¹ : Module.End ℤ (ℕ → ℤ)) f - f = -shift ℓ x f := by
      rw [map_inv]
      change (1 - shift ℓ x) f - f = _
      simp
    rw [this]
    exact neg_mem (shift_mem x hf)
  | mul x y hx hy =>
    intro j f hf
    have hyf : (rep hℓ y : Module.End ℤ (ℕ → ℤ)) f ∈ vanishBelow j := by
      have := add_mem (vanishBelow_antitone (Nat.le_succ j) (hy j f hf)) hf
      simpa using this
    have : (rep hℓ (x * y) : Module.End ℤ (ℕ → ℤ)) f - f =
        ((rep hℓ x : Module.End ℤ (ℕ → ℤ)) ((rep hℓ y : Module.End ℤ (ℕ → ℤ)) f) -
          (rep hℓ y : Module.End ℤ (ℕ → ℤ)) f) + ((rep hℓ y : Module.End ℤ (ℕ → ℤ)) f - f) := by
      rw [map_mul, Units.val_mul, Module.End.mul_apply]
      abel
    rw [this]
    exact add_mem (hx j _ hyf) (hy j f hf)

/-- The extension of the representation to the integral group ring. -/
noncomputable def repAlg (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) :
    MonoidAlgebra ℤ (FreeGroup α) →ₐ[ℤ] Module.End ℤ (ℕ → ℤ) :=
  MonoidAlgebra.lift ℤ _ _ ((Units.coeHom _).comp (rep hℓ))

/-- The extended representation on a basis element. -/
@[simp]
lemma repAlg_single (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (g : FreeGroup α) (c : ℤ) :
    repAlg hℓ (single g c) = c • (rep hℓ g : Module.End ℤ (ℕ → ℤ)) := by
  simp [repAlg]

/-- Every element of the group ring preserves the order of vanishing. -/
lemma repAlg_mem (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a)
    (x : MonoidAlgebra ℤ (FreeGroup α)) {j : ℕ} {f : ℕ → ℤ} (hf : f ∈ vanishBelow j) :
    repAlg hℓ x f ∈ vanishBelow j := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem hy hz
  | single g c =>
    rw [repAlg_single, LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have := add_mem (vanishBelow_antitone (Nat.le_succ j) (rep_sub_mem hℓ g j f hf)) hf
    simpa using this

/-- The augmentation ideal raises the order of vanishing. -/
lemma repAlg_augSub_mem (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a)
    {y : MonoidAlgebra ℤ (FreeGroup α)} (hy : y ∈ augSub ℤ (FreeGroup α)) {j : ℕ} {f : ℕ → ℤ}
    (hf : f ∈ vanishBelow j) : repAlg hℓ y f ∈ vanishBelow (j + 1) := by
  rw [augSub_eq_span] at hy
  refine Submodule.span_induction (p := fun y _ => repAlg hℓ y f ∈ vanishBelow (j + 1))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨g, rfl⟩
    have := rep_sub_mem hℓ g j f hf
    simpa [map_sub, LinearMap.sub_apply] using this
  · simp
  · intro u v _ _ hu hv
    rw [map_add, LinearMap.add_apply]
    exact add_mem hu hv
  · intro c u _ hu
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ hu

/-- The `m`-th power of the augmentation ideal raises the order of vanishing by `m`. -/
lemma repAlg_augPow_mem (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) {m : ℕ}
    {x : MonoidAlgebra ℤ (FreeGroup α)} (hx : x ∈ augPow ℤ (FreeGroup α) m) {j : ℕ}
    {f : ℕ → ℤ} (hf : f ∈ vanishBelow j) : repAlg hℓ x f ∈ vanishBelow (j + m) := by
  induction m generalizing x j f with
  | zero => exact repAlg_mem hℓ x hf
  | succ m ih =>
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul, Module.End.mul_apply, ← Nat.add_assoc]
      exact repAlg_augSub_mem hℓ ha (ih hb hf)
    · intro a b ha hb
      rw [map_add, LinearMap.add_apply]
      exact add_mem ha hb

/-- The matrix coefficient of the representation from the place `0` to the place `k`. -/
noncomputable def coef (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (k : ℕ)
    (g : FreeGroup α) : ℤ :=
  (rep hℓ g : Module.End ℤ (ℕ → ℤ)) (Pi.single 0 1) k

/-- The linear extension of a matrix coefficient is the matrix coefficient of the extended
representation. -/
lemma linExt_coef (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (k : ℕ)
    (x : MonoidAlgebra ℤ (FreeGroup α)) :
    linExt (coef hℓ k) x = repAlg hℓ x (Pi.single 0 1) k := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, hy, hz]
  | single g c => simp [coef]

/-- The matrix coefficient to the place `k` kills the `(k + 1)`-st power of the
augmentation ideal. -/
lemma linExt_coef_eq_zero (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (k : ℕ)
    {x : MonoidAlgebra ℤ (FreeGroup α)} (hx : x ∈ augPow ℤ (FreeGroup α) (k + 1)) :
    linExt (coef hℓ k) x = 0 := by
  rw [linExt_coef]
  have h0 : (Pi.single 0 1 : ℕ → ℤ) ∈ vanishBelow 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
  have := repAlg_augPow_mem hℓ hx h0
  exact this k (by omega)

/-- A syllable `x_i ^ z` of the free product decomposition acts by `(1 + N_i) ^ z`. -/
lemma rep_syllable (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a) (i : α)
    (m : FreeGroup Unit) :
    rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm (Monoid.CoprodI.of (i := i) m)) =
      unit hℓ i ^ (FreeGroup.freeGroupUnitEquivInt m) := by
  have hm : m = FreeGroup.of () ^ (FreeGroup.freeGroupUnitEquivInt m) :=
    (FreeGroup.freeGroupUnitEquivInt.symm_apply_apply m).symm
  have hgen : rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm
      (Monoid.CoprodI.of (i := i) (FreeGroup.of ()))) = unit hℓ i := by
    simp [freeGroupEquivCoprodI, rep]
  conv_lhs => rw [hm]
  rw [map_zpow, map_zpow, map_zpow, hgen]

/-- A labelling is compatible with a list of syllables when, reading the list from its end,
the `j`-th edge carries the index of the `j`-th syllable. -/
def Compat (ℓ : ℕ → Option α) : List (Σ _ : α, FreeGroup Unit) → Prop
  | [] => True
  | x :: W => ℓ W.length = some x.1 ∧ Compat ℓ W

/-- The labelling read off from the reversed list of syllables is compatible with it. -/
lemma compat_reverse (P W : List (Σ _ : α, FreeGroup Unit)) :
    Compat (fun j => ((P ++ W).reverse)[j]?.map Sigma.fst) W := by
  induction W generalizing P with
  | nil => trivial
  | cons x W ih =>
    refine ⟨?_, ?_⟩
    · simp
    · have := ih (P ++ [x])
      simpa using this

/-- **Key computation.**  On a reduced word compatible with the labelling, the matrix
coefficient from `0` to the length of the word does not vanish, and the coefficients to later
places vanish. -/
lemma rep_word (hℓ : ∀ j a, ℓ j = some a → ℓ (j + 1) ≠ some a)
    (W : Monoid.CoprodI.Word (fun _ : α => FreeGroup Unit)) (hW : Compat ℓ W.toList) :
    (rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm W.prod) : Module.End ℤ (ℕ → ℤ))
        (Pi.single 0 1) W.toList.length ≠ 0 ∧
      ∀ j, W.toList.length < j →
        (rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm W.prod) : Module.End ℤ (ℕ → ℤ))
          (Pi.single 0 1) j = 0 := by
  induction W using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro j hj
    have hj' : j ≠ 0 := by
      simp only [Monoid.CoprodI.Word.empty_toList, List.length_nil] at hj
      omega
    simp [hj']
  | cons i m W h1 h2 ih =>
    obtain ⟨hlab, hW'⟩ : ℓ W.toList.length = some i ∧ Compat ℓ W.toList := hW
    obtain ⟨ih1, ih2⟩ := ih hW'
    have hz : FreeGroup.freeGroupUnitEquivInt m ≠ 0 := by
      intro hz
      apply h2
      have hm : m = FreeGroup.of () ^ (FreeGroup.freeGroupUnitEquivInt m) :=
        (FreeGroup.freeGroupUnitEquivInt.symm_apply_apply m).symm
      rw [hz, zpow_zero] at hm
      exact hm
    have key : ∀ f : ℕ → ℤ,
        (rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm
          (Monoid.CoprodI.Word.cons (M := fun _ : α => FreeGroup Unit) (i := i)
            m W h1 h2).prod) : Module.End ℤ (ℕ → ℤ)) f =
        (rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm W.prod) : Module.End ℤ (ℕ → ℤ)) f +
          FreeGroup.freeGroupUnitEquivInt m •
            shift ℓ i ((rep hℓ ((freeGroupEquivCoprodI (ι := α)).symm W.prod) :
              Module.End ℤ (ℕ → ℤ)) f) := by
      intro f
      rw [Monoid.CoprodI.Word.prod_cons, map_mul, map_mul, Units.val_mul, rep_syllable,
        unit_zpow_val, Module.End.mul_apply]
      simp
    have hlen : (Monoid.CoprodI.Word.cons (M := fun _ : α => FreeGroup Unit) (i := i)
        m W h1 h2).toList.length = W.toList.length + 1 := by
      simp
    rw [hlen]
    refine ⟨?_, ?_⟩
    · rw [key, Pi.add_apply, Pi.smul_apply, shift_apply_succ, if_pos hlab, ih2 _ (Nat.lt_succ_self _),
        zero_add, smul_eq_mul]
      exact mul_ne_zero hz ih1
    · intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [key, Pi.add_apply, Pi.smul_apply, shift_apply_succ, ih2 _ (by omega), ih2 _ (by omega)]
      simp

end PathRep

/-- **Free groups are dimension separated**: every non-trivial element of a free group is told
apart from `1` by an integer-valued function whose linear extension kills a power of the
augmentation ideal (injectivity of the Magnus expansion). -/
theorem dimSeparated_freeGroup (α : Type*) : DimSeparated (FreeGroup α) := by
  classical
  intro w hw
  set W := Monoid.CoprodI.Word.equiv (freeGroupEquivCoprodI w) with hWdef
  have hprod : W.prod = freeGroupEquivCoprodI w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply (freeGroupEquivCoprodI w)
  have hback : (freeGroupEquivCoprodI (ι := α)).symm W.prod = w := by
    rw [hprod, MulEquiv.symm_apply_apply]
  have hne : W.toList.length ≠ 0 := by
    intro h0
    apply hw
    have hnil : W.toList = [] := List.length_eq_zero_iff.mp h0
    have hW : W = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
    rw [← hback, hW, Monoid.CoprodI.Word.prod_empty, map_one]
  have hℓ : ∀ j a, (fun j => (W.toList.reverse)[j]?.map Sigma.fst) j = some a →
      (fun j => (W.toList.reverse)[j]?.map Sigma.fst) (j + 1) ≠ some a := by
    intro j a h1 h2
    have hchain : List.IsChain (fun l l' : (Σ _ : α, FreeGroup Unit) => l.1 ≠ l'.1)
        W.toList.reverse := by
      rw [List.isChain_reverse]
      exact W.chain_ne.imp (fun _ _ h => h.symm)
    simp only [Option.map_eq_some_iff] at h1 h2
    obtain ⟨x, hx, hxa⟩ := h1
    obtain ⟨y, hy, hya⟩ := h2
    obtain ⟨hj1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact hchain.getElem j hj2 (hxa.trans hya.symm)
  have hcompat := PathRep.compat_reverse [] W.toList
  rw [List.nil_append] at hcompat
  obtain ⟨h1, -⟩ := PathRep.rep_word hℓ W hcompat
  rw [hback] at h1
  refine ⟨W.toList.length + 1, PathRep.coef hℓ W.toList.length, ?_, ?_⟩
  · intro x hx
    exact PathRep.linExt_coef_eq_zero hℓ _ hx
  · have h0 : PathRep.coef hℓ W.toList.length 1 = 0 := by
      simp [PathRep.coef, hne]
    rw [h0]
    exact h1

end GroupAlgebra
