/-
The universal property of an algebra presented by words times a lattice.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation

/-!
# Algebras spanned by words times a lattice

Families `e : J → A` and `g : L → A` form a weight pair for the scalars `χ` if `g` is
multiplicative in the lattice and `g μ e_j = χ j μ e_j g μ`.  The subalgebra they generate is
spanned by the products of a word in the `e_j` with one `g μ`.  If the linear relations between
these products are known, this gives the algebra maps out of it.

## Main definitions

* `GarsideBaxter.Presentation.IsWeightPair`: the relations between the two families.
* `GarsideBaxter.Presentation.normalEval`: the evaluation of combinations of normal words.

## Main statements

* `GarsideBaxter.Presentation.IsWeightPair.toSubmodule_adjoin_eq_range`: the spanning.
* `GarsideBaxter.Presentation.existsUnique_algHom`: the universal property.
-/

namespace GarsideBaxter

namespace Presentation

open QuantumGroup QuantumGroup.Words Finsupp

variable {k J L A B : Type*} [Field k] [AddCommGroup L] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {χ : J → L → k}

/-- The relations between raising elements `e` and group-like elements `g`. -/
structure IsWeightPair (χ : J → L → k) (e : J → A) (g : L → A) : Prop where
  /-- The group-like element at `0` is `1`. -/
  g_zero : g 0 = 1
  /-- The group-like elements multiply as the lattice adds. -/
  g_add : ∀ μ ν, g (μ + ν) = g μ * g ν
  /-- The group-like elements rescale the raising elements. -/
  g_e : ∀ μ j, g μ * e j = χ j μ • (e j * g μ)

/-- The value of a combination of normal words: `∑ μ, eval e (x μ) * g μ`. -/
noncomputable def normalEval (e : J → A) (g : L → A) : (L →₀ List J →₀ k) →ₗ[k] A :=
  Finsupp.lsum k fun μ => (LinearMap.mulRight k (g μ)).comp (eval e)

variable {e : J → A} {g : L → A}

omit [AddCommGroup L] in
/-- The value of combinations in a single torus component. -/
@[simp]
theorem normalEval_single (μ : L) (p : List J →₀ k) :
    normalEval e g (single μ p) = eval e p * g μ := by
  simp [normalEval]

omit [AddCommGroup L] in
/-- An algebra map commutes with the evaluation of normal words. -/
theorem map_normalEval (φ : A →ₐ[k] B) (x : L →₀ List J →₀ k) :
    φ (normalEval e g x) = normalEval (fun j => φ (e j)) (fun μ => φ (g μ)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single μ p => simp [map_eval]

omit [AddCommGroup L] in
/-- The normal evaluation vanishes on combinations whose components lie in a submodule that
evaluates to zero. -/
theorem normalEval_eq_zero {S : Submodule k (List J →₀ k)} (hS : ∀ p ∈ S, eval e p = 0)
    {x : L →₀ List J →₀ k} (hx : ∀ μ, x μ ∈ S) : normalEval e g x = 0 := by
  rw [normalEval, Finsupp.lsum_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun μ _ => by simp [hS _ (hx μ)]

namespace IsWeightPair

/-- A group-like element moves through a word by the product of its scalars. -/
theorem g_mul_prod (h : IsWeightPair χ e g) (μ : L) (w : List J) :
    g μ * (w.map e).prod = (w.map fun j => χ j μ).prod • ((w.map e).prod * g μ) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc, h.g_e,
      smul_mul_assoc, mul_assoc (e j), ih, mul_smul_comm, smul_smul, mul_assoc]

/-- The product of two normal words is a multiple of a normal word. -/
theorem normalEval_single_mul_single (h : IsWeightPair χ e g) (μ ν : L) (v w : List J)
    (a b : k) :
    normalEval e g (single μ (single v a)) * normalEval e g (single ν (single w b)) =
      normalEval e g (single (μ + ν)
        (single (v ++ w) (a * b * (w.map fun j => χ j μ).prod))) := by
  simp only [normalEval_single, eval_single, List.map_append, List.prod_append, h.g_add,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_assoc (v.map e).prod (g μ), ← mul_assoc (g μ), h.g_mul_prod, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc, mul_assoc]
  simp only [mul_assoc, mul_left_comm]

/-- The range of the evaluation is closed under products. -/
theorem mul_mem_range (h : IsWeightPair χ e g) {a b : A}
    (ha : a ∈ LinearMap.range (normalEval (k := k) e g))
    (hb : b ∈ LinearMap.range (normalEval (k := k) e g)) :
    a * b ∈ LinearMap.range (normalEval (k := k) e g) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, add_mul]; exact add_mem hx hx'
  | single μ p =>
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p p' hp hp' => rw [single_add, map_add, add_mul]; exact add_mem hp hp'
    | single v a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => rw [map_add, mul_add]; exact add_mem hy hy'
      | single ν r =>
        induction r using Finsupp.induction_linear with
        | zero => simp
        | add r r' hr hr' => rw [single_add, map_add, mul_add]; exact add_mem hr hr'
        | single w b => exact ⟨_, (h.normalEval_single_mul_single μ ν v w a b).symm⟩

/-- The normal words span the subalgebra generated by a weight pair. -/
theorem toSubmodule_adjoin_eq_range (h : IsWeightPair χ e g) :
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range e ∪ Set.range g)) =
      LinearMap.range (normalEval (k := k) e g) := by
  have hone : (1 : A) ∈ LinearMap.range (normalEval (k := k) e g) :=
    ⟨single 0 (single [] 1), by simp [h.g_zero]⟩
  refine le_antisymm ?_ ?_
  · let S : Subalgebra k A := (LinearMap.range (normalEval (k := k) e g)).toSubalgebra hone
      fun a b => h.mul_mem_range
    change Algebra.adjoin k (Set.range e ∪ Set.range g) ≤ S
    refine Algebra.adjoin_le ?_
    rintro _ (⟨j, rfl⟩ | ⟨μ, rfl⟩)
    · exact ⟨single 0 (single [j] 1), by simp [h.g_zero]⟩
    · exact ⟨single μ (single [] 1), by simp⟩
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single μ p =>
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p r hp hr => rw [single_add, map_add]; exact add_mem hp hr
      | single w a =>
        rw [normalEval_single, eval_single, smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        change (w.map e).prod * g μ ∈ Algebra.adjoin k (Set.range e ∪ Set.range g)
        refine mul_mem (list_prod_mem ?_) ?_
        · intro b hb
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
          exact Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)

/-- The normal words span an algebra generated by a weight pair. -/
theorem normalEval_surjective (h : IsWeightPair χ e g)
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range g) = ⊤) :
    Function.Surjective (normalEval (k := k) e g) := fun a => by
  have ha : a ∈ Subalgebra.toSubmodule (Algebra.adjoin k (Set.range e ∪ Set.range g)) := by
    simp [hgen]
  rw [h.toSubmodule_adjoin_eq_range] at ha
  exact ha

end IsWeightPair

omit [AddCommGroup L] in
/-- Two algebra maps that agree on generators are equal. -/
theorem algHom_ext (hgen : Algebra.adjoin k (Set.range e ∪ Set.range g) = ⊤) {φ ψ : A →ₐ[k] B}
    (he : ∀ j, φ (e j) = ψ (e j)) (hg : ∀ μ, φ (g μ) = ψ (g μ)) : φ = ψ := by
  refine AlgHom.ext_of_adjoin_eq_top hgen ?_
  rintro _ (⟨j, rfl⟩ | ⟨μ, rfl⟩)
  exacts [he j, hg μ]

/-- If the kernel of the evaluation of a generating pair evaluates to zero at a second pair,
one linear map carries the first evaluation to the second. -/
theorem exists_linearMap_normalEval {S : Submodule k (List J →₀ k)} {E : J → B} {G : L → B}
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range g) = ⊤) (h : IsWeightPair χ e g)
    (hker : ∀ x : L →₀ List J →₀ k, normalEval e g x = 0 → ∀ μ, x μ ∈ S)
    (hS : ∀ p ∈ S, eval E p = 0) :
    ∃ f : A →ₗ[k] B, ∀ x : L →₀ List J →₀ k, f (normalEval e g x) = normalEval E G x := by
  obtain ⟨t, ht⟩ := (normalEval (k := k) e g).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (h.normalEval_surjective hgen))
  refine ⟨(normalEval E G).comp t, fun x => ?_⟩
  have hz : normalEval e g (t (normalEval e g x) + (-1 : k) • x) = 0 := by
    rw [LinearMap.map_add, LinearMap.map_smul, ← LinearMap.comp_apply, ht, LinearMap.id_apply,
      neg_one_smul, add_neg_cancel]
  have hN := normalEval_eq_zero (g := G) hS (hker _ hz)
  rw [LinearMap.map_add, LinearMap.map_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hN
  exact hN

/-- A linear map carrying the evaluation of a generating pair to that of a second pair is
multiplicative. -/
theorem map_mul_of_normalEval {E : J → B} {G : L → B}
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range g) = ⊤) (h : IsWeightPair χ e g)
    (H : IsWeightPair χ E G) (f : A →ₗ[k] B)
    (hf : ∀ x : L →₀ List J →₀ k, f (normalEval e g x) = normalEval E G x) (a b : A) :
    f (a * b) = f a * f b := by
  obtain ⟨x, rfl⟩ := h.normalEval_surjective hgen a
  obtain ⟨y, rfl⟩ := h.normalEval_surjective hgen b
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | single μ p =>
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p p' hp hp' => simp only [single_add, map_add, add_mul, hp, hp']
    | single v a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
      | single ν r =>
        induction r using Finsupp.induction_linear with
        | zero => simp
        | add r r' hr hr' => simp only [single_add, map_add, mul_add, hr, hr']
        | single w b =>
          rw [h.normalEval_single_mul_single, hf, hf, hf, H.normalEval_single_mul_single]

/-- **Universal property**: if the relations between the normal words of a generating weight
pair come componentwise from `S`, every weight pair whose words kill `S` is the image of it
under exactly one algebra map. -/
theorem existsUnique_algHom {S : Submodule k (List J →₀ k)} {E : J → B} {G : L → B}
    (hgen : Algebra.adjoin k (Set.range e ∪ Set.range g) = ⊤) (h : IsWeightPair χ e g)
    (hker : ∀ x : L →₀ List J →₀ k, normalEval e g x = 0 → ∀ μ, x μ ∈ S) (H : IsWeightPair χ E G)
    (hS : ∀ p ∈ S, eval E p = 0) :
    ∃! φ : A →ₐ[k] B, (∀ j, φ (e j) = E j) ∧ ∀ μ, φ (g μ) = G μ := by
  obtain ⟨f, hf⟩ := exists_linearMap_normalEval hgen h hker hS
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b =>
    map_mul_of_normalEval hgen h H f hf a b
  have hone : f 1 = 1 := by
    have h1 := hf (single 0 (single [] 1))
    simpa [h.g_zero, H.g_zero] using h1
  let φ : A →ₐ[k] B := AlgHom.ofLinearMap f hone hmul
  have hφ : (∀ j, φ (e j) = E j) ∧ ∀ μ, φ (g μ) = G μ :=
    ⟨fun j => by simpa [φ, h.g_zero, H.g_zero] using hf (single 0 (single [j] 1)),
      fun μ => by simpa [φ] using hf (single μ (single [] 1))⟩
  exact ⟨φ, hφ, fun ψ hψ => algHom_ext hgen (fun j => (hψ.1 j).trans (hφ.1 j).symm)
    fun μ => (hψ.2 μ).trans (hφ.2 μ).symm⟩

end Presentation

end GarsideBaxter
