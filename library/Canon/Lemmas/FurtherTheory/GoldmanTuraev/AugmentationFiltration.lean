/-
The augmentation filtration of a group algebra and the degree filtration of series.
-/
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The augmentation filtration seen through an expansion

A homomorphism from a group with generators `γ x` to noncommutative formal series in the letters
`x`, with values of constant term `1` and `γ x` going to `1 + x` up to longer words, identifies the
steps of the augmentation filtration of the group algebra with those of the filtration by degree.
So a linear map that kills a step extends to the series.

## Main definitions

* `FurtherTheory.augmentationPower K G m`: the step `m` of the augmentation filtration.

## Main results

* `FurtherTheory.mem_augmentationPower_of_lift_mem`, `FurtherTheory.exists_sub_lift_mem`
* `FurtherTheory.exists_extension`, `FurtherTheory.exists_bilinear_extension`: linear and bilinear
  maps extend to the series; `FurtherTheory.eq_of_forall_apply_eq`: in one way.
-/

open KV GradedCompletion

noncomputable section

namespace FurtherTheory

section Group

variable (K : Type*) [CommRing K] (G : Type*) [Group G]

/-- The step `m` of the augmentation filtration of a group algebra: the span of the products
`(g₁ - 1) ⋯ (g_m - 1) a`. -/
def augmentationPower : ℕ → Submodule K (MonoidAlgebra K G)
  | 0 => ⊤
  | m + 1 => Submodule.span K
      {x | ∃ g, ∃ a ∈ augmentationPower m, x = (MonoidAlgebra.of K G g - 1) * a}

variable {K G}

theorem of_sub_one_mul_mem (g : G) {m : ℕ} {a : MonoidAlgebra K G}
    (ha : a ∈ augmentationPower K G m) :
    (MonoidAlgebra.of K G g - 1) * a ∈ augmentationPower K G (m + 1) :=
  Submodule.subset_span ⟨g, a, ha, rfl⟩

/-- The steps are left ideals. -/
theorem mul_mem_augmentationPower_right (h : MonoidAlgebra K G) {m : ℕ} {a : MonoidAlgebra K G}
    (ha : a ∈ augmentationPower K G m) : h * a ∈ augmentationPower K G m := by
  induction m generalizing h a with
  | zero => trivial
  | succ m ih =>
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
    | smul r a _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      induction h using MonoidAlgebra.induction_linear with
      | zero => simp
      | add h h' ih1 ih2 => rw [add_mul]; exact add_mem ih1 ih2
      | single k r =>
        have e : MonoidAlgebra.single k r * ((MonoidAlgebra.of K G g - 1) * a) =
            r • ((MonoidAlgebra.of K G (k * g * k⁻¹) - 1) * (MonoidAlgebra.of K G k * a)) := by
          rw [← MonoidAlgebra.smul_of, smul_mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, sub_mul, mul_sub, ← map_mul, ← map_mul,
            inv_mul_cancel_right, mul_one, one_mul]
        rw [e]
        exact Submodule.smul_mem _ r (of_sub_one_mul_mem _ (ih _ ha))

/-- The filtration is multiplicative. -/
theorem mul_mem_augmentationPower {p q : ℕ} {a b : MonoidAlgebra K G}
    (ha : a ∈ augmentationPower K G p) (hb : b ∈ augmentationPower K G q) :
    a * b ∈ augmentationPower K G (p + q) := by
  induction p generalizing a with
  | zero => rw [zero_add]; exact mul_mem_augmentationPower_right a hb
  | succ p ih =>
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ iha iha' => rw [add_mul]; exact add_mem iha iha'
    | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      rw [mul_assoc, Nat.add_right_comm]
      exact of_sub_one_mul_mem g (ih ha)

theorem of_sub_one_mem (g : G) : MonoidAlgebra.of K G g - 1 ∈ augmentationPower K G 1 := by
  simpa using of_sub_one_mul_mem (K := K) g (a := 1) (m := 0) trivial

/-- The filtration is decreasing. -/
theorem augmentationPower_antitone : Antitone (augmentationPower K G) :=
  antitone_nat_of_succ_le fun m => Submodule.span_le.2 <| by
    rintro _ ⟨g, a, ha, rfl⟩
    exact mul_mem_augmentationPower_right _ ha

/-- A homomorphism of groups keeps the filtration. -/
theorem lift_of_mem_augmentationPower {H : Type*} [Group H] (f : G →* H) {m : ℕ}
    {a : MonoidAlgebra K G} (ha : a ∈ augmentationPower K G m) :
    MonoidAlgebra.lift K (MonoidAlgebra K H) G ((MonoidAlgebra.of K H).comp f) a ∈
      augmentationPower K H m := by
  induction m generalizing a with
  | zero => trivial
  | succ m ih =>
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ iha iha' => rw [map_add]; exact add_mem iha iha'
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      rw [map_mul, map_sub, map_one, MonoidAlgebra.lift_of]
      exact of_sub_one_mul_mem (f g) (ih ha)

end Group

section Expansion

variable {K : Type*} [Field K] {X : Type*} {G : Type*} [Group G] {θ : G →* Ass K X} {γ : X → G}

/-- Values of constant term `1` carry the augmentation filtration to the filtration by degree. -/
theorem lift_mem_degreeGE (h1 : ∀ g, Ass.coeff [] (θ g) = 1) {m : ℕ} {a : MonoidAlgebra K G}
    (ha : a ∈ augmentationPower K G m) :
    MonoidAlgebra.lift K (Ass K X) G θ a ∈ degreeGE (FreeAlgebra.gradedPart K X) m := by
  induction m generalizing a with
  | zero => exact Ass.mem_degreeGE_iff.2 fun d hd => absurd hd d.not_lt_zero
  | succ m ih =>
    induction ha using Submodule.span_induction with
    | zero => simp
    | add a a' _ _ iha iha' => rw [map_add]; exact add_mem iha iha'
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha
    | mem a ha =>
      obtain ⟨g, a, ha, rfl⟩ := ha
      rw [map_mul, map_sub, map_one, MonoidAlgebra.lift_of, add_comm]
      refine Ass.mul_mem_degreeGE (Ass.mem_degreeGE_one_iff.2 ?_) (ih ha)
      rw [map_sub, h1, Ass.coeff_one, if_pos rfl, sub_self]

variable (K) in
/-- The product of the `γ x - 1` along a word. -/
def wordProduct (γ : X → G) (w : List X) : MonoidAlgebra K G :=
  (w.map fun x => MonoidAlgebra.of K G (γ x) - 1).prod

theorem wordProduct_cons (x : X) (w : List X) :
    wordProduct K γ (x :: w) = (MonoidAlgebra.of K G (γ x) - 1) * wordProduct K γ w := by
  rw [wordProduct, List.map_cons, List.prod_cons, wordProduct]

theorem wordProduct_mem (w : List X) :
    wordProduct K γ w ∈ augmentationPower K G w.length := by
  induction w with
  | nil => trivial
  | cons x w ih => rw [wordProduct_cons]; exact of_sub_one_mul_mem _ ih

/-- The value at the product along a word is the word up to longer ones. -/
theorem lift_wordProduct_sub_mem (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2) (w : List X) :
    MonoidAlgebra.lift K (Ass K X) G θ (wordProduct K γ w) - (w.map Ass.gen).prod ∈
      degreeGE (FreeAlgebra.gradedPart K X) (w.length + 1) := by
  induction w with
  | nil => simp [wordProduct]
  | cons x w ih =>
    rw [wordProduct_cons, map_mul, map_sub, map_one, MonoidAlgebra.lift_of, List.map_cons,
      List.prod_cons, List.length_cons]
    have h := lift_mem_degreeGE h1 (wordProduct_mem (K := K) (γ := γ) w)
    have e1 := Ass.mul_mem_degreeGE (h2 x) h
    have e2 := Ass.mul_mem_degreeGE (Ass.gen_mem_degreeGE_one (K := K) x) ih
    convert add_mem (Ass.degreeGE_antitone (by omega : w.length + 1 + 1 ≤ 2 + w.length) e1)
      (Ass.degreeGE_antitone (by omega : w.length + 1 + 1 ≤ 1 + (w.length + 1)) e2) using 1
    rw [sub_mul _ (Ass.gen x), mul_sub]
    abel

/-- The coefficients at words that are not longer. -/
theorem coeff_lift_wordProduct [DecidableEq X] (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2) {v w : List X}
    (h : v.length ≤ w.length) :
    Ass.coeff v (MonoidAlgebra.lift K (Ass K X) G θ (wordProduct K γ w)) =
      if v = w then 1 else 0 := by
  have e := Ass.mem_degreeGE_iff_coeff.1 (lift_wordProduct_sub_mem h1 h2 w) v (by omega)
  rw [map_sub, sub_eq_zero] at e
  rw [e, Ass.coeff_prod_map_gen]

/-- A generator of the group algebra is a combination of the `γ x - 1` up to the second step. -/
theorem of_sub_one_mem_sup (hγ : Function.Surjective (FreeGroup.lift γ)) (g : G) :
    MonoidAlgebra.of K G g - 1 ∈
      Submodule.span K (Set.range fun x => MonoidAlgebra.of K G (γ x) - 1) ⊔
        augmentationPower K G 2 := by
  obtain ⟨w, rfl⟩ := hγ g
  set S := Submodule.span K (Set.range fun x => MonoidAlgebra.of K G (γ x) - 1) ⊔
    augmentationPower K G 2
  have hmul : ∀ a b : G, MonoidAlgebra.of K G a - 1 ∈ S → MonoidAlgebra.of K G b - 1 ∈ S →
      MonoidAlgebra.of K G (a * b) - 1 ∈ S := fun a b ha hb => by
    have e : MonoidAlgebra.of K G (a * b) - 1 = (MonoidAlgebra.of K G a - 1) *
        (MonoidAlgebra.of K G b - 1) + ((MonoidAlgebra.of K G a - 1) +
          (MonoidAlgebra.of K G b - 1)) := by
      rw [map_mul, sub_mul, mul_sub, mul_one, one_mul]
      abel
    rw [e]
    exact add_mem (Submodule.mem_sup_right (of_sub_one_mul_mem a (of_sub_one_mem b)))
      (add_mem ha hb)
  have hof : ∀ x, MonoidAlgebra.of K G (γ x) - 1 ∈ S := fun x =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one, sub_self]; exact zero_mem S
  | of x => rw [FreeGroup.lift_apply_of]; exact hof x
  | inv_of x _ =>
    rw [map_inv, FreeGroup.lift_apply_of]
    have e : MonoidAlgebra.of K G (γ x)⁻¹ - 1 = -((MonoidAlgebra.of K G (γ x)⁻¹ - 1) *
        (MonoidAlgebra.of K G (γ x) - 1)) - (MonoidAlgebra.of K G (γ x) - 1) := by
      rw [sub_mul, mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, one_mul]
      abel
    rw [e]
    exact sub_mem (neg_mem (Submodule.mem_sup_right
      (of_sub_one_mul_mem _ (of_sub_one_mem _)))) (hof x)
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

/-- Each step is spanned by the products along words, up to the next step. -/
theorem augmentationPower_le (hγ : Function.Surjective (FreeGroup.lift γ)) (m : ℕ) :
    augmentationPower K G m ≤
      Submodule.span K (wordProduct K γ '' {w | w.length = m}) ⊔ augmentationPower K G (m + 1) := by
  induction m with
  | zero =>
    intro a _
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | single g r =>
      rw [← MonoidAlgebra.smul_of, ← sub_add_cancel (MonoidAlgebra.of K G g) 1]
      refine Submodule.smul_mem _ r (add_mem (Submodule.mem_sup_right (of_sub_one_mem g))
        (Submodule.mem_sup_left (Submodule.subset_span ⟨[], rfl, rfl⟩)))
  | succ m ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, a, ha, rfl⟩
    obtain ⟨s, hs, a', ha', rfl⟩ := Submodule.mem_sup.1 (ih ha)
    obtain ⟨t, ht, t', ht', e⟩ := Submodule.mem_sup.1 (of_sub_one_mem_sup (K := K) hγ g)
    have hs' : s ∈ augmentationPower K G m := by
      refine Submodule.span_le.2 ?_ hs
      rintro _ ⟨w, hw, rfl⟩
      exact hw ▸ wordProduct_mem w
    have e' : (MonoidAlgebra.of K G g - 1) * (s + a') =
        t * s + (t' * s + (MonoidAlgebra.of K G g - 1) * a') := by
      rw [mul_add, ← add_assoc, ← add_mul, e]
    rw [e']
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (add_mem ?_ ?_))
    · have h := Submodule.mul_mem_mul ht hs
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨x :: w, by simpa using hw, wordProduct_cons x w⟩
    · exact augmentationPower_antitone (by omega) (mul_mem_augmentationPower ht' hs')
    · exact of_sub_one_mul_mem g ha'

/-- **The kernel modulo a degree**: an element whose value starts in degree `m` lies in the step
`m` of the augmentation filtration. -/
theorem mem_augmentationPower_of_lift_mem (hγ : Function.Surjective (FreeGroup.lift γ))
    (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2) {m : ℕ}
    {a : MonoidAlgebra K G}
    (ha : MonoidAlgebra.lift K (Ass K X) G θ a ∈ degreeGE (FreeAlgebra.gradedPart K X) m) :
    a ∈ augmentationPower K G m := by
  classical
  induction m with
  | zero => trivial
  | succ m ih =>
    obtain ⟨s, hs, a', ha', rfl⟩ := Submodule.mem_sup.1 <|
      augmentationPower_le hγ m (ih (Ass.degreeGE_antitone m.le_succ ha))
    obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hs
    rw [map_add] at ha
    have hs' := (Submodule.add_mem_iff_left _ (lift_mem_degreeGE h1 ha')).1 ha
    have hz : l = 0 := Finsupp.ext fun v => by
      by_cases hv : v ∈ l.support
      · have hv' : v.length = m := hl hv
        have e := Ass.mem_degreeGE_iff_coeff.1 hs' v (by omega)
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
          Finset.sum_eq_single v] at e
        · rwa [map_smul, map_smul, coeff_lift_wordProduct h1 h2 le_rfl, if_pos rfl, smul_eq_mul,
            mul_one] at e
        · intro w hw hne
          have hw' : w.length = m := hl hw
          rw [map_smul, map_smul, coeff_lift_wordProduct h1 h2 (by omega), if_neg hne.symm,
            smul_zero]
        · intro h
          exact absurd hv h
      · exact Finsupp.notMem_support_iff.1 hv
    rw [hz, map_zero, zero_add]
    exact ha'

/-- **Density**: a series that starts in degree `m` is approached by values of the step `m` of the
augmentation filtration. -/
theorem exists_sub_lift_mem (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2) {m : ℕ}
    {b : Ass K X} (hb : b ∈ degreeGE (FreeAlgebra.gradedPart K X) m) (N : ℕ) :
    ∃ a ∈ augmentationPower K G m,
      b - MonoidAlgebra.lift K (Ass K X) G θ a ∈ degreeGE (FreeAlgebra.gradedPart K X) N := by
  classical
  induction N with
  | zero => exact ⟨0, zero_mem _, Ass.mem_degreeGE_iff.2 fun d hd => absurd hd d.not_lt_zero⟩
  | succ N ih =>
    obtain ⟨a, ha, hr⟩ := ih
    rcases lt_or_ge N m with h | h
    · exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact Ass.degreeGE_antitone h hb⟩
    set r := b - MonoidAlgebra.lift K (Ass K X) G θ a with hrdef
    set l : FreeMonoid X →₀ K := (FreeAlgebra.basisFreeMonoid K X).repr
      (component (FreeAlgebra.gradedPart K X) N r) with hl
    have hl0 : ∀ w : FreeMonoid X, w.length ≠ N → l w = 0 := fun w hw =>
      FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Ass.component_mem N r) hw
    have hmem : Finsupp.linearCombination K (fun w : FreeMonoid X => wordProduct K γ w.toList) l ∈
        augmentationPower K G N := by
      rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun w hw => Submodule.smul_mem _ _ ?_
      have : w.length = N := by_contra fun h => hw (hl0 w h)
      exact this ▸ wordProduct_mem w.toList
    refine ⟨a + Finsupp.linearCombination K (fun w : FreeMonoid X => wordProduct K γ w.toList) l,
      add_mem ha (augmentationPower_antitone h hmem), Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_⟩
    rw [map_add, ← sub_sub, ← hrdef, map_sub]
    rcases eq_or_ne v.length N with hvN | hvN
    · rw [sub_eq_zero, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
        Finset.sum_eq_single (FreeMonoid.ofList v)]
      · rw [map_smul, map_smul, FreeMonoid.toList_ofList, coeff_lift_wordProduct h1 h2 le_rfl,
          if_pos rfl, smul_eq_mul, mul_one, hl, Ass.coeff_eq_repr_component, hvN]
      · intro w hw hne
        have hw' : w.length = N := by_contra fun h => Finsupp.mem_support_iff.1 hw (hl0 w h)
        rw [map_smul, map_smul, coeff_lift_wordProduct h1 h2 (by
          rw [hvN, ← hw']; rfl), if_neg fun h => hne (by rw [h, FreeMonoid.ofList_toList]),
          smul_zero]
      · intro hv'
        rw [Finsupp.notMem_support_iff.1 hv', zero_smul, map_zero, map_zero]
    · have hvN' : v.length < N := by omega
      rw [Ass.mem_degreeGE_iff_coeff.1 hr v hvN',
        Ass.mem_degreeGE_iff_coeff.1 (lift_mem_degreeGE h1 hmem) v hvN', sub_zero]

/-- Two linear maps on the series are equal if they agree on the values of the expansion and on the
series that start in some degree. -/
theorem eq_of_forall_apply_eq (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2)
    {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} {Φ Ψ : Ass K X →ₗ[K] V}
    (h : ∀ g, Φ (θ g) = Ψ (θ g))
    (hm : ∀ b ∈ degreeGE (FreeAlgebra.gradedPart K X) m, Φ b = Ψ b) : Φ = Ψ := by
  have hL : ∀ a, Φ (MonoidAlgebra.lift K (Ass K X) G θ a) =
      Ψ (MonoidAlgebra.lift K (Ass K X) G θ a) := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [map_add, map_add, map_add, ha, ha']
    | single g r => rw [← MonoidAlgebra.smul_of, map_smul, MonoidAlgebra.lift_of, map_smul,
        map_smul, h]
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, -, ha⟩ := exists_sub_lift_mem (m := 0) h1 h2
    (Ass.mem_degreeGE_iff.2 fun d hd => absurd hd d.not_lt_zero : b ∈ _) m
  have e := hm _ ha
  rwa [map_sub, map_sub, hL, sub_left_inj] at e

/-- **Extension to the series**: a linear map that kills the step `m` of the augmentation
filtration is the composite of the expansion with a linear map on the series that kills those
starting in degree `m`. -/
theorem exists_extension (hγ : Function.Surjective (FreeGroup.lift γ))
    (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2)
    {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} {φ : MonoidAlgebra K G →ₗ[K] V}
    (hφ : ∀ a ∈ augmentationPower K G m, φ a = 0) :
    ∃ Φ : Ass K X →ₗ[K] V, (∀ a, Φ (MonoidAlgebra.lift K (Ass K X) G θ a) = φ a) ∧
      ∀ b ∈ degreeGE (FreeAlgebra.gradedPart K X) m, Φ b = 0 := by
  set D := degreeGE (FreeAlgebra.gradedPart K X) m
  let q : MonoidAlgebra K G →ₗ[K] Ass K X ⧸ D :=
    D.mkQ ∘ₗ (MonoidAlgebra.lift K (Ass K X) G θ).toLinearMap
  have hq : Function.Surjective q := fun y => by
    obtain ⟨b, rfl⟩ := D.mkQ_surjective y
    obtain ⟨a, -, ha⟩ := exists_sub_lift_mem (m := 0) h1 h2
      (Ass.mem_degreeGE_iff.2 fun d hd => absurd hd d.not_lt_zero : b ∈ _) m
    exact ⟨a, ((Submodule.Quotient.eq D).2 ha).symm⟩
  have hker : LinearMap.ker q ≤ LinearMap.ker φ := fun a ha => hφ a <|
    mem_augmentationPower_of_lift_mem hγ h1 h2 <| (Submodule.Quotient.mk_eq_zero D).1 ha
  refine ⟨(LinearMap.ker q).liftQ φ hker ∘ₗ (q.quotKerEquivOfSurjective hq).symm.toLinearMap ∘ₗ
    D.mkQ, fun a => ?_, fun b hb => ?_⟩
  · have e : (q.quotKerEquivOfSurjective hq).symm (q a) = Submodule.Quotient.mk a := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    exact congrArg ((LinearMap.ker q).liftQ φ hker) e
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero D).2 hb, map_zero, map_zero]

/-- **Extension of a bilinear map**: if `β` kills the pairs of steps of total index above `N`, it
comes from a bilinear map on the series that kills the pairs of total starting degree above `N`. -/
theorem exists_bilinear_extension (hγ : Function.Surjective (FreeGroup.lift γ))
    (h1 : ∀ g, Ass.coeff [] (θ g) = 1)
    (h2 : ∀ x, θ (γ x) - 1 - Ass.gen x ∈ degreeGE (FreeAlgebra.gradedPart K X) 2)
    {V : Type*} [AddCommGroup V] [Module K V] {N : ℕ}
    {β : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G →ₗ[K] V}
    (hβ : ∀ p q, N < p + q → ∀ a ∈ augmentationPower K G p, ∀ b ∈ augmentationPower K G q,
      β a b = 0) :
    ∃ Φ : Ass K X →ₗ[K] Ass K X →ₗ[K] V,
      (∀ a b, Φ (MonoidAlgebra.lift K (Ass K X) G θ a) (MonoidAlgebra.lift K (Ass K X) G θ b) =
        β a b) ∧
      ∀ p q, N < p + q → ∀ a ∈ degreeGE (FreeAlgebra.gradedPart K X) p,
        ∀ b ∈ degreeGE (FreeAlgebra.gradedPart K X) q, Φ a b = 0 := by
  obtain ⟨Φ₁, h11, h12⟩ := exists_extension (m := N + 1) (φ := β) hγ h1 h2 fun a ha =>
    LinearMap.ext fun b => hβ (N + 1) 0 (by omega) a ha b trivial
  have hflip : ∀ b ∈ augmentationPower K G (N + 1), Φ₁.flip b = 0 := fun b hb =>
    eq_of_forall_apply_eq (m := N + 1) h1 h2 (fun g => by
      rw [← MonoidAlgebra.lift_of (R := K) θ g, LinearMap.flip_apply, h11]
      exact hβ 0 (N + 1) (by omega) _ trivial b hb) fun a ha => by
        rw [LinearMap.flip_apply, h12 a ha, LinearMap.zero_apply, LinearMap.zero_apply]
  obtain ⟨Φ₂, h21, h22⟩ := exists_extension (m := N + 1) (φ := Φ₁.flip) hγ h1 h2 hflip
  have hval : ∀ a b, Φ₂.flip (MonoidAlgebra.lift K (Ass K X) G θ a)
      (MonoidAlgebra.lift K (Ass K X) G θ b) = β a b := fun a b => by
    rw [LinearMap.flip_apply, h21, LinearMap.flip_apply, h11]
  refine ⟨Φ₂.flip, hval, fun p q hpq a ha b hb => ?_⟩
  obtain ⟨a', ha', hra⟩ := exists_sub_lift_mem h1 h2 ha (N + 1)
  obtain ⟨b', hb', hrb⟩ := exists_sub_lift_mem h1 h2 hb (N + 1)
  have e := hβ p q hpq a' ha' b' hb'
  rw [← hval, LinearMap.flip_apply] at e
  have e1 : Φ₂ b = Φ₂ (MonoidAlgebra.lift K (Ass K X) G θ b') := by
    rw [← sub_eq_zero, ← map_sub, h22 _ hrb]
  have e2 : Φ₁ a = Φ₁ (MonoidAlgebra.lift K (Ass K X) G θ a') := by
    rw [← sub_eq_zero, ← map_sub, h12 _ hra]
  rw [LinearMap.flip_apply, e1, h21, LinearMap.flip_apply, e2, ← LinearMap.flip_apply, ← h21, e]

end Expansion

end FurtherTheory

end
