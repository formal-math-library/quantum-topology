/-
Dual families of foams between a trivial ladder and a closed one.
-/
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Universal

/-!
# Dual families of foams

A ladder `w` over the labels `ℓ` is closed if it ends at the labels `ℓ` too.  Families of foams from
the trivial ladder to `w` and back are dual if together they resolve the identity of the coloured
ladders of `w` with equal ends, where the uprights are closed off by spheres.

## Main definitions

* `FoamCat.Sl2.sphereWeight`: the value of the spheres that close off the uprights.
* `FoamCat.Sl2.HasDualFoams`: there are dual families of foams.

## Main results

* `FoamCat.Sl2.HasDualFoams.of_sum`: dual families pass to a ladder whose identity is a sum of
  composites through another one.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

open Colouring

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {ℓ : Labels m} {u v w : List (Rung m)}
  {L : Colouring m} {pre post : List (Colouring m)}

/-- The value of the spheres that close off the uprights labelled `1` of a colouring: the inverse
difference of the variables of the pigment there and of the other one. -/
def sphereWeight (x : Bool → K) (R : Colouring m) : K :=
  ∏ j, if R false j = R true j then 1 else (x (R true j) - x (!R true j))⁻¹

/-- The labels `1` are those of the uprights with one pigment. -/
theorem labels_eq_one_iff {R : Colouring m} {j : Fin m} :
    labels R j = 1 ↔ R false j ≠ R true j := by
  rw [Fin.ext_iff, labels_val, number]
  cases R false j <;> cases R true j <;> simp

/-- The spheres are on the uprights labelled `1`. -/
theorem sphereWeight_eq {R : Colouring m} (h : labels R = ℓ) :
    sphereWeight x R = ∏ j with ℓ j = 1, (x (R true j) - x (!R true j))⁻¹ := by
  subst h
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : R false j = R true j
  · rw [if_pos h, if_neg fun e => labels_eq_one_iff.1 e h]
  · rw [if_neg h, if_pos (labels_eq_one_iff.2 h)]

variable (x ℓ w) in
/-- The families `e` and `g` resolve the identity of the coloured ladders of `w` with equal ends. -/
def IsDual {ι : Type} [Fintype ι] (e g : ι → Cell m) : Prop :=
  ∀ (c c' : Colouring m) (p : List (Colouring m)), labels c = ℓ →
    IsPath fits rungMove (some ℓ) w p → p.head? = some c' → p.getLast? = some c' →
      ∑ i, (sphereWeight x c' * evaluation x (g i) (single p 1) [c']) •
        evaluation x (e i) (single [c] 1) = if c = c' then single p 1 else 0

/-- The resolution of the identity, for combinations of coloured ladders. -/
theorem IsDual.apply {ι : Type} [Fintype ι] {e g : ι → Cell m} (h : IsDual x ℓ w e g)
    {c c' : Colouring m} (hc : labels c = ℓ) {r : List (Colouring m) →₀ K}
    (hr : r ∈ Finsupp.supported K K
      {p | IsPath fits rungMove (some ℓ) w p ∧ p.head? = some c' ∧ p.getLast? = some c'}) :
    ∑ i, (sphereWeight x c' * evaluation x (g i) r [c']) • evaluation x (e i) (single [c] 1) =
      if c = c' then r else 0 := by
  let T : (List (Colouring m) →₀ K) →ₗ[K] (List (Colouring m) →₀ K) :=
    ∑ i, (sphereWeight x c' • Finsupp.lapply [c'] ∘ₗ evaluation x (g i)).smulRight
      (evaluation x (e i) (single [c] 1))
  have hT : ∀ r, T r = ∑ i, (sphereWeight x c' * evaluation x (g i) r [c']) •
      evaluation x (e i) (single [c] 1) := fun r => by
    simp [T, LinearMap.sum_apply]
  rw [← hT]
  refine (map_eq_of_forall_single T (if c = c' then LinearMap.id else 0) (fun t ht => ?_)
    hr).trans ?_
  · rw [hT, h c c' t hc ht.1 ht.2.1 ht.2.2]
    split_ifs <;> rfl
  · split_ifs <;> rfl

/-- There are families of foams from the trivial ladder over the labels `ℓ` to the ladder `w` and
back that are dual for all opposite variables. -/
def HasDualFoams (ℓ : Labels m) (w : List (Rung m)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e g : ι → Cell m),
    (∀ i, e i ∈ foamCells (some ℓ) [] w) ∧ (∀ i, g i ∈ foamCells (some ℓ) w []) ∧
      ∀ {K : Type} [Field K] {x : Bool → K}, x false ≠ x true → x false + x true = 0 →
        IsDual x ℓ w e g

/-- A foam evaluates on a path to paths with the same ends. -/
theorem evaluation_mem {c : Cell m} (hx : x false ≠ x true) (hc : c ∈ foamCells (some ℓ) u v)
    {s : List (Colouring m)} (hs : IsPath fits rungMove (some ℓ) u s) :
    evaluation x c (single s 1) ∈ Finsupp.supported K K
      {t | IsPath fits rungMove (some ℓ) v t ∧ t.head? = s.head? ∧ t.getLast? = s.getLast?} :=
  (Finsupp.mem_supported K _).2 fun _ ht =>
    ends_of_evaluation_ne_zero hx hc hs (Finsupp.mem_support_iff.1 ht)

/-- The evaluation of what vanishes as a foam is zero. -/
theorem evaluation_eq_zero_of_mem [FoamRelations m] {c : Cell m} (hx : x false ≠ x true)
    (h0 : x false + x true = 0) (hc : c ∈ foamCells (some ℓ) u v) (h : c ∈ foamIdeal (some ℓ) u v)
    {s : List (Colouring m)} (hs : IsPath fits rungMove (some ℓ) u s) :
    evaluation x c (single s 1) = 0 :=
  (evaluation_eq_zero_iff hx hc hs).2
    (pathOp_eq_zero_of_mem_ideal_relations hx h0 h (Finsupp.single_mem_supported K 1 hs))

/-- The first factor of a composite acts first. -/
theorem evaluation_mul (c d : Cell m) (s : List (Colouring m) →₀ K) :
    evaluation x (c * d) s = evaluation x d (evaluation x c s) := by
  rw [evaluation, pathOp_mul]
  rfl

/-- A foam with words written around it acts on the middle of a path. -/
theorem evaluation_whisk {c : Cell m} (hpre : pre.length = u.length)
    (hpost : post.length = v.length) (r : List (Colouring m) →₀ K) :
    evaluation x (whisk ℤ u v c) (embed K pre post r) = embed K pre post (evaluation x c r) :=
  LinearMap.congr_fun (pathOp_whisk_comp_embed _ u v hpre hpost c) r

/-- A foam to the trivial ladder multiplies a path with equal ends by a number. -/
theorem evaluation_closed {c : Cell m} (hx : x false ≠ x true) (hc : c ∈ foamCells (some ℓ) u [])
    {s : List (Colouring m)} (hs : IsPath fits rungMove (some ℓ) u s) (hL : s.head? = some L) :
    evaluation x c (single s 1) = evaluation x c (single s 1) [L] • single [L] 1 := by
  ext t
  rcases eq_or_ne t [L] with rfl | ht
  · simp
  · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ht, smul_zero]
    by_contra h
    obtain ⟨⟨⟨R, rfl⟩, -⟩, h₁, -⟩ := ends_of_evaluation_ne_zero hx hc hs h
    exact ht (by simpa using h₁.trans hL)

/-- A foam to the trivial ladder vanishes on a path with different ends. -/
theorem evaluation_eq_zero_of_open {c : Cell m} (hx : x false ≠ x true)
    (hc : c ∈ foamCells (some ℓ) u []) {s : List (Colouring m)}
    (hs : IsPath fits rungMove (some ℓ) u s) (h : s.head? ≠ s.getLast?) :
    evaluation x c (single s 1) = 0 := by
  ext t
  by_contra ht
  obtain ⟨⟨⟨R, rfl⟩, -⟩, h₁, h₂⟩ := ends_of_evaluation_ne_zero hx hc hs ht
  exact h (h₁.symm.trans h₂)

/-- An integral multiple of a foam. -/
theorem evaluation_zsmul (n : ℤ) (c : Cell m) (s : List (Colouring m) →₀ K) :
    evaluation x (n • c) s = (n : K) • evaluation x c s := by
  rw [evaluation, map_zsmul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  rfl

/-- **Dual families pass to summands.**  If the identity of the ladder `u` is, as a foam, a sum of
composites through `v`, then `u` has dual families if `v` has. -/
theorem HasDualFoams.of_sum [FoamRelations m] (h : HasDualFoams ℓ v) {κ : Type} [Fintype κ]
    {α β : κ → Cell m} (hα : ∀ k, α k ∈ foamCells (some ℓ) u v)
    (hβ : ∀ k, β k ∈ foamCells (some ℓ) v u)
    (hsum : ∑ k, α k * β k - 1 ∈ foamIdeal (some ℓ) u u) : HasDualFoams ℓ u := by
  obtain ⟨ι, _, e, g, he, hg, hd⟩ := h
  refine ⟨ι × κ, inferInstance, fun i => e i.1 * β i.2, fun i => α i.2 * g i.1,
    fun i => mul_mem_cells (he _) (hβ _), fun i => mul_mem_cells (hα _) (hg _),
    fun {K} _ {x} hx h0 c c' p hc hp hp₁ hp₂ => ?_⟩
  have hz := evaluation_eq_zero_of_mem hx h0
    (sub_mem (Submodule.sum_mem _ fun k _ => mul_mem_cells (hα k) (hβ k)) (one_mem_cells _ _))
    hsum hp
  rw [evaluation, map_sub, pathOp_one, map_sum, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, LinearMap.sum_apply] at hz
  have hα' : ∀ k, evaluation x (α k) (single p 1) ∈ Finsupp.supported K K {t |
      IsPath fits rungMove (some ℓ) v t ∧ t.head? = some c' ∧ t.getLast? = some c'} := fun k => by
    simpa only [hp₁, hp₂] using evaluation_mem hx (hα k) hp
  calc _ = ∑ k, evaluation x (β k) (∑ i, (sphereWeight x c' * evaluation x (g i)
        (evaluation x (α k) (single p 1)) [c']) • evaluation x (e i) (single [c] 1)) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [evaluation_mul, evaluation_mul, map_smul]
    _ = if c = c' then single p 1 else 0 := by
        simp only [(hd hx h0).apply hc (hα' _)]
        split_ifs
        · exact (Finset.sum_congr rfl fun k _ => (evaluation_mul _ _ _).symm).trans hz
        · simp

/-- Dual families pass to isomorphic ladders. -/
theorem HasDualFoams.of_iso [FoamRelations m] (h : HasDualFoams ℓ v)
    (hi : LadderIso (some ℓ) u v) : HasDualFoams ℓ u := by
  obtain ⟨α, hα, β, hβ, h1, -⟩ := hi
  exact h.of_sum (κ := Unit) (fun _ => hα.1) (fun _ => hβ.1) (by simpa using h1)

/-- Dual families pass to a ladder that is the sum of two shifts of another one. -/
theorem HasDualFoams.of_splitsTwo [FoamRelations m] (h : HasDualFoams ℓ v)
    (hs : SplitsTwo (some ℓ) u v) : HasDualFoams ℓ u := by
  obtain ⟨p, hp, q, hq, p', hp', q', hq', -, -, -, -, e⟩ := hs
  refine h.of_sum (κ := Bool) (α := fun b => if b then p else p')
    (β := fun b => if b then q else q') (fun b => ?_) (fun b => ?_) (by simpa using e)
  · cases b
    exacts [hp'.1, hp.1]
  · cases b
    exacts [hq'.1, hq.1]

/-- Dual families pass to a summand. -/
theorem HasDualFoams.of_splitsTwo' [FoamRelations m] (h : HasDualFoams ℓ v)
    (hs : SplitsTwo (some ℓ) v u) : HasDualFoams ℓ u := by
  obtain ⟨p, hp, q, hq, -, -, -, -, e, -⟩ := hs
  exact h.of_sum (κ := Unit) (fun _ => hq.1) (fun _ => hp.1) (by simpa using e)

end FoamCat.Sl2

end
