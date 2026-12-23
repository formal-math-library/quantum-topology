/-
Direct summands of finite sums of a triangular family of objects.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Direct summands of finite sums of a triangular family

A family of objects `Y i` of a linear category over a field, indexed by a linear order, is
triangular when there are no non-zero maps from `Y i` to `Y j` for `i < j` and every endomorphism
of `Y i` is a scalar.  The shifts of a graded object whose graded endomorphisms live in
non-negative degrees and are scalars in degree zero form such a family.

Over such a family the direct summands of finite sums are again finite sums of members, with
well-defined multiplicities.  This replaces the Krull–Schmidt property in the cancellation of
multiples in proofs of invariance of link complexes.

## Main results

* `FoamCat.IsTriangular.exists_decomposition`: an idempotent that factors through a finite sum of
  members is the projection to a sum of some of them.
* `FoamCat.Decomposition.card_filter_eq`: two decompositions of one idempotent have the same
  number of summands at every level with a non-zero member.
* `FoamCat.nonempty_iso_of_isomorphic_multiples`: if a sum of shifts of `X` and the same sum of
  shifts of `Y` agree, then `X` and `Y` are isomorphic, for `Y` with triangular shifts.
-/

open CategoryTheory

universe v u w

namespace FoamCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A family of objects over a linear order has no non-zero maps upwards, and all endomorphisms
of its members are scalars. -/
structure IsTriangular {ι : Type*} [LinearOrder ι] (Y : ι → C) : Prop where
  /-- maps from a member to a later member vanish -/
  hom_eq_zero : ∀ ⦃i j : ι⦄, i < j → ∀ f : Y i ⟶ Y j, f = 0
  /-- endomorphisms of members are scalars -/
  exists_smul : ∀ (i : ι) (f : Y i ⟶ Y i), ∃ c : k, f = c • 𝟙 (Y i)

/-- Maps `incl a : Z a ⟶ X` and `proj a : X ⟶ Z a`, for `a` in a finite set, that exhibit an
idempotent `q` of `X` as the projection to the sum of the objects `Z a`. -/
structure Decomposition {T : Type*} [DecidableEq T] (S : Finset T) (Z : T → C) {X : C}
    (q : X ⟶ X) where
  /-- the inclusion of a summand -/
  incl : ∀ a, Z a ⟶ X
  /-- the projection to a summand -/
  proj : ∀ a, X ⟶ Z a
  /-- the inclusion of a summand followed by its projection is the identity -/
  incl_proj_self : ∀ a ∈ S, incl a ≫ proj a = 𝟙 (Z a)
  /-- different summands are orthogonal -/
  incl_proj_of_ne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → incl a ≫ proj b = 0
  /-- the projections add up to the idempotent -/
  sum_proj_incl : ∑ a ∈ S, proj a ≫ incl a = q

variable {k} {ι : Type*} [LinearOrder ι] {Y : ι → C}

namespace IsTriangular

variable (h : IsTriangular k Y)

open scoped Classical in
/-- The scalar of a map between members: its coefficient on the identity if source and target
are one member that is not zero, and zero otherwise. -/
noncomputable def coef {i j : ι} (f : Y i ⟶ Y j) : k :=
  if hij : i = j ∧ 𝟙 (Y i) ≠ 0 then
    (h.exists_smul i (f ≫ eqToHom (congrArg Y hij.1.symm))).choose
  else 0

/-- A map between equal members is its scalar times the identification. -/
theorem eq_coef_smul {i j : ι} (e : i = j) (f : Y i ⟶ Y j) :
    f = h.coef f • eqToHom (congrArg Y e) := by
  subst e
  by_cases h0 : 𝟙 (Y i) = 0
  · rw [← Category.id_comp f, h0, Limits.zero_comp, eqToHom_refl, h0, smul_zero]
  · rw [coef, dif_pos ⟨rfl, h0⟩]
    have := (h.exists_smul i (f ≫ eqToHom rfl)).choose_spec
    simp only [eqToHom_refl, Category.comp_id] at this ⊢
    exact this

/-- Between different levels, and at zero members, the scalar is zero. -/
theorem coef_eq_zero {i j : ι} (e : i ≠ j ∨ 𝟙 (Y i) = 0) (f : Y i ⟶ Y j) : h.coef f = 0 := by
  rw [coef, dif_neg]
  rintro ⟨e₁, e₂⟩
  exact e.elim (fun e => e e₁) fun e => e₂ e

/-- The scalar of a multiple of the identity of a non-zero member. -/
theorem coef_smul_id {i : ι} (h0 : 𝟙 (Y i) ≠ 0) (c : k) : h.coef (c • 𝟙 (Y i)) = c := by
  have := h.eq_coef_smul rfl (c • 𝟙 (Y i))
  simp only [eqToHom_refl] at this
  by_contra hne
  refine h0 ?_
  have h' : (c - h.coef (c • 𝟙 (Y i))) • 𝟙 (Y i) = 0 := by rw [sub_smul, ← this, sub_self]
  rcases smul_eq_zero.1 h' with h'' | h''
  · exact absurd (sub_eq_zero.1 h'').symm hne
  · exact h''

/-- The zero map has scalar zero. -/
theorem coef_zero {i j : ι} : h.coef (0 : Y i ⟶ Y j) = 0 := by
  by_cases e : i = j ∧ 𝟙 (Y i) ≠ 0
  · obtain ⟨rfl, h0⟩ := e
    simpa using h.coef_smul_id h0 0
  · rw [coef, dif_neg e]

/-- The scalar is additive. -/
theorem coef_add {i j : ι} (f g : Y i ⟶ Y j) : h.coef (f + g) = h.coef f + h.coef g := by
  by_cases e : i = j ∧ 𝟙 (Y i) ≠ 0
  · obtain ⟨rfl, h0⟩ := e
    conv_lhs => rw [h.eq_coef_smul rfl f, h.eq_coef_smul rfl g, ← add_smul, eqToHom_refl,
      h.coef_smul_id h0]
  · simp [coef, dif_neg e]

/-- The scalar of a sum is the sum of the scalars. -/
theorem coef_sum {i j : ι} {T : Type*} (s : Finset T) (f : T → (Y i ⟶ Y j)) :
    h.coef (∑ a ∈ s, f a) = ∑ a ∈ s, h.coef (f a) :=
  map_sum (AddMonoidHom.mk' (fun f : Y i ⟶ Y j => h.coef f) h.coef_add) f s

/-- The scalar is multiplicative, also across different levels. -/
theorem coef_comp {i j l : ι} (f : Y i ⟶ Y j) (g : Y j ⟶ Y l) :
    h.coef (f ≫ g) = h.coef f * h.coef g := by
  by_cases hij : i = j
  · subst hij
    by_cases hjl : i = l
    · subst hjl
      by_cases h0 : 𝟙 (Y i) = 0
      · simp [h.coef_eq_zero (Or.inr h0)]
      · conv_lhs => rw [h.eq_coef_smul rfl f, h.eq_coef_smul rfl g]
        simp only [eqToHom_refl, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp]
        rw [h.coef_smul_id h0, mul_comm]
    · simp [h.coef_eq_zero (Or.inl hjl)]
  · rw [h.coef_eq_zero (Or.inl hij) f, zero_mul]
    by_cases hil : i = l
    · subst hil
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [h.hom_eq_zero hlt f, Limits.zero_comp, h.coef_zero]
      · rw [h.hom_eq_zero hlt g, Limits.comp_zero, h.coef_zero]
    · exact h.coef_eq_zero (Or.inl hil) _

variable {T : Type*} [DecidableEq T] (d : T → ι) {X : C}

omit [DecidableEq T] in

/-- If all scalar components of an idempotent on the summands vanish, the idempotent is zero. -/
theorem eq_zero_of_coef_eq_zero (A : Finset T) (q : X ⟶ X) (p : ∀ a, Y (d a) ⟶ X)
    (s : ∀ a, X ⟶ Y (d a)) (hq : ∑ a ∈ A, s a ≫ p a = q) (hp : ∀ a ∈ A, p a ≫ q = p a)
    (hc : ∀ a ∈ A, ∀ b ∈ A, h.coef (p a ≫ s b) = 0) : q = 0 := by
  have key : ∀ n : ℕ, ∀ a ∈ A, (A.filter fun b => d b < d a).card < n → p a = 0 := by
    intro n
    induction n with
    | zero => intro a _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro a ha hcard
      rw [← hp a ha, ← hq, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [← Category.assoc]
      rcases lt_trichotomy (d a) (d b) with hlt | heq | hgt
      · rw [h.hom_eq_zero hlt (p a ≫ s b), Limits.zero_comp]
      · rw [h.eq_coef_smul heq (p a ≫ s b), hc a ha b hb, zero_smul, Limits.zero_comp]
      · rw [ih b hb ?_, Limits.comp_zero]
        refine lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.1 hcard)
        refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2
          ⟨b, Finset.mem_filter.2 ⟨hb, hgt⟩, by simp⟩
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hgt⟩
  rw [← hq]
  exact Finset.sum_eq_zero fun a ha => by rw [key _ a ha (Nat.lt_succ_self _), Limits.comp_zero]

include h in
/-- **Summands of sums of a triangular family.**  An idempotent that factors through the members
`Y (d a)`, `a ∈ A`, is the projection to the sum of the members of a subset of `A`. -/
theorem exists_decomposition : ∀ (A : Finset T) (q : X ⟶ X), q ≫ q = q →
    ∀ (p : ∀ a, Y (d a) ⟶ X) (s : ∀ a, X ⟶ Y (d a)), ∑ a ∈ A, s a ≫ p a = q →
    (∀ a ∈ A, p a ≫ q = p a) → (∀ a ∈ A, q ≫ s a = s a) →
    ∃ S ⊆ A, ∃ D : Decomposition S (fun a => Y (d a)) q,
      (∀ a ∈ S, D.incl a ≫ q = D.incl a) ∧ ∀ a ∈ S, q ≫ D.proj a = D.proj a := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro q hqq p s hq hp hs
  by_cases hc : ∀ a ∈ A, ∀ b ∈ A, h.coef (p a ≫ s b) = 0
  · refine ⟨∅, Finset.empty_subset _, ⟨p, s, by simp, by simp, ?_⟩, by simp, by simp⟩
    rw [Finset.sum_empty, h.eq_zero_of_coef_eq_zero d A q p s hq hp hc]
  push Not at hc
  obtain ⟨a₀, ha₀, b₀, hb₀, hc₀⟩ := hc
  have hd : d a₀ = d b₀ := by
    by_contra hd
    exact hc₀ (h.coef_eq_zero (Or.inl hd) _)
  set c := h.coef (p a₀ ≫ s b₀) with hcdef
  let g : X ⟶ Y (d a₀) := c⁻¹ • (s b₀ ≫ eqToHom (congrArg Y hd.symm))
  have hfg : p a₀ ≫ g = 𝟙 _ := by
    simp only [g, Linear.comp_smul, ← Category.assoc]
    conv_lhs => rw [h.eq_coef_smul hd (p a₀ ≫ s b₀), ← hcdef]
    simp [smul_smul, inv_mul_cancel₀ hc₀]
  have hqg : q ≫ g = g := by
    simp only [g, Linear.comp_smul, ← Category.assoc, hs b₀ hb₀]
  have hfq : p a₀ ≫ q = p a₀ := hp a₀ ha₀
  let q' : X ⟶ X := q - g ≫ p a₀
  have hfq' : p a₀ ≫ q' = 0 := by
    simp only [q', Preadditive.comp_sub, hfq, ← Category.assoc, hfg, Category.id_comp, sub_self]
  have hq'g : q' ≫ g = 0 := by
    simp only [q', Preadditive.sub_comp, hqg, Category.assoc, hfg, Category.comp_id, sub_self]
  have hq'q : q' ≫ q = q' := by
    simp only [q', Preadditive.sub_comp, hqq, Category.assoc, hfq]
  have hqq' : q ≫ q' = q' := by
    simp only [q', Preadditive.comp_sub, hqq, ← Category.assoc, hqg]
  have hq'q' : q' ≫ q' = q' := by
    calc q' ≫ q' = q' ≫ q - q' ≫ g ≫ p a₀ := by rw [← Preadditive.comp_sub]
      _ = q' := by rw [hq'q, ← Category.assoc, hq'g, Limits.zero_comp, sub_zero]
  have hsum : ∑ a ∈ A.erase a₀, (q' ≫ s a) ≫ (p a ≫ q') = q' := by
    have hfull : ∑ a ∈ A, (q' ≫ s a) ≫ (p a ≫ q') = q' ≫ q ≫ q' := by
      rw [← hq, Preadditive.sum_comp, Preadditive.comp_sum]
      simp only [Category.assoc]
    rw [Finset.sum_erase _ (by rw [hfq', Limits.comp_zero]), hfull, hqq', hq'q']
  obtain ⟨S, hS, D, hDi, hDp⟩ := ih (A.erase a₀) (Finset.erase_ssubset ha₀) q' hq'q'
    (fun a => p a ≫ q') (fun a => q' ≫ s a) hsum
    (fun a _ => by rw [Category.assoc, hq'q']) (fun a _ => by rw [← Category.assoc, hq'q'])
  have hnot : a₀ ∉ S := fun ha => Finset.notMem_erase a₀ A (hS ha)
  have hne₀ : ∀ a ∈ S, a ≠ a₀ := by
    rintro a ha rfl
    exact hnot ha
  let incl : ∀ a, Y (d a) ⟶ X := Function.update D.incl a₀ (p a₀)
  let proj : ∀ a, X ⟶ Y (d a) := Function.update D.proj a₀ g
  have hi : ∀ a ∈ S, incl a = D.incl a := fun a ha =>
    Function.update_of_ne (hne₀ a ha) _ _
  have hj : ∀ a ∈ S, proj a = D.proj a := fun a ha =>
    Function.update_of_ne (hne₀ a ha) _ _
  have hi₀ : incl a₀ = p a₀ := Function.update_self _ _ _
  have hj₀ : proj a₀ = g := Function.update_self _ _ _
  refine ⟨insert a₀ S, Finset.insert_subset ha₀ (hS.trans (Finset.erase_subset _ _)),
    ⟨incl, proj, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [hi₀, hj₀, hfg]
    · rw [hi a ha, hj a ha, D.incl_proj_self a ha]
  · intro a ha b hb hne
    rcases Finset.mem_insert.1 ha with ha' | ha <;> rcases Finset.mem_insert.1 hb with hb' | hb
    · exact absurd (ha'.trans hb'.symm) hne
    · cases ha'
      rw [hi₀, hj b hb, ← hDp b hb, ← Category.assoc, hfq', Limits.zero_comp]
    · cases hb'
      rw [hi a ha, hj₀, ← hDi a ha, Category.assoc, hq'g, Limits.comp_zero]
    · rw [hi a ha, hj b hb, D.incl_proj_of_ne a ha b hb hne]
  · rw [Finset.sum_insert hnot, hi₀, hj₀,
      Finset.sum_congr rfl fun a ha => by rw [hi a ha, hj a ha], D.sum_proj_incl]
    exact add_sub_cancel _ _
  · intro a ha
    show incl a ≫ q = incl a
    rcases Finset.mem_insert.1 ha with ha | ha
    · cases ha
      rw [hi₀, hfq]
    · rw [hi a ha, ← hDi a ha, Category.assoc, hq'q]
  · intro a ha
    show q ≫ proj a = proj a
    rcases Finset.mem_insert.1 ha with ha | ha
    · cases ha
      rw [hj₀, hqg]
    · rw [hj a ha, ← hDp a ha, ← Category.assoc, hqq']

end IsTriangular

namespace Decomposition

variable {T : Type*} [DecidableEq T] {S : Finset T} {X : C}

/-- The inclusion of a summand is fixed by the idempotent of the decomposition. -/
theorem incl_comp {Z : T → C} {q : X ⟶ X} (D : Decomposition S Z q) {a : T} (ha : a ∈ S) :
    D.incl a ≫ q = D.incl a := by
  refine (congrArg (D.incl a ≫ ·) D.sum_proj_incl).symm.trans ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [← Category.assoc, D.incl_proj_self a ha, Category.id_comp]
  · intro b hb hne
    rw [← Category.assoc, D.incl_proj_of_ne a ha b hb (Ne.symm hne), Limits.zero_comp]
  · exact fun hn => absurd ha hn

variable {T' : Type*} [DecidableEq T'] {S' : Finset T'} {d : T → ι} {d' : T' → ι} {q : X ⟶ X}

/-- Two decompositions of one idempotent into members of a triangular family: at each level with
a non-zero member the first has at most as many summands as the second. -/
theorem card_filter_le (h : IsTriangular k Y) (D : Decomposition S (fun a => Y (d a)) q)
    (D' : Decomposition S' (fun a => Y (d' a)) q) {t : ι} (h0 : 𝟙 (Y t) ≠ 0) :
    (S.filter fun a => d a = t).card ≤ (S'.filter fun a => d' a = t).card := by
  let M : Matrix {a // a ∈ S.filter fun a => d a = t} {b // b ∈ S'.filter fun b => d' b = t} k :=
    fun a b => h.coef (D.incl a.1 ≫ D'.proj b.1)
  let N : Matrix {b // b ∈ S'.filter fun b => d' b = t} {a // a ∈ S.filter fun a => d a = t} k :=
    fun b a => h.coef (D'.incl b.1 ≫ D.proj a.1)
  have hMN : M * N = 1 := by
    ext ⟨a, ha⟩ ⟨a', ha'⟩
    obtain ⟨haS, hat⟩ := Finset.mem_filter.1 ha
    obtain ⟨haS', hat'⟩ := Finset.mem_filter.1 ha'
    have hzero : ∀ b ∈ S', b ∉ S'.filter (fun b => d' b = t) →
        h.coef (D.incl a ≫ D'.proj b) * h.coef (D'.incl b ≫ D.proj a') = 0 := by
      intro b hb hn
      rw [h.coef_eq_zero (i := d a) (Or.inl ?_), zero_mul]
      exact fun e => hn (Finset.mem_filter.2 ⟨hb, e.symm.trans hat⟩)
    have hval : h.coef (D.incl a ≫ D.proj a') =
        if a = a' then 1 else 0 := by
      split_ifs with e
      · subst e
        rw [D.incl_proj_self a haS, ← one_smul k (𝟙 (Y (d a))), h.coef_smul_id]
        rwa [hat]
      · rw [D.incl_proj_of_ne a haS a' haS' e, h.coef_zero]
    calc (M * N) ⟨a, ha⟩ ⟨a', ha'⟩
        = ∑ b ∈ S'.filter (fun b => d' b = t),
            h.coef (D.incl a ≫ D'.proj b) * h.coef (D'.incl b ≫ D.proj a') := by
          rw [Matrix.mul_apply]
          exact Finset.sum_coe_sort _ (fun b =>
            h.coef (D.incl a ≫ D'.proj b) * h.coef (D'.incl b ≫ D.proj a'))
      _ = ∑ b ∈ S', h.coef ((D.incl a ≫ D'.proj b) ≫ D'.incl b ≫ D.proj a') := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) hzero]
          simp only [h.coef_comp]
      _ = h.coef ((D.incl a ≫ q) ≫ D.proj a') := by
          rw [← h.coef_sum]
          refine congrArg _ ?_
          refine Eq.trans ?_ (congrArg (fun x => (D.incl a ≫ x) ≫ D.proj a') D'.sum_proj_incl)
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = if a = a' then 1 else 0 := by rw [D.incl_comp haS, hval]
      _ = _ := by simp [Matrix.one_apply]
  have h1 := Matrix.rank_mul_le_left M N
  rw [hMN, Matrix.rank_one, Fintype.card_coe] at h1
  exact h1.trans ((Matrix.rank_le_card_width M).trans (Fintype.card_coe _).le)

/-- Two decompositions of one idempotent into members of a triangular family have the same
number of summands at each level with a non-zero member. -/
theorem card_filter_eq (h : IsTriangular k Y) (D : Decomposition S (fun a => Y (d a)) q)
    (D' : Decomposition S' (fun a => Y (d' a)) q) {t : ι} (h0 : 𝟙 (Y t) ≠ 0) :
    (S.filter fun a => d a = t).card = (S'.filter fun a => d' a = t).card :=
  (card_filter_le h D D' h0).antisymm (card_filter_le h D' D h0)

end Decomposition

/-- A finite set of integers `D` added to a non-empty one `M`, with multiplicities, gives back
`M` only if `D` is a single zero. -/
theorem exists_eq_singleton_zero {T M : Type*} [Fintype M] [Nonempty M]
    (S : Finset T) (d : T → ℤ) (m : M → ℤ)
    (h : ∀ t : ℤ, ((Finset.univ ×ˢ S).filter fun p : M × T => m p.1 + d p.2 = t).card =
      (Finset.univ.filter fun j : M => m j = t).card) :
    ∃ a, S = {a} ∧ d a = 0 := by
  classical
  have hmem : ∀ (j : M), ∀ a ∈ S, ∃ j', m j + d a = m j' := by
    intro j a ha
    have hpos : 0 < ((Finset.univ ×ˢ S).filter fun p : M × T =>
        m p.1 + d p.2 = m j + d a).card :=
      Finset.card_pos.2 ⟨(j, a), by simp [ha]⟩
    rw [h] at hpos
    obtain ⟨j', hj'⟩ := Finset.card_pos.1 hpos
    exact ⟨j', (Finset.mem_filter.1 hj').2.symm⟩
  obtain ⟨jmax, hmax⟩ := Finite.exists_max m
  obtain ⟨jmin, hmin⟩ := Finite.exists_min m
  have hd : ∀ a ∈ S, d a = 0 := by
    intro a ha
    obtain ⟨j₁, h₁⟩ := hmem jmax a ha
    obtain ⟨j₂, h₂⟩ := hmem jmin a ha
    have := hmax j₁
    have := hmin j₂
    omega
  have hS := h (m jmax)
  have hfilter : ((Finset.univ ×ˢ S).filter fun p : M × T => m p.1 + d p.2 = m jmax) =
      (Finset.univ.filter fun j : M => m j = m jmax) ×ˢ S := by
    ext ⟨j, a⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, e⟩
      exact ⟨by have := hd a ha; omega, ha⟩
    · rintro ⟨e, ha⟩
      exact ⟨ha, by have := hd a ha; omega⟩
  rw [hfilter, Finset.card_product] at hS
  have hpos : 0 < (Finset.univ.filter fun j : M => m j = m jmax).card :=
    Finset.card_pos.2 ⟨jmax, by simp⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((Nat.mul_eq_left hpos.ne').1 hS)
  exact ⟨a, ha, hd a (by simp [ha])⟩

section Shift

variable {Y : ℤ → C} (F : ℤ → C ⥤ C) [∀ a, (F a).Additive]

/-- **Cancellation of multiples.**  Let `F` be shift functors, `Y` a family of shifts of one
object that is triangular, and `X` an object.  If one object is at once the sum of the shifts
`X{m j}` and of the shifts `Y (m j)` for a non-empty finite family `m` of integers, then `X` is
isomorphic to `Y 0`. -/
theorem nonempty_iso_of_isomorphic_multiples (h : IsTriangular k Y)
    (eY : ∀ a b, (F a).obj (Y b) ≅ Y (a + b)) (X : C)
    (eX : ∀ a b, (F a).obj ((F b).obj X) ≅ (F (a + b)).obj X) (eX₀ : (F 0).obj X ≅ X)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (m : M → ℤ) {W : C}
    (DX : Decomposition Finset.univ (fun j => (F (m j)).obj X) (𝟙 W))
    (DY : Decomposition Finset.univ (fun j => Y (m j)) (𝟙 W)) :
    Nonempty (X ≅ Y 0) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty M›
  -- `X` is a retract of a finite sum of the members
  let φ : (F (-m j₀)).obj ((F (m j₀)).obj X) ≅ X :=
    eX _ _ ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ eX₀
  let d : M → ℤ := fun j => -m j₀ + m j
  let p : ∀ j, Y (d j) ⟶ X := fun j =>
    (eY _ _).inv ≫ (F (-m j₀)).map (DY.incl j ≫ DX.proj j₀) ≫ φ.hom
  let s : ∀ j, X ⟶ Y (d j) := fun j =>
    φ.inv ≫ (F (-m j₀)).map (DX.incl j₀ ≫ DY.proj j) ≫ (eY _ _).hom
  have hsp : ∑ j, s j ≫ p j = 𝟙 X := by
    simp only [s, p, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum]
    rw [show ∑ j, DY.proj j ≫ DY.incl j ≫ DX.proj j₀ =
        (∑ j, DY.proj j ≫ DY.incl j) ≫ DX.proj j₀ by
      simp only [Preadditive.sum_comp, Category.assoc],
      DY.sum_proj_incl, Category.id_comp, DX.incl_proj_self j₀ (Finset.mem_univ _),
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨S, -, D, -, -⟩ := h.exists_decomposition d Finset.univ (𝟙 X) (Category.id_comp _) p s
    hsp (fun _ _ => Category.comp_id _) (fun _ _ => Category.id_comp _)
  by_cases h0 : 𝟙 (Y 0) = 0
  · -- every member, and so `X`, is a zero object
    have hall : ∀ t, 𝟙 (Y t) = 0 := by
      intro t
      have := congrArg ((F t).map) h0
      rw [CategoryTheory.Functor.map_id, Functor.map_zero] at this
      let e := eY t 0 ≪≫ eqToIso (congrArg Y (add_zero t))
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, this, Limits.zero_comp, Limits.comp_zero]
    have hX : 𝟙 X = 0 := by
      rw [← D.sum_proj_incl]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Category.id_comp (D.incl a), hall, Limits.zero_comp, Limits.comp_zero]
    exact ⟨{ hom := 0, inv := 0, hom_inv_id := by simp [hX], inv_hom_id := by simp [h0] }⟩
  -- the sum of the shifts of `X` is a sum of members
  let DW : Decomposition (Finset.univ ×ˢ S) (fun p : M × M => Y (m p.1 + d p.2)) (𝟙 W) :=
    { incl := fun p => (eY _ _).inv ≫ (F (m p.1)).map (D.incl p.2) ≫ DX.incl p.1
      proj := fun p => DX.proj p.1 ≫ (F (m p.1)).map (D.proj p.2) ≫ (eY _ _).hom
      incl_proj_self := by
        rintro ⟨j, a⟩ hp
        have ha := (Finset.mem_product.1 hp).2
        simp [reassoc_of% (DX.incl_proj_self j (Finset.mem_univ _)),
          ← Functor.map_comp_assoc, D.incl_proj_self a ha]
      incl_proj_of_ne := by
        rintro ⟨j, a⟩ hp ⟨j', a'⟩ hp' hne
        by_cases hj : j = j'
        · subst hj
          simp [reassoc_of% (DX.incl_proj_self j (Finset.mem_univ _)),
            ← Functor.map_comp_assoc, D.incl_proj_of_ne a (Finset.mem_product.1 hp).2 a'
              (Finset.mem_product.1 hp').2 fun e => hne (by rw [e])]
        · simp [reassoc_of% (DX.incl_proj_of_ne j (Finset.mem_univ _) j' (Finset.mem_univ _) hj)]
      sum_proj_incl := by
        rw [Finset.sum_product]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) DX.sum_proj_incl
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Preadditive.comp_sum,
          ← Functor.map_comp_assoc, ← Preadditive.sum_comp, ← Functor.map_sum,
          D.sum_proj_incl, CategoryTheory.Functor.map_id, Category.id_comp] }
  obtain ⟨a, ha, hda⟩ := exists_eq_singleton_zero S d m fun t => by
    refine Decomposition.card_filter_eq h DW DY fun ht => h0 ?_
    have := congrArg ((F (-t)).map) ht
    rw [CategoryTheory.Functor.map_id, Functor.map_zero] at this
    let e := eY (-t) t ≪≫ eqToIso (congrArg Y (neg_add_cancel t))
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, this, Limits.zero_comp, Limits.comp_zero]
  have hsum : D.proj a ≫ D.incl a = 𝟙 X := by
    refine Eq.trans ?_ D.sum_proj_incl
    exact (Eq.trans (congrArg (fun s => ∑ b ∈ s, D.proj b ≫ D.incl b) ha)
      (Finset.sum_singleton _ _)).symm
  exact ⟨⟨D.proj a, D.incl a, hsum, D.incl_proj_self a (by simp [ha])⟩ ≪≫
    eqToIso (congrArg Y hda)⟩

end Shift

end FoamCat
