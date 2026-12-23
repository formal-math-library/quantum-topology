import Canon.Lemmas.GarsideBaxter.Artin.Affine.RootClasses
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.CharZero.Infinite

/-!
# A special vertex of an irreducible affine matrix

Some index `s` has the property that every root differs by a multiple of `δ` from a root with
vanishing coordinate at `s`. A smallest set of root classes generating the positive ones as a cone
is obtuse, hence independent; a form vanishing on these generators vanishes on one root of each
class, and one element carries that form to the closed chamber.

* `GarsideBaxter.exists_forall_dotProduct_ne_zero`: a form nonzero on given vectors.
* `GarsideBaxter.exists_obtuse_generators`: the generators.
* `GarsideBaxter.exists_special_vertex`: the theorem.
-/

open Matrix Module

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- A vector not orthogonal to any of finitely many vectors outside the radical. -/
theorem exists_forall_dotProduct_ne_zero (R : Finset (B → ℝ))
    (hR : ∀ α ∈ R, cartanForm M α α ≠ 0) : ∃ x, ∀ α ∈ R, cartanForm M α x ≠ 0 := by
  induction R using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a R _ ih =>
    obtain ⟨x, hx⟩ := ih fun α hα => hR α (Finset.mem_insert_of_mem hα)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a R).image fun α => -cartanForm M α x / cartanForm M α a)
    refine ⟨x + t • a, fun α hα h => ?_⟩
    simp only [map_add, map_smul, smul_eq_mul] at h
    by_cases hαa : cartanForm M α a = 0
    · rw [hαa, mul_zero, add_zero] at h
      rcases Finset.mem_insert.1 hα with rfl | hα'
      · exact hR _ (Finset.mem_insert_self _ _) hαa
      · exact hx α hα' h
    · exact ht (Finset.mem_image.2 ⟨α, hα, by field_simp; linarith⟩)

/-- There are roots with pairwise non-positive forms, positive on one form that vanishes at `δ`,
that generate as a cone modulo `δ` one of each pair of opposite root classes. -/
theorem exists_obtuse_generators (hM : M.IsIrreducibleAffine) :
    ∃ (ℓ : (B → ℝ) →ₗ[ℝ] ℝ) (S P : Finset (B → ℝ)), ℓ (nullVector M) = 0 ∧ S ⊆ P ∧
      (∀ α ∈ P, IsRoot M α ∧ 0 < ℓ α) ∧
      (∀ α, IsRoot M α → ∃ β ∈ P, α - β ∈ ℝ ∙ nullVector M ∨ -α - β ∈ ℝ ∙ nullVector M) ∧
      (∀ α ∈ P, ∃ c : (B → ℝ) → ℝ, 0 ≤ c ∧ α - ∑ p ∈ S, c p • p ∈ ℝ ∙ nullVector M) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → cartanForm M p q ≤ 0 := by
  classical
  set N := ℝ ∙ nullVector M
  obtain ⟨R, hR⟩ : ∃ R : Finset (B → ℝ), (∀ β ∈ R, IsRoot M β) ∧
      ∀ α, IsRoot M α → ∃ β ∈ R, α - β ∈ N := by
    refine ⟨(finite_image_mkQ_isRoot hM).toFinset.attach.image
      fun c => ((finite_image_mkQ_isRoot hM).mem_toFinset.1 c.2).choose, fun β hβ => ?_,
      fun α hα => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hβ
      exact ((finite_image_mkQ_isRoot hM).mem_toFinset.1 c.2).choose_spec.1
    · set c : (finite_image_mkQ_isRoot hM).toFinset :=
        ⟨N.mkQ α, (finite_image_mkQ_isRoot hM).mem_toFinset.2 (Set.mem_image_of_mem _ hα)⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ c), (Submodule.Quotient.eq _).1
        ((finite_image_mkQ_isRoot hM).mem_toFinset.1 c.2).choose_spec.2.symm⟩
  obtain ⟨x, hx⟩ := exists_forall_dotProduct_ne_zero (M := M) R fun α hα => by
    rw [(hR.1 α hα).cartanForm_self]
    exact two_ne_zero
  set ℓ : (B → ℝ) →ₗ[ℝ] ℝ := cartanForm M x with hℓ
  have hℓN : ∀ z ∈ N, ℓ z = 0 := fun z hz => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    simp [hℓ]
  have hℓ0 : ∀ α, IsRoot M α → ℓ α ≠ 0 := fun α hα h => by
    obtain ⟨β, hβ, hαβ⟩ := hR.2 α hα
    have := hℓN _ hαβ
    rw [map_sub, h, hℓ, cartanForm_comm] at this
    exact hx β hβ (by linarith)
  set P := R.filter fun β => 0 < ℓ β
  have hP : ∀ α ∈ P, IsRoot M α ∧ 0 < ℓ α := fun α hα =>
    ⟨hR.1 α (Finset.mem_filter.1 hα).1, (Finset.mem_filter.1 hα).2⟩
  have hpos : ∀ α, IsRoot M α → 0 < ℓ α → ∃ β ∈ P, α - β ∈ N := fun α hα hp => by
    obtain ⟨β, hβ, hαβ⟩ := hR.2 α hα
    have := hℓN _ hαβ
    rw [map_sub] at this
    exact ⟨β, Finset.mem_filter.2 ⟨hβ, by linarith⟩, hαβ⟩
  have hsign : ∀ α, IsRoot M α → ∃ β ∈ P, α - β ∈ N ∨ -α - β ∈ N := fun α hα => by
    rcases (hℓ0 α hα).lt_or_gt with h | h
    · obtain ⟨β, hβ, hαβ⟩ := hpos (-α) hα.neg (by simpa using h)
      exact ⟨β, hβ, .inr hαβ⟩
    · obtain ⟨β, hβ, hαβ⟩ := hpos α hα h
      exact ⟨β, hβ, .inl hαβ⟩
  let Gen : Finset (B → ℝ) → Prop := fun S =>
    ∀ α ∈ P, ∃ c : (B → ℝ) → ℝ, 0 ≤ c ∧ α - ∑ p ∈ S, c p • p ∈ N
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (P.powerset.filter Gen) Finset.card
    ⟨P, Finset.mem_filter.2 ⟨Finset.mem_powerset_self P, fun α hα =>
      ⟨fun p => if p = α then 1 else 0, fun p => by by_cases hp : p = α <;> simp [hp],
        by simp [hα]⟩⟩⟩
  obtain ⟨hSP, hgen⟩ := Finset.mem_filter.1 hS
  rw [Finset.mem_powerset] at hSP
  refine ⟨ℓ, S, P, hℓN _ (Submodule.mem_span_singleton_self _), hSP, hP, hsign, hgen, ?_⟩
  -- no generator is a combination of the others
  have hirr : ∀ q ∈ S, ∀ c : (B → ℝ) → ℝ, 0 ≤ c → c q < 1 → q - ∑ p ∈ S, c p • p ∈ N → False := by
    intro q hq c hc hcq hmem
    refine (Finset.card_erase_lt_of_mem hq).not_ge (hmin (S.erase q) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hSP), fun α hα => ?_⟩))
    obtain ⟨d, hd, hdmem⟩ := hgen α hα
    refine ⟨fun p => d p + d q / (1 - c q) * c p,
      fun p => add_nonneg (hd p) (mul_nonneg (div_nonneg (hd q) (by linarith)) (hc p)), ?_⟩
    have key : α - ∑ p ∈ S.erase q, (d p + d q / (1 - c q) * c p) • p =
        (α - ∑ p ∈ S, d p • p) + (d q / (1 - c q)) • (q - ∑ p ∈ S, c p • p) := by
      simp only [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
        ← Finset.add_sum_erase _ _ hq]
      have hne : 1 - c q ≠ 0 := by linarith
      match_scalars <;> field_simp
      ring
    rw [key]
    exact N.add_mem hdmem (N.smul_mem _ hmem)
  intro p hp q hq hpq
  by_contra hk
  set k := cartanForm M p q
  have hγ : IsRoot M (q - k • p) := by
    have := (hP q (hSP hq)).1.apply (reflectionOf M p)
    rwa [titsRepresentation_reflectionOf (hP p (hSP hp)).1, rootReflection_apply] at this
  have hℓp := (hP p (hSP hp)).2
  have hℓq := (hP q (hSP hq)).2
  obtain ⟨β, hβ, hβγ⟩ := hsign _ hγ
  obtain ⟨c, hc, hcmem⟩ := hgen β hβ
  have hsum : ∀ r ∈ S, c r * ℓ r ≤ ℓ β := fun r hr => by
    have := hℓN _ hcmem
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]
    simp only [map_smul, smul_eq_mul]
    exact Finset.single_le_sum (f := fun p => c p * ℓ p)
      (fun p hp' => mul_nonneg (hc p) (hP p (hSP hp')).2.le) hr
  have hkp : 0 < k * ℓ p := mul_pos (not_le.1 hk) hℓp
  rcases hβγ with h | h <;> have hℓβ := hℓN _ h <;>
    simp only [map_sub, map_neg, map_smul, smul_eq_mul] at hℓβ
  · refine hirr q hq (fun r => c r + if r = p then k else 0)
      (fun r => add_nonneg (hc r) (by split_ifs <;> linarith)) ?_ ?_
    · simp only [hpq.symm, if_false, add_zero]
      by_contra hc1
      have := hsum q hq
      nlinarith
    · have e : q - ∑ r ∈ S, (c r + if r = p then k else 0) • r =
          (q - k • p - β) + (β - ∑ r ∈ S, c r • r) := by
        simp [add_smul, Finset.sum_add_distrib, ite_smul, hp]
        abel
      rw [e]
      exact N.add_mem h hcmem
  · refine hirr p hp (fun r => (c r + if r = q then 1 else 0) / k)
      (fun r => div_nonneg (add_nonneg (hc r) (by split_ifs <;> norm_num)) (not_le.1 hk).le) ?_ ?_
    · simp only [hpq, if_false, add_zero]
      rw [div_lt_one (not_le.1 hk)]
      by_contra hc1
      have := hsum p hp
      nlinarith
    · have e : p - ∑ r ∈ S, ((c r + if r = q then 1 else 0) / k) • r =
          k⁻¹ • ((-(q - k • p) - β) + (β - ∑ r ∈ S, c r • r)) := by
        simp [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib,
          ite_smul, hq, smul_add, smul_sub, (not_le.1 hk).ne']
        abel
      rw [e]
      exact N.smul_mem _ (N.add_mem h hcmem)

/-- An obtuse set of vectors on which one form vanishing at `δ` is positive is independent
modulo `δ`. -/
theorem eq_zero_of_obtuse (hM : M.IsIrreducibleAffine) {ℓ : (B → ℝ) →ₗ[ℝ] ℝ}
    (hℓ : ℓ (nullVector M) = 0) {S : Finset (B → ℝ)} (hpos : ∀ p ∈ S, 0 < ℓ p)
    (hobt : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → cartanForm M p q ≤ 0) {c : (B → ℝ) → ℝ}
    (hc : cartanForm M (∑ p ∈ S, c p • p) (∑ p ∈ S, c p • p) = 0) : ∀ p ∈ S, c p = 0 := by
  set a := fun p => max (c p) 0
  set b := fun p => max (-c p) 0
  have hcross : cartanForm M (∑ p ∈ S, a p • p) (∑ p ∈ S, b p • p) ≤ 0 := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_nonpos fun q hq => Finset.sum_nonpos fun p hp => ?_
    by_cases hpq : p = q
    · subst hpq
      rcases le_total (c p) 0 with h | h <;> simp [a, b, h]
    · refine mul_nonpos_of_nonneg_of_nonpos ?_
        (mul_nonpos_of_nonneg_of_nonpos ?_ (hobt p hp q hq hpq)) <;> simp [a, b]
  have hsplit : ∑ p ∈ S, c p • p = (∑ p ∈ S, a p • p) - ∑ p ∈ S, b p • p := by
    simp only [← Finset.sum_sub_distrib, ← sub_smul, a, b]
    exact Finset.sum_congr rfl fun p _ => by rw [max_zero_sub_max_neg_zero_eq_self]
  simp only [hsplit, map_sub, LinearMap.sub_apply,
    cartanForm_comm M (∑ p ∈ S, b p • p) (∑ p ∈ S, a p • p)] at hc
  have ha0 := cartanForm_self_nonneg hM (∑ p ∈ S, a p • p)
  have hb0 := cartanForm_self_nonneg hM (∑ p ∈ S, b p • p)
  have key : ∀ d : (B → ℝ) → ℝ, (∀ p, 0 ≤ d p) →
      cartanForm M (∑ p ∈ S, d p • p) (∑ p ∈ S, d p • p) = 0 → ∀ p ∈ S, d p = 0 := by
    intro d hd hd0 p hp
    obtain ⟨r, hr⟩ := (cartanForm_self_eq_zero_iff hM).1 hd0
    have h := congrArg ℓ hr
    rw [map_smul, hℓ, smul_zero, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q hq =>
      mul_nonneg (hd q) (hpos q hq).le).1 h p hp)).resolve_right (hpos p hp).ne'
  intro p hp
  have h1 := key a (fun _ => le_max_right _ _) (by linarith) p hp
  have h2 := key b (fun _ => le_max_right _ _) (by linarith) p hp
  linarith [le_max_left (c p) 0, le_max_left (-c p) 0]

/-- Some form with value `1` at `δ` vanishes on one root of each class. -/
theorem exists_dotProduct_eq_zero_of_class (hM : M.IsIrreducibleAffine) :
    ∃ f : B → ℝ, f ⬝ᵥ nullVector M = 1 ∧
      ∀ α, IsRoot M α → ∃ β, IsRoot M β ∧ f ⬝ᵥ β = 0 ∧ α - β ∈ ℝ ∙ nullVector M := by
  classical
  set N := ℝ ∙ nullVector M
  obtain ⟨ℓ, S, P, hℓ, hSP, hP, hsign, hgen, hobt⟩ := exists_obtuse_generators hM
  have hind := @eq_zero_of_obtuse _ _ _ M hM ℓ hℓ S (fun p hp => (hP p (hSP hp)).2) hobt
  obtain ⟨f, hf, hfS⟩ := exists_dotProduct_eq_zero hM (fun p : S => (p : B → ℝ)) fun c hc => by
    funext p
    have e : ∑ q ∈ S, (if h : q ∈ S then c ⟨q, h⟩ else 0) • q = ∑ q : S, c q • (q : B → ℝ) := by
      rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun q _ => by simp
    simpa using hind (c := fun q => if h : q ∈ S then c ⟨q, h⟩ else 0) (e ▸ hc) p p.2
  have hℓN : ∀ z ∈ N, ℓ z = 0 := fun z hz => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_smul, hℓ, smul_zero]
  have hqN : ∀ y z, z ∈ N → cartanForm M y z = 0 := fun y z hz => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    simp
  have main : ∀ β ∈ P, ∃ b, IsRoot M b ∧ f ⬝ᵥ b = 0 ∧ β - b ∈ N := by
    by_contra hbad
    push Not at hbad
    obtain ⟨β₀, hβ₀, hbad₀⟩ := hbad
    obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image
      (P.filter fun β => ¬∃ b, IsRoot M b ∧ f ⬝ᵥ b = 0 ∧ β - b ∈ N) ℓ
      ⟨β₀, Finset.mem_filter.2 ⟨hβ₀, fun ⟨b, h1, h2, h3⟩ => hbad₀ b h1 h2 h3⟩⟩
    obtain ⟨hβP, hbad⟩ := Finset.mem_filter.1 hβ
    obtain ⟨c, hc, hcmem⟩ := hgen β hβP
    obtain ⟨p, hp, hk⟩ : ∃ p ∈ S, 0 < cartanForm M β p := by
      by_contra h
      push Not at h
      have h1 := hqN β _ hcmem
      rw [map_sub, (hP β hβP).1.cartanForm_self, map_sum, sub_eq_zero] at h1
      have h2 : ∑ p ∈ S, cartanForm M β (c p • p) ≤ 0 := Finset.sum_nonpos fun p hp => by
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hc p) (h p hp)
      linarith
    set k := cartanForm M β p with hkdef
    have hpr := (hP p (hSP hp)).1
    have hrp : ∀ y, IsRoot M y → IsRoot M (y - cartanForm M p y • p) := fun y hy => by
      have := hy.apply (reflectionOf M p)
      rwa [titsRepresentation_reflectionOf hpr, rootReflection_apply] at this
    have hγ : IsRoot M (β - k • p) := by
      simpa only [hkdef, cartanForm_comm M β p] using hrp β (hP β hβP).1
    obtain ⟨β', hβ', h | h⟩ := hsign _ hγ
    · have h' := hℓN _ h
      simp only [map_sub, map_smul, smul_eq_mul] at h'
      have : ℓ β' < ℓ β := by
        have := mul_pos hk (hP p (hSP hp)).2
        linarith
      obtain ⟨b, hb, hfb, hb'⟩ : ∃ b, IsRoot M b ∧ f ⬝ᵥ b = 0 ∧ β' - b ∈ N := by
        by_contra hne
        exact absurd (hmin β' (Finset.mem_filter.2 ⟨hβ', hne⟩)) (not_le.2 this)
      refine hbad ⟨_, hrp b hb, by rw [dotProduct_sub, dotProduct_smul, hfb, hfS ⟨p, hp⟩,
        smul_zero, sub_zero], ?_⟩
      have hbp : cartanForm M p b = -k := by
        have h1 := hqN p _ (N.add_mem h hb')
        simp only [map_add, map_sub, map_smul, hpr.cartanForm_self, cartanForm_comm M p β,
          ← hkdef, smul_eq_mul] at h1
        linarith
      rw [hbp, show β - (b - -k • p) = (β - k • p - β') + (β' - b) by module]
      exact N.add_mem h hb'
    · obtain ⟨d, hd, hdmem⟩ := hgen β' hβ'
      have hmem : ∑ r ∈ S, (c r + d r - if r = p then k else 0) • r ∈ N := by
        have e : ∑ r ∈ S, (c r + d r - if r = p then k else 0) • r =
            -(β - ∑ r ∈ S, c r • r) - (β' - ∑ r ∈ S, d r • r) - (-(β - k • p) - β') := by
          simp [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_smul, hp]
          abel
        rw [e]
        exact N.sub_mem (N.sub_mem (N.neg_mem hcmem) hdmem) h
      have hzero := hind (c := fun r => c r + d r - if r = p then k else 0) (hqN _ _ hmem)
      have hcp : ∑ r ∈ S, c r • r = c p • p :=
        Finset.sum_eq_single p (fun r hr hrp' => by
          have := hzero r hr
          simp only [hrp', if_false, sub_zero] at this
          have hc0 : (0 : ℝ) ≤ c r := hc r
          have hd0 : (0 : ℝ) ≤ d r := hd r
          rw [show c r = 0 by linarith, zero_smul]) (fun h => absurd hp h)
      rw [hcp] at hcmem
      have hone : c p = 1 := by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hcmem
        have h2 : cartanForm M β β = cartanForm M (c p • p) (c p • p) := by
          rw [show β = c p • p + r • nullVector M by rw [hr]; abel]
          simp
        simp only [(hP β hβP).1.cartanForm_self, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hpr.cartanForm_self] at h2
        nlinarith [show (0 : ℝ) ≤ c p from hc p]
      rw [hone, one_smul] at hcmem
      exact hbad ⟨p, hpr, hfS ⟨p, hp⟩, hcmem⟩
  refine ⟨f, hf, fun α hα => ?_⟩
  obtain ⟨β, hβ, h⟩ := hsign α hα
  obtain ⟨b, hb, hfb, hb'⟩ := main β hβ
  rcases h with h | h
  · exact ⟨b, hb, hfb, by simpa using N.add_mem h hb'⟩
  · refine ⟨-b, hb.neg, by rw [dotProduct_neg, hfb, neg_zero], ?_⟩
    rw [show α - -b = -((-α - β) + (β - b)) by abel]
    exact N.neg_mem (N.add_mem h hb')

/-- **A special vertex**: some index `s` is such that every root differs by a multiple of `δ` from
a root whose coordinate at `s` vanishes. -/
theorem exists_special_vertex (hM : M.IsIrreducibleAffine) :
    ∃ s : B, ∀ α, IsRoot M α → ∃ β, IsRoot M β ∧ β s = 0 ∧ α - β ∈ ℝ ∙ nullVector M := by
  obtain ⟨f, hf, hclass⟩ := exists_dotProduct_eq_zero_of_class hM
  obtain ⟨w, T, hT, hsupp⟩ := exists_supported_of_dotProduct_eq_zero hM (hf ▸ one_pos)
  obtain ⟨s, hs⟩ := (Set.ne_univ_iff_exists_notMem _).1 hT
  refine ⟨s, fun α hα => ?_⟩
  obtain ⟨β, hβ, hβf, hαβ⟩ := hclass _ (hα.apply w⁻¹)
  refine ⟨_, hβ.apply w, hsupp β hβ hβf s hs, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hαβ
  exact Submodule.mem_span_singleton.2 ⟨r, by
    simpa using congrArg (M.titsRepresentation w) hr⟩

end GarsideBaxter
