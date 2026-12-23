/-
The horizontal elements of the interval below an affine Coxeter element as products of factors.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Splitting
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.HorizontalElements
import Canon.Published3.Coxeter.HorizontalComponent

/-!
# The factors of the horizontal elements

The proofs about an affine Coxeter element `c` split the horizontal elements of `[1, c]` into
components, one for each orbit of `c` on the simple horizontal roots.  The horizontal roots that
come from the span of an orbit are an irreducible component of the horizontal root system, and every
irreducible component is of this form.  So the components of a horizontal element are its factors.

## Main results

* `Published3.Links.HorizontalSplitting.exists_mem_orbitSpan`,
  `Published3.Links.HorizontalSplitting.horizontalComponent_eq`: the irreducible components are
  given by the orbits.
* `Published3.Links.HorizontalSplitting.mem_splitting_iff`: the splitting consists of the horizontal
  elements.
* `Published3.Links.HorizontalSplitting.isHorizontalFactor_iff`: its components are the factors.
-/

open GarsideBaxter Submodule

namespace Published3.Links.HorizontalSplitting

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

/-- The roots of the horizontal reflections for the Coxeter element with the word `l`. -/
abbrev horizontalRoots (M : CoxeterMatrix B) (l : List B) : Set (B → ℝ) :=
  Coxeter.rootsAlong M (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l))

section

variable (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- The roots of the horizontal reflections are the roots on which the null form vanishes. -/
theorem mem_horizontalRoots_iff {α : B → ℝ} :
    α ∈ horizontalRoots M l ↔ IsRoot M α ∧ nullForm M l α = 0 := by
  have hneg : -α ∈ horizontalRoots M l ↔ α ∈ horizontalRoots M l := by
    rw [Coxeter.mem_rootsAlong_horizontalRootSystem, Coxeter.mem_rootsAlong_horizontalRootSystem]
    refine and_congr ?_ (forall₂_congr fun v _ => by rw [map_neg, neg_eq_zero])
    rw [← CoxeterRoots.isRoot_iff_mem_rootSystem, ← CoxeterRoots.isRoot_iff_mem_rootSystem]
    exact ⟨fun h => neg_neg α ▸ h.neg, fun h => h.neg⟩
  constructor
  · intro h
    have hr := (CoxeterRoots.isRoot_iff_mem_rootSystem M α).2 h.1
    refine ⟨hr, ?_⟩
    rcases hr.nonneg_or_nonpos with hp | hn
    · exact ((HorizontalRoots.isHorizontalRoot_iff hM hl hmem).2 ⟨h, hp⟩).2.2
    · have := ((HorizontalRoots.isHorizontalRoot_iff hM hl hmem).2
        ⟨hneg.2 h, neg_nonneg.2 hn⟩).2.2
      rwa [map_neg, neg_eq_zero] at this
  · rintro ⟨hr, h0⟩
    rcases hr.isHorizontalRoot_or_neg h0 with h | h
    · exact ((HorizontalRoots.isHorizontalRoot_iff hM hl hmem).1 h).1
    · exact hneg.1 ((HorizontalRoots.isHorizontalRoot_iff hM hl hmem).1 h).1

include hM in
/-- The positive values of the form on pairs of roots are bounded below. -/
theorem exists_le_cartanForm : ∃ ε > 0, ∀ a b, IsRoot M a → IsRoot M b →
    0 < cartanForm M a b → ε ≤ cartanForm M a b := by
  have hfin := ((finite_setOf_cartanForm_eq hM).inter_of_left (Set.Ioi 0)).insert 2
  obtain ⟨ε, hε, hmin⟩ := Set.exists_min_image _ id hfin (Set.insert_nonempty _ _)
  refine ⟨ε, ?_, fun a b ha hb h => ?_⟩
  · rcases hε with rfl | h
    · exact two_pos
    · exact h.2
  · by_cases h2 : cartanForm M a b < 2
    · exact hmin _ (Or.inr ⟨⟨abs_lt.2 ⟨by linarith, h2⟩, a, b, ha, hb, rfl⟩, h⟩)
    · exact (hmin 2 (Or.inl rfl)).trans (not_lt.1 h2)

include hmem in
/-- The form vanishes between the spans of different orbits. -/
theorem cartanForm_eq_zero_of_ne {H : HorizontalSystem M l} {O O' : H.Orbit} (h : O ≠ O')
    {x y : B → ℝ} (hx : x ∈ H.orbitSpan O) (hy : y ∈ H.orbitSpan O') : cartanForm M x y = 0 := by
  rw [← eulerForm_add_flip M hmem x y, HorizontalSystem.eulerForm_eq_zero_of_ne h hx hy,
    HorizontalSystem.eulerForm_eq_zero_of_ne h.symm hy hx, add_zero]

include hM hl hmem in
/-- Each positive horizontal root lies in the span of an orbit. -/
theorem exists_mem_orbitSpan_of_nonneg (H : HorizontalSystem M l) {a : B → ℝ}
    (ha : IsHorizontalRoot M l a) : ∃ O : H.Orbit, a ∈ H.orbitSpan O := by
  obtain ⟨ε, hε, hform⟩ := exists_le_cartanForm hM
  have hsum : ∀ g ∈ H.simples, 0 < ∑ r, g r := fun g hg =>
    Finset.sum_pos' (fun r _ => H.nonneg g hg r) (by
      by_contra! hle
      exact (H.isRoot g hg).not_nonpos (H.nonneg g hg) fun r => hle r (Finset.mem_univ r))
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ > 0, ∀ g ∈ H.simples, σ ≤ ∑ r, g r := by
    rcases H.simples.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨g, hg, hmin⟩ := H.simples.exists_min_image (fun g => ∑ r, g r) h
      exact ⟨_, hsum g hg, hmin⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ r, a r) / (ε * σ))
  rw [div_lt_iff₀ (mul_pos hε hσ)] at hn
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact absurd (Finset.sum_nonneg fun r _ => ha.2.1 r) hn.not_ge
  | succ n ih =>
    obtain ⟨b, hb, hab⟩ := H.exists_combination a ha.1 ha.2.1 ha.2.2
    obtain ⟨g, hg, hgpos⟩ : ∃ g ∈ H.simples, 0 < cartanForm M a g := by
      by_contra! h
      have h2 := ha.1.cartanForm_self
      have : cartanForm M a a = ∑ g ∈ H.simples, b g * cartanForm M a g := by
        conv_lhs => arg 2; rw [hab]
        simp [map_sum, smul_eq_mul]
      linarith [Finset.sum_nonpos fun g hg => mul_nonpos_of_nonneg_of_nonpos (hb g) (h g hg)]
    have hgr := H.isRoot g hg
    have hgO := subset_span (R := ℝ) (HorizontalSystem.self_mem_orbitOf hg)
    set a' := a - cartanForm M a g • g with ha'
    have haa' : a = a' + cartanForm M a g • g := (sub_add_cancel _ _).symm
    have hr' : IsRoot M a' := by
      have h := ha.1.apply (reflectionOf M g)
      rwa [titsRepresentation_reflectionOf hgr, rootReflection_apply, cartanForm_comm] at h
    have hd' : nullForm M l a' = 0 := by
      rw [ha', map_sub, map_smul, ha.2.2, show nullForm M l g = 0 from H.defect g hg, smul_zero,
        sub_zero]
    rcases hr'.nonneg_or_nonpos with hp | hneg
    · have hlt : ∑ r, a' r < n * (ε * σ) := by
        have h1 : ∑ r, a' r = ∑ r, a r - cartanForm M a g * ∑ r, g r := by
          simp [ha', Finset.sum_sub_distrib, Finset.mul_sum]
        have h2 := mul_le_mul (hform a g ha.1 hgr hgpos) (hσg g hg) hσ.le hgpos.le
        push_cast at hn
        linarith
      obtain ⟨O, hO⟩ := ih ⟨hr', hp, hd'⟩ hlt
      have hOg : O = H.orbitOf hg := by
        by_contra hne
        have h1 := cartanForm_eq_zero_of_ne hmem hne hO hgO
        rw [ha', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          hgr.cartanForm_self, smul_eq_mul] at h1
        linarith
      exact ⟨O, haa' ▸ add_mem hO (smul_mem _ _ (hOg ▸ hgO))⟩
    · obtain ⟨m, s, hz⟩ := HorizontalRoots.exists_coordAt_eq_zero_of_mem hM hl hmem H hg
      have h1 : 0 ≤ coordAt M l m s a := (ha.apply_coxeter_pow hM hl hmem m).2.1 s
      have h2 : 0 ≤ coordAt M l m s (-a') := (IsHorizontalRoot.apply_coxeter_pow hM hl hmem
        ⟨hr'.neg, neg_nonneg.2 hneg, by rw [map_neg, hd', neg_zero]⟩ m).2.1 s
      have h3 : coordAt M l m s a = coordAt M l m s a' := by
        rw [ha', map_sub, map_smul, hz, smul_zero, sub_zero]
      rw [map_neg, ← h3] at h2
      obtain ⟨O, -, hO⟩ := HorizontalSystem.exists_orbit_of_root (H := H) hmem hl hM ha.1 ha.2.2
        (le_antisymm (neg_nonneg.1 h2) h1)
      exact ⟨O, hO⟩

include hM hl hmem in
/-- **Each horizontal root lies in the span of an orbit.** -/
theorem exists_mem_orbitSpan (H : HorizontalSystem M l) {a : B → ℝ}
    (ha : a ∈ horizontalRoots M l) : ∃ O : H.Orbit, a ∈ H.orbitSpan O := by
  obtain ⟨hr, h0⟩ := (mem_horizontalRoots_iff hM hl hmem).1 ha
  rcases hr.isHorizontalRoot_or_neg h0 with h | h
  · exact exists_mem_orbitSpan_of_nonneg hM hl hmem H h
  · exact (exists_mem_orbitSpan_of_nonneg hM hl hmem H h).imp fun O hO => neg_mem_iff.1 hO

include hmem in
/-- A simple root is not orthogonal to its translate. -/
theorem cartanForm_shift_ne_zero (H : HorizontalSystem M l) {e : B → ℝ} (he : e ∈ H.simples) :
    cartanForm M e (H.shift e) ≠ 0 := by
  rcases eq_or_ne (H.shift e) e with h | h
  · rw [h, (H.isRoot e he).cartanForm_self]
    exact two_ne_zero
  · rw [← eulerForm_add_flip M hmem, H.eulerForm_eq e he _ (H.map_mem e he),
      H.eulerForm_eq _ (H.map_mem e he) e he, if_neg h, if_pos rfl, if_neg h.symm]
    split_ifs <;> norm_num

include hM hl hmem in
/-- **The components are the orbits.** The component of the horizontal root of `α`, for a root `α`
in the span of an orbit, consists of the horizontal roots of the roots in this span. -/
theorem horizontalComponent_eq (H : HorizontalSystem M l) {O : H.Orbit} {α : B → ℝ}
    (hα : α ∈ horizontalRoots M l) (hO : α ∈ H.orbitSpan O) :
    Coxeter.rootsAlong M (Coxeter.horizontalComponent M (M.toCoxeterSystem.wordProd l)
      (Coxeter.bilinearForm M α)) = horizontalRoots M l ∩ H.orbitSpan O := by
  have hform : ∀ γ γ', Coxeter.bilinearForm M γ γ' ≠ 0 ↔ cartanForm M γ γ' ≠ 0 := fun γ γ' => by
    rw [RootReflections.cartanForm_eq, LinearMap.smul_apply, LinearMap.smul_apply, smul_ne_zero_iff]
    simp
  have hHR := fun γ => mem_horizontalRoots_iff hM hl hmem (α := γ)
  have hsimple : ∀ g ∈ H.simples, g ∈ horizontalRoots M l := fun g hg =>
    (hHR g).2 ⟨H.isRoot g hg, H.defect g hg⟩
  have hspan : ∀ {γ γ'}, γ ∈ H.orbitSpan O → γ' ∈ horizontalRoots M l →
      Coxeter.bilinearForm M γ γ' ≠ 0 → γ' ∈ H.orbitSpan O := fun {γ γ'} hγ hγ' hne => by
    obtain ⟨O', hO'⟩ := exists_mem_orbitSpan hM hl hmem H hγ'
    by_cases h1 : O = O'
    · exact h1 ▸ hO'
    · exact absurd (cartanForm_eq_zero_of_ne hmem h1 hγ hO') ((hform _ _).1 hne)
  have hself : ∀ {γ}, γ ∈ horizontalRoots M l → Coxeter.bilinearForm M γ γ ≠ 0 := fun {γ} hγ =>
    (hform _ _).2 (by rw [((hHR γ).1 hγ).1.cartanForm_self]; exact two_ne_zero)
  have hsub : ∀ y ∈ Coxeter.horizontalComponent M (M.toCoxeterSystem.wordProd l)
      (Coxeter.bilinearForm M α), ∀ β ∈ Coxeter.rootSystem M, Coxeter.bilinearForm M β = y →
        β ∈ horizontalRoots M l ∩ H.orbitSpan O := by
    intro y hy
    induction hy with
    | refl =>
      intro β hβ h
      have hβ' : β ∈ horizontalRoots M l := ⟨hβ, h ▸ hα.2⟩
      refine ⟨hβ', hspan hO hβ' ?_⟩
      rw [← h]
      exact hself hβ'
    | tail _ h ih =>
      intro β hβ hy
      obtain ⟨⟨⟨γ, hγ, rfl⟩, -⟩, hz, δ, hδ, hne⟩ := h
      have hβ' : β ∈ horizontalRoots M l := ⟨hβ, hy ▸ hz⟩
      refine ⟨hβ', hspan (ih γ hγ rfl).2 hβ' ?_⟩
      rwa [Coxeter.bilinearForm_swap, hy, ← hδ, Coxeter.bilinearForm_swap]
  ext β
  constructor
  · exact fun h => hsub _ h.2 β h.1 rfl
  · rintro ⟨hβ, hβO⟩
    refine ⟨hβ.1, ?_⟩
    have hstep : ∀ {γ γ'}, γ ∈ horizontalRoots M l → γ' ∈ horizontalRoots M l →
        cartanForm M γ γ' ≠ 0 → Coxeter.bilinearForm M γ' ∈ Coxeter.horizontalComponent M
          (M.toCoxeterSystem.wordProd l) (Coxeter.bilinearForm M γ) := fun hγ hγ' h =>
      .single ⟨hγ.2, hγ'.2, _, rfl, (hform _ _).2 h⟩
    -- every root of the span is joined to a simple root of the orbit
    have hjoin : ∀ γ, IsRoot M γ → γ ∈ H.orbitSpan O → ∃ e ∈ O.1, cartanForm M γ e ≠ 0 := by
      intro γ hγ hγO
      by_contra! h
      have h1 : cartanForm M γ γ = 0 := Triangular.apply_eq_zero_of_forall_mem h hγO
      rw [hγ.cartanForm_self] at h1
      exact two_ne_zero h1
    obtain ⟨e, heO, he⟩ := hjoin α ((hHR α).1 hα).1 hO
    obtain ⟨f, hfO, hf⟩ := hjoin β ((hHR β).1 hβ).1 hβO
    rw [← O.eq_orbit heO] at hfO
    obtain ⟨-, k, rfl⟩ := HorizontalSystem.mem_orbit.1 hfO
    have heS := O.subset heO
    refine .trans (.trans (hstep hα (hsimple e heS) he) ?_)
      (hstep (hsimple _ (H.iterate_mem heS k)) hβ (by rwa [cartanForm_comm]))
    clear hf hfO
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep (hsimple _ (H.iterate_mem heS k))
        (hsimple _ (H.map_mem _ (H.iterate_mem heS k)))
        (cartanForm_shift_ne_zero hmem H (H.iterate_mem heS k)))

include hM hl hmem in
/-- The roots of the horizontal reflections outside the component of a root. -/
theorem rootsAlong_sdiff (H : HorizontalSystem M l) {O : H.Orbit} {α : B → ℝ}
    (hα : α ∈ horizontalRoots M l) (hO : α ∈ H.orbitSpan O) :
    Coxeter.rootsAlong M (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l) \
      Coxeter.horizontalComponent M (M.toCoxeterSystem.wordProd l) (Coxeter.bilinearForm M α)) =
        horizontalRoots M l \ H.orbitSpan O := by
  rw [← Set.sdiff_self_inter (s := horizontalRoots M l),
    ← horizontalComponent_eq hM hl hmem H hα hO]
  ext β
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 h'.2⟩, fun h => ⟨h.1.1, h.1.2, fun h' =>
    h.2 ⟨h.1.1, h'⟩⟩⟩

/-- A product of reflections in roots of `S` changes a linear form by the product with a vector of
the span of `S`. -/
theorem exists_forall_sub_eq {S : Set (B → ℝ)} (hS : ∀ a ∈ S, IsRoot M a) {z : M.Group}
    (hz : z ∈ Subgroup.closure (Coxeter.reflection M '' S)) (f : (B → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x ∈ span ℝ S, ∀ v, f (M.titsRepresentation z v) = f v + cartanForm M x v := by
  have hrefl : ∀ a ∈ S, ∀ f : (B → ℝ) →ₗ[ℝ] ℝ, ∃ x ∈ span ℝ S, ∀ v,
      f (M.titsRepresentation (reflectionOf M a) v) = f v + cartanForm M x v := fun a ha f =>
    ⟨-(f a • a), neg_mem (smul_mem _ _ (subset_span ha)), fun v => by
      rw [titsRepresentation_reflectionOf (hS a ha), rootReflection_apply]
      simp
      ring⟩
  induction hz using Subgroup.closure_induction'' generalizing f with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [← RootReflections.reflectionOf_eq]
    exact hrefl a ha f
  | inv_mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [← RootReflections.reflectionOf_eq,
      inv_eq_of_mul_eq_one_left (reflectionOf_mul_self (hS a ha))]
    exact hrefl a ha f
  | one => exact ⟨0, zero_mem _, by simp⟩
  | mul z w _ _ hz hw =>
    obtain ⟨x, hx, h1⟩ := hz f
    obtain ⟨y, hy, h2⟩ := hw (f + cartanForm M x)
    refine ⟨x + y, add_mem hx hy, fun v => ?_⟩
    rw [map_mul, Module.End.mul_apply, h1]
    have := h2 v
    simp only [LinearMap.add_apply] at this
    rw [this, map_add, LinearMap.add_apply, add_assoc]

include hM in
/-- The reflections in two sets of roots that are orthogonal to each other generate subgroups that
meet trivially. -/
theorem eq_one_of_mem_closure {S T : Set (B → ℝ)} (hS : ∀ a ∈ S, IsRoot M a)
    (hT : ∀ a ∈ T, IsRoot M a) (hST : ∀ a ∈ S, ∀ b ∈ T, cartanForm M a b = 0) {z : M.Group}
    (h1 : z ∈ Subgroup.closure (Coxeter.reflection M '' S))
    (h2 : z ∈ Subgroup.closure (Coxeter.reflection M '' T)) : z = 1 := by
  refine titsRepresentation_injective M (LinearMap.ext fun v => funext fun r => ?_)
  obtain ⟨x, hx, h⟩ := exists_forall_sub_eq hS h1 (LinearMap.proj r)
  obtain ⟨y, hy, h'⟩ := exists_forall_sub_eq hT h2 (LinearMap.proj r)
  have h0 : cartanForm M x x = 0 := by
    rw [add_left_cancel ((h x).symm.trans (h' x)), cartanForm_comm]
    exact Triangular.apply_eq_zero_of_forall_mem (fun b hb =>
      (cartanForm_comm M x b).trans (Triangular.apply_eq_zero_of_forall_mem (fun a ha =>
        (cartanForm_comm M b a).trans (hST a ha b hb)) hx)) hy
  obtain ⟨t, rfl⟩ := (cartanForm_self_eq_zero_iff hM).1 h0
  have := h v
  rw [map_smul, LinearMap.smul_apply, cartanForm_nullVector_left, smul_zero, add_zero] at this
  simpa using this

/-- Reflections in orthogonal roots commute. -/
theorem commute_reflectionOf {a b : B → ℝ} (ha : IsRoot M a) (hb : IsRoot M b)
    (h : cartanForm M a b = 0) : Commute (reflectionOf M a) (reflectionOf M b) := by
  have := reflectionOf_titsRepresentation hb (reflectionOf M a)
  rw [titsRepresentation_reflectionOf ha, rootReflection_apply, h, zero_smul, sub_zero] at this
  exact (eq_mul_inv_iff_mul_eq.1 this).symm

include hM hl hmem in
open Classical in
/-- The component of a horizontal element at an orbit is its factor in the component of the roots in
the span of the orbit. -/
theorem isHorizontalFactor_comp (H : HorizontalSystem M l) {O : H.Orbit} {α : B → ℝ}
    (hα : α ∈ horizontalRoots M l) (hO : α ∈ H.orbitSpan O) {u : M.Group}
    (hu : IsHorizontalElement M l u) :
    Coxeter.IsHorizontalFactor M (M.toCoxeterSystem.wordProd l) (Coxeter.bilinearForm M α) u
      (HorizontalSystem.comp O u) := by
  obtain ⟨as, n, s, has, hd, hz, htri, rfl, -, -⟩ :=
    HorizontalSystem.exists_horizontal_word hmem hl hM hu
  rw [(HorizontalSystem.comp_rootProd hmem hl hM has hd hz htri O).1, Coxeter.IsHorizontalFactor,
    horizontalComponent_eq hM hl hmem H hα hO, rootsAlong_sdiff hM hl hmem H hα hO]
  clear htri hz hu
  have hHR := fun a ha => (mem_horizontalRoots_iff hM hl hmem).2 ⟨has a ha, hd a ha⟩
  clear hd
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih (fun b hb => has b (List.mem_cons_of_mem a hb)) fun b hb =>
      hHR b (List.mem_cons_of_mem a hb)
    have ha := has a List.mem_cons_self
    have haH := hHR a List.mem_cons_self
    have hmemcl : ∀ {S : Set (B → ℝ)}, a ∈ S →
        reflectionOf M a ∈ Subgroup.closure (Coxeter.reflection M '' S) := fun h =>
      Subgroup.subset_closure ⟨a, h, (RootReflections.reflectionOf_eq M a).symm⟩
    by_cases haO : a ∈ H.orbitSpan O
    · rw [List.filter_cons_of_pos (by simpa using haO), rootProd_cons, rootProd_cons]
      refine ⟨mul_mem (hmemcl ⟨haH, haO⟩) h1, ?_⟩
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · rw [List.filter_cons_of_neg (by simpa using haO), rootProd_cons]
      refine ⟨h1, ?_⟩
      have hcomm : Commute (reflectionOf M a)
          (rootProd M (as.filter fun x => decide (x ∈ H.orbitSpan O))) := by
        refine Commute.list_prod_right _ _ fun t ht => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
        obtain ⟨hb, hbO⟩ := List.mem_filter.1 hb
        obtain ⟨O', hO'⟩ := exists_mem_orbitSpan hM hl hmem H haH
        have hne : O' ≠ O := fun e => haO (e ▸ hO')
        exact commute_reflectionOf ha (has b (List.mem_cons_of_mem a hb))
          (cartanForm_eq_zero_of_ne hmem hne hO' (by simpa using hbO))
      rw [← mul_assoc, ← hcomm.inv_right.eq, mul_assoc]
      exact mul_mem (hmemcl ⟨haH, haO⟩) h2

/-- **The splitting consists of the horizontal elements** of the interval. -/
theorem mem_splitting_iff (H : HorizontalSystem M l)
    {u : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet} :
    u ∈ (H.splitting hl hmem hM).carrier ↔
      Coxeter.IsHorizontalElement M (M.toCoxeterSystem.wordProd l) u :=
  HorizontalElements.isHorizontalElement_iff hM hl hmem

/-- **The components of the splitting are the factors.** Let `O` be an orbit of simple horizontal
roots and `α` the root of a horizontal reflection in its span. The component at `O` of a horizontal
element of the interval is its factor in the irreducible component of the horizontal root of `α`,
and it is the only factor. -/
theorem isHorizontalFactor_iff (H : HorizontalSystem M l) {O : H.Orbit} {α : B → ℝ}
    (hα : α ∈ horizontalRoots M l) (hO : α ∈ H.orbitSpan O)
    {u : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet}
    (hu : u ∈ (H.splitting hl hmem hM).carrier) {x : M.Group} :
    Coxeter.IsHorizontalFactor M (M.toCoxeterSystem.wordProd l) (Coxeter.bilinearForm M α) u x ↔
      x = ((H.splitting hl hmem hM).comp (some O) u : M.Group) := by
  have h1 := isHorizontalFactor_comp hM hl hmem H hα hO hu
  have h2 : ((H.splitting hl hmem hM).comp (some O) u : M.Group) = HorizontalSystem.comp O u :=
    H.coe_intervalComp_some hl hmem hM O hu
  rw [h2]
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  rw [Coxeter.IsHorizontalFactor, horizontalComponent_eq hM hl hmem H hα hO,
    rootsAlong_sdiff hM hl hmem H hα hO] at h h1
  have h3 := mul_mem h1.2 (inv_mem h.2)
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h3
  have hr := fun a ha => ((mem_horizontalRoots_iff hM hl hmem (α := a)).1 ha).1
  refine (inv_mul_eq_one.1 (eq_one_of_mem_closure hM (fun a ha => hr a ha.1)
    (fun a ha => hr a ha.1) (fun a ha b hb => ?_) (mul_mem (inv_mem h1.1) h.1) h3)).symm
  obtain ⟨O', hO'⟩ := exists_mem_orbitSpan hM hl hmem H hb.1
  exact cartanForm_eq_zero_of_ne hmem (fun e : O = O' => hb.2 (e ▸ hO')) ha.2 hO'

end

end Published3.Links.HorizontalSplitting
