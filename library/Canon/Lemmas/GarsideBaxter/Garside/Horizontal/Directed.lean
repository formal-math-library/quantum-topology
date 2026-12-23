import Canon.Lemmas.GarsideBaxter.Garside.ComponentMeet
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Crossing
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Splitting

/-!
# Common multiples in a component

Two elements of the component of an orbit have a common multiple there as soon as some simple of
the orbit lies in no arc of a root of either: the other simples are independent and triangular.
With the crossing lemma this gives the hypothesis of
`PreGerm.Horizontal.exists_comp_meet`.

* `GarsideBaxter.HorizontalSystem.exists_bound_of_not_mem_arc`: the common multiple.
* `GarsideBaxter.HorizontalSystem.exists_splitting_bound_of_products`: the crossing lemma for
  the splitting.
-/

namespace GarsideBaxter

open Module Submodule PreGerm

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

namespace HorizontalSystem

variable {H : HorizontalSystem M l} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
  (hM : M.IsIrreducibleAffine)

include hl hmem hM in
/-- A positive root in the subspace of an element of the component of an orbit is the sum of an
arc of the orbit. -/
theorem exists_arc_of_mem {u : M.Group} (hu : IsHorizontalElement M l u) {O : H.Orbit}
    (huO : intervalSpace M u ≤ H.orbitSpan O) {a : B → ℝ} (ha : IsRoot M a) (ha0 : 0 ≤ a)
    (hau : a ∈ intervalSpace M u) :
    ∃ e k, H.arc e k ⊆ O.1 ∧ a = H.arcSum e k := by
  obtain ⟨n, s, hns⟩ := hu.exists_coordAt_eq_zero hl hmem hM
  obtain ⟨e, k, hsub, he⟩ := H.exists_arc hmem hM hl ha ha0 (hu.2 hau) (hns a hau)
  have hes : e ∈ H.simples := (Finset.mem_filter.1 (hsub (H.self_mem_arc e k))).1
  have harc : H.arc e k ⊆ (H.orbitOf hes).1 := fun x hx => by
    obtain ⟨i, -, rfl⟩ := H.mem_arc_iff.1 hx
    exact mem_orbit.2 ⟨H.iterate_mem hes i, i, rfl⟩
  refine ⟨e, k, ?_, he⟩
  by_cases h : H.orbitOf hes = O
  · exact h ▸ harc
  · have h0 := eulerForm_eq_zero_of_ne h (x := a) (y := a)
      (he ▸ sum_mem fun x hx => subset_span (harc hx)) (huO hau)
    rw [ha.eulerForm_self M hmem] at h0
    exact absurd h0 one_ne_zero

include hl hmem hM in
/-- Elements of the component of an orbit missing one of its simples in all their arcs lie below
one element of the component. -/
theorem exists_bound_of_not_mem_arc (O : H.Orbit) {x₀ : B → ℝ} (hx₀ : x₀ ∈ O.1) :
    ∃ j, IsHorizontalElement M l j ∧ intervalSpace M j ≤ H.orbitSpan O ∧
      ∀ u, IsHorizontalElement M l u → intervalSpace M u ≤ H.orbitSpan O →
        (∀ e k, H.arc e k ⊆ O.1 → H.arcSum e k ∈ intervalSpace M u → x₀ ∉ H.arc e k) →
        reflectionLength M.toCoxeterSystem u + reflectionLength M.toCoxeterSystem (u⁻¹ * j) =
          reflectionLength M.toCoxeterSystem j := by
  classical
  have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have hxs := O.subset hx₀
  set e := H.shift x₀ with he
  have hes : e ∈ H.simples := H.map_mem _ hxs
  have hex : ∃ i, H.shift^[i] e = x₀ := by
    obtain ⟨p, hp, hper⟩ := exists_iterate_eq_self hxs
    refine ⟨p - 1, ?_⟩
    rw [he, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
  set p := Nat.find hex with hpdef
  have hp : H.shift^[p] e = x₀ := Nat.find_spec hex
  have hinj : ∀ a b, a < b → b ≤ p → H.shift^[a] e ≠ H.shift^[b] e := fun a b hab hb h => by
    refine Nat.find_min hex (m := p - b + a) (by omega) ?_
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hb, hp]
  have hO : ∀ i, H.shift^[i] e ∈ O.1 := fun i => by
    rw [← O.eq_orbit hx₀]
    exact mem_orbit.2 ⟨H.iterate_mem hes i, i + 1, Function.iterate_succ_apply _ _ _⟩
  set L := (List.range p).map fun i => H.shift^[i] e with hL
  have hLmem : ∀ {x}, x ∈ L ↔ ∃ i < p, H.shift^[i] e = x := by
    simp [hL, eq_comm]
  have hcover : ∀ x ∈ O.1, x ≠ x₀ → x ∈ L := fun x hx hne => by
    rw [← O.eq_orbit hx₀] at hx
    obtain ⟨-, i, rfl⟩ := mem_orbit.1 hx
    have hper : Function.IsPeriodicPt H.shift (p + 1) x₀ := by
      change H.shift^[p + 1] x₀ = x₀
      rw [Function.iterate_succ_apply]
      exact hp
    rw [← hper.iterate_mod_apply i] at hne ⊢
    have hlt : i % (p + 1) < p + 1 := Nat.mod_lt i (Nat.succ_pos p)
    cases hk : i % (p + 1) with
    | zero => exact absurd (by rw [hk]; rfl) hne
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hLmem.2 ⟨j, by omega, rfl⟩
  obtain ⟨n, s, hns⟩ := H.exists_coordAt L.toFinset
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := hLmem.1 (List.mem_toFinset.1 hx)
      exact H.iterate_mem hes i)
    fun x hx => by
      obtain ⟨i, hi, rfl⟩ := hLmem.1 (List.mem_toFinset.1 hx)
      refine ⟨p - i, fun hmem' => ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le] at hmem'
      obtain ⟨j, hj, hje⟩ := hLmem.1 (List.mem_toFinset.1 hmem')
      exact hinj j p hj le_rfl hje
  have hz : ∀ x ∈ L, coordAt M l n s x = 0 := fun x hx => hns x (List.mem_toFinset.2 hx)
  have hsimple : ∀ x ∈ L, x ∈ H.simples := fun x hx => by
    obtain ⟨i, -, rfl⟩ := hLmem.1 hx
    exact H.iterate_mem hes i
  have htri : L.Pairwise fun a b => eulerForm M l b a = 0 := by
    rw [hL, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
    have hj' := List.mem_range.1 hj
    rw [H.eulerForm_eq _ (H.iterate_mem hes j) _ (H.iterate_mem hes i), if_neg, if_neg, sub_zero]
    · rw [← Function.iterate_succ_apply' (f := H.shift)]
      exact hinj i (j + 1) (by omega) (by omega)
    · exact hinj i j hij hj'.le
  obtain ⟨hj, -, hspace⟩ := isHorizontalElement_rootProd hl hmem hM
    (fun x hx => H.isRoot x (hsimple x hx)) (fun x hx => H.defect x (hsimple x hx)) hz htri
  refine ⟨_, hj, hspace.le.trans (span_le.2 fun x hx => subset_span ?_), fun u hu huO hun => ?_⟩
  · obtain ⟨i, -, rfl⟩ := hLmem.1 hx
    exact hO i
  have hδ : nullVector M ∉ intervalSpace M (rootProd M L) := fun h => by
    rw [hspace] at h
    have h0 := Triangular.apply_eq_zero_of_forall_mem (φ := coordAt M l n s) hz h
    rw [coordAt_nullVector] at h0
    exact (nullVector_pos hM s).ne' h0
  obtain ⟨ξ, hξ, hξj⟩ := exists_mem_interior_dotProduct_eq_zero hM hδ
  refine le_of_intervalSpace_le hl hmem hker hj.1 hξ hξj hu.1 ?_
  obtain ⟨as, has, hla, hprod⟩ := exists_minimal_rootList u
  have has' : ∀ a ∈ as, IsRoot M a := fun a ha => (has a ha).1
  have hs := intervalSpace_eq_span hl hmem hker hu.1 has' hprod hla
  have key : ∀ a, IsRoot M a → 0 ≤ a → a ∈ intervalSpace M u → a ∈ span ℝ {x | x ∈ L} := by
    intro a ha ha0 hau
    obtain ⟨f, k, hsub, rfl⟩ := exists_arc_of_mem hl hmem hM hu huO ha ha0 hau
    exact sum_mem fun x hx => subset_span (hcover x (hsub hx) fun h =>
      hun f k hsub hau (h ▸ hx))
  rw [hspace, hs]
  refine span_le.2 fun a ha => ?_
  have hau : a ∈ intervalSpace M u := hs ▸ subset_span ha
  rcases (has' a ha).nonneg_or_nonpos with h | h
  · exact key a (has' a ha) h hau
  · exact neg_mem_iff.1 (key (-a) (has' a ha).neg (neg_nonneg.2 h) (neg_mem hau))

include hl hmem hM in
/-- Two elements of a component of the splitting have a common multiple in it unless their arcs
cover the orbit. -/
theorem exists_splitting_bound (O : H.Orbit)
    {a b : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet}
    (ha : (H.splitting hl hmem hM).Fixed (some O) a)
    (hb : (H.splitting hl hmem hM).Fixed (some O) b) {x₀ : B → ℝ} (hx₀ : x₀ ∈ O.1)
    (hno : ∀ q ∈ ({(a : M.Group), (b : M.Group)} : Set M.Group), ∀ e k, H.arc e k ⊆ O.1 →
      H.arcSum e k ∈ intervalSpace M q → x₀ ∉ H.arc e k) :
    ∃ j, (H.splitting hl hmem hM).Fixed (some O) j ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre a j ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre b j := by
  obtain ⟨j, hj, hjO, hbound⟩ := exists_bound_of_not_mem_arc hl hmem hM O hx₀
  rw [fixed_some_iff] at ha hb
  have hpre : ∀ q : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet,
      reflectionLength M.toCoxeterSystem (q : M.Group) +
          reflectionLength M.toCoxeterSystem ((q : M.Group)⁻¹ * j) =
        reflectionLength M.toCoxeterSystem j →
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre q
        ⟨j, hj.1⟩ := fun q h => by
    have he : (q : M.Group) * ((q : M.Group)⁻¹ * j) = j := mul_inv_cancel_left _ _
    exact ⟨⟨(q : M.Group)⁻¹ * j, BalancedInterval.mem_belowSet_of_right (a := (q : M.Group))
      (he.symm ▸ hj.1) (he.symm ▸ h)⟩, he, h⟩
  exact ⟨⟨j, hj.1⟩, (fixed_some_iff H hl hmem hM).2 ⟨hj, hjO⟩,
    hpre a (hbound _ ha.1 ha.2 (hno _ (Or.inl rfl))),
    hpre b (hbound _ hb.1 hb.2 (hno _ (Or.inr rfl)))⟩

include hl hmem hM in
/-- In a component of the splitting, if the four products of `g` or `g'` with `b` or `b'` are
defined and `g`, `g'` have no common multiple there, then `b`, `b'` have one. With
`PreGerm.Horizontal.exists_comp_meet` this gives the meets of complements in a component. -/
theorem exists_splitting_bound_of_products (i : Option H.Orbit)
    (g g' b b' : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet)
    (hg : (H.splitting hl hmem hM).Fixed i g) (hg' : (H.splitting hl hmem hM).Fixed i g')
    (hb : (H.splitting hl hmem hM).Fixed i b) (hb' : (H.splitting hl hmem hM).Fixed i b')
    (hgb : ∃ c, (coxeterBalanced M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l)).toPreGerm.IsMul g b c)
    (hgb' : ∃ c, (coxeterBalanced M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l)).toPreGerm.IsMul g b' c)
    (hg'b : ∃ c, (coxeterBalanced M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l)).toPreGerm.IsMul g' b c)
    (hg'b' : ∃ c, (coxeterBalanced M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l)).toPreGerm.IsMul g' b' c)
    (hno : ∀ j, (H.splitting hl hmem hM).Fixed i j →
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre g j →
      ¬(coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre g' j) :
    ∃ j, (H.splitting hl hmem hM).Fixed i j ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre b j ∧
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Pre b' j := by
  set G := (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm
  cases i with
  | none =>
    refine ⟨G.one, (fixed_none_iff H hl hmem hM).2 rfl, ?_, ?_⟩
    · rw [show b = G.one from Subtype.ext ((fixed_none_iff H hl hmem hM).1 hb)]
      exact G.one_pre _
    · rw [show b' = G.one from Subtype.ext ((fixed_none_iff H hl hmem hM).1 hb')]
      exact G.one_pre _
  | some O =>
    have hker := finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
    by_contra hcon
    push Not at hcon
    -- the arcs of each pair cover the orbit
    have hcover : ∀ {a a'}, (H.splitting hl hmem hM).Fixed (some O) a →
        (H.splitting hl hmem hM).Fixed (some O) a' →
        (∀ j, (H.splitting hl hmem hM).Fixed (some O) j → G.Pre a j → ¬G.Pre a' j) →
        ∀ x ∈ O.1, ∃ p ∈ ({(a : M.Group), (a' : M.Group)} : Set M.Group), ∃ e k, x ∈ H.arc e k ∧
          H.arc e k ⊆ H.simples ∧ H.arcSum e k ∈ intervalSpace M p := by
      intro a a' ha ha' hn x hx
      by_contra hx'
      obtain ⟨j, hj, h1, h2⟩ := exists_splitting_bound hl hmem hM O ha ha' hx
        fun q hq e k hsub hm hxarc => hx' ⟨q, hq, e, k, hxarc, hsub.trans O.subset, hm⟩
      exact hn j hj h1 h2
    obtain ⟨x, hx⟩ : O.1.Nonempty := by
      obtain ⟨y, hy, hyO⟩ := Finset.mem_image.1 O.2
      exact ⟨y, hyO ▸ self_mem_orbitOf hy⟩
    have hprod : ∀ {p q}, (H.splitting hl hmem hM).Fixed (some O) p →
        (H.splitting hl hmem hM).Fixed (some O) q → (∃ c, G.IsMul p q c) →
        (p : M.Group) * q ∈ reflectionInterval M.toCoxeterSystem
            (M.toCoxeterSystem.wordProd l) ∧
          reflectionLength M.toCoxeterSystem (p : M.Group) +
              reflectionLength M.toCoxeterSystem (q : M.Group) =
            reflectionLength M.toCoxeterSystem ((p : M.Group) * q) ∧
          ∃ n s, ∀ x ∈ intervalSpace M ((p : M.Group) * q), coordAt M l n s x = 0 := by
      intro p q hp hq ⟨c, hc⟩
      have hch := ((fixed_some_iff H hl hmem hM).1 (hp.mul hc hq)).1
      obtain ⟨n, s, hns⟩ := hch.exists_coordAt_eq_zero hl hmem hM
      exact ⟨hc.1.symm ▸ c.2, hc.1.symm ▸ hc.2, n, s, hc.1.symm ▸ hns⟩
    refine false_of_products hl hmem hker hM H (g := g) (g' := g') (b := b) (b' := b') ?_ O.1
      ⟨x, hx⟩ (fun y hy => (O.shift_mem_iff (O.subset hy)).2 hy) (hcover hg hg' hno)
      (hcover hb hb' hcon)
    rintro p (rfl | rfl) q (rfl | rfl)
    · exact hprod hg hb hgb
    · exact hprod hg hb' hgb'
    · exact hprod hg' hb hg'b
    · exact hprod hg' hb' hg'b'

end HorizontalSystem

end GarsideBaxter
