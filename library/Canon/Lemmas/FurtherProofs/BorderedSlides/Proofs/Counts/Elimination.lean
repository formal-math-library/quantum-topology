/-
Elimination of pairs of generators after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Chains
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.PairCount

/-!
# Elimination of pairs of generators after a slide

After a slide inside the tip of a finger the generators are the old ones and pairs.  The numbers of
domains of index one satisfy the conditions under which the pairs can be eliminated, and what is
left are the numbers before the slide.

## Main results

* `FurtherProofs.BorderedSlides.IsTipSite.exists_elimination`.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}

/-- Generators joined by a domain with a bigon meet the same curves. -/
theorem IsTip.labels_eq {a : M.Dart} (hT : IsTip C a) (hC : IsNiceMap C) {X Y : Set M.Dart}
    (h : Joins a X Y) : C.labels X = C.labels Y := by
  obtain ⟨n, hn, hXY⟩ := h
  obtain ⟨h1, h2⟩ := hT.mem hC hn hXY
  refine hXY.labels_eq h1 h2 ?_ ?_
  · rw [← hT.sA_eq, ← hC.sA_turn_pow (n := n) (fun j _ => hn j) le_rfl, C.alpha_sA]
  · rw [beta_turn_pow, beta_turn_pow, C.beta_sB]

section

variable (h : (bare M).CanSlide t e)

/-- Old generators meet the same curves. -/
theorem labels_oldDart (X : Set M.Dart) :
    (slidCurves h C).labels (oldDart h '' X) = C.labels X := by
  rw [Curves.labels, Set.image_image, Set.image_image]
  rfl

/-- The two generators of a pair meet the same curves. -/
theorem labels_swapDart (hs : IsTipSite C t e) {F : Set (slid h).Dart}
    (hF : IsTuple (slidCurves h C) F) {i j : ℕ} (hp : HasPoints h F i j) :
    (slidCurves h C).labels (swapDart h '' F) = (slidCurves h C).labels F := by
  classical
  have key : ∀ {F : Set (slid h).Dart}, IsTuple (slidCurves h C) F → ∀ {i j}, HasPoints h F i j →
      slidBeta h C '' (swapDart h '' F) ⊆ slidBeta h C '' F := by
    rintro F hF i j hp _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hp.beta_swapDart h hs hF x hx]
    by_cases ht : slidBeta h C x = C.beta t
    · rw [ht, Equiv.swap_apply_left]
      exact ⟨_, hp.mem₂, beta_of_mem_side C (circleDart e j).2⟩
    by_cases he : slidBeta h C x = C.beta e
    · rw [he, Equiv.swap_apply_right]
      exact ⟨_, hp.mem₁, rfl⟩
    · exact ⟨x, hx, (Equiv.swap_apply_of_ne_of_ne ht he).symm⟩
  obtain ⟨hG, hq⟩ := isTuple_swapDart h hs hF hp
  refine Prod.ext ?_ ((key hF hp).antisymm ?_)
  · show _ '' _ = _ '' _
    rw [Set.image_image]
    exact Set.image_congr fun x _ => (alpha_swapDart h C x).1
  · have := key hG hq
    rwa [image_swapDart_swapDart] at this

end

/-- The elements of a finite set with a property and those without it. -/
theorem ncard_eq_add {α : Type*} {S : Set α} (hS : S.Finite) (p : α → Prop) :
    S.ncard = {x ∈ S | p x}.ncard + {x ∈ S | ¬ p x}.ncard :=
  (Set.ncard_inter_add_ncard_sdiff_eq_ncard S {x | p x} hS).symm

namespace IsTipSite

variable (hs : IsTipSite C t e) (hsign : dartSign e = -1) {X Y : Set M.Dart}
  {F G : Set (slid hs.canSlide).Dart} {σ : Type} {z : σ → M.Dart} (hz : ∀ l, z l ∉ C.free)
  (f : σ → ℤ) {c : ℤ} (hc : c ≤ 4)
include hsign hz hc

/-- **The numbers of domains between old generators.** -/
theorem domainCount_eq_add (hX : IsTuple C X) (hY : IsTuple C Y) : domainCount C.free z f c X Y =
    domainCount (slidCurves hs.canSlide C).free (fun l => oldDart hs.canSlide (z l)) f c
        (oldDart hs.canSlide '' X) (oldDart hs.canSlide '' Y) +
      bit ((f = 0 ∧ c = 4) ∧ (RowJoins t e X Y ∨ ShellJoins t e X Y)) := by
  classical
  rw [domainCount, domainCount, hs.ncard_old hsign f hc hX hY,
    ncard_eq_add ((hs.nice.finite_isDomain X Y).subset fun v hv => hv.1) fun v => v t = 0,
    Nat.cast_add, ← natCast_ite, ← hs.ncard_rigid hsign hX hY hz f hc]

variable (hF : IsTuple (slidCurves hs.canSlide C) F) {i j : ℕ} (hp : HasPoints hs.canSlide F i j)
include hF hp

/-- **The numbers of domains into a pair.** -/
theorem domainCount_left (hX : IsTuple C X) : domainCount (slidCurves hs.canSlide C).free
    (fun l => oldDart hs.canSlide (z l)) f c (oldDart hs.canSlide '' X) F = bit ((f = 0 ∧ c = 4) ∧
      Joins (oldDart hs.canSlide (M.sB t)) (oldDart hs.canSlide '' X) F) := by
  classical
  rw [domainCount, hs.ncard_left hsign f hc hz hF hp hX, natCast_ite]

/-- **The numbers of domains out of a pair.** -/
theorem domainCount_right (hY : IsTuple C Y) : domainCount (slidCurves hs.canSlide C).free
    (fun l => oldDart hs.canSlide (z l)) f c F (oldDart hs.canSlide '' Y) = bit ((f = 0 ∧ c = 4) ∧
      Joins (newDart hs.canSlide (slideEnd e true) false) F (oldDart hs.canSlide '' Y)) := by
  classical
  rw [domainCount, hs.ncard_right hsign f hc hz hF hp hY, natCast_ite]

/-- **The numbers of domains between pairs.** -/
theorem domainCount_pair (hG : IsTuple (slidCurves hs.canSlide C) G) {i' j' : ℕ}
    (hq : HasPoints hs.canSlide G i' j') (hij : j < i) (hij' : i' < j') :
    domainCount (slidCurves hs.canSlide C).free (fun l => oldDart hs.canSlide (z l)) f c F G =
      bit ((f = 0 ∧ c = 4) ∧ G = swapDart hs.canSlide '' F) +
        bit ((f = 0 ∧ c = 4) ∧ Joins (oldDart hs.canSlide (M.fB e)) F G) := by
  classical
  rw [domainCount, ncard_eq_add (((isNiceMap_slidCurves hs).finite_isDomain F G).subset
      fun v hv => hv.1) fun u => u (oldDart hs.canSlide (M.fB e)) = 0, Nat.cast_add,
    hs.ncard_strip hsign hF hG hp hq hz f hc hij hij', natCast_ite,
    ← natCast_ite (_ ∧ Joins _ _ _), ← (hs.isTip_tip hsign).ncard_rigid (isNiceMap_slidCurves hs)
      hF hG (z := fun l => oldDart hs.canSlide (z l)) hz f hc]

omit hz hc hF hp in
/-- **Elimination of pairs of generators after a slide.**  The generators are the old ones and two
for each element of `P`.  The numbers of domains satisfy the conditions under which the pairs can be
eliminated, and what is left are the numbers before the slide. -/
theorem exists_elimination : ∃ (P : Type) (_ : Fintype P)
    (σ : {F // IsTuple (slidCurves hs.canSlide C) F} ≃ ({X // IsTuple C X} ⊕ P) ⊕ P)
    (φ : {X // IsTuple C X} → P → ZMod 2) (r : P → ℝ),
    (∀ X, (slidCurves hs.canSlide C).labels (σ.symm (.inl (.inl X))).1 = C.labels X.1) ∧
    (∀ X p, φ X p ≠ 0 →
      (slidCurves hs.canSlide C).labels (σ.symm (.inr p)).1 = C.labels X.1) ∧
    ∀ {τ : Type} (z : τ → M.Dart), (∀ l, z l ∉ C.free) →
      let N := fun (f : τ → ℤ) (c : ℤ) (F G : {F // IsTuple (slidCurves hs.canSlide C) F}) =>
        domainCount (slidCurves hs.canSlide C).free (fun l => oldDart hs.canSlide (z l)) f c F.1 G.1
      (∀ p, N 0 4 (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) = 1) ∧
      (∀ p q, N 0 4 (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) ≠ 0 → p ≠ q → r p < r q) ∧
      (∀ X q, N 0 4 (σ.symm (.inl (.inl X))) (σ.symm (.inl (.inr q))) =
        ∑ p, φ X p * N 0 4 (σ.symm (.inr p)) (σ.symm (.inl (.inr q)))) ∧
      (∀ f X q, N f 2 (σ.symm (.inl (.inl X))) (σ.symm (.inl (.inr q))) = 0) ∧
      (∀ f p q, N f 2 (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) = 0) ∧
      ∀ f c, c ≤ 4 → ∀ X Y, domainCount C.free z f c X.1 Y.1 =
        N f c (σ.symm (.inl (.inl X))) (σ.symm (.inl (.inl Y))) +
          ∑ p, φ X p * N f c (σ.symm (.inr p)) (σ.symm (.inl (.inl Y))) := by
  classical
  obtain ⟨σ, h1, h2, h3⟩ := exists_tupleEquiv (C := C) hs.canSlide hs
  let P := {F // IsTuple (slidCurves hs.canSlide C) F ∧ IsFirst hs.canSlide F}
  let B : {X // IsTuple C X} → P → Prop := fun X p => Joins (oldDart hs.canSlide (M.sB t))
    (oldDart hs.canSlide '' X.1) (swapDart hs.canSlide '' p.1)
  let K : P → P → Prop := fun p q => Joins (oldDart hs.canSlide (M.fB e)) p.1
    (swapDart hs.canSlide '' q.1)
  let R : P → {X // IsTuple C X} → Prop := fun p Y =>
    Joins (newDart hs.canSlide (slideEnd e true) false) p.1 (oldDart hs.canSlide '' Y.1)
  have := Fintype.ofFinite P
  -- the points of the pairs
  have hpts : ∀ p : P, ∃ j, j < p.2.2.choose ∧ HasPoints hs.canSlide p.1 p.2.2.choose j :=
    fun p => p.2.2.choose_spec
  have hsec : ∀ p : P, IsTuple (slidCurves hs.canSlide C) (swapDart hs.canSlide '' p.1) :=
    fun p => by
      obtain ⟨j, -, hp⟩ := hpts p
      exact (isTuple_swapDart hs.canSlide hs p.2.1 hp).1
  have hinj : ∀ {p q : P}, swapDart hs.canSlide '' p.1 = swapDart hs.canSlide '' q.1 → p = q :=
    fun {p q} h => Subtype.ext (by
      rw [← image_swapDart_swapDart hs.canSlide p.1, h, image_swapDart_swapDart])
  have hK : ∀ {p q : P}, K p q → p.2.2.choose < q.2.2.choose ∧ ∀ s, ¬ K q s := by
    intro p q h
    obtain ⟨j, hj, hp⟩ := hpts p
    obtain ⟨j', hj', hq⟩ := hpts q
    obtain ⟨h4, h5, -⟩ := hs.tip_differ hsign p.2.1 hp q.2.1 hq h
    refine ⟨by omega, fun s h' => ?_⟩
    obtain ⟨j'', hj'', hs'⟩ := hpts s
    obtain ⟨h6, h7, -⟩ := hs.tip_differ hsign q.2.1 hq s.2.1 hs' h'
    omega
  have hC := isNiceMap_slidCurves hs
  refine ⟨P, inferInstance, σ, fun X p => ∑ q, bit (B X q) * (bit (q = p) + bit (K q p)),
    fun p => p.2.2.choose, fun X => ?_, fun X p hp => ?_, fun {τ} z hz => ?_⟩
  · rw [h1, labels_oldDart]
  · obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hlab : ∀ q : P, (slidCurves hs.canSlide C).labels (swapDart hs.canSlide '' q.1) =
        (slidCurves hs.canSlide C).labels q.1 := fun q => by
      obtain ⟨j, -, hq⟩ := hpts q
      exact labels_swapDart hs.canSlide hs q.2.1 hq
    have hB : B X q := by
      by_contra h
      exact hq (by rw [bit_of_neg h, zero_mul])
    have hqp : (slidCurves hs.canSlide C).labels q.1 = (slidCurves hs.canSlide C).labels p.1 := by
      by_cases h : q = p
      · rw [h]
      · by_contra h'
        refine hq ?_
        rw [bit_of_neg h, zero_add, bit_of_neg (p := K q p) fun hK => h' ?_, mul_zero]
        rw [(hs.isTip_tip hsign).labels_eq hC hK, hlab]
    rw [h3, ← hqp, ← hlab, ← (hs.isTip_left hsign).labels_eq hC hB, labels_oldDart]
  intro N
  have hN1 : ∀ f c, c ≤ 4 → ∀ X q, N f c (σ.symm (.inl (.inl X))) (σ.symm (.inl (.inr q))) =
      bit ((f = 0 ∧ c = 4) ∧ B X q) := fun f c hc X q => by
    obtain ⟨j, -, hq⟩ := hpts q
    simp only [N, h1, h2]
    exact hs.domainCount_left hsign hz f hc (hsec q)
      (isTuple_swapDart hs.canSlide hs q.2.1 hq).2 X.2
  have hN2 : ∀ f c, c ≤ 4 → ∀ p Y, N f c (σ.symm (.inr p)) (σ.symm (.inl (.inl Y))) =
      bit ((f = 0 ∧ c = 4) ∧ R p Y) := fun f c hc p Y => by
    obtain ⟨j, -, hp⟩ := hpts p
    simp only [N, h1, h3]
    exact hs.domainCount_right hsign hz f hc p.2.1 hp Y.2
  have hN3 : ∀ f c, c ≤ 4 → ∀ p q, N f c (σ.symm (.inr p)) (σ.symm (.inl (.inr q))) =
      bit ((f = 0 ∧ c = 4) ∧ p = q) + bit ((f = 0 ∧ c = 4) ∧ K p q) := fun f c hc p q => by
    obtain ⟨j, hj, hp⟩ := hpts p
    obtain ⟨j', hj', hq⟩ := hpts q
    simp only [N, h2, h3]
    rw [hs.domainCount_pair hsign hz f hc p.2.1 hp (hsec q)
      (isTuple_swapDart hs.canSlide hs q.2.1 hq).2 hj hj']
    refine congrArg (· + _) (congrArg bit (propext (and_congr_right fun _ => ?_)))
    exact ⟨fun h => (hinj h).symm, fun h => by rw [h]⟩
  refine ⟨fun p => ?_, fun p q hpq hne => ?_, fun X q => ?_, fun f X q => ?_, fun f p q => ?_,
    fun f c hc X Y => ?_⟩
  · rw [hN3 0 4 le_rfl, bit_of_pos ⟨⟨rfl, rfl⟩, rfl⟩, bit_of_neg fun h => (hK h.2).1.false,
      add_zero]
  · rw [hN3 0 4 le_rfl, bit_of_neg fun h => hne h.2, zero_add] at hpq
    have h : K p q := by
      by_contra h
      exact hpq (bit_of_neg fun h' => h h'.2)
    exact Nat.cast_lt.2 (hK h).1
  · simp only [hN1 0 4 le_rfl, hN3 0 4 le_rfl, true_and, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinv := sum_bit_mul_bit (K := K) fun s p q h => (hK h).2 q
    simp only [mul_assoc, ← Finset.mul_sum, hinv, sum_mul_bit_eq]
  · rw [hN1 f 2 (by norm_num), bit_of_neg]
    exact fun h => absurd h.1.2 (by norm_num)
  · rw [hN3 f 2 (by norm_num), bit_of_neg, bit_of_neg, add_zero]
    all_goals exact fun h => absurd h.1.2 (by norm_num)
  · have h4 : N f c (σ.symm (.inl (.inl X))) (σ.symm (.inl (.inl Y))) = domainCount
        (slidCurves hs.canSlide C).free (fun l => oldDart hs.canSlide (z l)) f c
          (oldDart hs.canSlide '' X.1) (oldDart hs.canSlide '' Y.1) := by simp only [N, h1]
    rw [hs.domainCount_eq_add hsign hz f hc X.2 Y.2, h4]
    refine congrArg _ ?_
    simp only [hN2 f c hc]
    by_cases hfc : f = 0 ∧ c = 4
    · simp only [hfc, true_and, and_self]
      rw [sum_chains (fun p q h h' => ?_) (fun p q h h' => ?_) fun p h => (hK h).1.false]
      · refine congrArg bit (propext (or_congr ?_ ?_))
        · rw [hs.rowJoins_iff hsign X.2 Y.2]
          exact ⟨fun ⟨F, hF, h⟩ => ⟨⟨F, hF⟩, h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
        · rw [hs.shellJoins_iff hsign X.2 Y.2]
          exact ⟨fun ⟨F, G, hF, hG, h⟩ => ⟨⟨F, hF⟩, ⟨G, hG⟩, h⟩,
            fun ⟨p, q, h⟩ => ⟨p.1, q.1, p.2, q.2, h⟩⟩
      · exact hinj ((hs.isTip_left hsign).eq_right hC ((isTuple_oldDart_iff _).2 X.2) h h')
      · exact Subtype.ext ((hs.isTip_right hsign).eq_left hC ((isTuple_oldDart_iff _).2 Y.2) h h')
    · rw [bit_of_neg fun h => hfc h.1, Finset.sum_eq_zero]
      exact fun p _ => by rw [bit_of_neg fun h => hfc h.1, mul_zero]

end IsTipSite

end FurtherProofs.BorderedSlides
