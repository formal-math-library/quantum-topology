/-
The completion of the span of free classes and the series of cyclic words.
-/
import Canon.Lemmas.GoldmanTuraev.Completion.Filtration

/-!
# The completion is the space of series

For a group-like expansion with induced map `f` the linear extension of `f` extends to an
isomorphism of the completion of `K|π|` with the series of cyclic words that matches the
filtrations.  The same holds for pairs: modulo a subspace `N` that accounts exactly for the pairs
of cyclic words outside `S`, an element of the square lies in the `m`-th step as soon as its
coefficients on the pairs in `S` of total length below `m` vanish.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- The completion is isomorphic to the series, level by level given by the map on
representatives. -/
theorem IsGroupLikeExpansion.exists_completionEquiv (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (hγ : Function.Surjective (FreeGroup.lift γ))
    (hc : Function.Surjective P.classOf) :
    ∃ Φ : filtrationCompletion (loopFiltration K P) ≃ₗ[K] CyclicSeries K (Fin n),
      (∀ x, Φ (filtrationCompletion.of (loopFiltration K P) x) = extendLoops f x) ∧
      (∀ s m, s.1 m = 0 ↔ ∀ c : Cycle (Fin n), c.length < m → Φ s c = 0) ∧
      ∀ s m a, (loopFiltration K P m).mkQ a = s.1 m →
        ∀ c : Cycle (Fin n), c.length < m → Φ s c = extendLoops f a c := by
  let F := loopFiltration K P
  have hker : ∀ c : Cycle (Fin n), F (c.length + 1) ≤
      LinearMap.ker (LinearMap.proj c ∘ₗ extendLoops f) := fun c x hx =>
    h.extendLoops_eq_zero_of_mem hf hx (by omega)
  let T : filtrationCompletion F →ₗ[K] CyclicSeries K (Fin n) := LinearMap.pi fun c =>
    (F (c.length + 1)).liftQ _ (hker c) ∘ₗ LinearMap.proj (c.length + 1) ∘ₗ
      (filtrationCompletion F).subtype
  have hrule : ∀ (s : filtrationCompletion F) m a, (F m).mkQ a = s.1 m →
      ∀ c : Cycle (Fin n), c.length < m → T s c = extendLoops f a c := by
    intro s m a ha c hc'
    obtain ⟨b, hb, hb'⟩ := s.2 (c.length + 1) m
    have hab : b - a ∈ F m := (Submodule.Quotient.eq _).1 (hb'.trans ha.symm)
    have h0 := h.extendLoops_eq_zero_of_mem hf hab hc'
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h0
    show (F (c.length + 1)).liftQ _ (hker c) (s.1 (c.length + 1)) = _
    rw [← hb, ← h0]
    rfl
  have hzero : ∀ (s : filtrationCompletion F) m,
      s.1 m = 0 ↔ ∀ c : Cycle (Fin n), c.length < m → T s c = 0 := by
    intro s m
    obtain ⟨a, ha⟩ := (F m).mkQ_surjective (s.1 m)
    constructor
    · intro h0 c hc'
      rw [hrule s m a ha c hc']
      exact h.extendLoops_eq_zero_of_mem hf
        ((Submodule.Quotient.mk_eq_zero _).1 (ha.trans h0)) hc'
    · intro h0
      rw [← ha]
      exact (Submodule.Quotient.mk_eq_zero _).2 ((h.mem_loopFiltration_iff hf hγ hc).2
        fun c hc' => (hrule s m a ha c hc').symm.trans (h0 c hc'))
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun s hs => Subtype.ext (funext fun m => ?_)
    exact (hzero s m).2 fun c _ => congrFun hs c
  have hsurj : Function.Surjective T := by
    intro d
    choose x hx using h.exists_extendLoops_eq hf d
    have hdiff : ∀ m m', m ≤ m' → x m' - x m ∈ F m := fun m m' hm =>
      (h.mem_loopFiltration_iff hf hγ hc).2 fun c hc' => by
        rw [map_sub, Pi.sub_apply, hx m' c (by omega), hx m c hc', sub_self]
    refine ⟨⟨fun m => (F m).mkQ (x m), fun m m' => ⟨x (max m m'), ?_, ?_⟩⟩, funext fun c => ?_⟩
    · exact (Submodule.Quotient.eq _).2 (hdiff m _ (le_max_left _ _))
    · exact (Submodule.Quotient.eq _).2 (hdiff m' _ (le_max_right _ _))
    · exact hx (c.length + 1) c (by omega)
  refine ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, fun x => funext fun c => rfl,
    fun s m => hzero s m, fun s m a ha => hrule s m a ha⟩

omit [CharZero K] in
/-- The pairing on a pair of elements is the product of the coefficients. -/
theorem pairCoeff_tmul (cd : Cycle (Fin n) × Cycle (Fin n)) (x y : LoopModule K P) :
    pairCoeff f cd (x ⊗ₜ[K] y) = extendLoops f x cd.1 * extendLoops f y cd.2 := rfl

/-- The lifts of pairs of cyclic words of total length `k` are dual to these pairs. -/
theorem IsGroupLikeExpansion.pairCoeff_pairLift (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) {cd cd' : Cycle (Fin n) × Cycle (Fin n)}
    (hl : cd'.1.length + cd'.2.length = cd.1.length + cd.2.length) :
    pairCoeff f cd' (wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2) =
      if cd = cd' then 1 else 0 := by
  obtain ⟨c, d⟩ := cd
  obtain ⟨c', d'⟩ := cd'
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = c := ⟨_, coe_cycleWord c⟩
  obtain ⟨v, rfl⟩ : ∃ v : List (Fin n), (↑v : Cycle (Fin n)) = d := ⟨_, coe_cycleWord d⟩
  simp only [Cycle.length_coe] at hl
  rw [pairCoeff_tmul]
  dsimp only
  rcases lt_trichotomy c'.length w.length with hlt | heq | hgt
  · rw [h.extendLoops_wordLift hf w hlt.le, if_neg, zero_mul, if_neg]
    all_goals intro e
    · obtain rfl : (↑w : Cycle (Fin n)) = c' := (Prod.ext_iff.1 e).1
      exact lt_irrefl _ (Cycle.length_coe w ▸ hlt)
    · rw [← e, Cycle.length_coe] at hlt
      exact lt_irrefl _ hlt
  · rw [h.extendLoops_wordLift hf w heq.le, h.extendLoops_wordLift hf v (c := d') (by omega)]
    by_cases e1 : (↑w : Cycle (Fin n)) = c' <;> by_cases e2 : (↑v : Cycle (Fin n)) = d' <;>
      simp [e1, e2]
  · rw [h.extendLoops_wordLift hf v (c := d') (by omega), if_neg, mul_zero, if_neg]
    all_goals intro e
    · obtain rfl : (↑v : Cycle (Fin n)) = d' := (Prod.ext_iff.1 e).2
      rw [Cycle.length_coe] at hl
      omega
    · rw [← e, Cycle.length_coe] at hl
      omega

omit [CharZero K] in
/-- The `k`-th step of the square is spanned by the lifts of the pairs of total length `k` and
the next step. -/
theorem pairFiltration_le_span_sup (hγ : Function.Surjective (FreeGroup.lift γ)) (k : ℕ) :
    pairFiltration K P k ≤
      Submodule.span K ((fun cd : Cycle (Fin n) × Cycle (Fin n) =>
          wordLift (K := K) γ cd.1 ⊗ₜ[K] wordLift γ cd.2) ''
          {cd | cd.1.length + cd.2.length = k}) ⊔ pairFiltration K P (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, x, y, hab, hx, hy, rfl⟩
  obtain ⟨s, hs, x', hx', rfl⟩ := Submodule.mem_sup.1 (loopFiltration_le_span_sup hγ a hx)
  obtain ⟨t, ht, y', hy', rfl⟩ := Submodule.mem_sup.1 (loopFiltration_le_span_sup hγ b hy)
  have hsa : s ∈ loopFiltration K P a := (Submodule.span_le.2 (by
    rintro _ ⟨u, hu, rfl⟩
    exact hu ▸ wordLift_mem_loopFiltration γ u)) hs
  rw [SetLike.mem_coe, TensorProduct.add_tmul, TensorProduct.tmul_add s]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (Submodule.subset_span ⟨a, b + 1, _, _, by omega, hsa, hy', rfl⟩)))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨a + 1, b, _, _, by omega, hx', hy, rfl⟩))
  clear hx hy hx' hy' hsa
  have := Submodule.apply_mem_map₂ (TensorProduct.mk K _ _) hs ht
  rw [Submodule.map₂_span_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨(u, v), show u.length + v.length = k by
    rw [show u.length = a from hu, show v.length = b from hv, hab], rfl⟩

/-- An element of the `k`-th step of the square, up to `N`, lies in the next one when its
coefficients on the pairs in `S` of total length `k` vanish. -/
theorem IsGroupLikeExpansion.mem_succ_of_mem_pairFiltration_sup (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (hγ : Function.Surjective (FreeGroup.lift γ))
    {N : Submodule K (LoopModule K P ⊗[K] LoopModule K P)}
    {S : Set (Cycle (Fin n) × Cycle (Fin n))}
    (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0)
    (hS : ∀ cd, cd ∉ S → wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2 ∈ N) {k : ℕ}
    {z : LoopModule K P ⊗[K] LoopModule K P} (hz : z ∈ pairFiltration K P k ⊔ N)
    (hz' : ∀ cd ∈ S, cd.1.length + cd.2.length = k → pairCoeff f cd z = 0) :
    z ∈ pairFiltration K P (k + 1) ⊔ N := by
  classical
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 (pairFiltration_le_span_sup hγ k hp)
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_left hr))
    (Submodule.mem_sup_right hq)
  obtain ⟨l, hl, rfl⟩ := Finsupp.mem_span_image_iff_linearCombination K |>.1 hs
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun cd hcd => ?_
  have hlen : cd.1.length + cd.2.length = k := (Finsupp.mem_supported K l).1 hl hcd
  by_cases hmem : cd ∈ S
  · have h0 := hz' cd hmem hlen
    rw [map_add, map_add, h.pairCoeff_eq_zero_of_mem hf hr (by omega), hN q hq cd hmem, add_zero,
      add_zero, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum, Finset.sum_eq_single cd] at h0
    · rw [map_smul, h.pairCoeff_pairLift hf rfl, if_pos rfl, smul_eq_mul, mul_one] at h0
      simp [h0]
    · intro e he hne
      rw [map_smul, h.pairCoeff_pairLift hf
        (by rw [hlen]; exact ((Finsupp.mem_supported K l).1 hl he).symm), if_neg hne, smul_zero]
    · intro hn
      exact absurd hcd hn
  · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (hS _ hmem))

/-- An element of the square lies in the `m`-th step up to `N` when its coefficients on the pairs
in `S` of total length below `m` vanish. -/
theorem IsGroupLikeExpansion.mem_pairFiltration_sup (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (hγ : Function.Surjective (FreeGroup.lift γ))
    (hc : Function.Surjective P.classOf)
    {N : Submodule K (LoopModule K P ⊗[K] LoopModule K P)}
    {S : Set (Cycle (Fin n) × Cycle (Fin n))}
    (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0)
    (hS : ∀ cd, cd ∉ S → wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2 ∈ N)
    {m : ℕ} {z : LoopModule K P ⊗[K] LoopModule K P}
    (hz : ∀ cd ∈ S, cd.1.length + cd.2.length < m → pairCoeff f cd z = 0) :
    z ∈ pairFiltration K P m ⊔ N := by
  induction m with
  | zero =>
    refine Submodule.mem_sup_left ?_
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | tmul x y =>
      exact Submodule.subset_span ⟨0, 0, x, y, rfl, by rw [loopFiltration_zero hc]; trivial,
        by rw [loopFiltration_zero hc]; trivial, rfl⟩
  | succ m ih =>
    exact h.mem_succ_of_mem_pairFiltration_sup hf hγ hN hS
      (ih fun cd hcd hl => hz cd hcd (by omega)) fun cd hcd hl => hz cd hcd (by omega)

end GoldmanTuraev

end
