/-
Operations transported exactly are carried by the completion.
-/
import Canon.Lemmas.GoldmanTuraev.Completion.Connected
import Canon.Lemmas.GoldmanTuraev.Completion.Equivalence

/-!
# From exact transport to the completions

If the series of the bracket of two combinations of classes is the value of an operation of degree
`-1` on their series, and likewise for the cobracket on the pairs of cyclic words in `S`, then the
operations have filtration degree `-1`, their continuous extensions correspond to the operations on
series, and their leading parts agree with these.

## Main results

* `GoldmanTuraev.carriesBracket_of_transport`, `GoldmanTuraev.carriesModulo_of_transport`
* `GoldmanTuraev.IsGroupLikeExpansion.leadingBracket_eq`,
  `GoldmanTuraev.IsGroupLikeExpansion.leadingCobracket_eq`
* `GoldmanTuraev.CarriesBracket.extendLoops_bracket`,
  `GoldmanTuraev.CarriesModulo.pairCoeff_cobracket`: conversely.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

section Extend

variable {K : Type*} [Field K] {n : ℕ}
  (β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K)

/-- A bracket of degree `-1` lowers the sum of the starting lengths by one. -/
theorem extendBracket_eq_zero {a b : CyclicSeries K (Fin n)} {p q : ℕ} {c : Cycle (Fin n)}
    (ha : ∀ u : Cycle (Fin n), u.length < p → a u = 0)
    (hb : ∀ u : Cycle (Fin n), u.length < q → b u = 0) (hc : c.length < p + q - 1) :
    extendBracket β a b c = 0 := by
  refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun u hu =>
    Finset.sum_eq_zero fun v hv => ?_
  rw [Finset.mem_range] at hr
  by_cases h : u.length < p
  · rw [ha u h, zero_mul, zero_mul]
  · rw [hb v (by rw [mem_cyclicWords.1 hv]; rw [mem_cyclicWords.1 hu] at h; omega), mul_zero,
      zero_mul]

/-- A bracket of degree `-1` as a bilinear map of series. -/
theorem exists_extendBracket_linear :
    ∃ B : CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n),
      ∀ a b, B a b = extendBracket β a b := by
  refine ⟨LinearMap.mk₂ K (extendBracket β) ?_ ?_ ?_ ?_, fun a b => rfl⟩ <;> intros <;> funext c <;>
    simp only [extendBracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, add_mul, mul_add] <;>
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_ <;>
    ring

variable (ρ : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K)

/-- The coefficient of a cobracket of degree `-1` at a pair only sees one length. -/
theorem extendCobracket_congr {a a' : CyclicSeries K (Fin n)}
    {cd : Cycle (Fin n) × Cycle (Fin n)}
    (ha : ∀ u : Cycle (Fin n), u.length = cd.1.length + cd.2.length + 1 → a u = a' u) :
    extendCobracket ρ a cd = extendCobracket ρ a' cd :=
  Finset.sum_congr rfl fun u hu => by rw [ha u (mem_cyclicWords.1 hu)]

end Extend

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P}
  {N : Submodule K (LoopModule K P ⊗[K] LoopModule K P)}
  {δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ N}
  {β : Cycle (Fin n) → Cycle (Fin n) → Cycle (Fin n) → K}
  {ρ : Cycle (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
  {S : Set (Cycle (Fin n) × Cycle (Fin n))}

/-- A cobracket transported exactly has filtration degree `-1`. -/
theorem IsGroupLikeExpansion.cobracket_mem (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hγ : Function.Surjective (FreeGroup.lift γ)) (hc : Function.Surjective P.classOf)
    (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0)
    (hS : ∀ cd, cd ∉ S → wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2 ∈ N)
    (hδ : ∀ x a, N.mkQ a = δ x → ∀ cd ∈ S,
      pairCoeff f cd a = extendCobracket ρ (extendLoops f x) cd)
    {m : ℕ} {x : LoopModule K P} (hx : x ∈ loopFiltration K P m) :
    δ x ∈ (pairFiltration K P (m - 1)).map N.mkQ := by
  obtain ⟨a, ha⟩ := N.mkQ_surjective (δ x)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (h.mem_pairFiltration_sup hf hγ hc hN hS
    (m := m - 1) (z := a) fun cd hcd hl => by
      rw [hδ x a ha cd hcd]
      exact Finset.sum_eq_zero fun u hu => by
        rw [h.extendLoops_eq_zero_of_mem hf hx (by rw [mem_cyclicWords.1 hu]; omega), zero_mul])
  exact ⟨p, hp, by rw [← ha, map_add, (Submodule.Quotient.mk_eq_zero N).2 hq |>
    (fun e : N.mkQ q = 0 => e), add_zero]⟩

omit [CharZero K] in
/-- A bracket of classes transported exactly extends to the completion. -/
theorem exists_bracket_extension
    (Φ : filtrationCompletion (loopFiltration K P) ≃ₗ[K] CyclicSeries K (Fin n))
    (hΦ : ∀ x, Φ (filtrationCompletion.of (loopFiltration K P) x) = extendLoops f x)
    (hzero : ∀ s m, s.1 m = 0 ↔ ∀ c : Cycle (Fin n), c.length < m → Φ s c = 0)
    (hbr : ∀ x y, extendLoops f (br x y) =
      extendBracket β (extendLoops f x) (extendLoops f y)) :
    ∃ br' : filtrationCompletion (loopFiltration K P) →ₗ[K]
        filtrationCompletion (loopFiltration K P) →ₗ[K]
          filtrationCompletion (loopFiltration K P),
      (∀ x y, br' (filtrationCompletion.of (loopFiltration K P) x)
          (filtrationCompletion.of (loopFiltration K P) y) =
        filtrationCompletion.of (loopFiltration K P) (br x y)) ∧
      (∀ s t p q, s.1 p = 0 → t.1 q = 0 → (br' s t).1 (p + q - 1) = 0) ∧
      ∀ s t, Φ (br' s t) = extendBracket β (Φ s) (Φ t) := by
  obtain ⟨B, hB⟩ := exists_extendBracket_linear β
  let br' := (B.compl₁₂ Φ.toLinearMap Φ.toLinearMap).compr₂ Φ.symm.toLinearMap
  have hval : ∀ s t, Φ (br' s t) = extendBracket β (Φ s) (Φ t) := fun s t =>
    (Φ.apply_symm_apply (B (Φ s) (Φ t))).trans (hB _ _)
  refine ⟨br', fun x y => Φ.injective ?_, fun s t p q hs ht => ?_, hval⟩
  · rw [hval, hΦ, hΦ, hΦ, hbr]
  · refine (hzero _ _).2 fun c hc' => ?_
    rw [hval]
    exact extendBracket_eq_zero β ((hzero s p).1 hs) ((hzero t q).1 ht) hc'

omit [CharZero K] in
/-- A cobracket of filtration degree `-1` extends to the completions. -/
theorem exists_cobracket_extension
    (hdeg : ∀ m x, x ∈ loopFiltration K P m → δ x ∈ (pairFiltration K P (m - 1)).map N.mkQ) :
    ∃ δ' : filtrationCompletion (loopFiltration K P) →ₗ[K]
        filtrationCompletion fun m => (pairFiltration K P m).map N.mkQ,
      (∀ x, δ' (filtrationCompletion.of (loopFiltration K P) x) =
        filtrationCompletion.of (fun m => (pairFiltration K P m).map N.mkQ) (δ x)) ∧
      (∀ s m, s.1 m = 0 → (δ' s).1 (m - 1) = 0) ∧
      ∀ s m b, (loopFiltration K P (m + 1)).mkQ b = s.1 (m + 1) →
        (δ' s).1 m = ((pairFiltration K P m).map N.mkQ).mkQ (δ b) := by
  let F := loopFiltration K P
  let G := fun m => (pairFiltration K P m).map N.mkQ
  have hle : ∀ m, F (m + 1) ≤ LinearMap.ker ((G m).mkQ ∘ₗ δ) := fun m x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (hdeg (m + 1) x hx)
  let d : filtrationCompletion F →ₗ[K] ((m : ℕ) → _ ⧸ G m) := LinearMap.pi fun m =>
    (F (m + 1)).liftQ _ (hle m) ∘ₗ LinearMap.proj (m + 1) ∘ₗ (filtrationCompletion F).subtype
  have hd : ∀ (s : filtrationCompletion F) m a, (F (m + 1)).mkQ a = s.1 (m + 1) →
      d s m = (G m).mkQ (δ a) := fun s m a ha => by
    show (F (m + 1)).liftQ _ (hle m) (s.1 (m + 1)) = _
    rw [← ha]
    rfl
  refine ⟨d.codRestrict (filtrationCompletion G) fun s m m' => ?_, fun x => ?_, fun s m hs => ?_,
    hd⟩
  · obtain ⟨a, ha, ha'⟩ := s.2 (m + 1) (m' + 1)
    exact ⟨δ a, (hd s m a ha).symm, (hd s m' a ha').symm⟩
  · exact Subtype.ext (funext fun m => hd _ m x rfl)
  · show d s (m - 1) = 0
    obtain ⟨a, ha, ha'⟩ := s.2 m (m - 1 + 1)
    rw [hd s (m - 1) a ha']
    exact (Submodule.Quotient.mk_eq_zero _).2
      (hdeg m a ((Submodule.Quotient.mk_eq_zero _).1 (ha.trans hs)))

/-- An exactly transported cobracket has the transported coefficients on the completion. -/
theorem IsGroupLikeExpansion.pairCoeff_eq_of_mkQ (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0) {m : ℕ}
    {a a' : LoopModule K P ⊗[K] LoopModule K P}
    (haa : ((pairFiltration K P m).map N.mkQ).mkQ (N.mkQ a) =
      ((pairFiltration K P m).map N.mkQ).mkQ (N.mkQ a'))
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd ∈ S) (hl : cd.1.length + cd.2.length < m) :
    pairCoeff f cd a = pairCoeff f cd a' := by
  have hmem : N.mkQ (a - a') ∈ (pairFiltration K P m).map N.mkQ := by
    rw [map_sub]
    exact (Submodule.Quotient.eq _).1 haa
  obtain ⟨p, hp, hpq⟩ := hmem
  have hq : a - a' - p ∈ N := (Submodule.Quotient.eq N).1 hpq.symm
  have h1 := hN _ hq cd hcd
  rwa [map_sub, map_sub, h.pairCoeff_eq_zero_of_mem hf hp hl, sub_zero, sub_eq_zero] at h1

/-- The isomorphism of the completion is the map `|θ|` read on representatives. -/
theorem IsGroupLikeExpansion.exists_completedLoops_equiv (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) :
    ∃ Φ : filtrationCompletion (loopFiltration K P) ≃ₗ[K] CyclicSeries K (Fin n),
      ⇑Φ = completedLoops f ∧
      (∀ x, Φ (filtrationCompletion.of (loopFiltration K P) x) = extendLoops f x) ∧
      (∀ s m, s.1 m = 0 ↔ ∀ c : Cycle (Fin n), c.length < m → Φ s c = 0) ∧
      ∀ s m a, (loopFiltration K P m).mkQ a = s.1 m →
        ∀ c : Cycle (Fin n), c.length < m → Φ s c = extendLoops f a c := by
  obtain ⟨Φ, hΦ, hzero, hrule⟩ :=
    h.exists_completionEquiv hf h.2.1.1.2 P.classOf_surjective
  exact ⟨Φ, funext fun s => funext fun c =>
    hrule s (c.length + 1) _ (Quotient.out_eq _) c (Nat.lt_succ_self _), hΦ, hzero, hrule⟩

/-- The map `|θ|` on the completion is a bijection. -/
theorem IsGroupLikeExpansion.completedLoops_bijective (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) : Function.Bijective (completedLoops f) := by
  obtain ⟨Φ, e, -⟩ := h.exists_completedLoops_equiv hf
  rw [← e]
  exact Φ.bijective

/-- The map `|θ|` on the completion is linear. -/
theorem IsGroupLikeExpansion.completedLoops_isLinearMap (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) : IsLinearMap K (completedLoops f) := by
  obtain ⟨Φ, e, -⟩ := h.exists_completedLoops_equiv hf
  rw [← e]
  exact ⟨map_add Φ, map_smul Φ⟩

/-- The map `|θ|` on the completion extends `f`. -/
theorem IsGroupLikeExpansion.completedLoops_of (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (x : LoopModule K P) :
    completedLoops f (filtrationCompletion.of (loopFiltration K P) x) = extendLoops f x := by
  obtain ⟨Φ, e, hΦ, -⟩ := h.exists_completedLoops_equiv hf
  rw [← e, hΦ]

/-- The map `|θ|` on the completion matches the filtrations. -/
theorem IsGroupLikeExpansion.mem_filtration_iff (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (s : filtrationCompletion (loopFiltration K P)) (m : ℕ) :
    s ∈ filtrationCompletion.filtration (loopFiltration K P) m ↔
      ∀ c : Cycle (Fin n), c.length < m → completedLoops f s c = 0 := by
  obtain ⟨Φ, e, -, hzero, -⟩ := h.exists_completedLoops_equiv hf
  rw [← e]
  exact hzero s m

/-- A bracket transported exactly is carried by the completion. -/
theorem carriesBracket_of_transport (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hbr : ∀ x y, extendLoops f (curveBracket K P x y) =
      extendBracket β (extendLoops f x) (extendLoops f y)) :
    CarriesBracket γ θ f (extendBracket β) := by
  obtain ⟨Φ, e, hΦ, hzero, -⟩ := h.exists_completedLoops_equiv hf
  obtain ⟨br', h1, h2, h3⟩ := exists_bracket_extension Φ hΦ hzero hbr
  exact ⟨h, hf, br', h1, h2, fun s t => by rw [← e]; exact h3 s t⟩

/-- A bracket transported exactly has filtration degree `-1`. -/
theorem IsGroupLikeExpansion.bracket_mem (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hbr : ∀ x y, extendLoops f (br x y) =
      extendBracket β (extendLoops f x) (extendLoops f y))
    {p q : ℕ} {x y : LoopModule K P} (hx : x ∈ loopFiltration K P p)
    (hy : y ∈ loopFiltration K P q) : br x y ∈ loopFiltration K P (p + q - 1) :=
  (h.mem_loopFiltration_iff hf h.2.1.1.2 P.classOf_surjective).2 fun c hc' => by
    rw [hbr]
    exact extendBracket_eq_zero β (fun u hu => h.extendLoops_eq_zero_of_mem hf hx hu)
      (fun u hu => h.extendLoops_eq_zero_of_mem hf hy hu) hc'

/-- A cobracket transported exactly is carried by the completion. -/
theorem carriesModulo_of_transport (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hN : ∀ z ∈ N, ∀ cd ∈ S, pairCoeff f cd z = 0)
    (hS : ∀ cd, cd ∉ S → wordLift γ cd.1 ⊗ₜ[K] wordLift γ cd.2 ∈ N)
    (hδ : ∀ x a, N.mkQ a = δ x → ∀ cd ∈ S,
      pairCoeff f cd a = extendCobracket ρ (extendLoops f x) cd) :
    CarriesModulo f N δ (extendCobracket ρ) S := by
  obtain ⟨Φ, e, -, -, hrule⟩ := h.exists_completedLoops_equiv hf
  obtain ⟨δ', hd1, hd2, hd3⟩ := exists_cobracket_extension (δ := δ) fun m x hx =>
    h.cobracket_mem hf h.2.1.1.2 P.classOf_surjective hN hS hδ hx
  refine ⟨δ', hd1, hd2, fun s m cd hcd hl a ha => ?_⟩
  obtain ⟨b, hb⟩ := (loopFiltration K P (m + 1)).mkQ_surjective (s.1 (m + 1))
  obtain ⟨a', ha'⟩ := N.mkQ_surjective (δ b)
  rw [hd3 s m b hb, ← ha'] at ha
  rw [h.pairCoeff_eq_of_mkQ hf hN ha hcd hl, hδ b a' ha' cd hcd, ← e]
  exact extendCobracket_congr ρ fun u hu => (hrule s (m + 1) b hb u (by omega)).symm

/-- Two values on the pairs in `S` give the same carrying. -/
theorem CarriesModulo.congr {D D₀ : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (hC : CarriesModulo f N δ D S) (hD : ∀ s, ∀ cd ∈ S, D₀ s cd = D s cd) :
    CarriesModulo f N δ D₀ S := by
  obtain ⟨δ', hd1, hd2, hd3⟩ := hC
  exact ⟨δ', hd1, hd2, fun s m cd hcd hl a ha => by rw [hD _ cd hcd]; exact hd3 s m cd hcd hl a ha⟩

/-- An exactly transported bracket has the same associated graded bracket. -/
theorem IsGroupLikeExpansion.leadingBracket_eq (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f)
    (hbr : ∀ x y, extendLoops f (br x y) =
      extendBracket β (extendLoops f x) (extendLoops f y)) :
    leadingBracket γ f br = extendBracket β := by
  funext a b c
  unfold leadingBracket extendBracket
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun u hu =>
    Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mem_range] at hp
  rw [mem_cyclicWords] at hu hv
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
  obtain ⟨z, rfl⟩ : ∃ z : List (Fin n), (↑z : Cycle (Fin n)) = v := ⟨_, coe_cycleWord v⟩
  rw [Cycle.length_coe] at hu hv
  congr 1
  show extendLoops f (br (wordLift γ ↑w) (wordLift γ ↑z)) c = β ↑w ↑z c
  rw [hbr, extendBracket, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single (↑w : Cycle (Fin n)), Finset.sum_eq_single (↑z : Cycle (Fin n)),
      h.extendLoops_wordLift hf w (by simp), h.extendLoops_wordLift hf z (by simp), if_pos rfl,
      if_pos rfl, one_mul, one_mul]
    · intro v' hv' hne
      rw [h.extendLoops_wordLift hf z (c := v') (by rw [mem_cyclicWords.1 hv', hv]),
        if_neg hne.symm, mul_zero, zero_mul]
    · intro hn
      exact absurd (mem_cyclicWords.2 (by simp [hv])) hn
    · intro u' hu' hne
      refine Finset.sum_eq_zero fun v' _ => ?_
      rw [h.extendLoops_wordLift hf w (c := u') (by rw [mem_cyclicWords.1 hu', hu]),
        if_neg hne.symm, zero_mul, zero_mul]
    · intro hn
      exact absurd (mem_cyclicWords.2 (by simp [hu])) hn
  · intro p' hp' hne
    rw [Finset.mem_range] at hp'
    refine Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun v' hv' => ?_
    rw [mem_cyclicWords] at hu' hv'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [h.extendLoops_wordLift hf w (c := u') (by omega), if_neg, zero_mul, zero_mul]
      intro e
      rw [← e, Cycle.length_coe] at hu'
      omega
    · rw [h.extendLoops_wordLift hf z (c := v') (by omega), if_neg, mul_zero, zero_mul]
      intro e
      rw [← e, Cycle.length_coe] at hv'
      omega
  · intro hn
    exact absurd (Finset.mem_range.2 hp) hn

/-- An exactly transported cobracket has the same associated graded cobracket on the pairs in
`S`. -/
theorem IsGroupLikeExpansion.leadingCobracket_eq (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f)
    (hδ : ∀ x a, N.mkQ a = δ x → ∀ cd ∈ S,
      pairCoeff f cd a = extendCobracket ρ (extendLoops f x) cd)
    {D : LoopModule K P → LoopModule K P ⊗[K] LoopModule K P} (hD : ∀ x, N.mkQ (D x) = δ x)
    (s : CyclicSeries K (Fin n)) {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd ∈ S) :
    leadingCobracket γ f D s cd = extendCobracket ρ s cd := by
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
  rw [mem_cyclicWords, Cycle.length_coe] at hu
  congr 1
  show pairCoeff f cd (D (wordLift γ ↑w)) = ρ ↑w cd
  rw [hδ _ _ (hD _) cd hcd, extendCobracket,
    Finset.sum_eq_single (↑w : Cycle (Fin n)), h.extendLoops_wordLift hf w (by simp), if_pos rfl,
    one_mul]
  · intro v hv hne
    rw [h.extendLoops_wordLift hf w (c := v) (by rw [mem_cyclicWords.1 hv, hu]), if_neg hne.symm,
      zero_mul]
  · intro hn
    exact absurd (mem_cyclicWords.2 (by simp [hu])) hn

/-- A carried cobracket is transported exactly. -/
theorem CarriesModulo.pairCoeff_cobracket
    {D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K}
    (hC : CarriesModulo f N δ D S) (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    {x : LoopModule K P} {a : LoopModule K P ⊗[K] LoopModule K P} (ha : N.mkQ a = δ x)
    {cd : Cycle (Fin n) × Cycle (Fin n)} (hcd : cd ∈ S) :
    pairCoeff f cd a = D (extendLoops f x) cd := by
  obtain ⟨δ', hδ', -, hD⟩ := hC
  rw [← h.completedLoops_of hf]
  exact hD _ (cd.1.length + cd.2.length + 1) cd hcd (Nat.lt_succ_self _) a (by rw [hδ', ha]; rfl)

/-- A carried bracket is transported exactly. -/
theorem CarriesBracket.extendLoops_bracket
    {B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (hC : CarriesBracket γ θ f B) (x y : LoopModule K P) :
    extendLoops f (curveBracket K P x y) = B (extendLoops f x) (extendLoops f y) := by
  obtain ⟨h, hf, br', hof, -, hB⟩ := hC
  rw [← h.completedLoops_of hf, ← h.completedLoops_of hf, ← h.completedLoops_of hf, ← hof]
  exact hB _ _

end GoldmanTuraev

end
