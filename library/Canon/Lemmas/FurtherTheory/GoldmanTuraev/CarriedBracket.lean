/-
The bracket of loops transferred by a group-like expansion.
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.Operations
import Canon.Lemmas.GoldmanTuraev.Necklace.Jacobi
import Canon.Lemmas.GoldmanTuraev.Solutions.Iterated

/-!
# The transferred bracket of a group-like expansion

Two group-like expansions for the same standard system agree on the lowest terms, so the series
of the one are obtained from those of the other by a linear automorphism that starts with the
identity.  It takes the bracket transferred by the one to the bracket transferred by the other.
Since a special expansion transfers the bracket of loops to the necklace bracket, every group-like
expansion transfers it to a Lie bracket whose lowest part is the necklace bracket.

## Main results

* `GoldmanTuraev.IsGroupLikeExpansion.exists_change`: the automorphism.
* `GoldmanTuraev.IsGroupLikeExpansion.existsUnique_carriesBracket`: a group-like expansion carries
  the bracket of loops to exactly one bracket.
* `GoldmanTuraev.IsSpecialExpansion.carriesBracket_iff`: for a special expansion it is the
  associated graded bracket.
* `GoldmanTuraev.CarriesBracket.exists_conj_necklaceBracket`: it is conjugate to the necklace
  bracket.
* `GoldmanTuraev.CarriesBracket.isLieBracket`, `GoldmanTuraev.CarriesBracket.lowest_part`: it is a
  Lie bracket with lowest part the necklace bracket.
* `GoldmanTuraev.IsGroupLikeExpansion.leadingBracket_curveBracket`: so the associated graded
  bracket of every group-like expansion is the necklace bracket.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ θ' : P.Pi →* Ass K (Fin n)}
  {f f' : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
  {B B' : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}

/-- The lowest terms of a combination of classes do not depend on the group-like expansion. -/
theorem IsGroupLikeExpansion.extendLoops_eq_of_mem (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) (h' : IsGroupLikeExpansion γ θ') (hf' : IsInducedMap θ' f') {m : ℕ}
    {x : LoopModule K P} (hx : x ∈ loopFiltration K P m) {c : Cycle (Fin n)} (hc : c.length ≤ m) :
    extendLoops f x c = extendLoops f' x c := by
  have key : ∀ {θ : P.Pi →* Ass K (Fin n)}
      {g : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}, IsGroupLikeExpansion γ θ →
      IsInducedMap θ g → extendLoops g x c =
        ∑ u ∈ cyclicWords n m, extendLoops f x u * if u = c then 1 else 0 := fun {_ g} h₁ hg => by
    have e := h₁.extendLoops_eq_zero_of_mem hg (h.sub_sum_wordLift_mem hf h.2.1.1.2 hx)
      (c := c) (by omega)
    rw [map_sub, Pi.sub_apply, sub_eq_zero, map_sum, Finset.sum_apply] at e
    rw [e]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, h₁.extendLoops_wordLift hg w
      (by rwa [← Cycle.length_coe w, mem_cyclicWords.1 hu])]
  rw [key h hf, key h' hf']

/-- **Change of expansion.**  The series of a group-like expansion are those of another one up to
a linear automorphism that preserves the starting lengths and the lowest terms. -/
theorem IsGroupLikeExpansion.exists_change (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (h' : IsGroupLikeExpansion γ θ') (hf' : IsInducedMap θ' f') :
    ∃ T : CyclicSeries K (Fin n) ≃ₗ[K] CyclicSeries K (Fin n),
      (∀ s : filtrationCompletion (loopFiltration K P),
        T (completedLoops f' s) = completedLoops f s) ∧
      ∀ a m, (∀ u : Cycle (Fin n), u.length < m → a u = 0) →
        ∀ c : Cycle (Fin n), c.length ≤ m → T a c = a c := by
  obtain ⟨Φ, e, -, -, hΦ⟩ := h.exists_completedLoops_equiv hf
  obtain ⟨Ψ, e', -, hzero, hΨ⟩ := h'.exists_completedLoops_equiv hf'
  refine ⟨Ψ.symm.trans Φ, fun s => ?_, fun a m ha c hc => ?_⟩
  · rw [← e, ← e', LinearEquiv.trans_apply, Ψ.symm_apply_apply]
  · obtain ⟨s, rfl⟩ := Ψ.surjective a
    rw [LinearEquiv.trans_apply, Ψ.symm_apply_apply]
    obtain ⟨x, hx, hx'⟩ := s.2 m (m + 1)
    have hmem : x ∈ loopFiltration K P m :=
      (Submodule.Quotient.mk_eq_zero _).1 (hx.trans ((hzero s m).2 ha))
    rw [hΦ s _ x hx' c (by omega), hΨ s _ x hx' c (by omega),
      h.extendLoops_eq_of_mem hf h' hf' hmem hc]

omit [CharZero K] in
/-- A bilinear operation of filtration degree `-1` on the completion is determined, up to a given
step, by its values on combinations of classes. -/
theorem sub_mem_filtration_of_degree
    {b : filtrationCompletion (loopFiltration K P) →ₗ[K]
      filtrationCompletion (loopFiltration K P) →ₗ[K] filtrationCompletion (loopFiltration K P)}
    (hdeg : ∀ s t p q, s ∈ filtrationCompletion.filtration (loopFiltration K P) p →
      t ∈ filtrationCompletion.filtration (loopFiltration K P) q →
        b s t ∈ filtrationCompletion.filtration (loopFiltration K P) (p + q - 1))
    (hzero : ∀ s, s ∈ filtrationCompletion.filtration (loopFiltration K P) 0)
    {s s' t t' : filtrationCompletion (loopFiltration K P)} {m : ℕ}
    (hs : s - s' ∈ filtrationCompletion.filtration (loopFiltration K P) (m + 1))
    (ht : t - t' ∈ filtrationCompletion.filtration (loopFiltration K P) (m + 1)) :
    b s t - b s' t' ∈ filtrationCompletion.filtration (loopFiltration K P) m := by
  have h1 := hdeg _ _ _ 0 hs (hzero t)
  have h2 := hdeg _ _ 0 _ (hzero s') ht
  rw [show 0 + (m + 1) - 1 = m by omega] at h2
  rw [show m + 1 + 0 - 1 = m by omega] at h1
  have := add_mem h1 h2
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at this

/-- **Two transferred brackets are conjugate** by the change of expansion. -/
theorem CarriesBracket.conj (h : CarriesBracket γ θ f B) (h' : CarriesBracket γ θ' f' B')
    {T : CyclicSeries K (Fin n) → CyclicSeries K (Fin n)}
    (hT : ∀ s : filtrationCompletion (loopFiltration K P),
      T (completedLoops f' s) = completedLoops f s) (a b : CyclicSeries K (Fin n)) :
    B (T a) (T b) = T (B' a b) := by
  obtain ⟨hθ, hf, br, hof, hdeg, hB⟩ := h
  obtain ⟨hθ', hf', br', hof', hdeg', hB'⟩ := h'
  have hzero : ∀ s, s ∈ filtrationCompletion.filtration (loopFiltration K P) 0 := fun s =>
    (hθ.mem_filtration_iff hf s 0).2 fun c hc => absurd hc (Nat.not_lt_zero _)
  have happrox : ∀ (s : filtrationCompletion (loopFiltration K P)) m, ∃ x,
      s - filtrationCompletion.of _ x ∈
        filtrationCompletion.filtration (loopFiltration K P) m := fun s m => by
    obtain ⟨x, hx, -⟩ := s.2 m m
    exact ⟨x, sub_eq_zero.2 hx.symm⟩
  have e : ∀ s t, br s t = br' s t := fun s t => by
    refine (hθ.completedLoops_bijective hf).1 (funext fun c => ?_)
    obtain ⟨x, hx⟩ := happrox s (c.length + 2)
    obtain ⟨y, hy⟩ := happrox t (c.length + 2)
    have h1 := sub_mem (sub_mem_filtration_of_degree hdeg hzero hx hy)
      (sub_mem_filtration_of_degree hdeg' hzero hx hy)
    rw [hof, hof', sub_sub_sub_cancel_right, hθ.mem_filtration_iff hf] at h1
    have h2 := h1 c (Nat.lt_succ_self _)
    rwa [(hθ.completedLoops_isLinearMap hf).map_sub, Pi.sub_apply, sub_eq_zero] at h2
  obtain ⟨s, rfl⟩ := (hθ'.completedLoops_bijective hf').2 a
  obtain ⟨t, rfl⟩ := (hθ'.completedLoops_bijective hf').2 b
  rw [hT, hT, ← hB, ← hB', hT, e]

variable (K) in
/-- Every standard system has a special expansion with its induced map. -/
theorem exists_isSpecialExpansion_isInducedMap (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin n))
      (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)),
      IsSpecialExpansion γ θ ∧ IsInducedMap θ f := by
  obtain ⟨Φ, hΦ⟩ := exists_isDrinfeldSeries K
  obtain ⟨v, a, hva⟩ := exists_isAlekseevTorossianPair hΦ
  obtain ⟨u, -, -, hu, hsum, -⟩ := exists_isKVSolution_iteratedInverse n hva
  rw [mem_tangentialDerivations_iff] at hu
  obtain ⟨θ, hθ, -⟩ := exists_isSpecialExpansion_tanExp hγ hu hsum
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  exact ⟨θ, f, hθ, hf⟩

/-- **A group-like expansion carries the bracket of loops to exactly one bracket.** -/
theorem IsGroupLikeExpansion.existsUnique_carriesBracket (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) : ∃! B, CarriesBracket γ θ f B := by
  obtain ⟨θ', f', hθ', hf'⟩ := exists_isSpecialExpansion_isInducedMap K h.2.1
  obtain ⟨-, -, br, hof, hdeg, -⟩ := hθ'.carriesBracket_necklace hf'
  obtain ⟨Φ, e, -⟩ := h.exists_completedLoops_equiv hf
  have hC : CarriesBracket γ θ f fun a b => Φ (br (Φ.symm a) (Φ.symm b)) :=
    ⟨h, hf, br, hof, hdeg, fun s t => by
      rw [← e]
      exact congrArg₂ (fun x y => Φ (br x y)) (Φ.symm_apply_apply s).symm
        (Φ.symm_apply_apply t).symm⟩
  exact ⟨_, hC, fun B hB => funext₂ fun a b => hB.conj hC (T := id) (fun s => rfl) a b⟩

/-- **A special expansion carries the bracket of loops to the associated graded bracket**, without
terms of higher degree, and to no other bracket. -/
theorem IsSpecialExpansion.carriesBracket_iff (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) : CarriesBracket γ θ f B ↔ B = gradedBracket hθ hf := by
  rw [hθ.gradedBracket_eq hf]
  have h := hθ.carriesBracket_necklace hf
  exact ⟨fun hB => (h.1.existsUnique_carriesBracket hf).unique hB h, fun hB => hB ▸ h⟩

/-- **A transferred bracket is conjugate to the necklace bracket**, by an automorphism that
preserves the lowest terms. -/
theorem CarriesBracket.exists_conj_necklaceBracket (h : CarriesBracket γ θ f B) :
    ∃ T : CyclicSeries K (Fin n) ≃ₗ[K] CyclicSeries K (Fin n),
      (∀ a m, (∀ u : Cycle (Fin n), u.length < m → a u = 0) →
        ∀ c : Cycle (Fin n), c.length ≤ m → T a c = a c) ∧
      ∀ a b, B (T a) (T b) = T (necklaceBracket a b) := by
  obtain ⟨θ', f', hθ', hf'⟩ := exists_isSpecialExpansion_isInducedMap K h.1.2.1
  obtain ⟨T, hT, hlow⟩ := h.1.exists_change h.2.1 hθ'.isGroupLike hf'
  exact ⟨T, hlow, h.conj (hθ'.carriesBracket_necklace hf') hT⟩

/-- **A transferred bracket is a Lie bracket** on the series of cyclic words. -/
theorem CarriesBracket.isLieBracket (h : CarriesBracket γ θ f B) :
    (∃ L : CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n) →ₗ[K] CyclicSeries K (Fin n),
      ∀ a b, L a b = B a b) ∧ (∀ a, B a a = 0) ∧
      ∀ a b c, B a (B b c) = B (B a b) c + B b (B a c) := by
  obtain ⟨T, -, hT⟩ := h.exists_conj_necklaceBracket
  refine ⟨⟨(necklaceBracketLinear.compl₁₂ T.symm.toLinearMap T.symm.toLinearMap).compr₂
    T.toLinearMap, fun a b => ?_⟩, fun a => ?_, fun a b c => ?_⟩
  · obtain ⟨a, rfl⟩ := T.surjective a
    obtain ⟨b, rfl⟩ := T.surjective b
    simp [hT]
  · obtain ⟨a, rfl⟩ := T.surjective a
    have e : necklaceBracket a a = 0 := funext fun c =>
      self_eq_neg.1 (necklaceBracket_neg_swap a a c)
    rw [hT, e, map_zero]
  · obtain ⟨a, rfl⟩ := T.surjective a
    obtain ⟨b, rfl⟩ := T.surjective b
    obtain ⟨c, rfl⟩ := T.surjective c
    simp only [hT, ← map_add, ← necklaceBracket_jacobi]

/-- **The lowest part of a transferred bracket is the necklace bracket**: if `a` has no words
shorter than `p` and `b` none shorter than `q`, the two brackets of `a` and `b` agree on the words
of length up to `p + q - 1`, the lowest one. -/
theorem CarriesBracket.lowest_part (h : CarriesBracket γ θ f B) {a b : CyclicSeries K (Fin n)}
    {p q : ℕ} (ha : ∀ u : Cycle (Fin n), u.length < p → a u = 0)
    (hb : ∀ u : Cycle (Fin n), u.length < q → b u = 0) {c : Cycle (Fin n)}
    (hc : c.length < p + q) : B a b c = necklaceBracket a b c := by
  obtain ⟨T, hlow, hT⟩ := h.exists_conj_necklaceBracket
  have hback : ∀ (a : CyclicSeries K (Fin n)) m, (∀ u : Cycle (Fin n), u.length < m → T a u = 0) →
      ∀ u : Cycle (Fin n), u.length < m → a u = 0 := fun a m => by
    induction m with
    | zero => exact fun _ u hu => absurd hu (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm u hu
      rw [← hlow a m (ih fun v hv => hm v (by omega)) u (by omega), hm u hu]
  obtain ⟨a, rfl⟩ := T.surjective a
  obtain ⟨b, rfl⟩ := T.surjective b
  have ha' := hback a p ha
  have hb' := hback b q hb
  rw [hT, hlow (necklaceBracket a b) (p + q - 1)
    (fun u hu => extendBracket_eq_zero _ ha' hb' hu) c (by omega)]
  unfold necklaceBracket extendBracket
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun u hu =>
    Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mem_range] at hr
  rw [mem_cyclicWords] at hu hv
  rcases lt_or_ge u.length p with hlt | hge
  · simp only [ha u hlt, ha' u hlt, zero_mul]
  rcases lt_or_ge v.length q with hlt' | hge'
  · simp only [hb v hlt', hb' v hlt', mul_zero, zero_mul]
  · rw [hlow a p ha' u (by omega), hlow b q hb' v (by omega)]

/-- **The associated graded bracket of a group-like expansion is the necklace bracket.** -/
theorem IsGroupLikeExpansion.leadingBracket_curveBracket (h : IsGroupLikeExpansion γ θ)
    (hf : IsInducedMap θ f) : leadingBracket γ f (curveBracket K P) = necklaceBracket := by
  obtain ⟨θ', f', hθ', hf'⟩ := exists_isSpecialExpansion_isInducedMap K h.2.1
  rw [← hθ'.gradedBracket_eq hf', gradedBracket]
  funext a b c
  unfold leadingBracket extendBracket
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun u hu =>
    Finset.sum_congr rfl fun v hv => congrArg (a u * b v * ·) ?_
  rw [Finset.mem_range] at hr
  rw [mem_cyclicWords] at hu hv
  exact h.extendLoops_eq_of_mem hf hθ'.isGroupLike hf' (hθ'.isGroupLike.bracket_mem hf'
    (hθ'.extendLoops_curveBracket hf') (wordLift_mem_loopFiltration γ u)
    (wordLift_mem_loopFiltration γ v)) (by omega)

end GoldmanTuraev

end
