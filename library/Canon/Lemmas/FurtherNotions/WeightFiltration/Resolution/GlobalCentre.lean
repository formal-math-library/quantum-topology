/-
The centre of a weighted set of functions on a smooth variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreNear
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Glue

/-!
# The centre of a weighted set of functions

Let `A` be an algebra of finite type over an algebraically closed field `K`, let `X` be an open set
of its points, and let `E` be a weighted set of functions that has a centre near each common zero
in `X`.  The points at which the weights of these centres are least form a closed subset of `X`,
the **centre** of `E`, and the ideals of functions of weight at least `c` glue.

## Main definitions

* `FurtherNotions.WeightFiltration.IsGlobalCentre X E v I`: the ideals `I c` are those of the centre of
  `E` in `X`, whose weights are `v`.

## Main results

* `FurtherNotions.WeightFiltration.exists_isGlobalCentre`
-/

namespace FurtherNotions.WeightFiltration

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra ℚ A]

/-- `IsGlobalCentre X E v I`: the ideals `I c` of functions of weight at least `c` belong to the
centre of the weighted set `E` in `X`.  Its points are the zeros of `I 1`. -/
structure IsGlobalCentre (X : Set (A →ₐ[K] K)) (E : Set (ℚ × A)) (v : List ℚ) (I : ℚ → Ideal A) :
    Prop where
  /-- The centre is not empty. -/
  nonempty : ∃ q ∈ X, ∀ a ∈ I 1, q a = 0
  /-- Near its points the ideals come from a centre of `E` with the weights `v`. -/
  exists_isCentreNear : ∀ q ∈ X, (∀ a ∈ I 1, q a = 0) → ∃ f l, IsCentreNear E q f l ∧
    (∀ r : A →ₐ[K] K, r f ≠ 0 → r ∈ X) ∧ l.map Prod.snd = v ∧ ∀ c,
      (∀ a ∈ I c, ∃ n : ℕ, f ^ n * a ∈ weightIdeal l c) ∧
      ∀ a ∈ weightIdeal l c, ∃ n : ℕ, f ^ n * a ∈ I c
  /-- Outside the centre the ideals are trivial. -/
  exists_apply_ne_zero : ∀ q ∈ X, (∃ a ∈ I 1, q a ≠ 0) → ∀ c, ∃ a ∈ I c, q a ≠ 0
  /-- At the other common zeros of `E` the weights are greater. -/
  lt : ∀ q ∈ X, ∀ f l, IsCentreNear E q f l → (∃ a ∈ I 1, q a ≠ 0) → v < l.map Prod.snd
  /-- Every function has weight at least `0`. -/
  of_nonpos : ∀ c ≤ 0, I c = ⊤
  antitone : Antitone I
  mul_le : ∀ c d, I c * I d ≤ I (c + d)
  /-- The members of `E` have at least their weights. -/
  mem : ∀ p ∈ E, p.2 ∈ I p.1

namespace IsGlobalCentre

variable {X : Set (A →ₐ[K] K)} {E : Set (ℚ × A)} {v : List ℚ} {I : ℚ → Ideal A}
  (hI : IsGlobalCentre X E v I)

include hI

/-- The weights of the centre are positive. -/
theorem pos {w : ℚ} (hw : w ∈ v) : 0 < w := by
  obtain ⟨q, hq, h⟩ := hI.nonempty
  obtain ⟨f, l, hl, -, rfl, -⟩ := hI.exists_isCentreNear q hq h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact hl.pos p hp

/-- At the points of the centre all functions of positive weight vanish. -/
theorem apply_eq_zero {q : A →ₐ[K] K} (hq : q ∈ X) (h : ∀ a ∈ I 1, q a = 0) {c : ℚ} (hc : 0 < c)
    {a : A} (ha : a ∈ I c) : q a = 0 := by
  obtain ⟨f, l, hl, -, -, hIl⟩ := hI.exists_isCentreNear q hq h
  obtain ⟨n, hn⟩ := (hIl c).1 a ha
  simpa [hl.apply_ne_zero] using apply_eq_zero_of_mem_weightIdeal hl.apply_eq_zero hc hn

end IsGlobalCentre

variable [IsAlgClosed K] [Algebra.FiniteType K A]

/-- **The centre of a weighted set of functions exists.**  Let `E` be a weighted set of functions
with positive weights that has common zeros in an open set `X` of points, and a centre near each of
them.  Then `E` has a centre in `X`, and the ideals of its functions of weight at least `c` are
stable under the automorphisms that preserve `X` and `E`. -/
theorem exists_isGlobalCentre {X : Set (A →ₐ[K] K)} {E : Set (ℚ × A)}
    (hX : ∀ q ∈ X, ∃ g, q g ≠ 0 ∧ ∀ r : A →ₐ[K] K, r g ≠ 0 → r ∈ X) (hpos : ∀ p ∈ E, 0 < p.1)
    (hne : ∃ q ∈ X, ∀ p ∈ E, q p.2 = 0)
    (hE : ∀ q ∈ X, (∀ p ∈ E, q p.2 = 0) → ∃ f l, IsCentreNear E q f l) :
    ∃ v I, IsGlobalCentre X E v I ∧ ∀ σ : A ≃ₐ[K] A,
      (∀ q ∈ X, q.comp σ ∈ X ∧ q.comp σ.symm ∈ X) →
      (∀ p ∈ E, σ p.2 ∈ Ideal.span {g | (p.1, g) ∈ E} ∧
        σ.symm p.2 ∈ Ideal.span {g | (p.1, g) ∈ E}) →
      ∀ c, ∀ a ∈ I c, σ a ∈ I c := by
  -- the common zeros of `E`, and a centre near each of them
  let S : Set (A →ₐ[K] K) := {q | q ∈ X ∧ ∀ p ∈ E, q p.2 = 0}
  have hex : ∀ q ∈ S, ∃ f l, IsCentreNear E q f l ∧ ∀ r : A →ₐ[K] K, r f ≠ 0 → r ∈ X := by
    intro q hq
    obtain ⟨f, l, h⟩ := hE q hq.1 hq.2
    obtain ⟨g, hg, hgX⟩ := hX q hq.1
    refine ⟨f * g, l, ⟨by simp [h.apply_ne_zero, hg], h.pairwise, h.pos, h.apply_eq_zero,
      fun r hr => h.isCentre r ?_⟩, fun r hr => hgX r ?_⟩
    · exact left_ne_zero_of_mul (by simpa using hr)
    · exact right_ne_zero_of_mul (by simpa using hr)
  choose! f l h hfX using hex
  let w : (A →ₐ[K] K) → List ℚ := fun q => (l q).map Prod.snd
  -- the weights are lower semicontinuous, so that they have a minimum `v`
  have hsc : ∀ q ∈ S, ∀ r ∈ S, r (f q) ≠ 0 → w q < w r ∨ w q = w r ∧ ∀ c a,
      (∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal (l q) c) ↔
        ∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal (l r) c := fun q hq r hr hrq =>
    ((h q hq).lt_or_eq hrq (h r hr).pairwise (h r hr).pos (h r hr).apply_eq_zero
      fun p hp => (h r hr).exists_mul_mem (h r hr).apply_ne_zero hp).imp id fun h => ⟨h.1, h.2.2⟩
  obtain ⟨F, hFS, hF⟩ := exists_finset_cover S (f := f) fun q hq => (h q hq).apply_ne_zero
  obtain ⟨q₁, hq₁X, hq₁⟩ := hne
  obtain ⟨q₂, hq₂, -⟩ := hF q₁ ⟨hq₁X, hq₁⟩
  obtain ⟨q₀, hq₀, hmin⟩ := F.exists_min_image w ⟨q₂, hq₂⟩
  have hv : ∀ r ∈ S, w q₀ ≤ w r := fun r hr => by
    obtain ⟨q, hq, hrq⟩ := hF r hr
    exact (hmin q hq).trans ((hsc q (hFS hq) r hr hrq).elim le_of_lt fun h => h.1.le)
  -- the centre
  let C : Set (A →ₐ[K] K) := {q | q ∈ S ∧ w q = w q₀}
  have hf : ∀ q ∈ C, q (f q) ≠ 0 := fun q hq => (h q hq.1).apply_ne_zero
  have hC : ∀ c, ∀ q ∈ C, ∀ r ∈ C, r (f q) ≠ 0 → ∀ a,
      (∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal (l q) c) ↔
        ∃ u, r u ≠ 0 ∧ u * a ∈ weightIdeal (l r) c := fun c q hq r hr hrq a => by
    rcases hsc q hq.1 r hr.1 hrq with h | h
    · exact absurd (hq.2.trans hr.2.symm) h.ne
    · exact h.2 c a
  have hmemS : ∀ q ∈ S, ∀ r ∈ X, r (f q) ≠ 0 → (∀ p ∈ l q, r p.1 = 0) → r ∈ S :=
    fun q hq r hr hrq hrl => ⟨hr, fun p hp => by
      obtain ⟨u, hu, hup⟩ := (h q hq).exists_mul_mem hrq hp
      simpa [hu] using apply_eq_zero_of_mem_weightIdeal hrl (hpos p hp) hup⟩
  have hC' : ∀ c, ∀ q ∈ C, ∀ r ∉ C, r (f q) ≠ 0 → ∃ b ∈ weightIdeal (l q) c, r b ≠ 0 := by
    intro c q hq r hr hrq
    obtain ⟨p, hp, hrp⟩ : ∃ p ∈ l q, r p.1 ≠ 0 := by
      by_contra! hrl
      have hrS : r ∈ S := hmemS q hq.1 r (hfX q hq.1 r hrq) hrq hrl
      refine hr ⟨hrS, le_antisymm ?_ (hv r hrS)⟩
      rw [← hq.2]
      exact ((h r hrS).lt_or_eq (h r hrS).apply_ne_zero (h q hq.1).pairwise (h q hq.1).pos hrl
        fun p hp => (h q hq.1).exists_mul_mem hrq hp).elim le_of_lt fun h => h.1.le
    obtain ⟨n, hn⟩ := exists_nat_ge (c / p.2)
    exact ⟨p.1 ^ n, weightIdeal_antitone _ ((div_le_iff₀ ((h q hq.1).pos p hp)).1 hn)
      (pow_mem_weightIdeal (mem_weightIdeal_of_mem hp) n), by simp [hrp]⟩
  have hzero : ∀ q ∈ C, ∀ c, 0 < c → ∀ a ∈ glue C (fun q => weightIdeal (l q) c), q a = 0 := by
    intro q hq c hc a ha
    obtain ⟨u, hu, hua⟩ := ha q hq
    simpa [hu] using apply_eq_zero_of_mem_weightIdeal (h q hq.1).apply_eq_zero hc hua
  have hout : ∀ q ∈ X, q ∉ C → ∀ c, ∃ a ∈ glue C (fun q => weightIdeal (l q) c), q a ≠ 0 := by
    intro q hq hqC c
    obtain ⟨g, hqg, hg⟩ : ∃ g, q g ≠ 0 ∧ ∀ r ∈ C, r g = 0 := by
      by_cases hqS : q ∈ S
      · refine ⟨f q, (h q hqS).apply_ne_zero, fun r hr => ?_⟩
        by_contra hrq
        refine hqC ⟨hqS, le_antisymm ?_ (hv q hqS)⟩
        rw [← hr.2]
        exact (hsc q hqS r hr.1 hrq).elim le_of_lt fun h => h.1.le
      · obtain ⟨p, hp, hqp⟩ : ∃ p ∈ E, q p.2 ≠ 0 := by
          by_contra! hcon
          exact hqS ⟨hq, hcon⟩
        exact ⟨p.2, hqp, fun r hr => hr.1.2 p hp⟩
    obtain ⟨n, hn⟩ := exists_pow_mem_glue hf (hC c) (hC' c) hg
    exact ⟨g ^ n, hn, by simp [hqg]⟩
  have hmemC : ∀ q ∈ X, (∀ a ∈ glue C (fun q => weightIdeal (l q) 1), q a = 0) → q ∈ C := by
    intro q hq hq1
    by_contra hqC
    obtain ⟨a, ha, hqa⟩ := hout q hq hqC 1
    exact hqa (hq1 a ha)
  refine ⟨w q₀, fun c => glue C (fun q => weightIdeal (l q) c), ?_, ?_⟩
  · refine ⟨⟨q₀, (hFS hq₀).1, hzero q₀ ⟨hFS hq₀, rfl⟩ 1 one_pos⟩, fun q hq hq1 => ?_,
      fun q hq ⟨a, ha, hqa⟩ => hout q hq fun hqC => hqa (hzero q hqC 1 one_pos a ha), ?_, ?_, ?_,
      ?_, fun p hp q hq => (h q hq.1).exists_mul_mem (hf q hq) hp⟩
    · have hqC := hmemC q hq hq1
      exact ⟨f q, l q, h q hqC.1, hfX q hqC.1, hqC.2, fun c =>
        ⟨fun a ha => exists_pow_mul_mem_of_mem_glue (hC c) (hC' c) hqC ha,
          fun a ha => exists_pow_mul_mem_glue hf (hC c) (hC' c) hqC ha⟩⟩
    · rintro q hq g l' h' ⟨a, ha, hqa⟩
      have hqS : q ∈ S := ⟨hq, fun p hp => by
        obtain ⟨u, hu, hup⟩ := h'.exists_mul_mem h'.apply_ne_zero hp
        simpa [hu] using apply_eq_zero_of_mem_weightIdeal h'.apply_eq_zero (hpos p hp) hup⟩
      refine lt_of_lt_of_le (lt_of_le_of_ne (hv q hqS) fun heq => ?_)
        (((h q hqS).lt_or_eq (h q hqS).apply_ne_zero h'.pairwise h'.pos h'.apply_eq_zero
          fun p hp => h'.exists_mul_mem h'.apply_ne_zero hp).elim le_of_lt fun h => h.1.le)
      exact hqa (hzero q ⟨hqS, heq.symm⟩ 1 one_pos a ha)
    · intro c hc
      refine (Ideal.eq_top_iff_one _).2 fun q _ => ⟨1, by simp, ?_⟩
      simp [weightIdeal_of_nonpos _ hc]
    · intro c d hcd a ha q hq
      obtain ⟨u, hu, hua⟩ := ha q hq
      exact ⟨u, hu, weightIdeal_antitone _ hcd hua⟩
    · intro c d
      refine Ideal.mul_le.2 fun a ha b hb q hq => ?_
      obtain ⟨u, hu, hua⟩ := ha q hq
      obtain ⟨v, hv, hvb⟩ := hb q hq
      refine ⟨u * v, by simp [hu, hv], weightIdeal_mul_le _ c d ?_⟩
      rw [mul_mul_mul_comm]
      exact Ideal.mul_mem_mul hua hvb
  · -- automorphisms carry centres to centres
    have key : ∀ σ : A ≃ₐ[K] A, (∀ q ∈ X, q.comp (σ : A →ₐ[K] A) ∈ X) →
        (∀ p ∈ E, σ p.2 ∈ Ideal.span {g | (p.1, g) ∈ E}) →
        (∀ p ∈ E, σ.symm p.2 ∈ Ideal.span {g | (p.1, g) ∈ E}) → ∀ q ∈ S,
        q.comp (σ : A →ₐ[K] A) ∈ S ∧ (w q < w (q.comp (σ : A →ₐ[K] A)) ∨
          w q = w (q.comp (σ : A →ₐ[K] A)) ∧
          ∀ c a, (∃ u, q u ≠ 0 ∧ u * σ a ∈ weightIdeal (l q) c) ↔
            ∃ u, q.comp (σ : A →ₐ[K] A) u ≠ 0 ∧
              u * a ∈ weightIdeal (l (q.comp (σ : A →ₐ[K] A))) c) := by
      intro σ hσX hσE hσE' q hq
      have hq' : q.comp (σ : A →ₐ[K] A) ∈ S := ⟨hσX q hq.1, fun p hp =>
        (Ideal.span_le (I := RingHom.ker q)).2 (fun g hg => hq.2 (p.1, g) hg) (hσE p hp)⟩
      have hmap : ∀ c a, (∃ u, q u ≠ 0 ∧ u * σ a ∈
            weightIdeal ((l (q.comp (σ : A →ₐ[K] A))).map (Prod.map (σ : A →+* A) id)) c) ↔
          ∃ u, q.comp (σ : A →ₐ[K] A) u ≠ 0 ∧
            u * a ∈ weightIdeal (l (q.comp (σ : A →ₐ[K] A))) c := by
        intro c a
        rw [weightIdeal_map]
        constructor
        · rintro ⟨u, hu, hua⟩
          obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_of_equiv (σ : A ≃+* A) _).1 hua
          refine ⟨σ.symm u, by simpa using hu, ?_⟩
          convert hb
          apply σ.injective
          simpa using hba.symm
        · rintro ⟨u, hu, hua⟩
          refine ⟨σ u, hu, ?_⟩
          simpa using Ideal.mem_map_of_mem (σ : A →+* A) hua
      refine ⟨hq', ?_⟩
      have := (h q hq).lt_or_eq (h q hq).apply_ne_zero
        (l₂ := (l (q.comp (σ : A →ₐ[K] A))).map (Prod.map (σ : A →+* A) id))
        (List.pairwise_map.2 (h _ hq').pairwise) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      · rw [List.map_map] at this
        exact this.imp id fun h => ⟨h.1, fun c a => (h.2.2 c (σ a)).trans (hmap c a)⟩
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
        exact (h _ hq').pos p hp'
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
        exact (h _ hq').apply_eq_zero p hp'
      · have hle : Ideal.span {g | (p.1, g) ∈ E} ≤ glue {q.comp (σ : A →ₐ[K] A)}
            fun q => weightIdeal (l q) p.1 := by
          refine Ideal.span_le.2 fun g hg r hr => ?_
          rw [Set.mem_singleton_iff.1 hr]
          exact (h _ hq').exists_mul_mem (h _ hq').apply_ne_zero hg
        simpa using (hmap p.1 (σ.symm p.2)).2 (hle (hσE' p hp) _ rfl)
    intro σ hσX hσE c a ha q hq
    obtain ⟨hq', h₁⟩ := key σ (fun q hq => (hσX q hq).1) (fun p hp => (hσE p hp).1)
      (fun p hp => (hσE p hp).2) q hq.1
    have h₂ := (key σ.symm (fun q hq => (hσX q hq).2) (fun p hp => (hσE p hp).2)
      (fun p hp => (hσE p hp).1) _ hq').2
    have hqq : (q.comp (σ : A →ₐ[K] A)).comp (σ.symm : A →ₐ[K] A) = q := by
      ext
      simp
    rw [hqq] at h₂
    have h₃ : w (q.comp (σ : A →ₐ[K] A)) = w q :=
      le_antisymm (h₂.elim le_of_lt fun h => h.1.le) (h₁.elim le_of_lt fun h => h.1.le)
    exact ((h₁.resolve_left h₃.le.not_gt).2 c a).2 (ha _ ⟨hq', h₃.trans hq.2⟩)

end FurtherNotions.WeightFiltration
