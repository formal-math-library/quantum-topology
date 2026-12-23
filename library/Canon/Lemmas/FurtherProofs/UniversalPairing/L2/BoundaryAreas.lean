/-
Stable sets are detected by two-cycles with positive areas.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Conclusion

/-!
# Positive areas and generating cycles

Groups `Λ i` are mapped to a group `X`, with two-cycles `c i` of which all two-cycles of the `Λ i`
are multiples, as for the groups of closed surfaces.  The pairing of two square summable cocycles of
`X` over a stable set is then a multiple of that of any other two-cycle.  So if some two-cycles of
the images have positive pairings, no matter how they are oriented, the `c i` detect stable sets.

## Main results

* `Canon.ProfiniteBoundary.exists_linearCombination_tsum_eq_mul`: the pairings of two cycles.
* `Canon.ProfiniteBoundary.detectsStableSets_of_areas`: generating cycles detect stable sets.
-/

open Function Set

noncomputable section

namespace Canon.ProfiniteBoundary

variable {X : Type*} [Group X]

section Pairing

variable {Λ : Type*} [Group Λ] {a : Λ →* X} {T : Set X} (hT : ∀ x g, x * a g ∈ T ↔ x ∈ T)
  {z : Fin 2 → X → X → ℝ} (hz : ∀ l, IsCocycle (MonoidHom.id X) (z l))
  (hz2 : ∀ l g, Summable fun x => z l g x ^ 2)

include hT hz hz2 in
/-- The pairing of square summable cocycles over a stable set is a two-cocycle. -/
theorem tsum_mul_isCocycle (j k l : Λ) :
    ((∑' x : T, z 0 (a k) x * z 1 (a l) (x * a k)) +
        ∑' x : T, z 0 (a j) x * z 1 (a (k * l)) (x * a j)) =
      (∑' x : T, z 0 (a (j * k)) x * z 1 (a l) (x * a (j * k))) +
        ∑' x : T, z 0 (a j) x * z 1 (a k) (x * a j) := by
  have hs : ∀ g h : Λ, Summable fun x : T => z 0 (a g) x * z 1 (a h) (x * a g) := fun g h =>
    (abs_tsum_mul_le (hz2 0 (a g))
      ((hz2 1 (a h)).comp_injective (mul_left_injective (a g)))).1.subtype T
  let e : T ≃ T := (Equiv.mulRight (a j)).subtypeEquiv fun x => (hT x j).symm
  have h1 : ∑' x : T, z 0 (a k) x * z 1 (a l) (x * a k) =
      ∑' x : T, z 0 (a k) (x * a j) * z 1 (a l) (x * a j * a k) :=
    (e.tsum_eq fun x : T => z 0 (a k) x * z 1 (a l) (x * a k)).symm
  have h2 : Summable fun x : T => z 0 (a k) (x * a j) * z 1 (a l) (x * a j * a k) :=
    e.summable_iff.2 (hs k l)
  rw [h1, ← h2.tsum_add (hs j _), ← (hs _ l).tsum_add (hs j k)]
  refine tsum_congr fun x => ?_
  have e1 := hz 0 (a j) (a k) x
  have e2 := hz 1 (a k) (a l) (x * a j)
  simp only [MonoidHom.id_apply] at e1 e2
  rw [map_mul, map_mul, e1, e2, mul_assoc]
  ring

/-- **The pairings of two cycles.**  When all two-cycles of a group are multiples of one of them on
cocycles, the pairings of a second cycle are a fixed multiple of those of the first. -/
theorem exists_linearCombination_tsum_eq_mul (ha : Injective a) {c : Λ × Λ →₀ ℝ}
    (hc : ∀ d : Λ × Λ →₀ ℝ,
      (∀ h : Λ → ℝ, Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) d = 0) →
      ∃ t : ℝ, ∀ f : Λ → Λ → ℝ, (∀ j k l, f k l + f j (k * l) = f (j * k) l + f j k) →
        Finsupp.linearCombination ℝ (fun g => f g.1 g.2) d =
          t * Finsupp.linearCombination ℝ (fun g => f g.1 g.2) c)
    {L : Subgroup X} (hL : a.range = L) {d : L × L →₀ ℝ} (hd : ∀ h : L → ℝ,
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) d = 0) :
    ∃ t : ℝ, ∀ T : Set X, (∀ x g, x * a g ∈ T ↔ x ∈ T) → ∀ z : Fin 2 → X → X → ℝ,
      (∀ l, IsCocycle (MonoidHom.id X) (z l)) → (∀ l g, Summable fun x => z l g x ^ 2) →
      Finsupp.linearCombination ℝ
          (fun g : L × L => ∑' x : T, z 0 g.1 x * z 1 g.2 (x * g.1)) d =
        t * Finsupp.linearCombination ℝ
          (fun g => ∑' x : T, z 0 (a g.1) x * z 1 (a g.2) (x * a g.1)) c := by
  subst hL
  let e := (MonoidHom.ofInjective ha).symm
  have he : ∀ g, a (e g) = g := MonoidHom.apply_ofInjective_symm ha
  have hval : ∀ f : Λ × Λ → ℝ, Finsupp.linearCombination ℝ f (d.mapDomain (Prod.map e e)) =
      Finsupp.linearCombination ℝ (f ∘ Prod.map e e) d :=
    fun f => Finsupp.linearCombination_mapDomain ..
  obtain ⟨t, ht⟩ := hc (d.mapDomain (Prod.map e e)) fun h => by
    rw [hval, ← hd (h ∘ e)]
    simp only [comp_def, Prod.map_fst, Prod.map_snd, map_mul]
  refine ⟨t, fun T hT z hz hz2 => ?_⟩
  rw [← ht _ (tsum_mul_isCocycle hT hz hz2), hval]
  simp only [comp_def, Prod.map_fst, Prod.map_snd, he]

end Pairing

/-- **Generating cycles detect stable sets.**  Let all two-cycles of the groups `Λ i` be multiples
of `c i`, and let some two-cycles `d i` of the images `L i` have positive pairings over every family
of stable sets that is not everything, while no combination of them with different weights vanishes
over everything.  Then the `c i` detect stable sets. -/
theorem detectsStableSets_of_areas {I : Type*} [Fintype I] {Λ : I → Type*} [∀ i, Group (Λ i)]
    {a : ∀ i, Λ i →* X} (ha : ∀ i, Injective (a i)) {c : ∀ i, Λ i × Λ i →₀ ℝ}
    (hc : ∀ i (d : Λ i × Λ i →₀ ℝ), (∀ h : Λ i → ℝ,
        Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) d = 0) →
      ∃ t : ℝ, ∀ f : Λ i → Λ i → ℝ, (∀ j k l, f k l + f j (k * l) = f (j * k) l + f j k) →
        Finsupp.linearCombination ℝ (fun g => f g.1 g.2) d =
          t * Finsupp.linearCombination ℝ (fun g => f g.1 g.2) (c i))
    {L : I → Subgroup X} (hL : ∀ i, (a i).range = L i) {d : ∀ i, L i × L i →₀ ℝ}
    (hd : ∀ i (h : L i → ℝ),
      Finsupp.linearCombination ℝ (fun g => h g.1 + h g.2 - h (g.1 * g.2)) (d i) = 0)
    (hA : ∀ T : I → Set X, (∀ i (x : X) (l : L i), x * l ∈ T i ↔ x ∈ T i) → (∃ i, T i ≠ univ) →
      ∃ z : Fin 2 → X → X → ℝ, (∀ l, IsCocycle (MonoidHom.id X) (z l)) ∧
        (∀ l g, Summable fun x => z l g x ^ 2) ∧
        ∀ i, (T i).Nonempty → 0 < Finsupp.linearCombination ℝ
          (fun g : L i × L i => ∑' x : T i, z 0 g.1 x * z 1 g.2 (x * g.1)) (d i))
    (hW : ∀ w : I → ℝ, (∀ z : Fin 2 → X → X → ℝ, (∀ l, IsCocycle (MonoidHom.id X) (z l)) →
        (∀ l g, Summable fun x => z l g x ^ 2) → ∑ i, w i * Finsupp.linearCombination ℝ
          (fun g : L i × L i => ∑' x, z 0 g.1 x * z 1 g.2 (x * g.1)) (d i) = 0) →
      ∀ i j, w i = w j) :
    DetectsStableSets a c := by
  classical
  intro T hT h0
  by_contra! ⟨⟨j, hj⟩, k, hk⟩
  choose t ht using fun i => exists_linearCombination_tsum_eq_mul (ha i) (hc i) (hL i) (hd i)
  have hT' : ∀ i (x : X) (l : L i), x * l ∈ T i ↔ x ∈ T i := fun i x l => by
    obtain ⟨g, hg⟩ := (hL i).ge l.2
    rw [← hg]
    exact hT i x g
  -- all multiples are different from zero
  have ht0 : ∀ i, t i ≠ 0 := fun i hi => by
    rcases (T i).eq_empty_or_nonempty with h | h
    · have hji : j ≠ i := fun e => hj.ne_empty (e ▸ h)
      obtain ⟨z, hz, hz2, hpos⟩ := hA (fun l => {_x | l = i}) (fun l x g => Iff.rfl)
        ⟨j, by simp [hji, eq_univ_iff_forall]⟩
      have h := hpos i ⟨1, rfl⟩
      rw [ht i _ (fun _ _ => Iff.rfl) z hz hz2, hi, zero_mul] at h
      exact h.false
    · obtain ⟨z, hz, hz2, hpos⟩ := hA T hT' ⟨k, hk⟩
      have h := hpos i h
      rw [ht i _ (hT i) z hz hz2, hi, zero_mul] at h
      exact h.false
  have hw := hW (fun i => (t i)⁻¹) fun z hz hz2 => by
    rw [← h0 z hz hz2 _ (Or.inr rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inv_mul_cancel_left₀ (ht0 i) (Finsupp.linearCombination ℝ _ (c i)),
      ← ht i univ (by simp) z hz hz2]
    refine congrArg _ (LinearMap.congr_fun (congrArg _ (funext fun g => ?_)) _)
    exact (tsum_univ fun x : X => z 0 g.1 x * z 1 g.2 (x * g.1)).symm
  obtain ⟨z, hz, hz2, hpos⟩ := hA T hT' ⟨k, hk⟩
  have h := h0 z hz hz2 T (Or.inl rfl)
  have hval : ∀ i, Finsupp.linearCombination ℝ
      (fun g => ∑' x : T i, z 0 (a i g.1) x * z 1 (a i g.2) (x * a i g.1)) (c i) =
      (t j)⁻¹ * Finsupp.linearCombination ℝ
        (fun g : L i × L i => ∑' x : T i, z 0 g.1 x * z 1 g.2 (x * g.1)) (d i) := fun i => by
    rw [ht i (T i) (hT i) z hz hz2, ← hw i j, inv_mul_cancel_left₀ (ht0 i)]
  simp only [hval] at h
  rw [← Finset.mul_sum, mul_eq_zero] at h
  refine (Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, hpos j hj⟩).ne'
    (h.resolve_left (inv_ne_zero (ht0 j)))
  rcases (T i).eq_empty_or_nonempty with h | h
  · rw [h]
    simp [Finsupp.linearCombination_apply]
  · exact (hpos i h).le

end Canon.ProfiniteBoundary
