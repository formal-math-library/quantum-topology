/-
The components of a connected sum of links, numbered.
-/
import Canon.Knot.PrimeLink
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SumPosition

/-!
# Connected sums of links with numbered components

The components of a connected sum of two links are those of the summands, except that the two
components along which the sum is taken become one.

The linking integral of two closed curves does not change when one of them is moved inside an open
half-space that the other one does not enter: the half-space is convex, so the straight motion
stays in it.  This compares the common component with its two parts.

## Main results

* `JonesUnknot.linkingIntegral_eq_of_halfSpace`
* `JonesUnknot.exists_isSumPosition_of_isConnectedSum`
-/

open scoped Manifold ContDiff

namespace JonesUnknot

open Knot

/-- The linking integral of two disjoint closed curves `c` and `d` does not change when parts of
`c` are moved inside an open half-space `0 < σ x` that `d` does not enter. -/
theorem linkingIntegral_eq_of_halfSpace {c c' d : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ 2 c) (hc' : ContDiff ℝ 2 c') (hd : ContDiff ℝ 2 d)
    (pc : Function.Periodic c (2 * Real.pi)) (pc' : Function.Periodic c' (2 * Real.pi))
    (pd : Function.Periodic d (2 * Real.pi)) (hne : ∀ s t, c s ≠ d t) (σ : ℝ)
    (hσ : ∀ t, σ * d t 0 ≤ 0) (h : ∀ t, c t = c' t ∨ 0 < σ * c t 0 ∧ 0 < σ * c' t 0) :
    linkingIntegral c d = linkingIntegral c' d := by
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => c t + Real.sin u ^ 2 • (c' t - c t)) (g₂ := fun _ => d)
    (by fun_prop) (by fun_prop) (fun u t => by simp only [pc t, pc' t]) (fun _ => pd)
    (fun u s t hst => ?_) 0 (Real.pi / 2)
  · simpa using key
  · rcases h s with hs | ⟨h1, h2⟩
    · exact hne s t (by simpa [hs] using hst)
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => σ * p 0) hst
      have h3 := Real.sin_sq_le_one u
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0
      rcases le_total (σ * c s 0) (σ * c' s 0) with hle | hle
      · nlinarith [hσ t, mul_nonneg (sq_nonneg (Real.sin u)) (sub_nonneg.2 hle)]
      · nlinarith [hσ t, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hle)]

variable {n₁ n₂ n : ℕ}

/-- One side of a connected sum.  Let every component of `M` but `a` be a component of `L` in the
half-space `σ x < 0`, and let the component `i` of `L` agree with the component `a` of `M` outside
the half-space `0 < σ x`.  Then the components of `M` are numbered by those of `L`, and the linking
numbers in `M` are those in `L`. -/
theorem exists_numbering_of_side {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a : Fin n₁} {i : Fin n} (σ : ℝ)
    (hoff : ∀ b, b ≠ a → (∀ t, σ * M b t 0 < 0) ∧ ∃ j, j ≠ i ∧ L j = M b)
    (hpart : ∀ t, L i t = M a t ∨ 0 < σ * L i t 0 ∧ 0 < σ * M a t 0) :
    ∃ e : Fin n₁ ↪ Fin n, e a = i ∧ (∀ b, b ≠ a → e b ≠ i ∧ L (e b) = M b) ∧
      ∀ b c, L.linkingNumber (e b) (e c) = M.linkingNumber b c := by
  classical
  choose hside f hf using hoff
  let e : Fin n₁ → Fin n := fun b => if hb : b = a then i else f b hb
  have hea : e a = i := dif_pos rfl
  have heb : ∀ b, b ≠ a → e b ≠ i ∧ L (e b) = M b := fun b hb => by
    rw [show e b = f b hb from dif_neg hb]; exact hf b hb
  have he : Function.Injective e := fun b c hbc => by
    by_cases hb : b = a <;> by_cases hc : c = a
    · rw [hb, hc]
    · rw [hb, hea] at hbc; exact absurd hbc.symm (heb c hc).1
    · rw [hc, hea] at hbc; exact absurd hbc (heb b hb).1
    · exact (M.injective (i := b) (j := c) (s := 0) (t := 0)
        (by rw [← (heb b hb).2, ← (heb c hc).2, hbc])).1
  have hcross : ∀ b, b ≠ a → L.linkingNumber i (e b) = M.linkingNumber a b := fun b hb => by
    rw [Link.linkingNumber_of_ne _ (heb b hb).1.symm, Link.linkingNumber_of_ne _ (Ne.symm hb),
      (heb b hb).2, linkingIntegral_eq_of_halfSpace ((L.contDiff i).of_le ENat.LEInfty.out)
        ((M.contDiff a).of_le ENat.LEInfty.out) ((M.contDiff b).of_le ENat.LEInfty.out)
        (L.periodic i) (M.periodic a) (M.periodic b) (fun s t h => (heb b hb).1
          (L.injective (h.trans (congrFun (heb b hb).2 t).symm)).1.symm) σ
        (fun t => (hside b hb t).le) hpart]
  refine ⟨⟨e, he⟩, hea, heb, fun b c => ?_⟩
  show L.linkingNumber (e b) (e c) = _
  by_cases hb : b = a <;> by_cases hc : c = a
  · rw [hb, hc, Link.linkingNumber_self, Link.linkingNumber_self]
  · rw [hb, hea, hcross c hc]
  · rw [hc, hea, Link.linkingNumber_symm, hcross b hb, Link.linkingNumber_symm]
  · by_cases hbc : b = c
    · rw [hbc, Link.linkingNumber_self, Link.linkingNumber_self]
    · rw [Link.linkingNumber_of_ne _ (he.ne hbc), Link.linkingNumber_of_ne _ hbc, (heb b hb).2,
        (heb c hc).2]

/-- **Connected sums with numbered components.**  Three links in sum position represent a connected
sum of links, and the components of the two summands are numbered by those of the sum: the
components `i₁` and `i₂` are in sum position with their common component, every other component lies
on its side of the plane `x = 0`, and the linking numbers in the summands are those in the sum. -/
theorem exists_isSumPosition_of_isConnectedSum {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L₁.IsConnectedSum L₂ L) :
    ∃ (l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
      (l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
      (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e₁ : Fin n₁ ↪ Fin n) (e₂ : Fin n₂ ↪ Fin n)
      (i₁ : Fin n₁) (i₂ : Fin n₂), l₁.IsotopicB L₁ ∧ l₂.IsotopicB L₂ ∧ l.IsotopicB L ∧
      e₁ i₁ = e₂ i₂ ∧ IsSumPosition (l₁ i₁) (l₂ i₂) (l (e₁ i₁)) ∧
      (∀ a, a ≠ i₁ → l (e₁ a) = l₁ a ∧ ∀ t, l₁ a t 0 < 0) ∧
      (∀ b, b ≠ i₂ → l (e₂ b) = l₂ b ∧ ∀ t, 0 < l₂ b t 0) ∧
      (∀ a b, e₁ a = e₂ b → a = i₁ ∧ b = i₂) ∧ (∀ k, (∃ a, e₁ a = k) ∨ ∃ b, e₂ b = k) ∧
      (∀ a b, l.linkingNumber (e₁ a) (e₁ b) = l₁.linkingNumber a b) ∧
      ∀ a b, l.linkingNumber (e₂ a) (e₂ b) = l₂.linkingNumber a b := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, h₁, h₂, hl, hsum, hleft, hright, hall⟩ := h
  obtain ⟨e₁, he₁, hcomp₁, hlk₁⟩ := exists_numbering_of_side (M := l₁) (L := l) (a := i₁) (i := i) 1
    (fun b hb => ⟨fun t => by simpa using (hleft b hb).1 t, (hleft b hb).2⟩) fun t => by
      rcases le_or_gt (Real.cos t) 0 with ht | ht
      · exact .inl (hsum.2.2.2 t ht)
      · refine .inr ⟨?_, ?_⟩
        · rw [hsum.2.2.1 t ht.le, one_mul]; exact hsum.2.1.apply_zero_pos ht
        · rw [hsum.1.eq_circle ht.le]; simpa using ht
  obtain ⟨e₂, he₂, hcomp₂, hlk₂⟩ := exists_numbering_of_side (M := l₂) (L := l) (a := i₂) (i := i)
    (-1) (fun b hb => ⟨fun t => by simpa using (hright b hb).1 t, (hright b hb).2⟩) fun t => by
      rcases le_or_gt 0 (Real.cos t) with ht | ht
      · exact .inl (hsum.2.2.1 t ht)
      · refine .inr ⟨?_, ?_⟩
        · rw [hsum.2.2.2 t ht.le]; linarith [hsum.1.apply_zero_neg ht]
        · rw [hsum.2.1.eq_circle ht.le]; simpa using ht
  refine ⟨l₁, l₂, l, e₁, e₂, i₁, i₂, h₁, h₂, hl, he₁.trans he₂.symm, he₁ ▸ hsum,
    fun a ha => ⟨(hcomp₁ a ha).2, (hleft a ha).1⟩, fun b hb => ⟨(hcomp₂ b hb).2, (hright b hb).1⟩,
    fun a b hab => ?_, fun k => ?_, hlk₁, hlk₂⟩
  · by_cases ha : a = i₁ <;> by_cases hb : b = i₂
    · exact ⟨ha, hb⟩
    · exact absurd (by rw [← hab, ha, he₁]) (hcomp₂ b hb).1
    · exact absurd (by rw [hab, hb, he₂]) (hcomp₁ a ha).1
    · have h1 := (hleft a ha).1 0
      rw [← (hcomp₁ a ha).2, hab, (hcomp₂ b hb).2] at h1
      exact absurd h1 ((hright b hb).1 0).not_gt
  · by_cases hk : k = i
    · exact .inl ⟨i₁, he₁.trans hk.symm⟩
    · rcases hall k hk with ⟨j, hj, hlj⟩ | ⟨j, hj, hlj⟩
      · exact .inl ⟨j, (l.injective (s := 0) (t := 0) (by rw [(hcomp₁ j hj).2, hlj])).1⟩
      · exact .inr ⟨j, (l.injective (s := 0) (t := 0) (by rw [(hcomp₂ j hj).2, hlj])).1⟩

end JonesUnknot
