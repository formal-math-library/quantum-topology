/-
Relative framed links which respect two choices of directions of the framed points.
-/
import Canon.Lemmas.Skein.Relative.EitherWayModule
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# Links which respect two choices of directions

The same subset of a manifold can be a relative framed link for several choices of directions of
its framed points.  Then the rectangles of a parametrisation for the first directions become a
parametrisation for the second ones when some of them are turned over, and the same holds along a
whole family of links.

## Main results

* `FurtherNotions.LinkDirections.isRelLinkParam_turn`: rectangles turned over, for given directions.
* `FurtherNotions.LinkDirections.exists_turn`: a link which respects two choices of directions has
  parametrisations for both which differ by turning rectangles over.
* `FurtherNotions.LinkDirections.isRelFamily_turn`: the same along a family.
* `FurtherNotions.LinkDirections.relBandIsotopic_of_isRelLink`: an isotopy of links for one choice of
  directions is an isotopy for every other choice which one of its ends respects.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherNotions.LinkDirections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {δ δ' : Fin k → ℝ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The rectangle `α` runs from the interval `ξ i` to the interval `ξ i'`, with the directions
`δ`. -/
def Joins (ξ : Fin k → ℝ → W) (δ : Fin k → ℝ) (α : ℝ × ℝ → W) (i i' : Fin k) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, α (0, t) = ξ i (δ i * -t) ∧ α (1, t) = ξ i' (δ i' * t)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- A number of `[-1, 1]` times a sign lies in `[-1, 1]`. -/
theorem sign_mul_mem {e t : ℝ} (he : |e| = 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    e * t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 ht)

/-- The ends of a rectangle and the directions there are determined by the rectangle. -/
theorem Joins.eq (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1) (hδ' : ∀ i, |δ' i| = 1)
    {α : ℝ × ℝ → W} {i i' l l' : Fin k} (h : Joins ξ δ α i i') (h' : Joins ξ δ' α l l') :
    (l = i ∧ δ' i = δ i) ∧ l' = i' ∧ δ' i' = δ i' := by
  have ho : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨rfl, e0⟩ := hξ.2.2.1 l i _ (sign_mul_mem (hδ' l) hm) _ (sign_mul_mem (hδ i) hm)
    ((h' 1 ho).1.symm.trans (h 1 ho).1)
  obtain ⟨rfl, e1⟩ := hξ.2.2.1 l' i' _ (sign_mul_mem (hδ' l') ho) _ (sign_mul_mem (hδ i') ho)
    ((h' 1 ho).2.symm.trans (h 1 ho).2)
  exact ⟨⟨rfl, by linarith⟩, rfl, by linarith⟩

/-- **Rectangles turned over, for given directions.**  Let `(b, a)` parametrise a relative framed
link for the directions `δ` of the framed points.  If the directions `δ'` at the two ends of the
rectangle `a j` are those of `δ` times the sign `σ j`, then the rectangles `a j`, turned over where
`σ j` is `-1`, parametrise a relative framed link for the directions `δ'`. -/
theorem isRelLinkParam_turn (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) {σ : Fin m → ℝ}
    (hσ : ∀ j, |σ j| = 1)
    (hj : ∀ j i i', Joins ξ δ (a j) i i' → δ' i = σ j * δ i ∧ δ' i' = σ j * δ i') :
    IsRelLinkParam I N (fun i t => ξ i (δ' i * t)) b fun j p => a j (p.1, σ j * p.2) := by
  obtain ⟨ε, hε, h'⟩ := h.exists_turn hδ hσ
  obtain rfl : δ' = ε := by
    funext i
    obtain ⟨j, hji⟩ := h.2.2.2.2.2.2.2.2 i
    obtain ⟨i₀, i₁, hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨l₀, l₁, hl⟩ := h'.2.2.2.2.2.2.2.1 j
    have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hs := mul_self_eq_one_of_abs_eq_one (hσ j)
    have hturn : Joins ξ ε (fun p => a j (p.1, σ j * p.2)) l₀ l₁ := hl
    have hturn' : Joins ξ (fun i => σ j * δ i) (fun p => a j (p.1, σ j * p.2)) i₀ i₁ := by
      intro t ht
      have := hi (σ j * t) (sign_mul_mem (hσ j) ht)
      exact ⟨this.1.trans (congrArg _ (by ring)), this.2.trans (congrArg _ (by ring))⟩
    obtain ⟨⟨-, e0⟩, -, e1⟩ := hturn'.eq hξ (fun i => by rw [abs_mul, hσ, hδ, one_mul]) hε hturn
    obtain ⟨d0, d1⟩ := hj j i₀ i₁ hi
    rcases hji with hji | hji
    · have : i₀ = i := (hξ.2.2.1 _ _ _ (by simp) _ (by simp)
        ((hi 0 hz).1.symm.trans hji)).1
      subst this
      rw [d0, e0]
    · have : i₁ = i := (hξ.2.2.1 _ _ _ (by simp) _ (by simp)
        ((hi 0 hz).2.symm.trans hji)).1
      subst this
      rw [d1, e1]
  exact h'

/-- **A link which respects two choices of directions.**  If the set swept out by a parametrised
relative framed link for the directions `δ` is a relative framed link for the directions `δ'` as
well, then `δ'` is obtained from `δ` by changing the directions at the two ends of some of the
rectangles. -/
theorem exists_turn (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1) (hδ' : ∀ i, |δ' i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a)
    (h' : Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) (bandSet b ∪ arcSet a)) :
    ∃ σ : Fin m → ℝ, (∀ j, |σ j| = 1) ∧
      ∀ j i i', Joins ξ δ (a j) i i' → δ' i = σ j * δ i ∧ δ' i' = σ j * δ i' := by
  choose i₀ i₁ hi using h.2.2.2.2.2.2.2.1
  obtain ⟨n', m', b', a', hp, hL⟩ := h'
  refine ⟨fun j => δ' (i₀ j) * δ (i₀ j), fun j => by rw [abs_mul, hδ, hδ', one_mul],
    fun j i i' hj => ?_⟩
  obtain ⟨⟨e0, -⟩, e1, -⟩ := Joins.eq hξ hδ hδ hj (hi j)
  have key := h.mul_eq_mul_of_union_eq hξ hδ hδ' hp hL (hi j)
  have s := mul_self_eq_one_of_abs_eq_one (hδ (i₀ j))
  have s' := mul_self_eq_one_of_abs_eq_one (hδ' (i₀ j))
  subst e0 e1
  constructor
  · linear_combination -δ' (i₀ j) * s
  · linear_combination -δ' (i₁ j) * s' - δ' (i₀ j) * key

/-- The directions which a parametrised relative framed link respects are determined by its
rectangles. -/
theorem eq_of_isRelLinkParam (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1)
    (hδ' : ∀ i, |δ' i| = 1) {n' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a)
    (h' : IsRelLinkParam I N (fun i t => ξ i (δ' i * t)) b' a) : δ' = δ := by
  funext i
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, hji⟩ := h.2.2.2.2.2.2.2.2 i
  obtain ⟨i₀, i₁, hi⟩ := h.2.2.2.2.2.2.2.1 j
  obtain ⟨l₀, l₁, hl⟩ := h'.2.2.2.2.2.2.2.1 j
  obtain ⟨⟨-, e0⟩, -, e1⟩ := Joins.eq hξ hδ hδ' hi hl
  rcases hji with hji | hji
  · have : i₀ = i := (hξ.2.2.1 _ _ _ (by simp) _ (by simp) ((hi 0 hz).1.symm.trans hji)).1
    rwa [← this]
  · have : i₁ = i := (hξ.2.2.1 _ _ _ (by simp) _ (by simp) ((hi 0 hz).2.symm.trans hji)).1
    rwa [← this]

/-- **Rectangles turned over along a family.**  Let `(b, a)` be a family of relative framed links
for the directions `δ`.  If the rectangles, some of them turned over, parametrise a relative framed
link for the directions `δ'` at one time, then they do so at all times. -/
theorem isRelFamily_turn (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1)
    (hδ' : ∀ i, |δ' i| = 1) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (h : IsRelFamily I N (fun i t => ξ i (δ i * t)) b a) {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h' : IsRelLinkParam I N (fun i t => ξ i (δ' i * t)) (b u₀)
      fun j p => a u₀ j (p.1, σ j * p.2)) :
    IsRelFamily I N (fun i t => ξ i (δ' i * t)) b fun u j p => a u j (p.1, σ j * p.2) := by
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1, σ j * q.2.2) : ℝ × ℝ × ℝ))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    fun j q hq => ⟨mem_univ _, hq.2.1, sign_mul_mem (hσ j) hq.2.2⟩
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => a q.1 j (q.2.1, σ j * q.2.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun j =>
    (h.2.1 j).comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn (hmaps j)
  obtain ⟨ε, hε, hfam⟩ := exists_sign_forall_isRelLinkParam hξ
    (b := b) (a := fun u j p => a u j (p.1, σ j * p.2))
    (fun j p hp => (hsm j).continuousOn.comp (f := fun u : ℝ => ((u, p) : ℝ × ℝ × ℝ))
      (by fun_prop) fun u _ => ⟨mem_univ _, hp⟩)
    fun u hu => (h.2.2 u hu).exists_turn hδ hσ
  obtain rfl := eq_of_isRelLinkParam hξ hδ' hε h' (hfam u₀ hu₀)
  exact ⟨h.1, hsm, hfam⟩

/-- **Isotopies and directions.**  An isotopy of relative framed links for the directions `δ` is an
isotopy for all directions `δ'` which the first of the two links respects. -/
theorem relBandIsotopic_of_isRelLink (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1)
    (hδ' : ∀ i, |δ' i| = 1) {L L' : Set W}
    (h : Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L L')
    (hL : Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) L) :
    Directed.RelBandIsotopic I N (fun i t => ξ i (δ' i * t)) L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨σ, hσ, hj⟩ := exists_turn hξ hδ hδ' (hp 0 h0) hL
  have key := (isRelFamily_turn hξ hδ hδ' ⟨hb, ha, hp⟩ hσ h0
    (isRelLinkParam_turn hξ hδ (hp 0 h0) hσ hj)).relBandIsotopic
  rwa [arcSet_turn _ hσ, arcSet_turn _ hσ] at key

end FurtherNotions.LinkDirections
