/-
The value of Roger and Yang at a curve without crossings.
-/
import Canon.Lemmas.FurtherTheory.Proofs.RogerYang.CurlingValue

/-!
# The sign of a curve without crossings

Roger and Yang send a generalized curve `α` of a punctured surface to `(-1) ^ c(α) λ(α)`, where
`c(α)` is the curling number and `λ(α)` the product of the lambda lengths of the arcs of `α` and of
`2 cosh (ℓ / 2)` for its closed curves of length `ℓ`.  For a curve without crossings this is the
product of the generalized traces of its components.

## Main results

* `FurtherTheory.RogerYang.classicalValue_eq_neg_one_pow_mul`: the value of a curve without
  crossings.
-/

open scoped Manifold ContDiff MatrixGroups
open Set Teichmuller Skein Skein.FrameSign Skein.RogerYang
open Skein.KRel Skein.RogerYang.Classical Published2.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The shadow of a crossingless link is generic: it has no double points off the punctures. -/
theorem isGeneric_of_isCrossingless {V : Set Sbar} {γ : Multicurve V} {L : Link V}
    {c : Fin γ.n → ℝ × ℝ → Sbar × ℝ} {a : Fin γ.m → ℝ × ℝ → Sbar × ℝ} (hL : L.IsCrossingless c a)
    (hc : ∀ i s, (c i (s, 0)).1 = γ.curve (.inl i) s)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (a i (t, 0)).1 = γ.curve (.inr i) t) :
    IsGeneric V γ.curve := by
  obtain ⟨⟨⟨-, -, -, hb, -⟩, -, -, -, hr, -, -, -, hd⟩, -, -, -, hx⟩ := hL
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hR {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ bandRect := ⟨ht, by norm_num⟩
  have key : ∀ κ κ', ∀ t ∈ coreDom (n := γ.n) (m := γ.m) κ,
      ∀ t' ∈ coreDom (n := γ.n) (m := γ.m) κ', γ.curve κ t = γ.curve κ' t' → γ.curve κ t ∉ V →
        SameParam κ κ' t t' := by
    rintro (i | i) (j | j) t ht t' ht' e hV
    · have h1 := hx _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)) _ (.inl (mem_iUnion.2 ⟨j, t', rfl⟩))
        (by rw [hc, hc, e]) (by rwa [hc])
      obtain ⟨rfl, -, z, hz⟩ := hb _ _ _ _ _ _ h0 h0 h1
      exact ⟨rfl, .inr ⟨rfl, z, hz⟩⟩
    · have h1 := hx _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)) _ (.inr (mem_iUnion.2 ⟨j, t', ht', rfl⟩))
        (by rw [hc, ha j t' ht', e]) (by rwa [hc])
      exact (disjoint_left.1 hd ⟨i, t, 0, h0, rfl⟩
        (mem_iUnion.2 ⟨j, _, hR ht', h1.symm⟩)).elim
    · have h1 := hx _ (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) _ (.inl (mem_iUnion.2 ⟨j, t', rfl⟩))
        (by rw [hc, ha i t ht, e]) (by rwa [ha i t ht])
      exact (disjoint_left.1 hd ⟨j, t', 0, h0, rfl⟩
        (mem_iUnion.2 ⟨i, _, hR ht, h1⟩)).elim
    · have h1 := hx _ (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)) _
        (.inr (mem_iUnion.2 ⟨j, t', ht', rfl⟩)) (by rw [ha i t ht, ha j t' ht', e])
        (by rwa [ha i t ht])
      obtain ⟨rfl, h2⟩ := hr _ _ _ (hR ht) _ (hR ht') h1
      exact ⟨rfl, .inl (Prod.ext_iff.1 h2).1⟩
  refine ⟨?_, fun κ κ' t ht t' ht' e h hV => (h (key κ κ' t ht t' ht' e hV)).elim,
    fun κ κ' t ht t' ht' e h hV => (h (key κ κ' t ht t' ht' e hV)).elim⟩
  refine finite_empty.subset ?_
  rintro _ ⟨hV, κ, κ', t, ht, t', ht', rfl, e, h⟩
  exact (h (key κ κ' t ht t' ht' e.symm hV)).elim

/-- **The value of a curve without crossings** is `(-1) ^ c(γ) λ(γ)` as in the source: here `c(γ)`
is the curling number, and `λ(γ)` is the product of the numbers `2 cosh (ℓ / 2)` for the closed
curves of length `ℓ` and of the lambda lengths of the arcs. -/
theorem classicalValue_eq_neg_one_pow_mul {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
    {genus n : ℕ} (o : Manifold.Orientation (𝓡 2) Sbar) (hS : Surface.IsPuncturedSurface ι genus n)
    (hn : 1 ≤ n) (x : DecoratedSpace ι) {γ : Multicurve (range ι)ᶜ} {L : Link (range ι)ᶜ}
    {c : Fin γ.n → ℝ × ℝ → Sbar × ℝ} {a : Fin γ.m → ℝ × ℝ → Sbar × ℝ} (hL : L.IsCrossingless c a)
    (hc : ∀ i s, (c i (s, 0)).1 = γ.curve (.inl i) s)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (a i (t, 0)).1 = γ.curve (.inr i) t)
    {f : Fin γ.n → C(Circle, S)}
    (hf : ∀ i (s : ℝ), ι (f i (Circle.exp (2 * Real.pi * s))) = γ.curve (.inl i) s)
    {r : Fin γ.m → ℝ} (hr : ∀ i, HasLambdaLength x (γ.curve (.inr i)) (r i)) :
    classicalValue x c a = (-1) ^ γ.curlingNumber ι *
      (((∏ i, 2 * Real.cosh (FiniteAreaSpace.lengthFunction (f i) x.forget / 2)) * ∏ i, r i : ℝ) :
        ℂ) := by
  have hι := hS.2.1
  have : T2Space S := hι.isEmbedding.t2Space
  have hγ := isGeneric_of_isCrossingless hL hc ha
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, -, hD, hΨ, hΓ, ⟨E₀⟩⟩ :=
    exists_pointModels o hS hn x
  obtain ⟨E, hE⟩ := exists_areSigned hι.isEmbedding hS.2.2.1 hj hN hinj htr hD hΨ hΓ E₀
  have h1 (i) := hγ.knotValue_eq_neg_one_pow_mul hD hΨ hΓ hι hτ hN hx γ.isShadow hL.1
    (fun s t ht => (hL.2.2.1 i s t ht).trans (hc i s)) (hf i)
  have h2 (i) := hγ.arcBandValue_eq γ.isShadow hS hΓ hinj htr hx hE (IsLinkParam.single_rect hL.1 i)
    (fun q hq => (hL.2.2.2.1 i q hq).trans (ha i _ hq.1)) (hr i)
  rw [classicalValue, Finset.prod_congr rfl fun i _ =>
      (knotValue_eq_loopValue hΓ hι.isEmbedding hτ hN hx hL i).symm.trans (h1 i),
    Finset.prod_congr rfl fun i _ => (arcBandValue_eq_arcValue_of_nonneg hS hΓ hx hinj htr hL i
      (hE.nonneg_of_isCrossingless hι.isEmbedding hS.2.2.1 hΓ hinj htr hL i)).symm.trans (h2 i),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Multicurve.curlingNumber, pow_add]
  push_cast
  ring

end FurtherTheory.RogerYang
