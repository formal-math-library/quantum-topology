/-
Relations between webs by foams that stay invertible at every change of coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesBijection
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingRelation

/-!
# Unimodular relations

A relation between a web and shifted webs by decorated foams is unimodular when the stacks of
their colour matrices have no kernel for coefficients in any domain.  It then gives a relation over
the rational numbers, so it moves dual families, and it moves integral splittings.  Two webs with
foams both ways that match the colourings by invertible weights have such a relation when their
colourings can be filled.

* `GlFoam.HasUnimodularRelation`: the relation.
* `GlFoam.HasUnimodularRelation.hasFoamRelation`: over the rational numbers.
* `GlFoam.HasUnimodularRelation.hasIntegralSplitting`,
  `GlFoam.HasUnimodularRelation.hasIntegralSplitting_summand`: moving splittings.
* `GlFoam.MatchesColourings`: foams that match colourings, with
  `GlFoam.MatchesColourings.hasDualFamilies_iff` and
  `GlFoam.MatchesColourings.hasIntegralSplitting_iff`.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ}

/-- The web is related to the shifted webs by decorated foams of opposite degrees whose stacked
colour matrices have no kernel over the rational functions of any domain of coefficients, and the
evaluations add up. -/
def HasUnimodularRelation (N : ℕ) (Γ : PlaneWeb) {ι : Type} [Fintype ι] (Γs : ι → PlaneWeb)
    (s : ι → ℤ) : Prop :=
  Γ.moyEvaluation N = ∑ l, LaurentPolynomial.T (s l) * (Γs l).moyEvaluation N ∧
    ∃ (f : ∀ l, FoamBetween (Γs l) Γ) (g : ∀ l, FoamBetween Γ (Γs l)),
      (∀ l, (f l).toDecoratedFoam.IsHomogeneous) ∧ (∀ l, (g l).toDecoratedFoam.IsHomogeneous) ∧
      (∀ l, (f l).toDecoratedFoam.degree N = s l) ∧
      (∀ l, (g l).toDecoratedFoam.degree N = -s l) ∧
      ∀ (k : Type) [CommRing k] [IsDomain k] (L : Type) [Field L]
        (h : MvPolynomial (Fin N) k →+* L), Function.Injective h →
        ∀ x : (Fin Γ.numEdges → Finset (Fin N)) → L, (∀ γ', ¬ Γ.IsColouring γ' → x γ' = 0) →
          ((∀ l γ, (Γs l).IsColouring γ →
              ∑ γ', specialValue (coefficientHom h) (colourMatrix N (f l) γ γ') * x γ' = 0) →
            x = 0) ∧
          ((∀ l γ', (Γs l).IsColouring γ' →
              ∑ γ, x γ * specialValue (coefficientHom h) (colourMatrix N (g l) γ γ') = 0) →
            x = 0)

variable {Γ : PlaneWeb} {ι : Type} [Fintype ι] {Γs : ι → PlaneWeb} {s : ι → ℤ}

/-- A unimodular relation is a relation over the rational numbers. -/
theorem HasUnimodularRelation.hasFoamRelation (h : HasUnimodularRelation N Γ Γs s) :
    HasFoamRelation N Γ Γs s := by
  obtain ⟨hmoy, f, g, hf, hg, hfd, hgd, hk⟩ := h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
  refine HasFoamRelation.of_foams hmoy f g hf hg hfd hgd (fun x hx he => ?_) fun x hx he => ?_
  · exact (hk ℤ (RatFunInt N) _ hinj x hx).1 fun l γ hγ => by
      simpa only [specialValue_coefficientHom_algebraMap] using he l γ hγ
  · exact (hk ℤ (RatFunInt N) _ hinj x hx).2 fun l γ hγ => by
      simpa only [specialValue_coefficientHom_algebraMap] using he l γ hγ

/-- A vector over the colourings, extended by zero. -/
theorem exists_extension {L : Type*} [Zero L] (x : {γ // γ ∈ Γ.colourings N} → L) :
    ∃ y : (Fin Γ.numEdges → Finset (Fin N)) → L, (∀ γ, ¬ Γ.IsColouring γ → y γ = 0) ∧
      ∀ γ : {γ // γ ∈ Γ.colourings N}, y γ.1 = x γ := by
  classical
  exact ⟨fun γ => if h : γ ∈ Γ.colourings N then x ⟨γ, h⟩ else 0,
    fun γ h => dif_neg fun h' => h (Finset.mem_filter.1 h').2, fun γ => dif_pos γ.2⟩

/-- **Splittings of the shifted webs give one of the web, and back.** -/
theorem HasUnimodularRelation.hasIntegralSplitting_and (h : HasUnimodularRelation N Γ Γs s) :
    ((∀ l, HasIntegralSplitting N (Γs l)) → HasIntegralSplitting N Γ) ∧
      (HasIntegralSplitting N Γ → ∀ l, HasIntegralSplitting N (Γs l)) := by
  classical
  obtain ⟨hmoy, f, g, hf, hg, hfd, hgd, hk⟩ := h
  let F := fun l => Matrix.of fun (γ : {γ // γ ∈ (Γs l).colourings N})
    (γ' : {γ // γ ∈ Γ.colourings N}) => colourMatrix N (f l) γ.1 γ'.1
  let G := fun l => Matrix.of fun (γ : {γ // γ ∈ Γ.colourings N})
    (γ' : {γ // γ ∈ (Γs l).colourings N}) => colourMatrix N (g l) γ.1 γ'.1
  have hF : ∀ l, F l ∈ matrixPart N (Γs l) Γ (s l) := fun l =>
    hfd l ▸ colourMatrix_mem_matrixPart (hf l)
  have hG : ∀ l, G l ∈ matrixPart N Γ (Γs l) (-s l) := fun l =>
    hgd l ▸ colourMatrix_mem_matrixPart (hg l)
  have hker : ∀ (p : ℕ) [Fact p.Prime] (x : {γ // γ ∈ Γ.colourings N} →
      FractionRing (MvPolynomial (Fin N) (ZMod p))),
      ((∀ l, Matrix.mulVec ((F l).map (specialValue (modPrimeHom N p))) x = 0) → x = 0) ∧
      ((∀ l, Matrix.vecMul x ((G l).map (specialValue (modPrimeHom N p))) = 0) → x = 0) := by
    intro p _ x
    obtain ⟨y, hy, hyx⟩ := exists_extension x
    obtain ⟨h₁, h₂⟩ := hk (ZMod p) (FractionRing (MvPolynomial (Fin N) (ZMod p))) _
      (IsFractionRing.injective _ _) y hy
    constructor <;> intro hx <;> funext γ
    · rw [← hyx γ, h₁ fun l γ' hγ' => ?_]
      · rfl
      rw [sum_labelling_eq_sum_colourings _ fun z hz => by rw [hy z hz, mul_zero]]
      simp only [hyx]
      exact congrFun (hx l) ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
    · rw [← hyx γ, h₂ fun l γ' hγ' => ?_]
      · rfl
      rw [sum_labelling_eq_sum_colourings _ fun z hz => by rw [hy z hz, zero_mul]]
      simp only [hyx]
      exact congrFun (hx l) ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
  exact ⟨HasIntegralSplitting.of_relation F G hF hG (card_sigma_colourings hmoy)
      (fun p _ x => (hker p x).1) (fun p _ x => (hker p x).2),
    HasIntegralSplitting.of_relation_summand F G hF hG (card_sigma_colourings hmoy)
      (fun p _ x => (hker p x).1) (fun p _ x => (hker p x).2)⟩

/-- Splittings of the shifted webs give one of the web. -/
theorem HasUnimodularRelation.hasIntegralSplitting (h : HasUnimodularRelation N Γ Γs s)
    (hs : ∀ l, HasIntegralSplitting N (Γs l)) : HasIntegralSplitting N Γ :=
  h.hasIntegralSplitting_and.1 hs

/-- A splitting of the web gives one of each shifted web. -/
theorem HasUnimodularRelation.hasIntegralSplitting_summand (h : HasUnimodularRelation N Γ Γs s)
    (hΓ : HasIntegralSplitting N Γ) (l : ι) : HasIntegralSplitting N (Γs l) :=
  h.hasIntegralSplitting_and.2 hΓ l

/-- Foams both ways between two webs that induce exactly the pairs of corresponding colourings,
with a shift of the evaluation and, where these can be filled, opposite degrees and weights that
are invertible at every change of coefficients. -/
structure MatchesColourings {Γ Γ' : PlaneWeb} (f : FoamBetween Γ Γ') (g : FoamBetween Γ' Γ)
    (s : ℤ) (e : {γ // Γ.IsColouring (N := N) γ} ≃ {γ' // Γ'.IsColouring (N := N) γ'}) : Prop where
  /-- The evaluations differ by the shift. -/
  moyEvaluation_eq : Γ'.moyEvaluation N = LaurentPolynomial.T s * Γ.moyEvaluation N
  /-- The decorations upwards are homogeneous. -/
  isHomogeneous_left : f.toDecoratedFoam.IsHomogeneous
  /-- The decorations back are homogeneous. -/
  isHomogeneous_right : g.toDecoratedFoam.IsHomogeneous
  /-- The degrees are opposite. -/
  degree_eq : ∀ γ, IsFillable γ.1 → IsFillable (e γ).1 →
    f.toDecoratedFoam.degree N = s ∧ g.toDecoratedFoam.degree N = -s
  /-- Upwards a colouring induces the matched pair. -/
  exists_left : ∀ γ, ∃ c : Colouring N f.toFoam,
    f.bottomPigments c = γ.1 ∧ f.topPigments c = (e γ).1
  /-- Back a colouring induces the matched pair. -/
  exists_right : ∀ γ, ∃ c : Colouring N g.toFoam,
    g.bottomPigments c = (e γ).1 ∧ g.topPigments c = γ.1
  /-- Upwards no other pairs are induced. -/
  eq_zero_left : ∀ γ γ', γ' ≠ e γ → colourMatrix N f γ.1 γ'.1 = 0
  /-- Back no other pairs are induced. -/
  eq_zero_right : ∀ γ γ', γ' ≠ e γ → colourMatrix N g γ'.1 γ.1 = 0
  /-- The weights are invertible. -/
  isSpecialUnit : ∀ γ, IsFillable γ.1 → IsFillable (e γ).1 →
    ∀ (L : Type) [Field L] (h : MvPolynomial (Fin N) ℤ →+* L),
      (Function.Injective fun i : Fin N => h (MvPolynomial.X i)) →
        IsSpecialUnit h (colourMatrix N f γ.1 (e γ).1) ∧
          IsSpecialUnit h (colourMatrix N g (e γ).1 γ.1)

namespace MatchesColourings

variable {Γ Γ' : PlaneWeb} {f : FoamBetween Γ Γ'} {g : FoamBetween Γ' Γ} {s : ℤ}
  {e : {γ // Γ.IsColouring (N := N) γ} ≃ {γ' // Γ'.IsColouring (N := N) γ'}}

/-- All colourings of both webs can be filled if those of one can. -/
theorem isFillable (h : MatchesColourings f g s e)
    (hfill : (∀ γ, Γ.IsColouring (N := N) γ → IsFillable γ) ∨
      ∀ γ', Γ'.IsColouring (N := N) γ' → IsFillable γ') (γ) :
    IsFillable γ.1 ∧ IsFillable (e γ).1 := by
  obtain ⟨c, hb, ht⟩ := h.exists_left γ
  obtain ⟨c', hb', ht'⟩ := h.exists_right γ
  rcases hfill with hfill | hfill
  · refine ⟨hfill _ γ.2, ?_⟩
    rw [← ht]
    exact IsFillable.of_foams f g c c' (ht.trans hb'.symm) (hb ▸ hfill _ γ.2) (ht' ▸ hfill _ γ.2)
  · refine ⟨?_, hfill _ (e γ).2⟩
    rw [← ht']
    exact IsFillable.of_foams g f c' c (ht'.trans hb.symm) (hb' ▸ hfill _ (e γ).2)
      (ht ▸ hfill _ (e γ).2)

/-- Matched webs with fillable colourings have a unimodular relation. -/
theorem hasUnimodularRelation (h : MatchesColourings f g s e)
    (γ₀ : {γ // Γ.IsColouring (N := N) γ})
    (hfill : ∀ γ, IsFillable γ.1 ∧ IsFillable (e γ).1) :
    HasUnimodularRelation N Γ' (fun _ : Unit => Γ) fun _ => s := by
  classical
  obtain ⟨hfd, hgd⟩ := h.degree_eq γ₀ (hfill _).1 (hfill _).2
  refine ⟨by simpa using h.moyEvaluation_eq, fun _ => f, fun _ => g,
    fun _ => h.isHomogeneous_left, fun _ => h.isHomogeneous_right, fun _ => hfd, fun _ => hgd,
    fun k _ _ L _ φ hφ x hx₀ => ?_⟩
  have hX := injective_coefficientHom_X hφ
  have hz : specialValue (coefficientHom φ) (0 : RatFunInt N) = 0 :=
    (specialiseHom (coefficientHom φ)).map_zero
  constructor <;> intro hx <;> funext γ' <;>
    (by_cases hγ' : Γ'.IsColouring γ'; swap; · exact hx₀ γ' hγ') <;>
    obtain ⟨γ, hγ⟩ := e.surjective ⟨γ', hγ'⟩ <;>
    obtain rfl : (e γ).1 = γ' := congrArg Subtype.val hγ <;>
    have hu := h.isSpecialUnit γ (hfill γ).1 (hfill γ).2 L _ hX <;>
    have h₁ := hx () γ.1 γ.2
  · rw [Finset.sum_eq_single (e γ).1 (fun z _ hne => ?_) fun hn => absurd (Finset.mem_univ _) hn]
      at h₁
    · exact (mul_eq_zero.1 h₁).resolve_left hu.1.2
    · by_cases hzc : Γ'.IsColouring z
      · rw [h.eq_zero_left γ ⟨z, hzc⟩ fun he => hne (congrArg Subtype.val he), hz, zero_mul]
      · rw [hx₀ z hzc, mul_zero]
  · rw [Finset.sum_eq_single (e γ).1 (fun z _ hne => ?_) fun hn => absurd (Finset.mem_univ _) hn]
      at h₁
    · exact (mul_eq_zero.1 h₁).resolve_right hu.2.2
    · by_cases hzc : Γ'.IsColouring z
      · rw [h.eq_zero_right γ ⟨z, hzc⟩ fun he => hne (congrArg Subtype.val he), hz, mul_zero]
      · rw [hx₀ z hzc, zero_mul]

/-- **Matched webs have dual families together.** -/
theorem hasDualFamilies_iff (h : MatchesColourings f g s e) :
    HasDualFamilies N Γ ↔ HasDualFamilies N Γ' := by
  by_cases hne : Nonempty {γ // Γ.IsColouring (N := N) γ}
  · constructor <;> intro hd
    · exact (h.hasUnimodularRelation hne.some
        (h.isFillable (Or.inl fun _ => hd.isFillable))).hasFoamRelation.hasDualFamilies_iff.2 hd
    · exact (h.hasUnimodularRelation hne.some
        (h.isFillable (Or.inr fun _ => hd.isFillable))).hasFoamRelation.hasDualFamilies_iff.1 hd
  · exact iff_of_true (hasDualFamilies_of_isEmpty fun γ hγ => hne ⟨⟨γ, hγ⟩⟩)
      (hasDualFamilies_of_isEmpty fun γ' hγ' => hne ⟨e.symm ⟨γ', hγ'⟩⟩)

/-- **Matched webs have integral splittings together.** -/
theorem hasIntegralSplitting_iff (h : MatchesColourings f g s e) :
    HasIntegralSplitting N Γ ↔ HasIntegralSplitting N Γ' := by
  by_cases hne : Nonempty {γ // Γ.IsColouring (N := N) γ}
  · constructor <;> intro hd
    · exact (h.hasUnimodularRelation hne.some
        (h.isFillable (Or.inl fun _ => hd.isFillable))).hasIntegralSplitting fun _ => hd
    · exact (h.hasUnimodularRelation hne.some
        (h.isFillable (Or.inr fun _ => hd.isFillable))).hasIntegralSplitting_summand hd ()
  · exact iff_of_true (HasIntegralSplitting.of_isEmpty fun γ hγ => hne ⟨⟨γ, hγ⟩⟩)
      (HasIntegralSplitting.of_isEmpty fun γ' hγ' => hne ⟨e.symm ⟨γ', hγ'⟩⟩)

end MatchesColourings

end GlFoam
