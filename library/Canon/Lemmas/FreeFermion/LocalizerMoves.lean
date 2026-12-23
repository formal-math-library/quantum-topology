import Canon.Lemmas.FreeFermion.LocalizerPair
import Canon.Lemmas.FreeFermion.Split

/-!
# Deforming and padding pairs of localizers
-/

namespace FreeFermion

open Matrix
open scoped unitInterval

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {e : G.ι → ℤˣ}
  {Y : Set X} {n : Type} [Fintype n] [DecidableEq n] {N M : ℕ}

/-- A path of coefficients and shapes with invertible localizers joins the classes at its ends. -/
lemma cls_localizer_homotopy (R : Rep G n) {a a₀ : ℤ → X × I → Matrix n n ℂ}
    {w : X × I → Site M → Site M → ℝ} {δ : X × I → Site M → ℝ}
    (ha : IsCoef R (cylinderAct τ) e N a) (ha₀ : IsCoef R (cylinderAct τ) e N a₀)
    (heq : ∀ d, ∀ p ∈ Y ×ˢ Set.univ, a d p = a₀ d p) (hs : IsShape (cylinderAct τ) w δ)
    (hu : ∀ p, IsUnit (localizer a w δ p)) (hu₀ : ∀ p, IsUnit (localizer a₀ w δ p))
    (d₀ d₁ : Data (G.ext e) (extAct e τ) Y ((n × Site M) ⊕ (n × Site M)))
    (r₀ : d₀.rep = (R.onSites e M).double e) (r₁ : d₁.rep = (R.onSites e M).double e)
    (h₀ : ∀ x, d₀.H x = localizer a w δ (x, 0)) (k₀ : ∀ x, d₀.H₀ x = localizer a₀ w δ (x, 0))
    (h₁ : ∀ x, d₁.H x = localizer a w δ (x, 1)) (k₁ : ∀ x, d₁.H₀ x = localizer a₀ w δ (x, 1)) :
    Phases.cls d₀ = Phases.cls d₁ := by
  let P := localizerPair (Y := Y ×ˢ Set.univ) R e a a₀ w δ ha ha₀ heq hs hu hu₀
  have hact := extAct_cylinderAct e τ
  let P' : Data (G.ext e) (cylinderAct (extAct e τ)) (Y ×ˢ Set.univ)
      ((n × Site M) ⊕ (n × Site M)) :=
    ⟨P.rep, P.H, P.H₀, hact ▸ P.ham, hact ▸ P.ham₀, P.eqOn⟩
  have h := Phases.cls_homotopy P'
  convert h using 2
  · obtain ⟨R₀, A, B, hA, hB, hAB⟩ := d₀
    simp only at r₀ h₀ k₀
    subst r₀
    obtain rfl : A = _ := funext h₀
    obtain rfl : B = _ := funext k₀
    rfl
  · obtain ⟨R₁, A, B, hA, hB, hAB⟩ := d₁
    simp only at r₁ h₁ k₁
    subst r₁
    obtain rfl : A = _ := funext h₁
    obtain rfl : B = _ := funext k₁
    rfl

/-- Enlarging the window does not change the class, if the weights vanish outside the old one and
the shape restricts to the old shape. -/
lemma cls_localizer_padding {M' : ℕ} (hMM' : M ≤ M') (R : Rep G n) {a a₀ : ℤ → X → Matrix n n ℂ}
    {w : X → Site M → Site M → ℝ} {δ : X → Site M → ℝ}
    {w' : X → Site M' → Site M' → ℝ} {δ' : X → Site M' → ℝ}
    (hw : ∀ x i l i' l', i'.pos = i.pos → l'.pos = l.pos → w' x i' l' = w x i l)
    (hδ : ∀ x i i', i'.pos = i.pos → δ' x i' = δ x i)
    (hvan : ∀ x i l, ((M : ℤ) < |Site.pos i| ∨ (M : ℤ) < |Site.pos l|) → w' x i l = 0)
    (d : Data (G.ext e) (extAct e τ) Y ((n × Site M) ⊕ (n × Site M)))
    (d' : Data (G.ext e) (extAct e τ) Y ((n × Site M') ⊕ (n × Site M')))
    (r : d.rep = (R.onSites e M).double e) (r' : d'.rep = (R.onSites e M').double e)
    (hH : ∀ x, d.H x = localizer a w δ x) (hH₀ : ∀ x, d.H₀ x = localizer a₀ w δ x)
    (hH' : ∀ x, d'.H x = localizer a w' δ' x) (hH₀' : ∀ x, d'.H₀ x = localizer a₀ w' δ' x) :
    Phases.cls d' = Phases.cls d := by
  let inc : Site M → Site M' := fun i => ⟨i.pos, by
    have := Finset.mem_Icc.1 i.2
    exact Finset.mem_Icc.2 ⟨by simp only [Site.pos]; omega, by simp only [Site.pos]; omega⟩⟩
  have hinc : Function.Injective inc := fun i j h => Subtype.ext (congrArg (fun s => s.pos) h)
  let f : (n × Site M) ⊕ (n × Site M) → (n × Site M') ⊕ (n × Site M') :=
    Sum.map (Prod.map id inc) (Prod.map id inc)
  have hrange : ∀ s i, (Sum.inl (s, i) ∈ Set.range f ↔ |i.pos| ≤ M) ∧
      (Sum.inr (s, i) ∈ Set.range f ↔ |i.pos| ≤ M) := fun s i => by
    constructor <;> constructor
    all_goals
      first
      | (rintro ⟨(⟨s', j⟩ | ⟨s', j⟩), hj⟩ <;> simp [f] at hj
         obtain ⟨-, rfl⟩ := hj
         exact abs_le.2 (Finset.mem_Icc.1 j.2))
      | (intro hi
         first
         | exact ⟨Sum.inl (s, ⟨i.pos, Finset.mem_Icc.2 (abs_le.1 hi)⟩), rfl⟩
         | exact ⟨Sum.inr (s, ⟨i.pos, Finset.mem_Icc.2 (abs_le.1 hi)⟩), rfl⟩)
  have hloc : ∀ (a : ℤ → X → Matrix n n ℂ) x,
      IsSplit (Set.range f) (localizer a w' δ' x) := by
    intro a x p q hpq
    rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
      simp only [(hrange _ _).1, (hrange _ _).2] at hpq <;>
      simp only [localizer, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.neg_apply, locMat, posMat, of_apply, diagonal_apply,
        Prod.mk.injEq, neg_eq_zero, ite_eq_right_iff] <;>
      first
      | (rintro ⟨-, rfl⟩; exact absurd hpq (by tauto))
      | (by_cases hi : |i.pos| ≤ (M : ℤ)
         · simp [hvan x i j (Or.inr (not_le.1 (hpq.1 hi)))]
         · simp [hvan x i j (Or.inl (not_le.1 hi))])
  have hrep : ∀ i, IsSplit (Set.range f) (((R.onSites e M').double e).U i) := by
    intro g p q hpq
    cases g with
    | none =>
      rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
        simp only [(hrange _ _).1, (hrange _ _).2] at hpq <;>
        simp only [Rep.double, Option.elim, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
          one_apply, Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_eq_right_iff] <;>
        rintro ⟨-, rfl⟩ <;> exact absurd hpq (by tauto)
    | some g =>
      rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
        simp only [(hrange _ _).1, (hrange _ _).2] at hpq <;>
        simp only [Rep.double, Rep.onSites, Option.elim, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
          kroneckerMap_apply, siteMat, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_eq_right_iff] <;>
        rintro rfl <;>
        (have habs : |(siteAct (G.refl e g) i).pos| = |i.pos| := by
          rw [siteAct_pos, abs_mul]
          rcases Int.units_eq_one_or (G.refl e g) with h | h <;> simp [h]
         rw [habs] at hpq
         exact absurd hpq (by tauto))
  refine Phases.cls_of_injection d' d f
    ((Function.injective_id.prodMap hinc).sumMap (Function.injective_id.prodMap hinc))
    (fun i => r' ▸ hrep i) (fun x => hH' x ▸ hloc a x) (fun x => hH₀' x ▸ hloc a₀ x)
    (fun g => ?_) (fun x => ?_) (fun x => ?_) fun x p q hp hq => ?_
  · rw [r, r']
    ext p q
    cases g with
    | none =>
      rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
        simp [Rep.double, f, one_apply, hinc.eq_iff]
    | some g =>
      have hs : ∀ i j, (inc j = siteAct (G.refl e g) (inc i)) ↔ j = siteAct (G.refl e g) i :=
        fun i j => by
          rw [show siteAct (G.refl e g) (inc i) = inc (siteAct (G.refl e g) i) from Subtype.ext rfl,
            hinc.eq_iff]
      rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
        simp [Rep.double, Rep.onSites, f, siteMat, hs]
  · rw [hH, hH']
    have hw₀ : ∀ i l, w' x (inc i) (inc l) = w x i l := fun i l => hw x i l _ _ rfl rfl
    have hδ₀ : ∀ i, δ' x (inc i) = δ x i := fun i => hδ x i _ rfl
    ext p q
    rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
      simp [localizer, locMat, posMat, f, diagonal_apply, hinc.eq_iff, hw₀, hδ₀, inc, Site.pos]
  · rw [hH₀, hH₀']
    have hw₀ : ∀ i l, w' x (inc i) (inc l) = w x i l := fun i l => hw x i l _ _ rfl rfl
    have hδ₀ : ∀ i, δ' x (inc i) = δ x i := fun i => hδ x i _ rfl
    ext p q
    rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
      simp [localizer, locMat, posMat, f, diagonal_apply, hinc.eq_iff, hw₀, hδ₀, inc, Site.pos]
  · rw [hH', hH₀']
    rcases p with ⟨s, i⟩ | ⟨s, i⟩ <;> rcases q with ⟨t, j⟩ | ⟨t, j⟩ <;>
      simp only [(hrange _ _).1, (hrange _ _).2, not_le] at hp hq <;>
      simp [localizer, locMat, hvan x i j (Or.inl hp)]

end FreeFermion
