/-
Bubbles on the left of downward strands, moved to the right.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.DownGen
import Canon.Lemmas.KacMoody.Canonical.Span.RightIdeal

/-!
# Bubbles between downward strands

* `KacMoody.Spanning.IsDownModPos`: an endomorphism of a word of letters `F` that is a bent
  arrow of `B` up to the ideal of the positive degrees of the rightmost region.
* `KacMoody.Spanning.exists_actsOn_bubAt`: by the bubble slide every bubble between the letters
  of the word acts by such an endomorphism.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

variable [HasCoreRel α Q R] (C : QuantumGroup.CartanDatum I) (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hα : ∀ i j, h i (α j) = C.cartan i j)

variable (h) in
/-- An endomorphism of `F_(x.reverse)` is a bent arrow of `B` up to the ideal of the positive
degrees of the rightmost region. -/
def IsDownModPos (a : X) (x : List I)
    (τ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (Fword x).reverse (Fword x).reverse) : Prop :=
  ∃ t, τ - downHom hQ0 hQs a x x t ∈
    Hom₂.rightIdeal (Gen.deg C h (leftDeg C h)) R a (Fword x).reverse (Fword x).reverse

/-- A sum of bent arrows up to the ideal is one. -/
theorem IsDownModPos.add {a : X} {x : List I}
    {τ τ' : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (Fword x).reverse (Fword x).reverse} (h₁ : IsDownModPos h C hQ0 hQs a x τ)
    (h₂ : IsDownModPos h C hQ0 hQs a x τ') : IsDownModPos h C hQ0 hQs a x (τ + τ') := by
  obtain ⟨t, ht⟩ := h₁
  obtain ⟨t', ht'⟩ := h₂
  refine ⟨t + t', ?_⟩
  rw [map_add, add_sub_add_comm]
  exact add_mem ht ht'

/-- A multiple of the identity is a bent arrow. -/
theorem isDownModPos_smul_one [HasLeftRel α h Q c R] (a : X) (x : List I) (r : k) :
    IsDownModPos h C hQ0 hQs a x (r • Hom₂.one (act := act α) (reg := Gen.reg leftReg)
      (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) R a (Fword x).reverse) := by
  refine ⟨r • Hom₂.one _ () x, ?_⟩
  rw [map_smul, downHom_one (h := h) (c := c), sub_self]
  exact zero_mem _

include hα in
/-- A composite of bent arrows up to the ideal is one. -/
theorem IsDownModPos.comp [HasLeftRel α h Q c R] {a : X} {x : List I}
    {τ τ' : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
      (Fword x).reverse (Fword x).reverse} (h₁ : IsDownModPos h C hQ0 hQs a x τ)
    (h₂ : IsDownModPos h C hQ0 hQs a x τ') :
    IsDownModPos h C hQ0 hQs a x (Hom₂.comp τ τ') := by
  obtain ⟨t, ht⟩ := h₁
  obtain ⟨t', ht'⟩ := h₂
  refine ⟨Hom₂.comp t' t, ?_⟩
  rw [downHom_comp (h := h) (c := c) hQ0 hQs C hα]
  have e : Hom₂.comp τ τ' - Hom₂.comp (downHom (α := α) (R := R) hQ0 hQs a x x t)
      (downHom hQ0 hQs a x x t') =
      Hom₂.comp (τ - downHom hQ0 hQs a x x t) τ' +
        Hom₂.comp (downHom hQ0 hQs a x x t) (τ' - downHom hQ0 hQs a x x t') := by
    rw [sub_eq_add_neg τ, sub_eq_add_neg τ', Hom₂.add_comp, Hom₂.comp_add,
      ← neg_one_smul k (downHom (α := α) (R := R) hQ0 hQs a x x t),
      ← neg_one_smul k (downHom (α := α) (R := R) hQ0 hQs a x x t'), Hom₂.smul_comp,
      Hom₂.comp_smul]
    simp only [neg_one_smul]
    abel
  rw [e]
  exact add_mem (Hom₂.comp_mem_rightIdeal ht _) (Hom₂.comp_mem_rightIdeal' _ ht')

/-- A bubble at the far right of the word acts by a scalar or by an element of the ideal. -/
theorem exists_actsOn_bubble_right [HasLeftRel α h Q c R] (a : X) (x : List I) {i : I}
    {B : Module.End k (UFam k α R a)} (hB : B ∈ bubAt k α R a (Fword x) i []) :
    ∃ τ, ActsOn B (Fword x).reverse (Fword x).reverse τ ∧ IsDownModPos h C hQ0 hQs a x τ := by
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have key : ∀ (m : PreCell k (Letter I) (Gen I X (LeftGen I X))) (n : ℤ)
      (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a [] []),
      0 < n → m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n →
      B = rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (whisk k (Fword x).reverse [] m) →
      (∀ g, PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) R a (Fword x).reverse (B g) = B g) →
      ∃ τ, ActsOn B (Fword x).reverse (Fword x).reverse τ ∧
        IsDownModPos h C hQ0 hQs a x τ := by
    intro m n hm hn hmn hBm hproj
    refine ⟨Hom₂.rightAct (Fword x).reverse (Hom₂.mk R m hm),
      actsOn_of_rep _ hBm hproj, ⟨0, ?_⟩⟩
    have h1 := Hom₂.rightAct_comp_mem_rightIdeal (x := (Fword x).reverse) hn
      (Hom₂.mk_mem_degree (R := R) hm hmn)
      (Hom₂.one (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
        (cod := Gen.cod leftCod) R a (Fword x).reverse)
    rwa [Hom₂.comp_one, ← sub_zero (Hom₂.rightAct _ _),
      ← map_zero (downHom (α := α) (R := R) hQ0 hQs a x x)] at h1
  have scal : ∀ r : k, B = algebraMap k (Module.End k (UFam k α R a)) r * P a (Fword x) [] →
      ∃ τ, ActsOn B (Fword x).reverse (Fword x).reverse τ ∧
        IsDownModPos h C hQ0 hQs a x τ := by
    intro r hr
    refine ⟨_, ?_, isDownModPos_smul_one (c := c) C hQ0 hQs a x r⟩
    rw [hr, Algebra.algebraMap_eq_smul_one, smul_one_mul, P, List.append_nil]
    exact (actsOn_wordProj _).smul r
  obtain ⟨m, rfl | rfl⟩ := hB
  · rcases lt_trichotomy (1 - h i a + (m : ℤ)) 0 with hlt | heq | hgt
    · refine scal 0 (LinearMap.ext fun g => ?_)
      rw [ZbubCW_of_lt a _ i [] (by rw [wordAct_nil]; omega), map_zero, zero_mul]
      rfl
    · refine scal (c a i) (LinearMap.ext fun g => ?_)
      rw [ZbubCW_of_eq a _ i [] (by rw [wordAct_nil]; omega)]
      rfl
    · refine key (bubbleCW k α a i m) _ (bubbleCW_mem_cells a i m) (by positivity)
        (bubbleCW_mem_homogeneousPart a i m) ?_ fun g => ?_
      · rw [rep_whisk_bubbleCW k α a a _ _ _ _ rfl, List.reverse_reverse]
      · simpa [P] using (isSpanOp_bubCW (α := α) (R := R) a i m).proj (Fword x) [] g
  · rcases lt_trichotomy (1 + h i a + (m : ℤ)) 0 with hlt | heq | hgt
    · refine scal 0 (LinearMap.ext fun g => ?_)
      rw [ZbubCCW_of_lt a _ i [] (by rw [wordAct_nil]; omega), map_zero, zero_mul]
      rfl
    · refine scal ((c a i)⁻¹ : kˣ) (LinearMap.ext fun g => ?_)
      rw [ZbubCCW_of_eq a _ i [] (by rw [wordAct_nil]; omega)]
      rfl
    · refine key (bubbleCCW k α a i m) _ (bubbleCCW_mem_cells a i m) (by positivity)
        (bubbleCCW_mem_homogeneousPart a i m) ?_ fun g => ?_
      · rw [rep_whisk_bubbleCCW k α a a _ _ _ _ rfl, List.reverse_reverse]
      · simpa [P] using (isSpanOp_bubCCW (α := α) (R := R) a i m).proj (Fword x) [] g

include hα in
/-- By the bubble slide every bubble between the letters of a word of letters `F` acts by a bent
arrow up to the ideal of the positive degrees of the rightmost region. -/
theorem exists_actsOn_bubAt [HasLeftRel α h Q c R] {a : X} (hslide : BubbleSlide k α R a)
    (x₁ x₂ : List I) {i : I} {B : Module.End k (UFam k α R a)}
    (hB : B ∈ bubAt k α R a (Fword x₂) i (Fword x₁).reverse) :
    ∃ τ, ActsOn B (Fword (x₁ ++ x₂)).reverse (Fword (x₁ ++ x₂)).reverse τ ∧
      IsDownModPos h C hQ0 hQs a (x₁ ++ x₂) τ := by
  induction x₁ using List.reverseRecOn generalizing x₂ i B with
  | nil => exact exists_actsOn_bubble_right (c := c) C hQ0 hQs a x₂ hB
  | append_singleton x₁ j ih =>
    rw [List.append_assoc, List.singleton_append]
    have hv : (Fword (x₁ ++ [j])).reverse = (-1, j) :: (Fword x₁).reverse := by simp
    rw [hv] at hB
    obtain ⟨D, hD, hBD⟩ := hslide (Fword x₂) i (-1, j) (Fword x₁).reverse B hB
    have hmem : ∃ τ, ActsOn D (Fword (x₁ ++ j :: x₂)).reverse (Fword (x₁ ++ j :: x₂)).reverse τ ∧
        IsDownModPos h C hQ0 hQs a (x₁ ++ j :: x₂) τ := by
      clear hBD
      induction hD using Algebra.adjoin_induction with
      | mem T hT =>
        rcases hT with rfl | hT
        · rw [ZdotL, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
          exact ⟨_, actsOn_ZdotF hQ0 hQs C hα a x₁ j x₂, ⟨_, by rw [sub_self]; exact zero_mem _⟩⟩
        · exact ih (j :: x₂) hT
      | algebraMap r =>
        exact ⟨_, actsOn_algebraMap r _, isDownModPos_smul_one (c := c) C hQ0 hQs a _ r⟩
      | add T T' _ _ ih ih' =>
        obtain ⟨τ, hτ, hs⟩ := ih
        obtain ⟨τ', hτ', hs'⟩ := ih'
        exact ⟨_, hτ.add hτ', hs.add C hQ0 hQs hs'⟩
      | mul T T' _ _ ih ih' =>
        obtain ⟨τ, hτ, hs⟩ := ih
        obtain ⟨τ', hτ', hs'⟩ := ih'
        exact ⟨_, hτ.mul hτ', hs.comp (c := c) C hQ0 hQs hα hs'⟩
    obtain ⟨τ, hτ, hs⟩ := hmem
    refine ⟨τ, fun g hg => ?_, hs⟩
    rw [hBD, show (P a (Fword x₂) ((-1, j) :: (Fword x₁).reverse) g : UFam k α R a) = g from ?_]
    · exact hτ g hg
    · rw [P, show (Fword x₂).reverse ++ (-1, j) :: (Fword x₁).reverse =
        (Fword (x₁ ++ j :: x₂)).reverse by simp, hg]

end Spanning

end KacMoody
