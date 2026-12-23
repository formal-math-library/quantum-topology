import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.GradedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.OpenUnions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.ClosedPullback
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.DirectImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.OpenClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.Product

/-!
# Direct images on a closed substack

Let some coordinates consist of two parts. On a closed substack, the direct image for all of them is
the product of a class for the first part with the Euler class of the second part. For the first
part, it suffices to know the coordinates on the closed substack.

## Main definitions

* `WebsterWilliamson.QuotientStack.OpenPart.Coordinates.part`: a part of the coordinates.

## Main results

* `FurtherNotions.WebsterWilliamson.gysinSum_sub_mem_vanishing`: the direct image for two parts.
* `FurtherNotions.WebsterWilliamson.gysinSum_sub_comp_eulerMap_mem_vanishing`: the direct image, if the
  first part is only known on the closed substack.
-/

open CategoryTheory DerivedCategory Abelian WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum

universe w

noncomputable section

namespace WebsterWilliamson.QuotientStack.OpenPart.Coordinates

variable {k : Type} [Field k] {S : QuotientStack k} {U : OpenPart S} {m N : ℕ} (D : U.Coordinates N)
  {σ : Fin m → Fin N} (hσ : Function.Injective σ)

/-- Some of the coordinates in a family. -/
def part : Coordinates (S := S) ⊤ m where
  base := D.base
  weight := D.weight ∘ σ
  map := (lineSum.restrict D.weight σ).comp D.map
  isSmooth_map :=
    (lineSum.isAffineBundle_restrict_of_injective D.weight hσ).isSmooth.comp D.isSmooth_map
  mem _ _ := trivial

/-- Some of the coordinates are a part of them. -/
theorem isPart_part : (D.part hσ).IsPart D σ :=
  ⟨.id D.base, fun _ ↦ rfl, Map.isSmooth_id, rfl⟩

end WebsterWilliamson.QuotientStack.OpenPart.Coordinates

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- Classes with the same inverse image have restrictions with the same inverse image. -/
theorem classPull_comp_closedRestrict {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {V W : OpenPart T} (h : V.1 ≤ W.1) {s a : ℤ} {x : regularShift F ℓ T s ⟶
      (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T a)}
    {y : regularShift F ℓ S s ⟶ constantTwist F ℓ S a}
    (hxy : classPull hφ (mapClosed (U := openPreimage φ V) hφ (respectsClosed_openPreimage _ _)
      (twistIso (constantIso F hφ ℓ) a).hom) x =
        y ≫ (toClosed F ℤ_[ℓ] (openPreimage φ V)).app (constantTwist F ℓ S a)) :
    classPull hφ (mapClosed (U := openPreimage φ W) hφ (respectsClosed_openPreimage _ _)
      (twistIso (constantIso F hφ ℓ) a).hom) (x ≫ closedRestrict F ℤ_[ℓ] _ h) =
        y ≫ (toClosed F ℤ_[ℓ] (openPreimage φ W)).app (constantTwist F ℓ S a) := by
  have h' : (openPreimage φ V).1 ≤ (openPreimage φ W).1 := fun A _ _ q hq ↦ h A _ _ hq
  refine (classPull_naturality hφ x (map_closedRestrict hφ h h'
    (respectsClosed_openPreimage φ V) (respectsClosed_openPreimage φ W)
      (twistIso (constantIso F hφ ℓ) a).hom)).trans ?_
  refine (congrArg (· ≫ _) hxy).trans ((Category.assoc _ _ _).trans (congrArg (y ≫ ·) ?_))
  exact toClosed_comp_closedRestrict h'

variable [IsAlgClosed F]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {U U₁ U₂ : OpenPart S} {m n N : ℕ} {s b a a₁ a₂ : ℤ} {ε : ℕ}
  (hε : ε ≤ 1) (hs : s + ε = 2 * b) (h₁ : a + m = a₁) (h₂ : a₁ + n = a₂)

include hε in
omit [IsAlgClosed F] in
/-- The product of a class with an Euler class is the product with the Chern classes. -/
theorem sumClass_comp_eulerMap {A Φ : Type*} [CommMonoid A]
    [FunLike Φ A (Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b ε n))]
    [MonoidHomClass Φ A (Module.End ℤ_[ℓ] (⨁ n, Piece F ℓ S b ε n))] (φ : Φ)
    {χ : Fin m → Character S} {q : Fin m → A} (h : ∀ i, φ (q i) = c.mulSum (χ i))
    (x : regularShift F ℓ S s ⟶ constantTwist F ℓ S a) :
    sumClass hs a₁ (x ≫ eulerMap c χ h₁) = φ (∏ i, q i) (sumClass hs a x) := by
  induction m generalizing a₁ with
  | zero =>
    obtain rfl : a = a₁ := by simpa using h₁
    rw [eulerMap_zero, Category.comp_id, Finset.univ_eq_empty, Finset.prod_empty, map_one]
    rfl
  | succ m ih =>
    have h₂ : a + m = a₁ - 1 := by push_cast at h₁; lia
    have h₃ : a₁ - 1 + 1 = a₁ := sub_add_cancel a₁ 1
    have h₄ := mulSum_pow_sumClass hs (x ≫ eulerMap c (χ ∘ Fin.castSucc) h₂) hε c (χ (Fin.last m))
      (i := 1) h₃
    rw [chernPow_succ c _ h₃ h₃ (add_zero a₁), chernPow_zero, Category.comp_id, pow_one] at h₄
    rw [eulerMap_succ c χ h₁ h₂ h₃, Fin.prod_univ_castSucc, mul_comm, map_mul, Module.End.mul_apply,
      ← ih h₂ fun i ↦ h i.castSucc, h, ← Category.assoc]
    exact h₄.symm

section Parts

variable {D : U.Coordinates N} {D₁ : U₁.Coordinates m} {D₂ : U₂.Coordinates n}
  {σ : Fin m → Fin N} {τ : Fin n → Fin N} (hσ : D₁.IsPart D σ) (hτ : D₂.IsPart D τ)
  (hστ : Function.Bijective (Sum.elim σ τ)) {V₁ E E₁ : OpenPart S} (hV₁ : D₁.IsOff V₁)
  (hE : IsUnion E₁ E V₁)

include hσ hτ hστ hε in
/-- The direct image for some coordinates, on a closed substack. -/
theorem gysinSum_sub_mem_vanishing
    {y : regularShift F ℓ (Weil.openSubstack U) s ⟶ constantTwist F ℓ (Weil.openSubstack U) a}
    {x : regularShift F ℓ S s ⟶ (closedPart F ℤ_[ℓ] E₁ false).obj (constantTwist F ℓ S a)}
    (hxy : classPull U.isSmooth_inclusion (mapClosed (U := openPreimage U.inclusion E₁)
      U.isSmooth_inclusion (respectsClosed_openPreimage _ _)
        (twistIso (constantIso F U.isSmooth_inclusion ℓ) a).hom) x =
          y ≫ (toClosed F ℤ_[ℓ] (openPreimage U.inclusion E₁)).app
            (constantTwist F ℓ (Weil.openSubstack U) a))
    {z : regularShift F ℓ S s ⟶ constantTwist F ℓ S a₁}
    (hz : x ≫ hE.closedPair F ℤ_[ℓ] _ ≫
      (closedPart F ℤ_[ℓ] E false).map (thomMap c D₁ hV₁.mem_iff h₁) =
        z ≫ (toClosed F ℤ_[ℓ] E).app (constantTwist F ℓ S a₁)) :
    c.gysinSum D b ε (sumClass hs a y) -
        sumClass hs a₂ (z ≫ eulerMap c (D₂.inflate ∘ D₂.weight) h₂) ∈ vanishing F ℓ b ε E := by
  have h₀ : a + N = a₂ := by
    obtain rfl : m + n = N := by simpa using Fintype.card_of_bijective hστ
    push_cast
    lia
  obtain ⟨V, hV⟩ := D.exists_isOff
  obtain ⟨V₂, hV₂⟩ := D₂.exists_isOff
  obtain ⟨V', h'⟩ := exists_isUnion E₁ V
  have hU := isUnion_of_isPart hσ hτ hστ.2 hV hV₁ hV₂
  have hV' : IsUnion V' E V := ⟨hE.left_le.trans h'.left_le, h'.right_le, fun L _ _ q hq ↦
    (h'.mem_or_mem L q hq).elim (fun h ↦ (hE.mem_or_mem L q h).imp_right (hU.right_le L _ _ ·))
      .inr⟩
  obtain ⟨x', hx', hy⟩ := exists_comp_thomMap_eq_gysinSum c D hV.mem_iff hε hs h₀ y
  have key : x' ≫ closedRestrict F ℤ_[ℓ] _ hV'.right_le =
      x ≫ closedRestrict F ℤ_[ℓ] _ h'.left_le := by
    refine injective_classPull_inclusion (U := U) (V := V') (fun L _ _ q ↦ ?_) s a
      ((classPull_comp_closedRestrict U.isSmooth_inclusion hV'.right_le hx').trans
        (classPull_comp_closedRestrict U.isSmooth_inclusion h'.left_le hxy).symm)
    refine or_iff_not_imp_right.2 fun hq ↦ D.mem q fun i ↦ ?_
    by_contra hi
    exact hq (h'.right_le L _ _ ((hV L q).2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩) (isUnit_iff_ne_zero.2 hi))))
  have h₃ := (toClosed F ℤ_[ℓ] E).naturality (eulerMap c (D₂.inflate ∘ D₂.weight) h₂)
  rw [← hy, ← map_sub, sumClass_mem_vanishing_iff hs _ hε, Preadditive.sub_comp, sub_eq_zero,
    ← closedPair_comp_thomMap c hσ hτ hστ hV hV₁ hV₂ hU h₀ h₁ h₂,
    comp_toClosed_eq hU hE hV' h'.left_le _ _ key, toClosed_comp_thomMap, Functor.map_comp,
    reassoc_of% hz, Category.assoc]
  exact congrArg (z ≫ ·) h₃.symm

end Parts

section Agree

variable {D : U.Coordinates N} {D' : U₁.Coordinates m} {β : Map D'.base D.base} (hβ : β.IsSmooth)
  {σ : Fin m → Fin N} (hσ : Function.Injective σ)
  (hw : ∀ i, (D.weight (σ i)).pullback β = D'.weight i) {E : Equations S}
  (hE : (((lineSum.restrict D.weight σ).comp D.map).comp E.inclusion).IsSmooth)
  (h : ((lineSum.map β hw).comp D'.map).comp E.inclusion =
    ((lineSum.restrict D.weight σ).comp D.map).comp E.inclusion) {V₀ V V' : OpenPart S}
  (hV : (D.part hσ).IsOff V) (hV' : D'.IsOff V')

include h hV hV' in
omit [Fintype k] in
/-- Coordinates that agree on the closed substack have the same zeros there. -/
theorem isUnion_part (hV₀ : IsUnion V₀ E.openPart V') : IsUnion V₀ E.openPart V := by
  refine isUnion_iff.2 fun L _ _ x ↦ (isUnion_iff.1 hV₀ L x).trans (or_congr_right' fun hx ↦ ?_)
  have hx : E.ideal x = ⊥ := (Ideal.eq_bot_or_top _).resolve_right hx
  have h₀ := congr((($h).onPoints (⟨x, hx⟩ : E.closedStack.Points L)).2)
  exact (OpenPart.Coordinates.isOff_iff.1 hV' L x).trans ((iff_of_eq (congrArg
    (fun v : Fin m → L ↦ ∃ w : Fin m → L, w ⬝ᵥ v = 1) h₀)).trans
      (OpenPart.Coordinates.isOff_iff.1 hV L x).symm)

include h hβ hE in
/-- Coordinates that agree on the closed substack have the same Thom class there. -/
theorem closedPair_comp_map_thomMap_part (h₀ : IsUnion V₀ E.openPart V)
    (h₀' : IsUnion V₀ E.openPart V') :
    h₀.closedPair F ℤ_[ℓ] _ ≫ (closedPart F ℤ_[ℓ] E.openPart false).map
      (thomMap c (D.part hσ) hV.mem_iff h₁) =
    h₀'.closedPair F ℤ_[ℓ] _ ≫ (closedPart F ℤ_[ℓ] E.openPart false).map
      (thomMap c D' hV'.mem_iff h₁) := by
  have h₂ : (((lineSum.map (.id D.base) fun i ↦ (rfl : (D.weight (σ i)).pullback (.id D.base) =
      (D.part hσ).weight i)).comp (D.part hσ).map).comp E.inclusion).IsSmooth := hE
  have h₃ : (((lineSum.map β hw).comp D'.map).comp E.inclusion).IsSmooth := h ▸ hE
  exact closedPair_comp_map_thomMap E c h₁ (D.part hσ) D' Map.isSmooth_id hβ _ hw h₂ h₃
    (Eq.rec (motive := fun φ _ ↦ Map.Translation _ φ) (.refl _) h.symm) h₀ h₀' hV.mem_iff
      hV'.mem_iff

include h hβ hE hε in
/-- **Direct images on a closed substack.** Let some of the coordinates agree with others on the
closed substack. If the product of a class with the Thom class of the others is the restriction of a
class there, then the direct image for all coordinates is the product of this class with the Euler
class of the remaining coordinates. -/
theorem gysinSum_sub_comp_eulerMap_mem_vanishing {τ : Fin n → Fin N}
    (hστ : Function.Bijective (Sum.elim σ τ)) {E₁ : OpenPart S} (hE₁ : IsUnion E₁ E.openPart V')
    {y : regularShift F ℓ (Weil.openSubstack U) s ⟶ constantTwist F ℓ (Weil.openSubstack U) a}
    {x : regularShift F ℓ S s ⟶ (closedPart F ℤ_[ℓ] E₁ false).obj (constantTwist F ℓ S a)}
    (hxy : classPull U.isSmooth_inclusion (mapClosed (U := openPreimage U.inclusion E₁)
      U.isSmooth_inclusion (respectsClosed_openPreimage _ _)
        (twistIso (constantIso F U.isSmooth_inclusion ℓ) a).hom) x =
          y ≫ (toClosed F ℤ_[ℓ] (openPreimage U.inclusion E₁)).app
            (constantTwist F ℓ (Weil.openSubstack U) a))
    {z : regularShift F ℓ S s ⟶ constantTwist F ℓ S a₁}
    (hz : x ≫ hE₁.closedPair F ℤ_[ℓ] _ ≫
      (closedPart F ℤ_[ℓ] E.openPart false).map (thomMap c D' hV'.mem_iff h₁) =
        z ≫ (toClosed F ℤ_[ℓ] E.openPart).app (constantTwist F ℓ S a₁)) :
    c.gysinSum D b ε (sumClass hs a y) -
        sumClass hs a₂ (z ≫ eulerMap c (D.inflate ∘ D.weight ∘ τ) h₂) ∈
      vanishing F ℓ b ε E.openPart := by
  have hσ : Function.Injective σ := (Sum.elim_injective.1 hστ.1).1
  have hτ : Function.Injective τ := (Sum.elim_injective.1 hστ.1).2.1
  obtain ⟨V, hV⟩ := (D.part hσ).exists_isOff
  have h₀ := isUnion_part hσ hw h hV hV' hE₁
  refine gysinSum_sub_mem_vanishing c hε hs h₁ h₂ (D.isPart_part hσ) (D.isPart_part hτ) hστ hV h₀
    hxy ((congrArg (x ≫ ·) ?_).trans hz)
  exact closedPair_comp_map_thomMap_part c h₁ hβ hσ hw hE h hV hV' h₀ hE₁

end Agree

end FurtherNotions.WebsterWilliamson
