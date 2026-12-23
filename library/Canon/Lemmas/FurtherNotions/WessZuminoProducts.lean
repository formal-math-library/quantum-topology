/-
Products of elements of the Wess–Zumino–Witten lines of two surfaces with the same boundary.
-/
import Canon.Lemmas.FurtherNotions.WessZuminoSurfaces

/-!
# The products in the Wess–Zumino–Witten lines of two surfaces

The lines `K_γ` of two surfaces bounded by the same circles are compared by the action of the closed
surface that extensions `Γ` and `Γ'` of `γ` form together. By the formula of Polyakov and Wiegmann
this comparison respects the multiplication `K_γ₁ ⊗ K_γ₂ → K_γ₁γ₂`.

## Main results

* `FurtherNotions.potential_mul_sub`: the action of a closed surface formed by two products of maps.
* `FurtherNotions.isProduct_of_apply_eq`: products of corresponding elements correspond.
-/

open Manifold ChernSimons LieGroup FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : LieGroup.InvariantQuadraticForm I G} {W W' : BorderedField I G}
  {B : (SmoothSimplex I G 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}
  (f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier) {i : W.Index} {i' : W'.Index}
  [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- The action of the closed surface that two products of maps form together. -/
theorem potential_mul_sub (hB : IsGroupPotential P B) {g h : W.carrier → G} {g' h' : W'.carrier → G}
    (hg : ContMDiff W.IY I ∞ g) (hh : ContMDiff W.IY I ∞ h) (hg' : ContMDiff W'.IY I ∞ g')
    (hh' : ContMDiff W'.IY I ∞ h') (eg : g' ∘ W'.incl = g ∘ W.incl ∘ f)
    (eh : h' ∘ W'.incl = h ∘ W.incl ∘ f)
    (hi : i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain) :
    B (pushChain (hg'.mul hh') 2 i'.surface.chain) - B (pushChain (hg.mul hh) 2 i.surface.chain) =
      (B (pushChain hg' 2 i'.surface.chain) - B (pushChain hg 2 i.surface.chain)) +
        (B (pushChain hh' 2 i'.surface.chain) - B (pushChain hh 2 i.surface.chain)) -
      ((chainIntegral W'.IY (gaugeForm P (pullback W'.IY I g' (leftMaurerCartan I)) h')
          i'.surface.chain -
        chainIntegral W.IY (gaugeForm P (pullback W.IY I g (leftMaurerCartan I)) h)
          i.surface.chain : ℝ) : AddCircle (1 : ℝ)) := by
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  obtain ⟨C, hC⟩ :=
    FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected (I := I.prod I)
      (pushChain (hg.prodMk hh) 2 i.surface.chain - pushChain (hg'.prodMk hh') 2 i'.surface.chain)
      (by
        rw [map_sub, chainBoundary_pushChain, chainBoundary_pushChain, i.chainBoundary_surface,
          i'.chainBoundary_surface, hi, pushChain_pushChain, pushChain_pushChain,
          pushChain_pushChain, sub_eq_zero]
        exact pushChain_congr _ _ (fun x => Prod.ext (congrFun eg x).symm (congrFun eh x).symm) _ _)
  have key : ∀ {k : G × G → G} (hk : ContMDiff (I.prod I) I ∞ k),
      B (pushChain (hk.comp (hg'.prodMk hh')) 2 i'.surface.chain) -
        B (pushChain (hk.comp (hg.prodMk hh)) 2 i.surface.chain) =
          (chainIntegral (I.prod I) (pullback (I.prod I) I k (form P)) C : AddCircle (1 : ℝ)) :=
    fun hk => by
    rw [← neg_sub, ← pushChain_pushChain (hg.prodMk hh) hk,
      ← pushChain_pushChain (hg'.prodMk hh') hk, ← map_sub, ← map_sub, ← hC,
      ← chainBoundary_pushChain hk, hB, chainIntegral_pushChain, neg_neg]
  have hω : IsSmoothForm I (form P) := isSmoothForm_form P
  have hσ := isSmoothForm_gaugeForm P (J := I.prod I) (g := Prod.snd)
    (isSmoothForm_maurerCartan.pullback (contMDiff_fst (I := I) (J := I) (M := G) (N := G)))
    contMDiff_snd
  have hp : ∀ {V : BorderedField I G} {k l : V.carrier → G} (hk : ContMDiff V.IY I ∞ k)
      (hl : ContMDiff V.IY I ∞ l) (a : SmoothSimplex V.IY V.carrier 2 →₀ ℤ),
      chainIntegral (I.prod I) (gaugeForm P (pullback (I.prod I) I Prod.fst
        (leftMaurerCartan I (G := G))) Prod.snd) (pushChain (hk.prodMk hl) 2 a) =
      chainIntegral V.IY (gaugeForm P (pullback V.IY I k (leftMaurerCartan I)) l) a :=
    fun hk hl a => by
    rw [chainIntegral_pushChain, pullback_gaugeForm P _
      (contMDiff_snd.mdifferentiable (n := ∞) (by simp))
      ((hk.prodMk hl).mdifferentiable (by simp)), ← pullback_comp
      (contMDiff_fst.mdifferentiable (n := ∞) (by simp)) ((hk.prodMk hl).mdifferentiable (by simp))]
    rfl
  have h1 : chainIntegral (I.prod I) (pullback (I.prod I) I (Prod.fst * Prod.snd) (form P)) C =
      chainIntegral (I.prod I) (pullback (I.prod I) I Prod.fst (form P)) C +
        (chainIntegral W.IY (gaugeForm P (pullback W.IY I g (leftMaurerCartan I)) h)
            i.surface.chain -
          chainIntegral W'.IY (gaugeForm P (pullback W'.IY I g' (leftMaurerCartan I)) h')
            i'.surface.chain) +
        chainIntegral (I.prod I) (pullback (I.prod I) I Prod.snd (form P)) C := by
    rw [pullback_mul_form P contMDiff_fst contMDiff_snd, chainIntegral_add
      ((hω.pullback contMDiff_fst).add hσ.extDeriv) (hω.pullback contMDiff_snd), chainIntegral_add
      (hω.pullback contMDiff_fst) hσ.extDeriv, chainIntegral_extDeriv_three hσ, hC, map_sub,
      hp hg hh, hp hg' hh']
  refine (key (contMDiff_fst.mul contMDiff_snd)).trans
    ((congrArg (fun r : ℝ => (r : AddCircle (1 : ℝ))) h1).trans (Eq.trans ?_
      (congrArg₂ (fun x y => x + y - _) (key contMDiff_fst) (key contMDiff_snd)).symm))
  rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_sub]
  abel

/-- Let the values of three pairs of elements of the lines of two surfaces differ by the action of
the closed surfaces formed by extensions. If the third element of the first surface is the product
of the others, so it is for the second surface. -/
theorem isProduct_of_apply_eq [Fact (HasIntegralPeriods I (form P))]
    (hi : i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain)
    {γ₁ γ₂ : W.circles.carrier → G} {κ₁ : line P W.orientation W.incl γ₁}
    {κ₂ : line P W.orientation W.incl γ₂} {κ : line P W.orientation W.incl (γ₁ * γ₂)}
    {κ₁' : line P W'.orientation W'.incl (γ₁ ∘ f)} {κ₂' : line P W'.orientation W'.incl (γ₂ ∘ f)}
    {κ' : line P W'.orientation W'.incl ((γ₁ * γ₂) ∘ f)} (Γ₁ : Extension I W.IY W.incl γ₁)
    (Γ₂ : Extension I W.IY W.incl γ₂) (Γ₁' : Extension I W'.IY W'.incl (γ₁ ∘ f))
    (Γ₂' : Extension I W'.IY W'.incl (γ₂ ∘ f))
    (h₁ : ∀ c, chainBoundary 2 c = pushChain Γ₁.2.1 2 i.surface.chain -
      pushChain Γ₁'.2.1 2 i'.surface.chain →
        κ₁'.1 Γ₁' = phase (chainIntegral I (form P) c) * κ₁.1 Γ₁)
    (h₂ : ∀ c, chainBoundary 2 c = pushChain Γ₂.2.1 2 i.surface.chain -
      pushChain Γ₂'.2.1 2 i'.surface.chain →
        κ₂'.1 Γ₂' = phase (chainIntegral I (form P) c) * κ₂.1 Γ₂)
    (h : ∀ (Γ : Extension I W.IY W.incl (γ₁ * γ₂)) (Γ' : Extension I W'.IY W'.incl ((γ₁ * γ₂) ∘ f))
      (c), chainBoundary 2 c = pushChain Γ.2.1 2 i.surface.chain -
        pushChain Γ'.2.1 2 i'.surface.chain →
          κ'.1 Γ' = phase (chainIntegral I (form P) c) * κ.1 Γ)
    (hκ : IsProduct P κ₁ κ₂ κ) : IsProduct P κ₁' κ₂' κ' := by
  obtain ⟨B, hB⟩ := exists_isGroupPotential P
  let Γ : Extension I W.IY W.incl (γ₁ * γ₂) :=
    ⟨Γ₁.1 * Γ₂.1, Γ₁.2.1.mul Γ₂.2.1, congrArg₂ (· * ·) Γ₁.2.2 Γ₂.2.2⟩
  let Γ' : Extension I W'.IY W'.incl ((γ₁ * γ₂) ∘ f) :=
    ⟨Γ₁'.1 * Γ₂'.1, Γ₁'.2.1.mul Γ₂'.2.1, congrArg₂ (· * ·) Γ₁'.2.2 Γ₂'.2.2⟩
  have hp : ∀ {g : W.circles.carrier → G} (Δ : Extension I W.IY W.incl g)
      (Δ' : Extension I W'.IY W'.incl (g ∘ f)), ∃ c, chainBoundary 2 c =
        pushChain Δ.2.1 2 i.surface.chain - pushChain Δ'.2.1 2 i'.surface.chain ∧
          phase (chainIntegral I (form P) c) = AddCircle.toCircle
            (B (pushChain Δ'.2.1 2 i'.surface.chain) - B (pushChain Δ.2.1 2 i.surface.chain)) :=
    fun Δ Δ' => by
    obtain ⟨c, hc⟩ := exists_chainBoundary_eq_sub f Δ.2.1 Δ'.2.1
      (Δ'.2.2.trans (congrArg (· ∘ f) Δ.2.2).symm) hi
    refine ⟨c, hc, ?_⟩
    rw [phase, ← neg_neg (chainIntegral I (form P) c : AddCircle (1 : ℝ)), ← hB, hc, map_sub,
      neg_sub]
  obtain ⟨c₁, hc₁, e₁⟩ := hp Γ₁ Γ₁'
  obtain ⟨c₂, hc₂, e₂⟩ := hp Γ₂ Γ₂'
  obtain ⟨c, hc, e⟩ := hp Γ Γ'
  refine isProduct_of_apply Γ₁' Γ₂' Γ' i'.surface rfl ?_
  rw [h Γ Γ' c hc, h₁ c₁ hc₁, h₂ c₂ hc₂, hκ.2 Γ₁ Γ₂ Γ i.surface rfl, e, e₁, e₂,
    potential_mul_sub f hB Γ₁.2.1 Γ₂.2.1 Γ₁'.2.1 Γ₂'.2.1
      (Γ₁'.2.2.trans (congrArg (· ∘ f) Γ₁.2.2).symm) (Γ₂'.2.2.trans (congrArg (· ∘ f) Γ₂.2.2).symm)
      hi]
  have key : ∀ (a b : AddCircle (1 : ℝ)) (s s' : ℝ) (k₁ k₂ : ℂ),
      (AddCircle.toCircle (a + b - ((s' - s : ℝ) : AddCircle (1 : ℝ))) : ℂ) *
        (phase (-s) * (k₁ * k₂)) =
          phase (-s') * (AddCircle.toCircle a * k₁ * (AddCircle.toCircle b * k₂)) := by
    intro a b s s' k₁ k₂
    have e : a + b - ((s' - s : ℝ) : AddCircle (1 : ℝ)) + ((-s : ℝ) : AddCircle (1 : ℝ)) =
        ((-s' : ℝ) : AddCircle (1 : ℝ)) + (a + b) := by
      rw [AddCircle.coe_sub, AddCircle.coe_neg, AddCircle.coe_neg]
      abel
    have e1 := congrArg (fun x => (AddCircle.toCircle x : ℂ)) e
    simp only [AddCircle.toCircle_add, Circle.coe_mul] at e1
    simp only [phase]
    linear_combination k₁ * k₂ * e1
  exact key _ _ _ _ _ _

end FurtherNotions
