import Canon.Lemmas.HQFT.Cover.Double

/-!
# Deck transformations act on the theory of lifts

A homeomorphism `σ` of the covering space over the identity of the base carries lifts to lifts,
and so gives an endomorphism of the homotopy quantum field theory of lifts: on every module the
basis vector of a lift `G` goes to the basis vector of `σ ∘ G`. For the double cover of the circle
the shift by half a turn gives an endomorphism that exchanges the two lifts of the constant loop:
it is an involution and not a scalar.

## Main definitions

* `HQFT.Model.Lifts.deck σ hσ`: the lift `σ ∘ G` of a lift `G`.
* `HQFT.Model.deckHom p hp hfin K σ hσ`: the endomorphism of the theory of lifts given by `σ`.
* `HQFT.Model.dblDeckHom K`: the endomorphism of the theory of the double cover of the circle
  given by the shift by half a turn, with `dblDeckHom_comp_self` and
  `dblDeckHom_app_ne_smul_id`.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The lift `σ ∘ G` of `g`, for a lift `G` of `g` through `p` and a homeomorphism `σ` of the
covering space with `p ∘ σ = p`. -/
def Lifts.deck {p : C(E, X)} (σ : E ≃ₜ E) (hσ : ∀ e, p (σ e) = p e) {Z : Type}
    [TopologicalSpace Z] {g : C(Z, X)} (G : Lifts p g) : Lifts p g :=
  ⟨(σ : C(E, E)).comp G.1, fun z => (hσ (G.1 z)).trans (G.2 z)⟩

section

variable {p : C(E, X)} (σ : E ≃ₜ E) (hσ : ∀ e, p (σ e) = p e)

theorem Lifts.deck_apply {Z : Type} [TopologicalSpace Z] {g : C(Z, X)} (G : Lifts p g) (z : Z) :
    (G.deck σ hσ).1 z = σ (G.1 z) :=
  rfl

/-- Composing lifts with a homeomorphism of the covering space over the base is a bijection of
the lifts of a map. -/
def Lifts.deckEquiv {Z : Type} [TopologicalSpace Z] (g : C(Z, X)) : Lifts p g ≃ Lifts p g where
  toFun := Lifts.deck σ hσ
  invFun := Lifts.deck σ.symm fun e => by rw [← hσ (σ.symm e), σ.apply_symm_apply]
  left_inv G := Lifts.ext fun z => σ.symm_apply_apply (G.1 z)
  right_inv G := Lifts.ext fun z => σ.apply_symm_apply (G.1 z)

variable (K : Type w) [CommRing K]

/-- The endomorphism of the free module on the lifts on an X-manifold given by a homeomorphism
`σ` of the covering space over the base: the basis vector of a lift `G` goes to the basis vector
of `σ ∘ G`. -/
def coverDeck (M : XManifold.{0} X x n) : CoverSpace p K M →ₗ[K] CoverSpace p K M :=
  Finsupp.lmapDomain K K (Lifts.deck σ hσ)

variable {K}

theorem coverDeck_single (M : XManifold.{0} X x n) (G : Lifts p M.charMap) (r : K) :
    coverDeck σ hσ K M (Finsupp.single G r) = Finsupp.single (G.deck σ hσ) r :=
  Finsupp.mapDomain_single

variable (K)

theorem coverDeck_act {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) :
    coverDeck σ hσ K N ∘ₗ (coverAct p K f).toLinearMap =
      (coverAct p K f).toLinearMap ∘ₗ coverDeck σ hσ K M := by
  refine Finsupp.lhom_ext fun G r => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverAct_single,
    coverDeck_single]
  rfl

theorem coverDeck_tensor {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L) :
    (coverTensorIso p K D).toLinearMap ∘ₗ coverDeck σ hσ K L =
      TensorProduct.map (coverDeck σ hσ K M) (coverDeck σ hσ K N) ∘ₗ
        (coverTensorIso p K D).toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverDeck_single,
    coverTensorIso_single, TensorProduct.map_tmul]
  rfl

theorem coverDeck_unit (M : XManifold.{0} X x n) (h : IsEmpty M.M) :
    (coverUnitIso p K M h).toLinearMap ∘ₗ coverDeck σ hσ K M =
      (coverUnitIso p K M h).toLinearMap := by
  refine Finsupp.lhom_ext fun G r => ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, coverDeck_single,
    coverUnitIso_single]

theorem coverDeck_tau (W : XCobordism.{0} X x n) [Finite (Lifts p W.charMap)] :
    coverDeck σ hσ K W.xBase₁ ∘ₗ coverTau p K W =
      coverTau p K W ∘ₗ coverDeck σ hσ K W.xBase₀ := by
  refine Finsupp.lhom_ext fun a r => ?_
  let e : {G : Lifts p W.charMap // G.res₀ = a} ≃
      {G : Lifts p W.charMap // G.res₀ = a.deck σ hσ} :=
    (Lifts.deckEquiv σ hσ W.charMap).subtypeEquiv fun G =>
      ⟨fun h => h ▸ rfl, fun h => (Lifts.deckEquiv σ hσ W.xBase₀.charMap).injective h⟩
  simp only [LinearMap.comp_apply, coverDeck_single, coverTau_single, map_smul]
  congr 1
  rw [coverTauVec, coverTauVec, map_finsum _ (Set.toFinite _), ← finsum_comp_equiv e]
  refine finsum_congr fun G => ?_
  rw [coverDeck_single]
  rfl

end

/-- The endomorphism of the theory of lifts through `p` given by a homeomorphism `σ` of the
covering space with `p ∘ σ = p`: on every module the basis vector of a lift `G` goes to the basis
vector of `σ ∘ G`. -/
def deckHom (p : C(E, X)) (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) (K : Type w)
    [CommRing K] (σ : E ≃ₜ E) (hσ : ∀ e, p (σ e) = p e) :
    Hom (coverHQFT (x := x) (n := n) p hp hfin K) (coverHQFT p hp hfin K) where
  app M := coverDeck σ hσ K M
  app_act f := coverDeck_act σ hσ K f
  app_tensor D := coverDeck_tensor σ hσ K D
  app_unit M h := coverDeck_unit σ hσ K M h
  app_τ W :=
    haveI := finite_lifts_cobordism hp hfin W
    coverDeck_tau σ hσ K W

theorem deckHom_app_single (p : C(E, X)) (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    (K : Type w) [CommRing K] (σ : E ≃ₜ E) (hσ : ∀ e, p (σ e) = p e) (M : XManifold.{0} X x n)
    (G : Lifts p M.charMap) (r : K) :
    (deckHom (x := x) (n := n) p hp hfin K σ hσ).app M (Finsupp.single G r) =
      Finsupp.single (G.deck σ hσ) r :=
  coverDeck_single σ hσ M G r

/-- The shift by half a turn of the circle `ℝ/ℤ`. -/
def halfShift : Circ ≃ₜ Circ := Homeomorph.addRight (((1 / 2 : ℝ) : ℝ) : Circ)

theorem windCirc_two_halfShift (θ : Circ) : windCirc 2 (halfShift θ) = windCirc 2 θ := by
  show (2 : ℤ) • (θ + (((1 / 2 : ℝ) : ℝ) : Circ)) = (2 : ℤ) • θ
  rw [smul_add, two_zsmul_eq_zero_iff.2 (Or.inr rfl), add_zero]

/-- The endomorphism of the theory of the double cover of the circle given by the shift by half
a turn, the deck transformation of the double cover. -/
def dblDeckHom (K : Type w) [CommRing K] : Hom (dblHQFT K) (dblHQFT K) :=
  deckHom (windCirc 2) (isCoveringMap_windCirc two_ne_zero) (finite_fiber_windCirc two_ne_zero) K
    halfShift windCirc_two_halfShift

/-- The endomorphism of the theory of the double cover given by the shift by half a turn is an
involution: its square is the identity morphism. -/
theorem dblDeckHom_comp_self (K : Type w) [CommRing K] :
    CategoryStruct.comp (obj := HQFT.{0} Circ 0 1 K) (dblDeckHom K) (dblDeckHom K) =
      𝟙 (dblHQFT K) := by
  refine Hom.ext (funext fun M => Finsupp.lhom_ext fun G r => ?_)
  show coverDeck halfShift windCirc_two_halfShift K M
      (coverDeck halfShift windCirc_two_halfShift K M (Finsupp.single G r)) = Finsupp.single G r
  rw [coverDeck_single, coverDeck_single]
  congr 1
  refine Lifts.ext fun z => ?_
  show G.1 z + (((1 / 2 : ℝ) : ℝ) : Circ) + (((1 / 2 : ℝ) : ℝ) : Circ) = G.1 z
  rw [add_assoc, ← two_zsmul, two_zsmul_eq_zero_iff.2 (Or.inr rfl), add_zero]

/-- The endomorphism of the theory of the double cover given by the shift by half a turn is not
a scalar on the module of the circle with the constant map: it exchanges the two constant lifts
`0` and `1 / 2`. -/
theorem dblDeckHom_app_ne_smul_id (K : Type w) [CommRing K] [Nontrivial K] (c : K) :
    (dblDeckHom K).app (circleX (ContinuousMap.const Circ (0 : Circ)) rfl) ≠ c • LinearMap.id := by
  intro h
  let G₀ : Lifts (windCirc 2) (ContinuousMap.const Circ (0 : Circ)) :=
    ⟨ContinuousMap.const Circ 0, fun _ => smul_zero _⟩
  have hne : G₀ ≠ G₀.deck halfShift windCirc_two_halfShift := fun h₃ => by
    have h₄ : (0 : Circ) = 0 + (((1 / 2 : ℝ) : ℝ) : Circ) :=
      congrArg (fun G : Lifts (windCirc 2) (ContinuousMap.const Circ (0 : Circ)) => G.1 0) h₃
    exact half_ne_zero (by rwa [zero_add, eq_comm] at h₄)
  have h₁ : (dblDeckHom K).app (circleX (ContinuousMap.const Circ (0 : Circ)) rfl)
      (Finsupp.single G₀ (1 : K)) = c • Finsupp.single G₀ 1 := by
    rw [h]
    rfl
  have h₂ : Finsupp.single (G₀.deck halfShift windCirc_two_halfShift) (1 : K) =
      c • Finsupp.single G₀ 1 :=
    (deckHom_app_single (windCirc 2) (isCoveringMap_windCirc two_ne_zero)
      (finite_fiber_windCirc two_ne_zero) K halfShift windCirc_two_halfShift
      (circleX (ContinuousMap.const Circ (0 : Circ)) rfl) G₀ 1).symm.trans h₁
  have h₅ := DFunLike.congr_fun h₂ (G₀.deck halfShift windCirc_two_halfShift)
  rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm,
    smul_zero] at h₅
  exact one_ne_zero h₅

end HQFT.Model
