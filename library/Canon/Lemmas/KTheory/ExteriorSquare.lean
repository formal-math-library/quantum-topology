/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.GradedExchange
import Canon.Lemmas.KTheory.ThomUnitFactor

/-!
# The exchange of the factors of an exterior square

Exterior products commute with the restriction to another group that acts on the factors through
the given one.  So the exchange of the factors of `G × G` acting on `Y × Y` takes the exterior
product of `x` and `y` to that of `y` and `x`, up to the sign of graded commutativity, and an
exterior product that is zero is zero for the diagonal action of `G`.

## Main definitions

* `KTheory.Square`: the product `Y × Y` with the action of `G × G`.
* `KTheory.CompactOperatorBundle.squarePairing`: the exterior square of a twisting with fibre `ℂ`.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.classMap_degreeProduct`: pull-back of products.
* `KTheory.CompactOperatorBundle.classMap_swap`: the exchange of the factors.
* `KTheory.CompactOperatorBundle.isProduct_of_degreeProduct_eq_zero`: the diagonal action.
-/

noncomputable section

open FurtherNotions.TwistedDegree

namespace KTheory

namespace CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace Pairing

variable {G G' G₁ G₂ X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G' X'] [ContinuousSMul G' X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G' P']
  {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂} {s : G' →ₜ* G}
  {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  {τ' : CompactOperatorBundle G' X' H P'}
  {f' : EquivariantMap G' (Along (φ₁.comp s) X₁ × Along (φ₂.comp s) X₂) X'}
  {e : X' → Along s X} {E : P' → Along s P}

/-- **Exterior products commute with restriction** along a homomorphism of the groups that act on
the products. -/
theorem classMap_degreeProduct (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (μ' : Pairing (τ₁.along (φ₁.comp s)) (τ₂.along (φ₂.comp s)) τ' f')
    (hE : IsBundleMap τ' (τ.along s) e E) (he : IsProperMap e) (hl : μ'.left = μ.left)
    (hr : μ'.right = μ.right)
    (hF : ∀ p q, (E (μ'.frame p q)).out = μ.frame (Along.mk φ₁ p.out) (Along.mk φ₂ q.out))
    (hf : IsHomeomorph f.1) (hf' : IsHomeomorph f'.1) {a b : ℕ} (x : τ₁.TwistedKDegree a)
    (y : τ₂.TwistedKDegree b) :
    hE.classMap he (a + b) (μ.degreeProduct hf a b x y) = μ'.degreeProduct hf' a b x y := by
  have h₁ : IsBundleMap (τ₁.along (φ₁.comp s)) ((τ₁.along φ₁).along s) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap (τ₂.along (φ₂.comp s)) ((τ₂.along φ₂).along s) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h : (μ.suspended a b).IsProduct (τ₁.alongClass φ₁ a x).val (τ₂.alongClass φ₂ b y).val
    (μ.degreeProduct hf a b x y).val := (exteriorProduct_eq_iff _ _ _ _ _).1 rfl
  refine ((exteriorProduct_eq_iff (μ'.suspended a b) _ (τ₁.alongClass (φ₁.comp s) a x)
    (τ₂.alongClass (φ₂.comp s) b y) _).2 ?_).symm
  rw [← alongClass_alongClass φ₁ s a x, ← alongClass_alongClass φ₂ s b y]
  refine h.k0Map (μ' := μ'.suspended a b)
      ((hf'.prodMap EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
        (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph)
      (h₁.suspension continuous_id a) (isProperMap_id.prodMap isProperMap_id)
      (h₂.suspension continuous_id b) (isProperMap_id.prodMap isProperMap_id)
      (hE.suspension he.continuous (a + b)) (he.prodMap isProperMap_id) hl hr fun p q =>
        Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (hF p.1.2 q.1.2))
  have h₄ := hE.proj_map (μ'.frame p.1.2 q.1.2)
  rw [μ'.proj_frame, ← show p.1.1.1 = (τ₁.along (φ₁.comp s)).proj p.1.2 from p.2,
    ← show q.1.1.1 = (τ₂.along (φ₂.comp s)).proj q.1.2 from q.2] at h₄
  refine (congrArg Along.out h₄.symm).trans ((congrArg τ.proj (hF p.1.2 q.1.2)).trans ?_)
  rw [μ.proj_frame]
  exact congrArg₂ (fun x y => f.1 (Along.mk φ₁ x, Along.mk φ₂ y)) p.2.symm q.2.symm

end Pairing

end CompactOperatorBundle

/-- The product `Y × Y` with the action of `G × G`. -/
abbrev Square (G Y : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  Along (ContinuousMonoidHom.fst G G) Y × Along (ContinuousMonoidHom.snd G G) Y

/-- The exchange of the factors of `Y × Y`, along that of the factors of `G × G`. -/
def Square.swap {G Y : Type*} [Group G] [TopologicalSpace G] (y : Square G Y) :
    Along (ContinuousMonoidHom.swap G G) (Square G Y) :=
  Along.mk _ (Along.mk _ y.2.out, Along.mk _ y.1.out)

namespace CompactOperatorBundle

variable {G Y P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] [TopologicalSpace P] [MulAction G P]

variable (G Y) in
/-- The exchange of the factors is a map of untwisted bundles. -/
theorem isBundleMap_swap :
    IsBundleMap (trivialTwisting (G × G) (Square G Y) ℂ)
      ((trivialTwisting (G × G) (Square G Y) ℂ).along (.swap G G)) Square.swap
      (fun q => Along.mk _ ((Square.swap q.1).out, Frame.one)) :=
  isBundleMap_toTrivial _ continuous_swap fun _ _ => rfl

variable (σ : CompactOperatorBundle G Y ℂ P)

/-- The exterior square of a twisting with fibre `ℂ`, by the product of scalars. -/
def squarePairing : Pairing (σ.along (.fst G G)) (σ.along (.snd G G))
    (trivialTwisting (G × G) (Square G Y) ℂ) ⟨.id _, fun _ _ => rfl⟩ :=
  scalarPairingTo _ _ _

variable [IsTopologicalGroup G] [CompactSpace G] {a b : ℕ}

/-- **The exchange of the factors** of `Y × Y` takes the exterior product of `x` and `y` to that of
`y` and `x`, up to the sign of graded commutativity. -/
theorem classMap_swap [T2Space Y] (x : σ.TwistedKDegree a) (y : σ.TwistedKDegree b) :
    (isBundleMap_swap G Y).classMap (Homeomorph.prodComm Y Y).isHomeomorph.isProperMap (a + b)
        (σ.squarePairing.degreeProduct .id a b x y) =
      (-1 : ℤ) ^ (b * a) • cast (congrArg (trivialTwisting (G × G) (Square G Y) ℂ).TwistedKDegree
        (Nat.add_comm b a)) (σ.squarePairing.degreeProduct .id b a y x) := by
  let f' : EquivariantMap (G × G) (Along (.snd G G) Y × Along (.fst G G) Y) (Square G Y) :=
    ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  let μ' : Pairing (σ.along (.snd G G)) (σ.along (.fst G G))
    (trivialTwisting (G × G) (Square G Y) ℂ) f' := scalarPairingTo _ _ _
  have hf' : IsHomeomorph f'.1 := (Homeomorph.prodComm Y Y).isHomeomorph
  exact (Pairing.classMap_degreeProduct (s := .swap G G) σ.squarePairing μ' (isBundleMap_swap G Y)
    _ rfl rfl (fun _ _ => rfl) .id hf' x y).trans
      (Pairing.degreeProduct_exchange σ.squarePairing μ' (fun _ _ => rfl) rfl rfl .id hf' y x)

/-- An exterior product that is zero for `G × G` is zero for the diagonal action of `G`. -/
theorem isProduct_of_degreeProduct_eq_zero {x : σ.TwistedKDegree a} {y : σ.TwistedKDegree b}
    (h : σ.squarePairing.degreeProduct .id a b x y = 0) :
    (scalarPairingTo (σ.suspension a) (σ.suspension b) ⟨.id _, fun _ _ => rfl⟩).IsProduct
      x.1 y.1 0 := by
  let δ := ContinuousMonoidHom.diag G
  let k : (Y × EuclideanSpace ℝ (Fin a)) × (Y × EuclideanSpace ℝ (Fin b)) ≃ₜ
      (Y × Y) × EuclideanSpace ℝ (Fin (a + b)) :=
    (Homeomorph.prodProdProdComm _ _ _ _).trans
      ((Homeomorph.refl _).prodCongr EuclideanSpace.finAddEquivProd.symm.toHomeomorph)
  have h₁ : IsBundleMap (σ.along ((ContinuousMonoidHom.fst G G).comp δ))
    ((σ.along (.fst G G)).along δ) id id :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap (σ.along ((ContinuousMonoidHom.snd G G).comp δ))
    ((σ.along (.snd G G)).along δ) id id :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₀ : IsBundleMap (trivialTwisting G (Suspended G Y a × Suspended G Y b) ℂ)
      (((trivialTwisting (G × G) (Square G Y) ℂ).suspension (a + b)).along δ)
      (fun q => Along.mk δ (((q.1.1, q.2.1), WithTrivialAction.mk
        (EuclideanSpace.finAddEquivProd.symm (q.1.2.out, q.2.2.out)))))
      (fun q => Along.mk δ ⟨(((q.1.1.1, q.1.2.1), WithTrivialAction.mk
        (EuclideanSpace.finAddEquivProd.symm (q.1.1.2.out, q.1.2.2.out))),
          ((q.1.1.1, q.1.2.1), q.2)), rfl⟩) :=
    ⟨Continuous.subtype_mk ((k.continuous.comp continuous_fst).prodMk
      ((continuous_fst.comp (k.continuous.comp continuous_fst)).prodMk continuous_snd)) _,
        fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp : (σ.squarePairing.suspended a b).IsProduct (σ.alongClass (.fst G G) a x).val
    (σ.alongClass (.snd G G) b y).val 0 :=
      (Pairing.exteriorProduct_eq_iff (σ.squarePairing.suspended a b) _
        (σ.alongClass (.fst G G) a x) (σ.alongClass (.snd G G) b y) 0).1 h
  have h₃ := hp.k0Map
    (μ' := scalarPairingTo (σ.suspension a) (σ.suspension b) ⟨.id _, fun _ _ => rfl⟩)
    IsHomeomorph.id (h₁.suspension continuous_id a) (isProperMap_id.prodMap isProperMap_id)
    (h₂.suspension continuous_id b) (isProperMap_id.prodMap isProperMap_id) h₀
    k.isHomeomorph.isProperMap rfl rfl
    fun p q => Subtype.ext (Prod.ext rfl (Prod.ext (Prod.ext p.2 q.2) rfl))
  rw [map_zero] at h₃
  exact (congrArg₂ (fun u w => Pairing.IsProduct _ u w _)
    (congrArg Subtype.val ((alongClass_alongClass (.fst G G) δ a x).trans (alongClass_id a x)))
    (congrArg Subtype.val
      ((alongClass_alongClass (.snd G G) δ b y).trans (alongClass_id b y)))).mp h₃

/-- If an exterior square is its own opposite, then the double of the class times the class is zero
for the diagonal action. -/
theorem isProduct_add_self {x : σ.TwistedKDegree a}
    (h : -σ.squarePairing.degreeProduct .id a a x x = σ.squarePairing.degreeProduct .id a a x x) :
    (scalarPairingTo (σ.suspension a) (σ.suspension a) ⟨.id _, fun _ _ => rfl⟩).IsProduct
      (x + x).1 x.1 0 := by
  refine σ.isProduct_of_degreeProduct_eq_zero ?_
  rw [map_add, AddMonoidHom.add_apply]
  exact (congrArg (· + σ.squarePairing.degreeProduct .id a a x x) h.symm).trans (neg_add_cancel _)

end CompactOperatorBundle

end KTheory
