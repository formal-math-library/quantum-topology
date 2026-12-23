/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.PontryaginProduct
import Canon.Lemmas.KTheory.ExchangedFactors

/-!
# The Pontryagin product in the degree of a representation

Let a compact group `G` of unitary matrices act on itself by conjugation.  The product of
`ConjugationTwisting.IsPontryaginProduct` lives in the degree of `ℝ^d`, `d` the dimension of `G`,
and needs spinors of `𝔤 × ℝ^d`, which not every group has.  A representation `W` of `G` may take
the place of `ℝ^d`.  For `W = 𝔤` the spinors are those of the complex representation `𝔤 ⊗ ℂ`, which
every compact group has.

## Main definitions

* `KTheory.ConjugationTwisting.TwistedKRep`: the twisted group in the degree of `W`.
* `KTheory.ConjugationTwisting.IsPontryaginProductIn`: the product in the degree of `W`.

## Main results

* `KTheory.ConjugationTwisting.isPontryaginProduct_iff_isPontryaginProductIn`: the case of `ℝ^d`.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (W : Type*) [TopologicalSpace W] [MulAction G W]

/-- The multiplication on pairs of points of `G × W`. -/
def repMul : EquivariantMap G ((Conjugation G × W) × (Conjugation G × W)) (Conjugation G) :=
  ⟨Conjugation.mulMap.1.comp ⟨fun y => (y.1.1, y.2.1), by fun_prop⟩,
    fun g y => Conjugation.mulMap.2 g (y.1.1, y.2.1)⟩

/-- The tubular neighbourhood `mulTube` of the multiplication, times the coordinates in `W × W`. -/
def repTube (δ : ℝ) :
    EquivariantMap G (((Conjugation G × W) × (Conjugation G × W)) × MatrixConj G)
      (((Conjugation G × W) × MatrixConj G) × (AdjointSpace G × W)) :=
  let r (q : ((Conjugation G × W) × (Conjugation G × W)) × MatrixConj G) :=
    (mulTube (d := 0) δ).1 (((q.1.1.1, .mk 0), (q.1.2.1, .mk 0)), q.2)
  ⟨⟨fun q => (((((r q).1.1.1, q.1.1.2), (r q).1.2), ((r q).2.1, q.1.2.2))), by fun_prop⟩,
    fun g q => by
      have h := (mulTube (G := G) (d := 0) δ).2 g (((q.1.1.1, .mk 0), (q.1.2.1, .mk 0)), q.2)
      exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun z => z.1.1.1) h) rfl)
        (congrArg (fun z => z.1.2) h)) (Prod.ext (congrArg (fun z => z.2.1) h) rfl)⟩

/-- The product of the points of `(G × W)² × M`, `M` the matrices. -/
abbrev repSource [ContinuousSMul G W] :
    EquivariantMap G (((Conjugation G × W) × (Conjugation G × W)) × MatrixConj G) (Conjugation G) :=
  compFst (repMul G W)

/-- The first point of `G × W × M`, `M` the matrices. -/
abbrev repBase [ContinuousSMul G W] :
    EquivariantMap G ((Conjugation G × W) × MatrixConj G) (Conjugation G) :=
  compFst EquivariantMap.fst

/-- The first point of `G × W × M × 𝔤 × W`. -/
abbrev repTarget [ContinuousSMul G W] :
    EquivariantMap G (((Conjugation G × W) × MatrixConj G) × (AdjointSpace G × W))
      (Conjugation G) :=
  compFst (repBase G W)

variable {G W} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [ContinuousSMul G W]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The twisting of `G × W`. -/
abbrev repTwisting (W : Type*) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] :=
  τ.pullback (EquivariantMap.fst : EquivariantMap G (Conjugation G × W) (Conjugation G))

variable {τ}

/-- The pairing of the twisting of `G × W` with itself that an isomorphism over the multiplication
gives. -/
def repSquare (μ : MultiplicationIso τ) (W : Type*) [TopologicalSpace W] [MulAction G W]
    [ContinuousSMul G W] : Pairing (repTwisting τ W) (repTwisting τ W) (τ.pullback (repMul G W))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G
        ((Conjugation G × W) × (Conjugation G × W)) ((Conjugation G × W) × (Conjugation G × W))) :=
  μ.pulled fun _ => rfl

variable [CompactSpace G] [T2Space W]

variable (τ) in
/-- The **twisted `K`-group in the degree `-W`** of a representation `W`, `K^{τ-W}_G(G)`: the
twisted group with compact supports of `G × W`. -/
def TwistedKRep (W : Type*) [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    [T2Space W] : Type _ :=
  ↥(repTwisting τ W).twistedK

instance : AddCommGroup (TwistedKRep τ W) :=
  inferInstanceAs (AddCommGroup ↥(repTwisting τ W).twistedK)

variable [AddCommGroup W] [Module ℝ W] {q : AdjointSpace G × W → ℝ}

/-- The class `y` is the **Pontryagin product** of `a` and `b` **in the degree `-W` of a
representation** `W` of the group, of the dimension of the group: the push-forward `m_!(a ⊠ b)` of
their exterior product along the multiplication `m : G × G → G`, for classes in `K^τ_G(G × W)` with
compact supports.  The spinors `S` of `𝔤 × W` orient the multiplication; those of the matrices stand
on both sides, as in `IsPontryaginProduct`, which is the case of `ℝ^d` with trivial action.

Every compact group has this product for `W = 𝔤`: the representation `𝔤 × 𝔤` is the complex one
`𝔤 ⊗ ℂ`, so it has spinors, `KTheory.Spinors.nonempty_spinorModule_adjoint_prod`.  The twisting of
`K^τ_G(G × 𝔤)` is `τ` with the shift by the adjoint representation.

See more: fht-consistent-orientation-moduli p.6
See more: fht-consistent-orientation-moduli p.9
Convention: the twisting of the adjoint representation `𝔤` is read as compact supports on `𝔤`, to which the Thom isomorphism identifies it; the isomorphism `μ` of twistings and the spinors are arguments; `W` may be any representation of the dimension of `𝔤` for which `𝔤 × W` has spinors. -/
def IsPontryaginProductIn (μ : MultiplicationIso τ) (S : SpinorModule G (AdjointSpace G × W) q)
    (M : SpinorModule G (MatrixConj G) MatrixConj.form) (a b y : TwistedKRep τ W) : Prop :=
  μ.IsAssociative ∧ Module.finrank ℝ W = Module.finrank ℝ (AdjointSpace G) ∧
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ hδ : IsOpenEmbedding (repTube G W δ).1,
    τ.pushOpen (repSource G W) (repTarget G W) (repTube G W δ) (fun _ => rfl) hδ
        (τ.thomHom (repMul G W) M ((repSquare μ W).exteriorProduct IsHomeomorph.id a b)).1 =
      (τ.thomHom (repBase G W) S (τ.thomHom (EquivariantMap.fst :
        EquivariantMap G (Conjugation G × W) (Conjugation G)) M y)).1

variable {d : ℕ}

omit [CompactSpace G] in
/-- Push-forwards along equal tubes agree. -/
private theorem pushOpen_tube_congr {j j' : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)} (h : j = j')
    (hX : ∀ y, (targetMap d).1 (j.1 y) = (sourceMap d).1 y)
    (hX' : ∀ y, (targetMap d).1 (j'.1 y) = (sourceMap d).1 y)
    (z : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action)
    (w : equivariantK0 (τ.pullback (targetMap (G := G) d)).action) :
    (∃ hj : IsOpenEmbedding j.1, τ.pushOpen (sourceMap d) (targetMap d) j hX hj z = w) ↔
      ∃ hj : IsOpenEmbedding j'.1, τ.pushOpen (sourceMap d) (targetMap d) j' hX' hj z = w := by
  subst h
  exact Iff.rfl

/-- **The product in degree `-d`** is that in the degree of the trivial representation `ℝ^d`. -/
theorem isPontryaginProduct_iff_isPontryaginProductIn (μ : MultiplicationIso τ)
    (S : SpinOrientation G d) (a b y : τ.TwistedKDegree d) :
    IsPontryaginProduct τ μ S a b y ↔ IsPontryaginProductIn μ S.lie S.matrices a b y := by
  have h : Module.finrank ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) = d :=
    finrank_euclideanSpace_fin
  refine and_congr_right fun _ => and_congr (by rw [h]) (Filter.eventually_congr
    (.of_forall fun δ => ?_))
  refine (pushOpen_tube_congr (j' := repTube G (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) δ)
    (Subtype.ext (ContinuousMap.ext fun _ => rfl)) _ (fun _ => rfl) _ _).trans
    (exists_congr fun hδ => iff_of_eq (congrArg₂ Eq rfl rfl))

end KTheory.ConjugationTwisting
