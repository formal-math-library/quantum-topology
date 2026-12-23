import Canon.AlgebraicTopology.HQFT.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Lifts of characteristic maps through a map of target spaces

For a continuous map `p : E → X`, the lifts of the characteristic map of an X-manifold or of an
X-cobordism through `p` form a set. An X-homeomorphism carries lifts to lifts, a lift on an
X-cobordism restricts to lifts on its two bases, and a lift on a disjoint union restricts to a
pair of lifts on the pieces. The free modules on these sets, with the maps induced by transport
and by restriction to the bases, are the data of the homotopy quantum field theory that counts
lifts through a covering map `p` with finite fibres (`Canon.Lemmas.HQFT.Cover.Theory`).

## Main definitions

* `HQFT.Model.Lifts p g`: the lifts of `g` through `p`.
* `HQFT.Model.liftsCongr p f`: transport of lifts along an X-homeomorphism `f`.
* `HQFT.Model.Lifts.res₀`, `HQFT.Model.Lifts.res₁`: restriction of a lift on an X-cobordism to
  its two bases.
* `HQFT.Model.CoverSpace p K M`: the free module on the lifts of the characteristic map of `M`.
* `HQFT.Model.coverAct p K f`, `HQFT.Model.coverTau p K W`: the maps of these modules given by an
  X-homeomorphism and by an X-cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X]

/-- The lifts of a continuous map `g : Z → X` through `p : E → X`: the continuous maps
`G : Z → E` with `p ∘ G = g`. -/
abbrev Lifts (p : C(E, X)) {Z : Type} [TopologicalSpace Z] (g : C(Z, X)) : Type :=
  {G : C(Z, E) // ∀ z, p (G z) = g z}

namespace Lifts

variable {p : C(E, X)} {Z Z' Z'' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
  [TopologicalSpace Z''] {g : C(Z, X)} {g' : C(Z', X)} {g'' : C(Z'', X)}

/-- Two lifts with the same values are equal. -/
theorem ext {G G' : Lifts p g} (h : ∀ z, G.1 z = G'.1 z) : G = G' :=
  Subtype.ext (ContinuousMap.ext h)

/-- The lift `G ∘ φ` of `g'`, for a lift `G` of `g` and a continuous map `φ` with `g ∘ φ = g'`. -/
def pull (φ : C(Z', Z)) (h : ∀ z, g (φ z) = g' z) (G : Lifts p g) : Lifts p g' :=
  ⟨G.1.comp φ, fun z => (G.2 (φ z)).trans (h z)⟩

@[simp]
theorem pull_apply (φ : C(Z', Z)) (h : ∀ z, g (φ z) = g' z) (G : Lifts p g) (z : Z') :
    (G.pull φ h).1 z = G.1 (φ z) :=
  rfl

end Lifts

variable {x : X} {n : ℕ} (p : C(E, X))

/-- Transport of the lifts of the characteristic map along an X-homeomorphism `f : M → N`: a lift
`G` on `M` goes to the lift `G ∘ f⁻¹` on `N`. -/
def liftsCongr {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) :
    Lifts p M.charMap ≃ Lifts p N.charMap where
  toFun := Lifts.pull ⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩ fun z => by
    simpa using (f.charMap_comp (f.toDiffeomorph.symm z)).symm
  invFun := Lifts.pull ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ f.charMap_comp
  left_inv G := Lifts.ext fun z => by simp
  right_inv G := Lifts.ext fun z => by simp

variable {p} in
theorem liftsCongr_apply {M N : XManifold.{0} X x n} (f : M.XHomeomorph N)
    (G : Lifts p M.charMap) (m : M.M) : (liftsCongr p f G).1 (f.toDiffeomorph m) = G.1 m := by
  simp [liftsCongr]

variable {p} in
theorem liftsCongr_symm_apply {M N : XManifold.{0} X x n} (f : M.XHomeomorph N)
    (G : Lifts p N.charMap) (m : M.M) :
    ((liftsCongr p f).symm G).1 m = G.1 (f.toDiffeomorph m) :=
  rfl

/-- Transport along a composite of X-homeomorphisms is the composite of the transports. -/
theorem liftsCongr_trans {M N L : XManifold.{0} X x n} (f : M.XHomeomorph N)
    (g : N.XHomeomorph L) (h : M.XHomeomorph L)
    (hfg : ∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) :
    liftsCongr p h = (liftsCongr p f).trans (liftsCongr p g) := by
  refine Equiv.ext fun G => Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, h.toDiffeomorph m = z :=
    ⟨h.toDiffeomorph.symm z, h.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply, hfg, Equiv.trans_apply, liftsCongr_apply, liftsCongr_apply]

variable {p}

/-- The restriction of a lift on an X-cobordism to its incoming base. -/
def Lifts.res₀ {W : XCobordism.{0} X x n} (G : Lifts p W.charMap) : Lifts p W.xBase₀.charMap :=
  G.pull ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ fun _ => rfl

/-- The restriction of a lift on an X-cobordism to its outgoing base. -/
def Lifts.res₁ {W : XCobordism.{0} X x n} (G : Lifts p W.charMap) : Lifts p W.xBase₁.charMap :=
  G.pull ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ fun _ => rfl

/-- The restrictions of a lift on a disjoint union of X-manifolds to the two pieces. -/
def liftsProdMap {M N L : XManifold.{0} X x n} (D : M.DisjointUnion N L)
    (G : Lifts p L.charMap) : Lifts p M.charMap × Lifts p N.charMap :=
  (G.pull ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ D.charMap_i,
    G.pull ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩ D.charMap_j)

/-- The restrictions of a lift on a disjoint union of X-cobordisms to the two pieces. -/
def liftsProdMapCob {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W)
    (G : Lifts p W.charMap) : Lifts p W₁.charMap × Lifts p W₂.charMap :=
  (G.pull ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ D.charMap_i,
    G.pull ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩ D.charMap_j)

variable (K : Type w) [CommRing K] (p)

/-- The free `K`-module on the lifts of the characteristic map of an X-manifold `M` through
`p`. -/
abbrev CoverSpace (M : XManifold.{0} X x n) : Type w :=
  Lifts p M.charMap →₀ K

/-- The isomorphism of the free modules on lifts given by an X-homeomorphism: a basis vector
goes to the basis vector of the transported lift. -/
def coverAct {M N : XManifold.{0} X x n} (f : M.XHomeomorph N) :
    CoverSpace p K M ≃ₗ[K] CoverSpace p K N :=
  Finsupp.domLCongr (liftsCongr p f)

variable {p K} in
@[simp]
theorem coverAct_single {M N : XManifold.{0} X x n} (f : M.XHomeomorph N)
    (G : Lifts p M.charMap) (r : K) :
    coverAct p K f (Finsupp.single G r) = Finsupp.single (liftsCongr p f G) r :=
  Finsupp.domLCongr_single _ _ _

/-- The isomorphism of a composite of X-homeomorphisms is the composite of the isomorphisms. -/
theorem coverAct_trans {M N L : XManifold.{0} X x n} (f : M.XHomeomorph N)
    (g : N.XHomeomorph L) (h : M.XHomeomorph L)
    (hfg : ∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) :
    coverAct p K h = (coverAct p K f).trans (coverAct p K g) := by
  refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun G r => ?_)
  simp [liftsCongr_trans p f g h hfg]

/-- The sum of the basis vectors of the outgoing restrictions of the lifts on an X-cobordism `W`
with a given incoming restriction `a`. -/
def coverTauVec (W : XCobordism.{0} X x n) (a : Lifts p W.xBase₀.charMap) :
    CoverSpace p K W.xBase₁ :=
  ∑ᶠ G : {G : Lifts p W.charMap // G.res₀ = a}, Finsupp.single G.1.res₁ (1 : K)

/-- The homomorphism of the free modules on lifts given by an X-cobordism `W`: the basis vector
of a lift `a` on the incoming base goes to the sum of the basis vectors of the outgoing
restrictions of the lifts on `W` that restrict to `a`. -/
def coverTau (W : XCobordism.{0} X x n) : CoverSpace p K W.xBase₀ →ₗ[K] CoverSpace p K W.xBase₁ :=
  Finsupp.linearCombination K (coverTauVec p K W)

variable {p K} in
theorem coverTau_single (W : XCobordism.{0} X x n) (a : Lifts p W.xBase₀.charMap) (r : K) :
    coverTau p K W (Finsupp.single a r) = r • coverTauVec p K W a :=
  Finsupp.linearCombination_single K r a

end HQFT.Model
