import Canon.Lemmas.HigherFusion.Ribbon.Bun.Nerve
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Velocities

/-!
# Constructible bundles with a solid framing

The tangent spaces of the strata of the fibres of a constructible bundle over the simplex form a
functor from the exit paths of its total space to the vector spaces and their injections, the
fibrewise constructible tangent bundle.  A solid framing is an injection of it into the trivial
bundle `ℝ³`, that is a lift of the functor to the vector spaces with an injection to `ℝ³` (Ayala and
Francis, page 6 and Definition 2.33).  We write it as the velocities in `ℝ³` that it gives to the
smooth curves in the strata of the fibres.

## Main definitions

* `HigherFusion.SmoothSpace.IsFraming`: the solid framings.
* `HigherFusion.framedBun`: the constructible bundles over the simplices with a solid framing, and
  their isomorphisms, as nerves of simplicial groupoids.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)
open WalledBundle (velocity)

variable {P Q : ParameterSpace} {l m n q : ℕ}

namespace SmoothSpace

variable {X : SmoothSpace P n} {φ : P.Point × stdSimplex ℝ (Fin (n + 1)) → (ℝ → Place) → Fin 3 → ℝ}

variable (X φ) in
/-- The vectors `φ s γ` of `ℝ³` are the velocities of the curves `γ` in the strata of the fibres
over `s` for a solid framing: they are given by a lift of the tangent functor of a resolution. The
choice of the resolution does not matter: every resolution has exactly one such lift
(`HigherFusion.WalledBundle.existsUnique_velocity_eq`). The lift is strict, while the source's is
one up to coherent homotopy. -/
structure IsFraming : Prop where
  eq_zero : ∀ s γ, ¬X.IsCurve s γ → φ s γ = 0
  exists_lift : ∃ B : WalledBundle P n, B.HasConstructibleLinks ∧ ∃ f g,
    X.IsSmoothMap B.smoothSpace f ∧ B.smoothSpace.IsSmoothMap X g ∧
      (∀ x ∈ X.space, g (x.1, f x) = x.2) ∧ (∀ y ∈ B.smoothSpace.space, f (y.1, g y) = y.2) ∧
        ∃ ψ : B.frames.Framing 3, ∀ s γ, X.IsCurve s γ →
          φ s γ = velocity ψ s fun t => f (s, γ t)

/-- Solid framings restrict along smooth maps of the parameters. -/
theorem IsFraming.pull (h : X.IsFraming φ) {g : Q.Point → P.Point} (hg : IsSmooth g) :
    (X.pull g hg).IsFraming fun s => φ (g s.1, s.2) where
  eq_zero _ γ hs := h.eq_zero _ γ (mt (isCurve_pull hg).2 hs)
  exists_lift := by
    obtain ⟨B, hB, f, f', hf, hf', h₁, h₂, ψ, hψ⟩ := h.exists_lift
    have hB' := B.smoothSpace_pull hg
    refine ⟨B.pull g hg, hB.pull hg, _, _, hB' ▸ hf.pull hg, hB' ▸ hf'.pull hg, fun _ => h₁ _,
      fun _ hy => h₂ _ (hB' ▸ hy), ψ.comap (B.pullFrames hg), fun s γ hγ => ?_⟩
    exact (hψ _ γ ((isCurve_pull hg).1 hγ)).trans
      (WalledBundle.velocity_comap_pullFrames hg ψ s _).symm

/-- Solid framings restrict along operators of the simplex. -/
theorem IsFraming.reindex (h : X.IsFraming φ) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (X.reindex θ).IsFraming fun s => φ (s.1, stdSimplex.map θ s.2) where
  eq_zero _ γ hs := h.eq_zero _ γ (mt (isCurve_reindex θ).2 hs)
  exists_lift := by
    obtain ⟨B, hB, f, f', hf, hf', h₁, h₂, ψ, hψ⟩ := h.exists_lift
    have hB' := B.smoothSpace_reindex θ
    refine ⟨B.reindex θ, hB.reindex θ, _, _, hB' ▸ hf.reindex θ, hB' ▸ hf'.reindex θ, fun _ => h₁ _,
      fun _ hy => h₂ _ (hB' ▸ hy), ψ.comap (B.reindexFrames θ), fun s γ hγ => ?_⟩
    exact (hψ _ γ ((isCurve_reindex θ).1 hγ)).trans
      (WalledBundle.velocity_comap_reindexFrames θ ψ s _).symm

/-- A chain of `q` isomorphisms of families over `P` of constructible bundles over the `n`-simplex
with solid framings that the isomorphisms preserve. -/
@[ext]
structure FramedChain (P : ParameterSpace) (q n : ℕ) where
  /-- The chain without the framings. -/
  chain : Chain P q n
  /-- The framings. -/
  framing : Fin (q + 1) → P.Point × stdSimplex ℝ (Fin (n + 1)) → (ℝ → Place) → Fin 3 → ℝ
  isFraming : ∀ a, (chain.bundle a).IsFraming (framing a)
  iso : ∀ a b s γ, (chain.bundle a).IsCurve s γ →
    framing b s (fun t => chain.iso a b (s, γ t)) = framing a s γ

namespace FramedChain

/-- The restriction of a chain along a smooth map of the parameters. -/
def pull (c : FramedChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    FramedChain P q n where
  chain := c.chain.pull g hg
  framing a s := c.framing a (g s.1, s.2)
  isFraming a := (c.isFraming a).pull hg
  iso a b _ γ h := c.iso a b _ γ ((isCurve_pull hg).1 h)

/-- The restriction of a chain along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : FramedChain P q n) : FramedChain P q m where
  chain := c.chain.reindex θ
  framing a s := c.framing a (s.1, stdSimplex.map θ s.2)
  isFraming a := (c.isFraming a).reindex θ
  iso a b _ γ h := c.iso a b _ γ ((isCurve_reindex θ).1 h)

/-- Some of the bundles of a chain with their isomorphisms. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : FramedChain P q n) :
    FramedChain P p n where
  chain := c.chain.select β
  framing a := c.framing (β a)
  isFraming a := c.isFraming (β a)
  iso a b := c.iso (β a) (β b)

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : FramedChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

/-- Restriction along the identity changes nothing. -/
theorem reindex_id (c : FramedChain P q n) : c.reindex OrderHom.id = c := by
  refine FramedChain.ext c.chain.reindex_id (funext fun a => funext fun s => ?_)
  exact congrArg (fun x => c.framing a (s.1, x)) (stdSimplex.map_id_apply s.2)

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (c : FramedChain P q n) (θ : Fin (m + 1) →o Fin (n + 1))
    (φ : Fin (l + 1) →o Fin (m + 1)) : c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  refine FramedChain.ext (c.chain.reindex_comp θ φ) (funext fun a => funext fun s => ?_)
  exact congrArg (fun x => c.framing a (s.1, x)) (stdSimplex.map_comp_apply φ θ s.2).symm

end FramedChain

/-- The simplicial set of the chains of `q` isomorphisms of families over simplices of solidly
framed constructible bundles over the `n`-simplex. -/
def framedChains (q n : ℕ) : SSet.{0} where
  obj L := FramedChain (simplex L.unop.len) q n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

end SmoothSpace

open SmoothSpace

/-- The constructible bundles of manifolds with walls over the simplices, with a solid framing
(Ayala and Francis, Definitions 2.3 and 2.33), as the nerves of simplicial groupoids.  In degree
`(n, a)` the `p`-simplices are the chains of `a` isomorphisms, which preserve the framings, of
families over the `p`-simplex of solidly framed constructible bundles over the `n`-simplex. -/
def framedBun : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => framedChains A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom (FramedChain.select β.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (FramedChain.reindex θ.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact FramedChain.reindex_id c
  map_comp θ φ := by
    ext A L c : 5
    exact FramedChain.reindex_comp c θ.unop.toOrderHom φ.unop.toOrderHom

end HigherFusion

end
