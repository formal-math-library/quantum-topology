/-
Chains of a category of oriented families of surfaces with open and closed boundaries.
-/
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.StatementNotions.OpenModuli.CrossLaws
import Canon.StatementNotions.OpenModuli.OpenBoundary

/-!
# Chains of a category enriched in oriented simplicial sets

The moduli spaces of surfaces with open and closed boundaries, each with its determinant line, form
a symmetric monoidal category enriched in spaces with graded local systems.  `OrientedCategory` says
this for simplicial sets of oriented simplices.  The operations on the chains with coefficients in
the `d`-th power of the lines satisfy the laws of a differential graded symmetric monoidal category.

## Main definitions

* `FurtherNotions.OpenClosedModuli.OrientedCategory`: the enriched symmetric monoidal categories.
-/

open CategoryTheory Simplicial ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- A union with no boundaries on the left has the same boundaries. -/
def emptyUnion {L : Type u} (α : OpenClosedBoundary L) :
    BoundaryIso ((OpenBoundary.empty L).1.union α) α :=
  OpenClosed.unitLeftIso (K := ℤ) (d := 0) ⟨α⟩

/-- A symmetric monoidal category on the boundary types, enriched in spaces with graded local
systems, such as the moduli spaces of surfaces with their determinant lines.  Composition takes
the later morphism first.  The identifications of boundary types act by constant morphisms of degree
`0`, the strips; rebracketing and exchange of unions are strips. -/
structure OrientedCategory (L : Type u) where
  /-- The morphisms. -/
  hom : OpenClosedBoundary L → OpenClosedBoundary L → OrientedSimplicialSet.{u}
  /-- The morphism of an identification. -/
  strip : ∀ {α β : OpenClosedBoundary L} (n : ℕ), BoundaryIso α β → (hom α β).simplices _⦋n⦌
  /-- Composition. -/
  comp : ∀ α β γ : OpenClosedBoundary L, OrientedPairing (hom β γ) (hom α β) (hom α γ)
  /-- The union of morphisms. -/
  union : ∀ α α' β β' : OpenClosedBoundary L,
    OrientedPairing (hom α α') (hom β β') (hom (α.union β) (α'.union β'))
  map_strip : ∀ {α β : OpenClosedBoundary L} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : BoundaryIso α β),
    (hom α β).simplices.map θ.op (strip n e) = strip m e
  degree_strip : ∀ {α β : OpenClosedBoundary L} (n : ℕ) (e : BoundaryIso α β),
    (hom α β).degree (strip n e) = 0
  comp_assoc : ∀ {α β γ δ : OpenClosedBoundary L} (n : ℕ) (z : (hom γ δ).simplices _⦋n⦌)
    (y : (hom β γ).simplices _⦋n⦌) (x : (hom α β).simplices _⦋n⦌),
    (comp α β δ).toFun n ((comp β γ δ).toFun n z y) x =
      (comp α γ δ).toFun n z ((comp α β γ).toFun n y x)
  strip_comp : ∀ {α β : OpenClosedBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp α β β).toFun n (strip n (BoundaryIso.refl β)) x = x
  comp_strip : ∀ {α β : OpenClosedBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp α α β).toFun n x (strip n (BoundaryIso.refl α)) = x
  strip_trans : ∀ {α β γ : OpenClosedBoundary L} (n : ℕ) (e : BoundaryIso α β)
    (f : BoundaryIso β γ), (comp α β γ).toFun n (strip n f) (strip n e) = strip n (e.trans f)
  union_strip : ∀ {α α' β β' : OpenClosedBoundary L} (n : ℕ) (e : BoundaryIso α α')
    (f : BoundaryIso β β'), (union α α' β β').toFun n (strip n e) (strip n f) =
      strip (α := α.union β) (β := α'.union β') n (e.union f)
  interchange : ∀ {α α' α'' β β' β'' : OpenClosedBoundary L} (n : ℕ)
    (x' : (hom α' α'').simplices _⦋n⦌) (y' : (hom β' β'').simplices _⦋n⦌)
    (x : (hom α α').simplices _⦋n⦌) (y : (hom β β').simplices _⦋n⦌),
    (comp _ _ _).toFun n ((union α' α'' β' β'').toFun n x' y') ((union α α' β β').toFun n x y) =
      (hom (α.union β) (α''.union β'')).turn ((hom β' β'').degree y' * (hom α α').degree x)
        ((union α α'' β β'').toFun n ((comp α α' α'').toFun n x' x)
          ((comp β β' β'').toFun n y' y))
  union_assoc : ∀ {α α' β β' γ γ' : OpenClosedBoundary L} (n : ℕ) (x : (hom α α').simplices _⦋n⦌)
    (y : (hom β β').simplices _⦋n⦌) (z : (hom γ γ').simplices _⦋n⦌),
    (comp ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))).toFun n
        (strip n (BoundaryIso.assoc α' β' γ'))
        ((union _ _ γ γ').toFun n ((union α α' β β').toFun n x y) z) =
      (comp ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))).toFun n
        ((union α α' _ _).toFun n x ((union β β' γ γ').toFun n y z))
        (strip n (BoundaryIso.assoc α β γ))
  union_swap : ∀ {α α' β β' : OpenClosedBoundary L} (n : ℕ) (x : (hom α α').simplices _⦋n⦌)
    (y : (hom β β').simplices _⦋n⦌),
    (comp (α.union β) (α'.union β') (β'.union α')).toFun n
        (strip n (BoundaryIso.swap α' β')) ((union α α' β β').toFun n x y) =
      (hom (α.union β) (β'.union α')).turn ((hom α α').degree x * (hom β β').degree y)
        ((comp (α.union β) (β.union α) (β'.union α')).toFun n
          ((union β β' α α').toFun n y x) (strip n (BoundaryIso.swap α β)))
  union_empty : ∀ {α β : OpenClosedBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp ((OpenBoundary.empty L).1.union α) ((OpenBoundary.empty L).1.union β) β).toFun n
        (strip n (emptyUnion β))
        ((union _ _ α β).toFun n (strip n (BoundaryIso.refl (OpenBoundary.empty L).1)) x) =
      (comp ((OpenBoundary.empty L).1.union α) α β).toFun n x (strip n (emptyUnion α))

namespace OrientedCategory

open OrientedSimplicialSet OrientedPairing

variable {L : Type u} (S : OrientedCategory L) {K : Type u} [CommRing K] {d : ℤ}
  {α β γ δ : OpenClosedBoundary L}

variable (K d) in
/-- The chain of an identification. -/
def stripChain (e : BoundaryIso α β) : (S.hom α β).Chains K d := chain K d (S.strip 0 e)

theorem comp_stripChain_left (e : BoundaryIso β γ) {n : ℕ} (x : (S.hom α β).simplices _⦋n⦌) :
    (S.comp α β γ).cross K d (S.stripChain K d e) (chain K d x) =
      chain K d ((S.comp α β γ).toFun n (S.strip n e) x) := by
  rw [stripChain, cross_vertex_left _ _ (S.degree_strip 0 e) _
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip]

theorem comp_stripChain_right {n : ℕ} (x : (S.hom β γ).simplices _⦋n⦌) (e : BoundaryIso α β) :
    (S.comp α β γ).cross K d (chain K d x) (S.stripChain K d e) =
      chain K d ((S.comp α β γ).toFun n x (S.strip n e)) := by
  rw [stripChain, cross_vertex_right _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip]

theorem comp_stripChain_stripChain (e : BoundaryIso α β) (f : BoundaryIso β γ) :
    (S.comp α β γ).cross K d (S.stripChain K d f) (S.stripChain K d e) =
      S.stripChain K d (e.trans f) :=
  (S.comp_stripChain_left f (S.strip 0 e)).trans (congrArg _ (S.strip_trans 0 e f))

theorem union_stripChain (e : BoundaryIso α γ) (f : BoundaryIso β δ) :
    (S.union α γ β δ).cross K d (S.stripChain K d e) (S.stripChain K d f) =
      S.stripChain (α := α.union β) (β := γ.union δ) K d (e.union f) := by
  refine (cross_vertex_left _ _ (S.degree_strip 0 e) _ (𝟙 _)).trans (congrArg _ ?_)
  rw [S.map_strip, S.union_strip]

theorem stripChain_mem (e : BoundaryIso α β) :
    S.stripChain K d e ∈ (S.hom α β).ofDegree K d 0 := by
  have h := chain_mem (K := K) (d := d) (S.strip 0 e)
  rwa [S.degree_strip, Nat.cast_zero, mul_zero, add_zero] at h

theorem boundary_stripChain (e : BoundaryIso α β) :
    OrientedSimplicialSet.boundary K d (S.hom α β) (S.stripChain K d e) = 0 :=
  boundary_chain_zero _

/-- Gluing an identification to the outgoing boundaries. -/
def after (α : OpenClosedBoundary L) (e : BoundaryIso β γ) : (S.hom α β).Hom (S.hom α γ) where
  toFun n x := (S.comp α β γ).toFun n (S.strip n e) x
  map_toFun θ x := by rw [(S.comp α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.comp α β γ).reverse_right n _ _).symm
  degree_toFun n x := by rw [(S.comp α β γ).degree_toFun, S.degree_strip, zero_add]

/-- Gluing an identification to the incoming boundaries. -/
def before (e : BoundaryIso α β) (γ : OpenClosedBoundary L) : (S.hom β γ).Hom (S.hom α γ) where
  toFun n x := (S.comp α β γ).toFun n x (S.strip n e)
  map_toFun θ x := by rw [(S.comp α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.comp α β γ).reverse_left n _ _).symm
  degree_toFun n x := by rw [(S.comp α β γ).degree_toFun, S.degree_strip, add_zero]

/-- The union with strips on the right. -/
def unionRight (α β γ : OpenClosedBoundary L) :
    (S.hom α β).Hom (S.hom (α.union γ) (β.union γ)) where
  toFun n x := (S.union α β γ γ).toFun n x (S.strip n (BoundaryIso.refl γ))
  map_toFun θ x := by rw [(S.union α β γ γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.union α β γ γ).reverse_left n _ _).symm
  degree_toFun n x := by rw [(S.union α β γ γ).degree_toFun, S.degree_strip, add_zero]

/-- The union with strips on the left. -/
def unionLeft (α β γ : OpenClosedBoundary L) :
    (S.hom β γ).Hom (S.hom (α.union β) (α.union γ)) where
  toFun n x := (S.union α α β γ).toFun n (S.strip n (BoundaryIso.refl α)) x
  map_toFun θ x := by rw [(S.union α α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.union α α β γ).reverse_right n _ _).symm
  degree_toFun n x := by rw [(S.union α α β γ).degree_toFun, S.degree_strip, zero_add]

theorem mapChains_after (e : BoundaryIso β γ) (x : (S.hom α β).Chains K d) :
    (S.after α e).mapChains K d x = (S.comp α β γ).cross K d (S.stripChain K d e) x :=
  LinearMap.congr_fun (chains_ext fun x => by
    rw [comp_stripChain_left, Hom.mapChains_chain]
    rfl) x

theorem mapChains_before (e : BoundaryIso α β) (x : (S.hom β γ).Chains K d) :
    (S.before e γ).mapChains K d x = (S.comp α β γ).cross K d x (S.stripChain K d e) :=
  LinearMap.congr_fun (g := ((S.comp α β γ).cross K d).flip _) (chains_ext fun x => by
    rw [LinearMap.flip_apply, comp_stripChain_right, Hom.mapChains_chain]
    rfl) x

theorem comp_cross_assoc (h : (S.hom γ δ).Chains K d) (g : (S.hom β γ).Chains K d)
    (f : (S.hom α β).Chains K d) :
    (S.comp α β δ).cross K d ((S.comp β γ δ).cross K d h g) f =
      (S.comp α γ δ).cross K d h ((S.comp α β γ).cross K d g f) :=
  cross_assoc _ _ _ _ (fun n z y x => S.comp_assoc n z y x) h g f

theorem comp_stripChain_refl (f : (S.hom α β).Chains K d) :
    (S.comp α α β).cross K d f (S.stripChain K d (.refl α)) = f :=
  LinearMap.congr_fun (f := ((S.comp α α β).cross K d).flip (S.stripChain K d _))
    (g := LinearMap.id) (chains_ext fun x => by
      rw [LinearMap.flip_apply, comp_stripChain_right, S.comp_strip, LinearMap.id_apply]) f

theorem stripChain_refl_comp (f : (S.hom α β).Chains K d) :
    (S.comp α β β).cross K d (S.stripChain K d (.refl β)) f = f :=
  LinearMap.congr_fun (f := (S.comp α β β).cross K d (S.stripChain K d _)) (g := LinearMap.id)
    (chains_ext fun x => by rw [comp_stripChain_left, S.strip_comp, LinearMap.id_apply]) f

section Union

variable {α' α'' β' β'' γ' : OpenClosedBoundary L}

/-- A union is the composite of its two parts, the first one later. -/
theorem comp_unionRight_unionLeft (f : (S.hom α α').Chains K d) (g : (S.hom β β').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionRight α α' β').mapChains K d f)
      ((S.unionLeft α β β').mapChains K d g) = (S.union α α' β β').cross K d f g := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionRight α α' β')
    (S.unionLeft α β β') (Hom.refl _) f g).symm
  rw [Hom.mapChains_refl] at h
  refine h.trans (cross_congr (fun n a b => ?_) f g)
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, zero_mul, S.comp_strip, S.strip_comp]
  exact if_pos Even.zero

/-- A union is the composite of its two parts, the second one later, up to sign. -/
theorem comp_unionLeft_unionRight {p q : ℤ} {f : (S.hom α α').Chains K d}
    {g : (S.hom β β').Chains K d} (hf : f ∈ (S.hom α α').ofDegree K d p)
    (hg : g ∈ (S.hom β β').ofDegree K d q) :
    (S.comp _ _ _).cross K d ((S.unionLeft α' β β').mapChains K d g)
      ((S.unionRight α α' β).mapChains K d f) =
        (((p * q).negOnePow : ℤ) : K) • (S.union α α' β β').cross K d f g := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionLeft α' β β')
    (S.unionRight α α' β) (Hom.refl _) g f).symm
  rw [Hom.mapChains_refl] at h
  refine h.trans (cross_comm _ (fun n a b => ?_) hf hg)
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.strip_comp, S.comp_strip, mul_comm]

theorem comp_unionRight (f' : (S.hom α' α'').Chains K d) (f : (S.hom α α').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionRight α' α'' β).mapChains K d f')
      ((S.unionRight α α' β).mapChains K d f) =
        (S.unionRight α α'' β).mapChains K d ((S.comp _ _ _).cross K d f' f) := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionRight α' α'' β)
    (S.unionRight α α' β) (Hom.refl _) f' f).symm
  have h' := (S.comp α α' α'').cross_compHom (K := K) (d := d) (Hom.refl _) (Hom.refl _)
    (S.unionRight α α'' β) f' f
  rw [Hom.mapChains_refl] at h
  rw [Hom.mapChains_refl, Hom.mapChains_refl] at h'
  refine h.trans ((cross_congr (fun n a b => ?_) f' f).trans h')
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, zero_mul, S.comp_strip]
  exact if_pos Even.zero

theorem comp_unionLeft (g' : (S.hom β' β'').Chains K d) (g : (S.hom β β').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionLeft α β' β'').mapChains K d g')
      ((S.unionLeft α β β').mapChains K d g) =
        (S.unionLeft α β β'').mapChains K d ((S.comp _ _ _).cross K d g' g) := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionLeft α β' β'')
    (S.unionLeft α β β') (Hom.refl _) g' g).symm
  have h' := (S.comp β β' β'').cross_compHom (K := K) (d := d) (Hom.refl _) (Hom.refl _)
    (S.unionLeft α β β'') g' g
  rw [Hom.mapChains_refl] at h
  rw [Hom.mapChains_refl, Hom.mapChains_refl] at h'
  refine h.trans ((cross_congr (fun n a b => ?_) g' g).trans h')
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, mul_zero, S.comp_strip]
  exact if_pos Even.zero

/-- Composites of unions are unions of composites, up to the sign of exchanging the two morphisms in
the middle. -/
theorem comp_union {p q : ℤ} {f : (S.hom α α').Chains K d} (f' : (S.hom α' α'').Chains K d)
    (g : (S.hom β β').Chains K d) {g' : (S.hom β' β'').Chains K d}
    (hf : f ∈ (S.hom α α').ofDegree K d p) (hg' : g' ∈ (S.hom β' β'').ofDegree K d q) :
    (S.comp _ _ _).cross K d ((S.union α' α'' β' β'').cross K d f' g')
      ((S.union α α' β β').cross K d f g) = (((p * q).negOnePow : ℤ) : K) •
        (S.union α α'' β β'').cross K d ((S.comp _ _ _).cross K d f' f)
          ((S.comp _ _ _).cross K d g' g) := by
  rw [← comp_unionRight_unionLeft, ← comp_unionRight_unionLeft, comp_cross_assoc,
    ← comp_cross_assoc _ ((S.unionLeft α' β' β'').mapChains K d g'),
    comp_unionLeft_unionRight _ hf hg', ← comp_unionRight_unionLeft, map_smul, LinearMap.smul_apply,
    map_smul, comp_cross_assoc, comp_unionLeft, ← comp_cross_assoc, comp_unionRight,
    comp_unionRight_unionLeft]

/-- A product of chains followed by a map of simplices. -/
theorem cross_map {X Y Z Z' : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z) (χ : Z.Hom Z')
    (x : X.Chains K d) (y : Y.Chains K d) : χ.mapChains K d (P.cross K d x y) =
      (P.compHom (Hom.refl X) (Hom.refl Y) χ).cross K d x y := by
  rw [cross_compHom, Hom.mapChains_refl, Hom.mapChains_refl]

theorem comp_union_assoc (f : (S.hom α α').Chains K d) (g : (S.hom β β').Chains K d)
    (h : (S.hom γ γ').Chains K d) :
    (S.comp ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))).cross K d
        (S.stripChain K d (BoundaryIso.assoc α' β' γ'))
        ((S.union _ _ γ γ').cross K d ((S.union α α' β β').cross K d f g) h) =
      (S.comp ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))).cross K d
        ((S.union α α' _ _).cross K d f ((S.union β β' γ γ').cross K d g h))
        (S.stripChain K d (BoundaryIso.assoc α β γ)) := by
  rw [← mapChains_after, ← mapChains_before, cross_map, cross_map]
  exact cross_assoc _ _ _ _ (fun n x y z => S.union_assoc n x y z) f g h

theorem comp_union_swap {p q : ℤ} {f : (S.hom α α').Chains K d} {g : (S.hom β β').Chains K d}
    (hf : f ∈ (S.hom α α').ofDegree K d p) (hg : g ∈ (S.hom β β').ofDegree K d q) :
    (S.comp (α.union β) (α'.union β') (β'.union α')).cross K d
        (S.stripChain K d (BoundaryIso.swap α' β')) ((S.union α α' β β').cross K d f g) =
      (((p * q).negOnePow : ℤ) : K) •
        (S.comp (α.union β) (β.union α) (β'.union α')).cross K d
          ((S.union β β' α α').cross K d g f) (S.stripChain K d (BoundaryIso.swap α β)) := by
  rw [← mapChains_after, ← mapChains_before, cross_map, cross_map, mul_comm]
  refine cross_comm _ (fun n a b => ?_) hg hf
  rw [mul_comm]
  exact S.union_swap n b a

theorem comp_union_empty (f : (S.hom α β).Chains K d) :
    (S.comp ((OpenBoundary.empty L).1.union α) ((OpenBoundary.empty L).1.union β) β).cross K d
        (S.stripChain K d (emptyUnion β))
        ((S.union _ _ α β).cross K d
          (S.stripChain K d (BoundaryIso.refl (OpenBoundary.empty L).1)) f) =
      (S.comp ((OpenBoundary.empty L).1.union α) α β).cross K d f
        (S.stripChain K d (emptyUnion α)) := by
  rw [← mapChains_after, ← mapChains_before]
  refine LinearMap.congr_fun (f := (S.after _ (emptyUnion β)).mapChains K d ∘ₗ
    (S.union _ _ α β).cross K d (S.stripChain K d _)) (chains_ext fun {n} x => ?_) f
  rw [LinearMap.comp_apply, stripChain, cross_vertex_left _ _ (S.degree_strip 0 _) _
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip, Hom.mapChains_chain, Hom.mapChains_chain]
  exact congrArg _ (S.union_empty n x)

end Union

end OrientedCategory

end FurtherNotions.OpenClosedModuli
