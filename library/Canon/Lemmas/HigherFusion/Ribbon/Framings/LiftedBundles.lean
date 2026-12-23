import Canon.Lemmas.HigherFusion.Ribbon.Framings.FrameMaps
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Nerve

/-!
# The simplicial space of constructible bundles with lifts of their tangent functors

The tangent spaces of the strata of the fibres of a constructible bundle form a functor from the
exit paths of its total space to the vector spaces and their injections. A lift of this functor to
the vector spaces with an injection to `ℝ³` is a framing of the frames of the bundle
(`VectInj.FrameSpace.Framing.lift`). The constructible bundles with such lifts, and the isomorphisms
that preserve them, form a simplicial space, and solidly framed bundles are examples.

## Main definitions

* `HigherFusion.liftedBundles`: the constructible bundles with lifts of their tangent functors.
* `HigherFusion.solidToLifted`: the map from the solidly framed bundles.
-/

open CategoryTheory Opposite Set
open VectInj (FrameSpace)

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (unzipMap_mem simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)
open ConstructibleBundle (unzipPoint unzipPoint_id unzipPoint_comp)

namespace WalledBundle

variable {P Q : ParameterSpace} {l m n q : ℕ}

/-- The isomorphisms of a restriction, as maps of frames, are restrictions of the isomorphisms. -/
theorem Chain.unzipFrame_isoFrame (c : Chain P q n) (θ : Fin (m + 1) →o Fin (n + 1))
    (a b : Fin (q + 1)) (j : Fin (m + 1)) (x : (((c.bundle a).reindex θ).unzip j).TangentFrame l) :
    unzipFrame θ j ((c.reindex θ).isoFrame a b j x) = c.isoFrame a b (θ j) (unzipFrame θ j x) := by
  have hi (y) (hy : (y, x.1.1.2) ∈ (((c.bundle a).reindex θ).unzip j).space) :=
    c.reindexIso_of_mem θ a b (w := (y, x.1.1.2)) hy
  refine Subtype.ext (Prod.ext (congrArg (fun y => (y, _)) (hi _ x.2.1))
    (ContinuousLinearMap.ext fun v => ?_))
  have h₁ := ((c.reindex θ).isSmoothMap a b j).hasFDerivWithinAt x.2.1 x.2.1.2
  have h₂ := (c.isSmoothMap a b (θ j)).hasFDerivWithinAt x.2.1.1 (mem_overCube x.2.1.1)
  exact h₁.unique_on ((h₂.mono fun y hy => hy.1).congr hi (hi _ x.2.1)) (x.mem_tangents v).2

/-- Framings of the tangent frames of the bundles of a chain that the isomorphisms preserve. -/
@[ext]
structure Chain.Framing (c : Chain P q n) where
  /-- The framings of the bundles. -/
  framing : ∀ a : Fin (q + 1), (c.bundle a).frames.Framing 3
  comap_isoFrames : ∀ a b, (framing b).comap (c.isoFrames a b) = framing a

namespace Chain.Framing

/-- The framing of a chain over the parameters `P` given by one over `Q`. -/
def pull {c : Chain Q q n} (φ : c.Framing) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    (c.pull g hg).Framing where
  framing a := (φ.framing a).comap ((c.bundle a).pullFrames hg)
  comap_isoFrames a b := congrArg (FrameSpace.Framing.comap · ((c.bundle a).pullFrames hg))
    (φ.comap_isoFrames a b)

variable {c : Chain P q n} (φ : c.Framing)

/-- The framings of some of the bundles of a chain. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) : (c.select β).Framing where
  framing a := φ.framing (β a)
  comap_isoFrames a b := φ.comap_isoFrames (β a) (β b)

/-- The restriction of a framing of a chain along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) : (c.reindex θ).Framing where
  framing a := (φ.framing a).comap ((c.bundle a).reindexFrames θ)
  comap_isoFrames a b := by
    rw [← φ.comap_isoFrames a b]
    refine FrameSpace.Framing.ext fun m x => congrArg ((φ.framing b).map m) ?_
    exact TangentFrame.ext rfl (heq_of_eq (c.unzipFrame_isoFrame θ a b x.stratum x.frame))

end Chain.Framing

/-- A chain of `q` isomorphisms of families of constructible bundles over the `n`-simplex with lifts
of their tangent functors, whose link maps are constructible bundles. -/
structure LiftedChain (P : ParameterSpace) (q n : ℕ) where
  /-- The chain without the lifts. -/
  chain : Chain P q n
  /-- The lifts. -/
  framing : chain.Framing
  hasConstructibleLinks : ∀ a, (chain.bundle a).HasConstructibleLinks

namespace LiftedChain

/-- Chains are equal if they are so without the lifts and the lifts take equal frames to the same
injections. -/
theorem ext_of_map {c c' : LiftedChain P q n} (h : c.chain = c'.chain)
    (H : ∀ a m (x : (c.chain.bundle a).TangentFrame m) (x' : (c'.chain.bundle a).TangentFrame m),
      x.stratum = x'.stratum → HEq x.frame.1 x'.frame.1 →
        (c.framing.framing a).map m x = (c'.framing.framing a).map m x') : c = c' := by
  obtain ⟨c, φ, _⟩ := c
  obtain ⟨c', φ', _⟩ := c'
  obtain rfl : c = c' := h
  obtain rfl : φ = φ' := Chain.Framing.ext (funext fun a =>
    FrameSpace.Framing.ext fun m x => H a m x x rfl .rfl)
  rfl

/-- The chain of families over the parameters `P` given by one over `Q`. -/
def pull (c : LiftedChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : LiftedChain P q n :=
  ⟨c.chain.pull g hg, c.framing.pull g hg, fun a => (c.hasConstructibleLinks a).pull hg⟩

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : LiftedChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

variable (θ : Fin (m + 1) →o Fin (n + 1)) (c : LiftedChain P q n)

/-- The restriction of a chain along an operator of the simplex. -/
def reindex : LiftedChain P q m :=
  ⟨c.chain.reindex θ, c.framing.reindex θ, fun a => (c.hasConstructibleLinks a).reindex θ⟩

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : c.reindex OrderHom.id = c := by
  refine ext_of_map c.chain.reindex_id fun a m x x' h h' => congrArg ((c.framing.framing a).map m)
    (a₁ := ((c.chain.bundle a).reindexFrames OrderHom.id).map m x) ?_
  obtain ⟨i, ⟨p, hp⟩, hi⟩ := x
  obtain ⟨i', ⟨p', hp'⟩, hi'⟩ := x'
  obtain rfl : i = i' := h
  obtain rfl : p = p' := eq_of_heq h'
  exact TangentFrame.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (unzipPoint_id i p.1) rfl)))

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (φ : Fin (l + 1) →o Fin (m + 1)) :
    c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  refine ext_of_map (c.chain.reindex_comp θ φ) fun a r x x' h h' =>
    congrArg ((c.framing.framing a).map r)
      (a₁ := ((c.chain.bundle a).reindexFrames (θ.comp φ)).map r x)
      (a₂ := ((c.chain.bundle a).reindexFrames θ).map r
        ((((c.chain.bundle a).reindex θ).reindexFrames φ).map r x')) ?_
  obtain ⟨i, ⟨p, hp⟩, hi⟩ := x
  obtain ⟨i', ⟨p', hp'⟩, hi'⟩ := x'
  obtain rfl : i = i' := h
  obtain rfl : p = p' := eq_of_heq h'
  exact TangentFrame.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (unzipPoint_comp θ φ i p.1) rfl)))

end LiftedChain

/-- The simplicial set of the chains of `a` isomorphisms of families over simplices of constructible
bundles over the `n`-simplex with lifts of their tangent functors. -/
def liftedChains (a n : ℕ) : SSet.{0} where
  obj L := LiftedChain (simplex L.unop.len) a n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

/-- A solidly framed chain as one with lifts of the tangent functors. -/
def SolidChain.toLifted (c : SolidChain P q n) : LiftedChain P q n where
  chain := c.chain
  framing :=
    { framing := fun a => (c.framing.framing a).toFraming
      comap_isoFrames := fun a b => by
        refine FrameSpace.Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
        refine ((c.framing.framing b).toFraming_apply ((c.chain.isoFrames a b).map m y) v).trans
          (.trans ?_ ((c.framing.framing a).toFraming_apply y v).symm)
        exact congrArg _ (c.framing.iso a b y.stratum (y.frame.1.1, y.frame.1.2 v)
          (y.frame.mem_tangents v) _ ((c.chain.isSmoothMap a b y.stratum).hasFDerivWithinAt
            y.frame.2.1 (mem_overCube y.frame.2.1))).symm }
  hasConstructibleLinks := c.hasConstructibleLinks

/-- The lifts given by solid framings are natural in the parameters. -/
theorem SolidChain.toLifted_pull (c : SolidChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    (c.pull g hg).toLifted = c.toLifted.pull g hg := by
  refine congrArg (fun φ => LiftedChain.mk (c.chain.pull g hg) φ _) (Chain.Framing.ext (funext
    fun a => FrameSpace.Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)))
  exact (((c.pull g hg).framing.framing a).toFraming_apply y v).trans ((c.framing.framing
    a).toFraming_apply (((c.chain.bundle a).pullFrames hg).map m y) v).symm

/-- The lifts given by solid framings are natural in the simplex. -/
theorem SolidChain.toLifted_reindex (c : SolidChain P q n) (θ : Fin (m + 1) →o Fin (n + 1)) :
    (c.reindex θ).toLifted = c.toLifted.reindex θ := by
  refine congrArg (fun φ => LiftedChain.mk (c.chain.reindex θ) φ _) (Chain.Framing.ext (funext
    fun a => FrameSpace.Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)))
  exact (((c.reindex θ).framing.framing a).toFraming_apply y v).trans ((congrArg _
    ((c.framing.framing a).reindexMap_of_mem θ (x := (y.frame.1.1, y.frame.1.2 v))
      y.frame.2.1.2)).trans ((c.framing.framing a).toFraming_apply
        (((c.chain.bundle a).reindexFrames θ).map m y) v).symm)

end WalledBundle

open WalledBundle

/-- The constructible bundles of manifolds with walls over the simplices with lifts of their tangent
functors. -/
def liftedBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => liftedChains A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.chain.select β.unop.toOrderHom,
            c.framing.select β.unop.toOrderHom, fun _ => c.hasConstructibleLinks _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (LiftedChain.reindex θ.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact LiftedChain.reindex_id c
  map_comp θ φ := by
    ext A L c : 5
    exact LiftedChain.reindex_comp θ.unop.toOrderHom c φ.unop.toOrderHom

/-- The map that takes solid framings to lifts of the tangent functors. -/
def solidToLifted : solidBundles ⟶ liftedBundles where
  app N :=
    { app := fun A =>
        { app := fun _ => TypeCat.ofHom SolidChain.toLifted
          naturality := fun _ _ α => by
            ext c
            exact c.toLifted_pull _ (isSmooth_simplexMap α.unop.toOrderHom) }
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext A L c : 5
    exact c.toLifted_reindex θ.unop.toOrderHom

end HigherFusion
