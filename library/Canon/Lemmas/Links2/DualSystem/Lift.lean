/-
Classes of paths below the points of a universal covering.
-/
import Canon.Hyperbolic.UniversalCovering
import Mathlib.Topology.Homotopy.Lifting

/-!
# Path classes and points of a universal covering

A point of a universal covering gives the class of the path in the space that lies below a path from
a fixed point over the base point; it is unique since the covering space is simply connected.  A
covering transformation puts the class of a loop in front.  Conversely, the paths of a class lift to
paths from the fixed point that end in one point of the covering.

## Main definitions and results

* `Published2.Links.DualSystem.pathClass`: the class of a point of the covering;
* `Published2.Links.DualSystem.loopClass`: the class of a covering transformation;
* `Published2.Links.DualSystem.pathClass_smul`: how it acts on the classes of the points;
* `Published2.Links.DualSystem.endPoint`: the point of the covering of a class of paths.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published2.Links.DualSystem

variable {X : Type*} [TopologicalSpace X] (U : UniversalCovering X) (e₀ : U.E)

/-- The projection of a universal covering is the orbit map of its group. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap U.proj U.Γ :=
  U.isQuotientCoveringMap.homeomorph_comp U.homeomorph.symm

/-- The projection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap U.proj :=
  (isQuotientCoveringMap_proj U).isCoveringMap

/-- Covering transformations do not change the point below. -/
theorem proj_smul (g : U.Γ) (e : U.E) : U.proj (g • e) = U.proj e :=
  (isQuotientCoveringMap_proj U).map_smul g

attribute [local instance] UniversalCovering.simplyConnectedSpace

/-- The class of the paths below the paths from `e₀` to `e`. -/
def pathClass (e : U.E) : Path.Homotopic.Quotient (U.proj e₀) (U.proj e) :=
  .mk ((PathConnectedSpace.somePath e₀ e).map (isCoveringMap_proj U).continuous)

/-- The class of the path below any path from `e₀` to `e`. -/
theorem mk_map_eq_pathClass {e : U.E} (γ : Path e₀ e) :
    Path.Homotopic.Quotient.mk (γ.map (isCoveringMap_proj U).continuous) = pathClass U e₀ e :=
  Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic γ _).map ⟨_, (isCoveringMap_proj U).continuous⟩)

/-- A path in the covering from `e` to `e'` continues the class of `e` to that of `e'`; here `η` is
the path below, between points that are equal to those below `e` and `e'`. -/
theorem pathClass_trans {e e' : U.E} (γ : Path e e') {x y : X} (hx : x = U.proj e)
    (hy : y = U.proj e') (η : Path x y) (hη : ∀ t, η t = U.proj (γ t)) :
    (pathClass U e₀ e').cast rfl hy = ((pathClass U e₀ e).cast rfl hx).trans (.mk η) := by
  subst hx hy
  obtain rfl : η = γ.map (isCoveringMap_proj U).continuous := Path.ext (funext hη)
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    ← mk_map_eq_pathClass U e₀ ((PathConnectedSpace.somePath e₀ e).trans γ), Path.map_trans]
  rfl

/-- The class of the loops below the paths from `e₀` to its image under a covering
transformation. -/
def loopClass (g : U.Γ) : FundamentalGroup X (U.proj e₀) :=
  .fromPath ((pathClass U e₀ (g • e₀)).cast rfl (proj_smul U g e₀).symm)

/-- A covering transformation puts its loop in front of the class of a point. -/
theorem pathClass_smul (g : U.Γ) (e : U.E) :
    (pathClass U e₀ (g • e)).cast rfl (proj_smul U g e).symm =
      (loopClass U e₀ g).toPath.trans (pathClass U e₀ e) := by
  have := (isQuotientCoveringMap_proj U).toContinuousConstSMul
  let γ := PathConnectedSpace.somePath e₀ e
  exact pathClass_trans U e₀ (γ.map (continuous_const_smul g)) (proj_smul U g e₀).symm
    (proj_smul U g e).symm (γ.map (isCoveringMap_proj U).continuous) fun t =>
      (proj_smul U g (γ t)).symm

/-! ### The points of the covering as ends of paths -/

/-- The end of the paths in the covering that start at `e₀` and lie over the paths of a class. -/
def endPoint {x : X} (p : Path.Homotopic.Quotient (U.proj e₀) x) : U.E :=
  (isCoveringMap_proj U).monodromy p ⟨e₀, rfl⟩

/-- The end of the paths over a class lies over the end of the class. -/
theorem proj_endPoint {x : X} (p : Path.Homotopic.Quotient (U.proj e₀) x) :
    U.proj (endPoint U e₀ p) = x :=
  ((isCoveringMap_proj U).monodromy p ⟨e₀, rfl⟩).2

/-- A class is continued by a path below a path in the covering. -/
theorem endPoint_trans {x y : X} (p : Path.Homotopic.Quotient (U.proj e₀) x) {e : U.E}
    (γ : Path (endPoint U e₀ p) e) (η : Path x y) (hη : ∀ t, η t = U.proj (γ t)) :
    endPoint U e₀ (p.trans (.mk η)) = e := by
  have h : γ.toContinuousMap = (isCoveringMap_proj U).liftPath η (endPoint U e₀ p)
      (η.source.trans (proj_endPoint U e₀ p).symm) :=
    ((isCoveringMap_proj U).eq_liftPath_iff' _).2 ⟨funext fun t => (hη t).symm, γ.source⟩
  rw [endPoint, IsCoveringMap.monodromy_trans_apply]
  exact (DFunLike.congr_fun h 1).symm.trans γ.target

/-- The class of the end of the paths over a class is the class itself. -/
theorem pathClass_endPoint {x : X} (p : Path.Homotopic.Quotient (U.proj e₀) x) :
    (pathClass U e₀ (endPoint U e₀ p)).cast rfl (proj_endPoint U e₀ p).symm = p := by
  obtain ⟨γ, hγ⟩ := ((isCoveringMap_proj U).liftPathQuotient p ⟨e₀, rfl⟩).exists_rep
  have h := (isCoveringMap_proj U).map_liftPathQuotient p ⟨e₀, rfl⟩
  rw [← hγ] at h
  have h' : pathClass U e₀ (endPoint U e₀ p) = p.cast rfl (proj_endPoint U e₀ p) :=
    (mk_map_eq_pathClass U e₀ γ).symm.trans h
  rw [h', Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Every loop belongs to a covering transformation, which moves the ends of the paths in the
covering when the loop is put in front. -/
theorem exists_loopClass_eq (g : FundamentalGroup X (U.proj e₀)) : ∃ γ : U.Γ,
    loopClass U e₀ γ = g ∧ ∀ {x : X} (p : Path.Homotopic.Quotient (U.proj e₀) x),
      endPoint U e₀ (g.toPath.trans p) = γ • endPoint U e₀ p := by
  obtain ⟨γ, hγ⟩ := (isQuotientCoveringMap_proj U).exists_toPermFiber_eq ⟨e₀, rfl⟩
    ((isCoveringMap_proj U).monodromy g.toPath ⟨e₀, rfl⟩)
  have hγ' : endPoint U e₀ g.toPath = γ • e₀ := congrArg Subtype.val hγ.symm
  refine ⟨γ, ?_, fun {x} p => ?_⟩
  · have h := pathClass_endPoint U e₀ g.toPath
    refine eq_of_heq (HEq.trans ?_ (heq_of_eq h))
    refine (Path.Homotopic.Quotient.cast_heq _ _).trans
      (HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm)
    rw [hγ']
  · rw [endPoint, IsCoveringMap.monodromy_trans_apply, ← hγ,
      (isQuotientCoveringMap_proj U).monodromy_toPermFiber]
    rfl

/-- A function that is locally constant on a connected set is constant there. -/
theorem eq_of_forall_eventually_eq {A V : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsPreconnected S) {f : A → V} (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, f y = f x) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  let _ : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  exact hS.constant (fun x hx => by
    rw [ContinuousWithinAt, nhds_discrete]
    exact tendsto_pure.2 (h x hx)) hx hy

end Published2.Links.DualSystem
