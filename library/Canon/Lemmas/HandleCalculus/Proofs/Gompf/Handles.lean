/-
The handles of the part of a four-manifold over a disc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Cell
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodNull
import Canon.Surface.Basic

/-!
# The handles of a surface over a disc

Let `D` be a disc in a closed four-manifold `N`, for example a triangle of a smooth triangulation,
and `f` a map to `N` that is regular over it.  The part `F` of the source over `D` is a surface.  A
handle of `F` is given by two closed curves of `F` which cross in one point, with a tube of the
normal directions of `F`.  The tube gives tubes about the two curves.  The Arf invariant of `F` is
the number of the handles, modulo two, for which neither of these tubes is good.

## Main definitions

* `HandleCalculus.Gompf.IsRegularOver`: the map is regular at a point over a surface.
* `HandleCalculus.Gompf.IsHandle`: a handle.
* `HandleCalculus.Gompf.HasArf`: the surface over a disc has the given Arf invariant.

## Main results

* `HandleCalculus.Gompf.HasArf.congr`: the Arf invariant depends on the map near the surface.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel IsCircleTube thinCircle)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour}

/-- The map `f` is regular over the surface `D` at the point `y`, which lies over it: near `f y` the
surface is the zero set of the second coordinate of a tube, and this coordinate of `f` is smooth
and regular. -/
def IsRegularOver (f : M.carrier → N.carrier) (D : Set N.carrier) (y : M.carrier) : Prop :=
  ∃ ψ : CellModel 2 2 → N.carrier, IsCellTube N ψ ∧ (∀ p, ψ p ∈ D ↔ p.2 = 0) ∧ f y ∈ range ψ ∧
    (∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z) ∧
    Surjective (mfderiv (𝓡∂ 4) (𝓡 2) (fun z => (invFun ψ (f z)).2) y)

/-- The two circles of the torus which meet in `1`. -/
def wedge : Set (Circle × Circle) :=
  {p | p.1 = 1 ∨ p.2 = 1}

/-- The model of the tube about a handle: the torus, and the normal directions. -/
abbrev HandleModel :=
  (Circle × Circle) × EuclideanSpace ℝ (Fin 2)

/-- The tube about the first circle of a handle. -/
def firstTube {X : Type*} (e : HandleModel → X) (p : CircleModel) : X :=
  e ((p.2, Circle.exp (-p.1 2)), !₂[p.1 0, p.1 1])

/-- The tube about the second circle of a handle. -/
def secondTube {X : Type*} (e : HandleModel → X) (p : CircleModel) : X :=
  e ((Circle.exp (p.1 2), p.2), !₂[p.1 0, p.1 1])

/-- A handle of the part of `M` over the surface `D`: near two circles of the torus `e` is a
positive tube about a part of this surface, and the normal directions go to those of `D`. -/
structure IsHandle (f : M.carrier → N.carrier) (D : Set N.carrier) (e : HandleModel → M.carrier) :
    Prop where
  isLocalDiffeomorphAt : ∀ p ∈ wedge,
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0)
  preservesAt : ∀ p ∈ wedge, ((Surface.circleOrientation.prod Surface.circleOrientation).prod
    (Manifold.Orientation.euclidean 2)).PreservesAt M.orientation e (p, 0)
  injOn : InjOn (fun p => e (p, 0)) wedge
  exists_tube : ∃ ψ : CellModel 2 2 → N.carrier, IsCellTube N ψ ∧ (∀ p, ψ p ∈ D ↔ p.2 = 0) ∧
    ∀ p ∈ wedge, ∀ᶠ q in 𝓝 ((p, 0) : HandleModel), ∃ x, f (e q) = ψ (x, q.2)

open Classical in
/-- The parity of a tube about a contractible circle, given near the circle: zero if it is good. -/
def tubeParity (T : CircleModel → M.carrier) : ZMod 2 :=
  if ∃ r > 0, ∃ h : IsCircleTube M (thinCircle r T), h.IsGoodNull then 0 else 1

/-- The part of `M` over the disc `D` is a connected surface with one boundary circle, and has the
Arf invariant `a`. -/
structure HasArf (f : M.carrier → N.carrier) (D : Set N.carrier) (a : ZMod 2) : Prop where
  isRegularOver : ∀ y, f y ∈ D → IsStandardAt f (f y) ∨ IsRegularOver f D y
  exists_isHandle : ∃ (g : ℕ) (e : Fin g → HandleModel → M.carrier),
    Surface.IsOfType ↥(f ⁻¹' D) g 1 0 ∧ (∀ i, IsHandle f D (e i)) ∧
    (Pairwise fun i j => Disjoint ((fun p => e i (p, 0)) '' wedge)
      ((fun p => e j (p, 0)) '' wedge)) ∧
    a = ∑ i, tubeParity (firstTube (e i)) * tubeParity (secondTube (e i))

/-! ### Maps with the same germs -/

variable {f f' : M.carrier → N.carrier} {D : Set N.carrier} {a : ZMod 2}

/-- Being regular at a point depends on the map near the point. -/
theorem IsRegularOver.congr {y : M.carrier} (h : IsRegularOver f D y) (hf : f' =ᶠ[𝓝 y] f) :
    IsRegularOver f' D y := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ψ, h1, h2, hf.eq_of_nhds ▸ h3, ?_, ?_⟩
  · filter_upwards [h4, hf.eventuallyEq_nhds] with z hz hz'
    exact hz.congr_of_eventuallyEq hz'
  · have h6 : (fun z => (invFun ψ (f' z)).2) =ᶠ[𝓝 y] fun z => (invFun ψ (f z)).2 :=
      hf.fun_comp fun q => (invFun ψ q).2
    rwa [h6.mfderiv_eq]

/-- Being a handle depends on the map near the two circles. -/
theorem IsHandle.congr {e : HandleModel → M.carrier} (h : IsHandle f D e)
    (hf : ∀ p ∈ wedge, f' =ᶠ[𝓝 (e (p, 0))] f) : IsHandle f' D e := by
  obtain ⟨ψ, h1, h2, h3⟩ := h.exists_tube
  refine ⟨h.isLocalDiffeomorphAt, h.preservesAt, h.injOn, ψ, h1, h2, fun p hp => ?_⟩
  filter_upwards [h3 p hp, (h.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.eventually
    (hf p hp)] with q ⟨x, hx⟩ hq
  exact ⟨x, hq.trans hx⟩

/-- **The Arf invariant of a surface** depends on the map near it. -/
theorem HasArf.congr (h : HasArf f D a) (h1 : ∀ p, f p ∈ D → f' =ᶠ[𝓝 p] f)
    (h2 : ∀ p, f' p ∈ D → f p ∈ D) : HasArf f' D a := by
  have h3 : ∀ p, f' p ∈ D → f' p = f p := fun p hp => (h1 p (h2 p hp)).eq_of_nhds
  have h4 : f' ⁻¹' D = f ⁻¹' D := Subset.antisymm h2 fun p hp => by
    show f' p ∈ D
    rwa [(h1 p hp).eq_of_nhds]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [h3 y hy]
    refine (h.isRegularOver y (h2 y hy)).imp (fun hs => ?_) fun hs => hs.congr (h1 y (h2 y hy))
    refine hs.congr (fun p hp => h1 p (hp ▸ h2 y hy)) fun p hp => ?_
    have hp' : f' p ∈ D := hp ▸ h2 y hy
    exact (h3 p hp').symm.trans hp
  · obtain ⟨g, e, hg, he, hd, ha⟩ := h.exists_isHandle
    refine ⟨g, e, h4 ▸ hg, fun i => (he i).congr fun p hp => h1 _ ?_, hd, ha⟩
    obtain ⟨ψ, -, hψ, h5⟩ := (he i).exists_tube
    obtain ⟨x, hx⟩ := (h5 p hp).self_of_nhds
    rw [hx]
    exact (hψ _).2 rfl

end HandleCalculus.Gompf
