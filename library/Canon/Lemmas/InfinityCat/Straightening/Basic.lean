import Canon.Lemmas.InfinityCat.LeftStraighten.Rigidify
import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian families and transports on cubes

A family over `B` is coCartesian if the projection of its total object is a coCartesian fibration.
A map out of a product `W × K`, where `W` lies over some base, preserves coCartesian edges if it
sends every edge whose first component is coCartesian to a coCartesian edge; for `K` a parameter
this says at once that each member preserves coCartesian edges and that the members are connected
by natural equivalences.  A transport on a family over `S × Δ[m]` moves the members of a
simplicial set over `S` along the cube of subsets of `Fin m`, the subset `I` lying over the vertex
`max (0, i + 1 : i ∈ I)`; it is the part of a straightening system that comparisons use.

## Main definitions

* `InfinityCat.Straightening.IsCoCartesianFamily`
* `InfinityCat.Straightening.PreservesCoCartesian`
* `InfinityCat.Straightening.cubeMax`
* `InfinityCat.Straightening.CubeTransport`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat.Straightening

open LeftStraighten

variable {B B' : SSet.{u}}

/-- A family is coCartesian if its total object is a coCartesian fibration over the base. -/
def IsCoCartesianFamily (e : Family B) : Prop :=
  IsCoCartesianFibration e.proj

/-- Restriction of families is pullback of total objects. -/
theorem isPullback_pullMap (e : Family B) (g : B' ⟶ B) :
    IsPullback (e.pullMap g) (e.pull g).proj e.proj g :=
  IsPullback.of_forall_isPullback_app fun d ↦
    (Limits.Types.isPullback_iff _ _ _ _).2 ⟨rfl, by
      rintro ⟨x, a⟩ ⟨y, b⟩ ⟨h₁, h₂⟩
      obtain rfl : x = y := h₂
      exact congrArg (Sigma.mk x) (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2), by
      rintro ⟨y, b⟩ x (rfl : y = g.app d x)
      exact ⟨⟨x, b⟩, rfl, rfl⟩⟩

/-- A restriction of a coCartesian family is coCartesian. -/
theorem IsCoCartesianFamily.pull {e : Family B} (he : IsCoCartesianFamily e) (g : B' ⟶ B) :
    IsCoCartesianFamily (e.pull g) :=
  IsCoCartesianFibration.of_isPullback (isPullback_pullMap e g) he

/-- A family isomorphic to a coCartesian family is coCartesian. -/
theorem IsCoCartesianFamily.of_iso {e e' : Family B} (he : IsCoCartesianFamily e')
    (φ : Family.Iso e e') : IsCoCartesianFamily e :=
  IsCoCartesianFibration.of_isPullback
    (IsPullback.of_horiz_isIso (⟨φ.totalIso_hom_proj.trans (Category.comp_id _).symm⟩ :
      CommSq φ.totalIso.hom e.proj e'.proj (𝟙 B))) he

section Preserves

variable {W K T Y : SSet.{u}}

/-- A map out of a product preserves coCartesian edges if it sends each edge whose component in
the first factor is coCartesian to a coCartesian edge. -/
def PreservesCoCartesian (w : W ⟶ B) (q : Y ⟶ T) (g : W ⊗ K ⟶ Y) : Prop :=
  ∀ z : (W ⊗ K) _⦋1⦌, IsCoCartesianEdge w z.1 → IsCoCartesianEdge q (g.app _ z)

/-- Preservation of coCartesian edges is kept by maps of the parameter. -/
theorem PreservesCoCartesian.whiskerLeft {w : W ⟶ B} {q : Y ⟶ T} {g : W ⊗ K ⟶ Y}
    (hg : PreservesCoCartesian w q g) {K' : SSet.{u}} (k : K' ⟶ K) :
    PreservesCoCartesian w q (W ◁ k ≫ g) :=
  fun z hz ↦ hg (z.1, k.app _ z.2) hz

/-- Preservation of coCartesian edges is kept by maps of the first factor that preserve them. -/
theorem PreservesCoCartesian.whiskerRight {w : W ⟶ B} {q : Y ⟶ T} {g : W ⊗ K ⟶ Y}
    (hg : PreservesCoCartesian w q g) {W' B' : SSet.{u}} {w' : W' ⟶ B'} (r : W' ⟶ W)
    (hr : ∀ a, IsCoCartesianEdge w' a → IsCoCartesianEdge w (r.app _ a)) :
    PreservesCoCartesian w' q (r ▷ K ≫ g) :=
  fun z hz ↦ hg (r.app _ z.1, z.2) (hr _ hz)

end Preserves

/-! ### The cube over the simplex -/

/-- The vertex over which a subset of `Fin m` lies: the largest `i + 1` for `i` in the subset,
or `0`. -/
def vertexMax {m : ℕ} (I : Finset (Fin m)) : Fin (m + 1) :=
  I.sup Fin.succ

/-- The vertex of a subset is monotone in the subset. -/
theorem vertexMax_mono {m : ℕ} {I J : Finset (Fin m)} (h : I ⊆ J) : vertexMax I ≤ vertexMax J :=
  Finset.sup_mono h

/-- The cube lies over the simplex by the largest element of a subset. -/
def cubeMax (m : ℕ) : subsetCube.{u} m ⟶ Δ[m] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ vertexMax (subsetCube.chain x j),
      fun _ _ h ↦ vertexMax_mono (subsetCube.chain_mono x h)⟩)
  naturality _ _ _ := by
    ext x
    rfl

/-- The vertex `0` of the simplex with parameters. -/
noncomputable def atZero (S : SSet.{u}) (m : ℕ) : S ⟶ S ⊗ Δ[m] :=
  lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm 0))

/-- The empty subset, as a vertex of the cube. -/
def emptyVertex (m : ℕ) : (subsetCube.{u} m) _⦋0⦌ :=
  subsetCube.mk (fun _ ↦ ∅) (fun _ _ _ ↦ subset_rfl)

/-- A transport on a family `e` over `S × Δ[m]` of the members of `X` over `S`: a map of
`X × cube` to the total object over the base, which preserves coCartesian edges and identifies
`X` with the part of the family over the vertex `0`. -/
structure CubeTransport {S X : SSet.{u}} (p : X ⟶ S) {m : ℕ} (e : Family (S ⊗ Δ[m])) where
  /-- The transport. -/
  map : X ⊗ subsetCube m ⟶ e.total
  /-- The transport lies over the largest elements. -/
  map_proj : map ≫ e.proj = p ▷ _ ≫ S ◁ cubeMax m
  /-- The transport preserves coCartesian edges. -/
  preserves : PreservesCoCartesian p e.proj map
  /-- At the empty subset the transport is bijective onto the part over the vertex `0`. -/
  isPullback : IsPullback (lift (𝟙 X) (SSet.const (emptyVertex m)) ≫ map) p e.proj (atZero S m)

end InfinityCat.Straightening
