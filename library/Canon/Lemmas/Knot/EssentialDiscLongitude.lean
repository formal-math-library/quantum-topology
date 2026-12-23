/-
The boundary of an essential disc of the exterior of a knot of the 3-sphere is a longitude.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeDegrees
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Manifold3.EssentialDisc
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

/-!
# The boundary of an essential disc is a longitude

Let `T` be a tube around a link `L`.  The `i`-th boundary torus has the angular coordinates
`(u, w) ↦ T i (arg u, w)`, `u` and `w` on the unit circle: the first runs along the component, the
second around it.  A closed curve on the torus, read in these coordinates, has two degrees.

* `Knot.Tube.degree_of_isEssentialDisc`: for a knot of the 3-sphere and a tube of framing number
  `a`, the boundary of an essential disc of the exterior runs once along the knot and `-a` times
  around it, up to orientation: its pair of degrees is `(1, -a)` or `(-1, a)`.  For a zero-framed
  tube this is the class `(±1, 0)` of the preferred longitude
  (`Knot.Tube.degree_of_isEssentialDisc_of_isZeroFramed`).
* `Knot.Tube.exists_injective_range_eq_of_isProperDisc`: the boundary of every properly embedded
  disc of the exterior has such a parametrisation in the angular coordinates.
-/

open scoped Manifold unitInterval
open Set Metric

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

theorem coe_torusCoord (T : Tube L) (i : Fin n) (x : Circle × Circle) :
    (T.torusCoord i x : M) = T i (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) := rfl

/-- The angular coordinates of a boundary torus are injective. -/
theorem injective_torusCoord (T : Tube L) (i : Fin n) : Function.Injective (T.torusCoord i) := by
  rintro ⟨u, w⟩ ⟨u', w'⟩ h
  have h' : T i (Complex.arg (u : ℂ), (w : ℂ)) = T i (Complex.arg (u' : ℂ), (w' : ℂ)) :=
    congrArg Subtype.val h
  obtain ⟨-, hw, k, hk⟩ := T.injective h'
  refine Prod.ext ?_ (Circle.ext hw)
  rw [← Circle.exp_arg u, ← Circle.exp_arg u']
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- A point of the exterior of a tube does not lie on the link. -/
theorem notMem_range_of_mem_exterior (T : Tube L) (i : Fin n) {x : M} (hx : x ∈ T.exterior) :
    x ∉ Set.range (L i) := by
  rintro ⟨t, rfl⟩
  rw [← T.core i t] at hx
  have h := T.apply_mem_exterior_iff.1 hx
  rw [norm_zero] at h
  exact absurd h (by norm_num)

/-- If a closed curve on the `i`-th boundary torus of a tube, read in the angular coordinates,
runs through the image of a continuous map of the closed disc into the exterior that is a
homeomorphism onto its image, then it is null-homotopic in the complement of the `i`-th
component. -/
theorem nullhomotopic_torusCoord_comp (T : Tube L) (i : Fin n) (γ : C(Circle, Circle × Circle))
    {φ : closedBall (0 : ℂ) 1 → T.exterior} (hφ : Topology.IsEmbedding φ)
    (h : ∀ u, (T.torusCoord i (γ u) : M) ∈ Subtype.val '' Set.range φ) :
    ((T.torusCoord i).comp γ).Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  -- the curve as a map into the image of the disc
  have hmem : ∀ u, ∃ z, (φ z : M) = T.torusCoord i (γ u) := fun u => by
    obtain ⟨x, ⟨z, rfl⟩, hx⟩ := h u
    exact ⟨z, hx⟩
  let e := hφ.toHomeomorph
  let g : Circle → Set.range φ := fun u => ⟨φ (hmem u).choose, mem_range_self _⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : (fun u => ((φ (hmem u).choose : T.exterior) : M)) =
        fun u => (T.torusCoord i (γ u) : M) := funext fun u => (hmem u).choose_spec
    rw [h1]
    exact continuous_subtype_val.comp ((T.torusCoord i).continuous.comp γ.continuous)
  let c : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun u => e.symm (g u), e.symm.continuous.comp hg⟩
  let Φ : C(closedBall (0 : ℂ) 1, ↥(Set.range (L i))ᶜ) :=
    ⟨fun z => ⟨(φ z : M), T.notMem_range_of_mem_exterior i (φ z).2⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp hφ.continuous) _⟩
  have hc : (T.torusCoord i).comp γ = Φ.comp c := by
    ext u
    have h2 : φ (e.symm (g u)) = (g u : T.exterior) :=
      congrArg Subtype.val (e.apply_symm_apply (g u))
    show (T.torusCoord i (γ u) : M) = (φ (e.symm (g u)) : M)
    rw [h2]
    exact (hmem u).choose_spec.symm
  rw [hc]
  exact (Circle.nullhomotopic_of_contractibleSpace c).comp_right Φ

section Boundary

variable {K : Link (𝓡 3) M 1}

/-- The angular coordinates `(u, w) ↦ N 0 (arg u, w)` of the boundary torus of the exterior of a
knot, as a map of the torus `S¹ × S¹` into the boundary of the exterior. -/
def boundaryCoord (N : Tube K) : C(Circle × Circle, ↥(TopManifold.boundary 3 N.exterior)) where
  toFun x := ⟨⟨N 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)), N.boundaryTorus_subset_exterior 0
      (N.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩)⟩,
    N.mem_boundary_exterior (i := 0) (N.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩)⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp (N.torusCoord 0).continuous) _) _

theorem coe_boundaryCoord (N : Tube K) (x : Circle × Circle) :
    ((N.boundaryCoord x : N.exterior) : M) = N 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) := rfl

/-- The angular coordinates of the boundary of the exterior of a knot are injective. -/
theorem injective_boundaryCoord (N : Tube K) : Function.Injective N.boundaryCoord := fun _ _ h =>
  N.injective_torusCoord 0 (Subtype.ext
    (congrArg (fun z : ↥(TopManifold.boundary 3 N.exterior) => ((z : N.exterior) : M)) h))

variable [T2Space M]

/-- A boundary point of the exterior of a knot lies on the boundary torus. -/
theorem coe_mem_boundaryTorus (N : Tube K) (y : ↥(TopManifold.boundary 3 N.exterior)) :
    ((y : N.exterior) : M) ∈ N.boundaryTorus 0 :=
  (Set.ext_iff.1 N.boundary_exterior_knot _).1 y.2

/-- The angular coordinates of the boundary of the exterior of a knot are onto. -/
theorem surjective_boundaryCoord (N : Tube K) : Function.Surjective N.boundaryCoord := by
  intro y
  have hy : ((y : N.exterior) : M) ∈ N.boundaryTorus 0 := N.coe_mem_boundaryTorus y
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, htw⟩ := hy
  have hw' : ‖w‖ = 1 := by simpa using hw
  refine ⟨(Circle.exp t, ⟨w, by simpa [Submonoid.unitSphere] using hw'⟩), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_boundaryCoord, N.apply_arg_exp]
  exact htw

/-- The angular coordinates of the boundary of the exterior of a knot, as a homeomorphism of the
torus `S¹ × S¹` onto the boundary of the exterior. -/
def boundaryHomeomorph (N : Tube K) : Circle × Circle ≃ₜ ↥(TopManifold.boundary 3 N.exterior) :=
  N.boundaryCoord.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective N.boundaryCoord ⟨N.injective_boundaryCoord, N.surjective_boundaryCoord⟩)

theorem boundaryHomeomorph_apply (N : Tube K) (x : Circle × Circle) :
    N.boundaryHomeomorph x = N.boundaryCoord x := rfl

/-- The boundary of every properly embedded disc of the exterior of a knot has an injective
parametrisation in the angular coordinates of the boundary torus. -/
theorem exists_injective_range_eq_of_isProperDisc (N : Tube K) {D : Set N.exterior}
    (hD : Manifold3.IsProperDisc D) :
    ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      Set.range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
        Subtype.val '' D ∩ N.boundaryTorus 0 := by
  obtain ⟨δ, hδ, hδr⟩ := Manifold3.IsProperDiscRel.isSimpleClosedCurve_preimage hD
  refine ⟨⟨fun u => N.boundaryHomeomorph.symm (δ u),
    N.boundaryHomeomorph.symm.continuous.comp hδ.continuous⟩,
    N.boundaryHomeomorph.symm.injective.comp hδ.injective, ?_⟩
  have key : ∀ u : Circle, N 0 (Complex.arg ((N.boundaryHomeomorph.symm (δ u)).1 : ℂ),
      ((N.boundaryHomeomorph.symm (δ u)).2 : ℂ)) = ((δ u : N.exterior) : M) := fun u => by
    rw [← coe_boundaryCoord, ← boundaryHomeomorph_apply, Homeomorph.apply_symm_apply]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    show N 0 (Complex.arg ((N.boundaryHomeomorph.symm (δ u)).1 : ℂ),
      ((N.boundaryHomeomorph.symm (δ u)).2 : ℂ)) ∈ _
    rw [key]
    have h1 : δ u ∈ Subtype.val ⁻¹' D := hδr ▸ mem_range_self u
    exact ⟨⟨_, h1, rfl⟩, N.coe_mem_boundaryTorus (δ u)⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have hyb : y ∈ TopManifold.boundary 3 N.exterior := N.mem_boundary_exterior hx
    have h1 : (⟨y, hyb⟩ : ↥(TopManifold.boundary 3 N.exterior)) ∈ Set.range δ := by
      rw [hδr]
      exact hy
    obtain ⟨u, hu⟩ := h1
    refine ⟨u, ?_⟩
    show N 0 (Complex.arg ((N.boundaryHomeomorph.symm (δ u)).1 : ℂ),
      ((N.boundaryHomeomorph.symm (δ u)).2 : ℂ)) = _
    rw [key, hu]

/-- The boundary of an essential disc of the exterior of a knot, read in the angular coordinates
of the boundary torus, is not null-homotopic on the torus: its pair of degrees is not zero. -/
theorem loopClass_ne_zero_of_isEssentialDisc (N : Tube K) {D : Set N.exterior}
    (hD : Manifold3.IsEssentialDisc D) (γ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ)
    (hr : Set.range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      Subtype.val '' D ∩ N.boundaryTorus 0) :
    Torus.loopClass γ ≠ 0 := by
  intro h0
  have hnull : γ.Nullhomotopic := Torus.loopClass_eq_zero_iff.1 h0
  apply hD.2
  rw [← Surface.boundsDisk_image_homeomorph N.boundaryHomeomorph.symm,
    Surface.boundsDisk_torus_iff, Surface.isContractibleCurve_image_homeomorph]
  refine ⟨N.boundaryCoord.comp γ, ?_, ?_, hnull.comp_right N.boundaryCoord⟩
  · exact ((N.boundaryCoord.comp γ).continuous.isClosedEmbedding
      (N.injective_boundaryCoord.comp hγ)).isEmbedding
  · ext y
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ)) ∈
          Subtype.val '' D ∩ N.boundaryTorus 0 := hr ▸ mem_range_self u
      obtain ⟨x, hx, hxe⟩ := h1.1
      show (N.boundaryCoord (γ u) : N.exterior) ∈ D
      have h2 : x = (N.boundaryCoord (γ u) : N.exterior) := Subtype.ext hxe
      rwa [← h2]
    · intro hy
      have hy' : ((y : N.exterior) : M) ∈ Subtype.val '' D ∩ N.boundaryTorus 0 := by
        exact ⟨⟨_, hy, rfl⟩, N.coe_mem_boundaryTorus y⟩
      rw [← hr] at hy'
      obtain ⟨u, hu⟩ := hy'
      exact ⟨u, Subtype.ext (Subtype.ext hu)⟩

end Boundary

section SphereKnot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The boundary of an essential disc is a longitude.**  Let `N` be a tube around a knot of
the 3-sphere, with framing number `a`, and `D` an essential disc of the exterior of `N`.  Read in
the angular coordinates `(u, w) ↦ N 0 (arg u, w)` of the boundary torus, the boundary of `D` has
degree `1` along the knot and `-a` around it, or `-1` and `a`: it runs once along the knot, and
it is null-homologous in the complement of the knot. -/
theorem degree_of_isEssentialDisc (N : Tube K) {a : ℤ} (ha : N.HasFraming 0 a)
    {D : Set N.exterior} (hD : Manifold3.IsEssentialDisc D) (γ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ)
    (hr : Set.range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      Subtype.val '' D ∩ N.boundaryTorus 0) :
    (Circle.degree (ContinuousMap.fst.comp γ) = 1 ∧
        Circle.degree (ContinuousMap.snd.comp γ) = -a) ∨
      (Circle.degree (ContinuousMap.fst.comp γ) = -1 ∧
        Circle.degree (ContinuousMap.snd.comp γ) = a) := by
  obtain ⟨φ, hφ, hφD, -⟩ := hD.1
  have hne := N.loopClass_ne_zero_of_isEssentialDisc hD γ hγ hr
  have hco := Surface.SimpleLoop.isCoprime_loopClass_of_injective γ hγ hne
  rw [Torus.loopClass_zero, Torus.loopClass_one] at hco
  have hnull : ((N.torusCoord 0).comp γ).Nullhomotopic := by
    refine N.nullhomotopic_torusCoord_comp 0 γ hφ fun u => ?_
    rw [hφD]
    exact (hr ▸ mem_range_self u : N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ)) ∈
      Subtype.val '' D ∩ N.boundaryTorus 0).1
  have hq := N.degree_snd_eq_of_nullhomotopic 0 ha γ hnull
  have hunit : IsUnit (Circle.degree (ContinuousMap.fst.comp γ)) :=
    hco.isUnit_of_dvd' dvd_rfl (hq ▸ (Dvd.intro_left a rfl).neg_right)
  rcases Int.isUnit_iff.1 hunit with h1 | h1
  · exact Or.inl ⟨h1, by rw [hq, h1, mul_one]⟩
  · exact Or.inr ⟨h1, by rw [hq, h1]; ring⟩

/-- For a zero-framed tube around a knot of the 3-sphere, the boundary of every essential disc of
the exterior, read in the angular coordinates of the boundary torus, has degree `1` or `-1`
along the knot and degree `0` around it: it is a preferred longitude of the knot. -/
theorem degree_of_isEssentialDisc_of_isZeroFramed (N : Tube K) (hN : N.IsZeroFramed)
    {D : Set N.exterior} (hD : Manifold3.IsEssentialDisc D) (γ : C(Circle, Circle × Circle))
    (hγ : Function.Injective γ)
    (hr : Set.range (fun u : Circle => N 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
      Subtype.val '' D ∩ N.boundaryTorus 0) :
    (Circle.degree (ContinuousMap.fst.comp γ) = 1 ∨
        Circle.degree (ContinuousMap.fst.comp γ) = -1) ∧
      Circle.degree (ContinuousMap.snd.comp γ) = 0 := by
  have ha : N.HasFraming 0 0 := by
    show N.parallelHomology 0 = N.meridianHomology 0 ^ (0 : ℤ)
    rw [zpow_zero]
    exact hN 0
  rcases N.degree_of_isEssentialDisc ha hD γ hγ hr with h | h
  · exact ⟨Or.inl h.1, by simpa using h.2⟩
  · exact ⟨Or.inr h.1, h.2⟩

end SphereKnot

end Knot.Tube
