/-
A knot is null-homologous in each of its Seifert surfaces.
-/
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Surface.StandardCut

/-!
# A knot is null-homologous in its Seifert surfaces

Let `F` be a Seifert surface of a knot `K` in a manifold `M` modelled on `ℝ³`.  Every loop of `F`
that runs inside the knot is trivial in the abelianised fundamental group of `F`, and so in the
abelianised fundamental group of every subset of `M` that contains `F`: a knot bounds in the
complement of everything that its Seifert surface misses.  This is why two knots with disjoint
Seifert surfaces have linking number zero.

The surface `F` has genus `g` and one boundary circle, and its boundary circle, the set of its
non-planar points, is the knot (`Knot.IsSeifertSurface.isPlanarAt_iff`); the statement is then
`Surface.IsOfType.abelianization_eq_one_of_forall_not_isPlanarAt`.

## Main statements

* `Knot.IsSeifertSurface.abelianization_eq_one`: inside the Seifert surface.
* `Knot.IsSeifertSurface.abelianization_eq_one_of_subset`: inside any set that contains the
  Seifert surface.
* `Knot.IsSeifertSurface.abelianization_knot_eq_one`: the case of the loop `s ↦ K (2πs)` in the
  complement of a set disjoint from the Seifert surface.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

open FundamentalGroup

/-- **A knot is null-homologous in its Seifert surface.**  Every loop of a Seifert surface `F`
of the knot `K` that runs inside the knot is trivial in the abelianised fundamental group of
`F`. -/
theorem IsSeifertSurface.abelianization_eq_one {K : Link (𝓡 3) M 1} {F : Set M}
    (hF : IsSeifertSurface K F) {x : F} (ℓ : Path x x)
    (hℓ : ∀ t, ((ℓ t : F) : M) ∈ K.carrier) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  obtain ⟨g, hg⟩ := hF.1
  exact hg.abelianization_eq_one_of_forall_not_isPlanarAt ℓ
    fun t hpl => (hF.isPlanarAt_iff (ℓ t)).1 hpl (hℓ t)

/-- **A knot is null-homologous in every set that contains a Seifert surface of it.**  Let `F`
be a Seifert surface of the knot `K` and `B` a subset of the ambient manifold that contains `F`.
Every loop of `B` that runs inside the knot is trivial in the abelianised fundamental group of
`B`. -/
theorem IsSeifertSurface.abelianization_eq_one_of_subset {K : Link (𝓡 3) M 1} {F B : Set M}
    (hF : IsSeifertSurface K F) (hFB : F ⊆ B) {x : B} (ℓ : Path x x)
    (hℓ : ∀ t, ((ℓ t : B) : M) ∈ K.carrier) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  have hKF : K.carrier ⊆ F := hF.carrier_subset
  obtain ⟨x, hxB⟩ := x
  have hx : x ∈ F := by
    have h := hKF (hℓ 0)
    rwa [ℓ.source] at h
  let ℓ₀ : Path (⟨x, hx⟩ : F) ⟨x, hx⟩ :=
    { toFun := fun t => ⟨((ℓ t : B) : M), hKF (hℓ t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (congrArg (Subtype.val : B → M) ℓ.source)
      target' := Subtype.ext (congrArg (Subtype.val : B → M) ℓ.target) }
  have h0 := hF.abelianization_eq_one ℓ₀ fun t => hℓ t
  have h1 : fromPath (Path.Homotopic.Quotient.mk ℓ) =
      map ⟨Set.inclusion hFB, continuous_inclusion hFB⟩ ⟨x, hx⟩
        (fromPath (Path.Homotopic.Quotient.mk ℓ₀)) := rfl
  rw [h1, ← Abelianization.map_of, h0, map_one]

/-- **A knot bounds in the complement of what its Seifert surface misses.**  Let `F` be a
Seifert surface of the knot `K` and `A` a set disjoint from `F`.  The loop `s ↦ K (2πs)` is
trivial in the abelianised fundamental group of the complement of `A`. -/
theorem IsSeifertSurface.abelianization_knot_eq_one {K : Link (𝓡 3) M 1} {F A : Set M}
    (hF : IsSeifertSurface K F) (hA : Disjoint F A) {x : ↥Aᶜ} (ℓ : Path x x)
    (hℓ : ∀ t : unitInterval, ((ℓ t : ↥Aᶜ) : M) = K 0 (2 * Real.pi * t)) :
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 :=
  hF.abelianization_eq_one_of_subset hA.subset_compl_right ℓ fun t =>
    Set.mem_iUnion.2 ⟨0, 2 * Real.pi * t, (hℓ t).symm⟩

end Knot
