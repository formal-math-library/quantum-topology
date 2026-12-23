/-
Seifert surfaces of links with several components, and Seifert matrices read off their curves.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.SeifertSurface
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeCompact

/-!
# Seifert surfaces with several components and their curves

A Seifert surface of a link (`Knot.Link.IsSeifertSurface`) need not be connected.  Its first
homology is the sum of the abelianised fundamental groups of its components, and a family of
closed curves `a i` of the surface gives a basis of it when, at every base point `x₀`, the
classes of the curves joined to `x₀` form a basis of the abelianised fundamental group at `x₀`.

This file compares such data with `Knot.IsSeifertMatrix`, whose surfaces are connected.

## Main results

* `Knot.Link.IsSeifertSurface.isConnected_of_knot`: a Seifert surface of a knot is connected.
* `Knot.IsSeifertMatrix.exists_curves`: a Seifert matrix of a link with at least one component
  is the matrix of the linking numbers, with their push-offs, of closed curves of a Seifert
  surface that form a basis of its first homology.
* `Knot.isSeifertMatrix_of_curves`: for a knot, the matrix of such curves is a Seifert matrix.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Every connected component of a Seifert surface in `ℝ³` contains a point of the link: a
component that misses the link would be a closed surface. -/
theorem Link.IsSeifertSurface.nonempty_connectedComponentIn_inter_carrier
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsSeifertSurface F)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    (connectedComponentIn F p ∩ L.carrier).Nonempty := by
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  obtain ⟨g, b, hb, hT⟩ := h.2.2.2 p hp
  have hplanar : ∀ x : connectedComponentIn F p, Surface.IsPlanarAt x := by
    intro x
    have hxL : (x : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier := fun hx =>
      (Set.eq_empty_iff_forall_notMem.1 hcon x) ⟨x.2, hx⟩
    have hxF : (x : EuclideanSpace ℝ (Fin 3)) ∈ F := connectedComponentIn_subset F p x.2
    exact ((h.2.1 x ⟨hxF, hxL⟩).connectedComponentIn x.2).isPlanarAt
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hT
  have key := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph
    (M := Surface.standard g) D (P : Set (Surface.standard g))
    (fun x => Surface.StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e
  have hempty : IsEmpty (ConnectedComponents
      {x : connectedComponentIn F p // ¬ Surface.IsPlanarAt x}) :=
    ⟨fun c => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
      exact x.2 (hplanar x.1)⟩
  rw [Nat.card_of_isEmpty] at key
  omega

/-- **A Seifert surface of a knot is connected**: each of its components contains a point of
the knot, and the knot lies in one component. -/
theorem Link.IsSeifertSurface.isConnected_of_knot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsSeifertSurface F) :
    IsConnected F := by
  have hsub : K.carrier ⊆ F := Link.subset_of_isSurfaceWithEdgeAt h.2.2.1
  have hq : K 0 0 ∈ F := hsub (K.apply_mem_carrier 0 0)
  have hrange : IsPreconnected (Set.range (K 0)) :=
    isPreconnected_range (K.contMDiff 0).continuous
  have hcar : K.carrier = Set.range (K 0) := by
    ext x
    rw [Link.mem_carrier]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0]
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  refine ⟨⟨K 0 0, hq⟩, ?_⟩
  have hall : ∀ p ∈ F, p ∈ connectedComponentIn F (K 0 0) := by
    intro p hp
    obtain ⟨x, hxC, hxK⟩ := h.nonempty_connectedComponentIn_inter_carrier hp
    have hxF : x ∈ F := connectedComponentIn_subset F p hxC
    -- the knot lies in the component of `x`
    have h1 : Set.range (K 0) ⊆ connectedComponentIn F x :=
      hrange.subset_connectedComponentIn (hcar ▸ hxK) (hcar ▸ hsub)
    have h2 : connectedComponentIn F x = connectedComponentIn F p :=
      (connectedComponentIn_eq hxC).symm
    have h3 : K 0 0 ∈ connectedComponentIn F p := h2 ▸ h1 ⟨0, rfl⟩
    rw [← connectedComponentIn_eq h3]
    exact mem_connectedComponentIn hp
  have hF : F = connectedComponentIn F (K 0 0) :=
    Set.Subset.antisymm hall (connectedComponentIn_subset F _)
  rw [hF]
  exact isPreconnected_connectedComponentIn

/-- A Seifert surface of a knot is a connected surface with one boundary circle. -/
theorem Link.IsSeifertSurface.exists_isOfType_of_knot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsSeifertSurface F) :
    ∃ g : ℕ, Surface.IsOfType F g 1 0 := by
  have hF := h.isConnected_of_knot
  obtain ⟨p, hp⟩ := hF.nonempty
  obtain ⟨g, b, -, hgb⟩ := h.2.2.2 p hp
  have hgb' : Surface.IsOfType F g b 0 :=
    hgb.of_homeomorph (Homeomorph.setCongr (hF.isPreconnected.connectedComponentIn hp))
  obtain rfl := Link.boundaryCount_eq_of_isSurface h.2.1 h.2.2.1 hgb'
  exact ⟨g, hgb'⟩

/-- **A Seifert matrix comes from curves of a Seifert surface.**  A Seifert matrix `S` of a link
with at least one component is the matrix of the linking numbers, with their push-offs along the
positive normal field `ν`, of closed curves `a i` of a Seifert surface `F` of the link; at every
base point of `F`, the classes of the curves joined to it form a basis of the abelianised
fundamental group. -/
theorem IsSeifertMatrix.exists_curves (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (a : Fin r → C(Circle, F)),
      L.IsSeifertSurface F ∧ ContDiff ℝ ∞ ν ∧ (∀ p ∈ F, ‖ν p‖ = 1) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
          inner ℝ (ν (γ 0)) w = 0 ∧
            ∀ i t, γ 0 = L i t →
              0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det) ∧
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x₀ : F, ∃ b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
          (Additive (Abelianization (FundamentalGroup F x₀))),
        ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i.1) ∧
          b i = Additive.ofMul (Abelianization.of g)) ∧
      IsSeifertMatrix.OfCurves ν
        (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S := by
  obtain ⟨F, ν, ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩, x₁, a, b, hsm, hrep, hOf⟩ := hS
  have hc : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  have hcs : ConnectedSpace F := hg.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  refine ⟨F, ν, a, ⟨hc, hint, hedge, fun p hp => ⟨g, n, hn, ?_⟩⟩, hν, hunit, ho, hsm,
    fun x₀ => FundamentalGroup.exists_basis_joined_of_basis a b hrep x₀, hOf⟩
  exact hg.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)

/-- **For a knot, the matrix of a basis of curves of a Seifert surface is a Seifert matrix.**
Let `F` be a Seifert surface of the knot `K` with positive unit normal field `ν`, and `a i`
closed curves of `F`, smooth in `ℝ³`, such that at every base point the classes of the curves
joined to it form a basis of the abelianised fundamental group.  Then the matrix of the linking
numbers of the curves with their push-offs along `ν` is a Seifert matrix of `K`. -/
theorem isSeifertMatrix_of_curves {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hF : K.IsSeifertSurface F) (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧
          ∀ i t, γ 0 = K i t →
            0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (K i) t).ofLp]).det)
    {r : ℕ} {a : Fin r → C(Circle, F)}
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ x₀ : F, ∃ b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
        (Additive (Abelianization (FundamentalGroup F x₀))),
      ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i.1) ∧
        b i = Additive.ofMul (Abelianization.of g))
    {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S) :
    IsSeifertMatrix K S := by
  obtain ⟨g, hg⟩ := hF.exists_isOfType_of_knot
  have hcs : ConnectedSpace F := hg.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hF.2.1 hF.2.2.1
  obtain ⟨x₀⟩ := hcs.toNonempty
  obtain ⟨b, hb'⟩ := hb x₀
  obtain ⟨b', hb''⟩ := FundamentalGroup.exists_basis_of_basis_joined a b hb'
  exact ⟨F, ν, ⟨⟨g, hg⟩, hF.2.1, hF.2.2.1, hν, hunit, ho⟩, x₀, a, b', hsm, hb'', hS⟩

end Knot
