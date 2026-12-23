/-
The groups of hyperbolic and atoroidal pieces with their boundary tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Proofs.Lattice
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.NodeQuotients
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.TorusTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Pieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceVertex

/-!
# The groups of atoroidal pieces with their tori

Let a piece be bounded by tori, with an interior that has a hyperbolic structure of finite volume,
or let it be geometrically atoroidal with a boundary component that is no torus.  In the second case
the piece is a retract of its colour cover, which is a piece of the first kind, and the retraction
respects the tori.  So in both cases the group is a retract of a lattice, no element other than one
fixes two lifted boundary tori, and there are finite quotients that see the tori modulo powers.

## Main results

* `UniversalPairing.hasPairPowerQuotients_planes`
* `UniversalPairing.isCuspedRetract_of_isToralPiece`
* `UniversalPairing.isCuspedRetract_of_isGeomAtoroidal`
-/

noncomputable section

open Set Function Topology MulAction Hyperbolic
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece manifoldBoundary)
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace UniversalPairing

/-- Quotients that see the boundary groups modulo powers, in terms of the lifted boundary. -/
theorem hasPairPowerQuotients_planes {X : Type*} [TopologicalSpace X] {x : X}
    (h : Manifold3.HasBoundaryQuotients x) : Group.HasPairPowerQuotients
      fun w : Piece x (manifoldBoundary 3 X) => stabilizer (FundamentalGroup X x) w := by
  have hw : ∀ w : Piece x (manifoldBoundary 3 X), ∃ j : Manifold3.BoundaryPath x,
      Manifold3.boundaryGroup j = stabilizer (FundamentalGroup X x) w := fun w => by
    obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact ⟨⟨⟨z, hz⟩, γ⟩, Subgroup.ext fun g => (Piece.smul_mk_eq_iff g hz γ).symm⟩
  choose s hs using hw
  exact Eq.mp (congrArg Group.HasPairPowerQuotients (funext hs)) (h.comp s)

/-- **Hyperbolic pieces.** -/
theorem isCuspedRetract_of_isToralPiece {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (S : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hvol : S.volume < ⊤) (x : X) :
    IsCuspedRetract (FundamentalGroup X x) (Piece x (manifoldBoundary 3 X)) := by
  obtain ⟨hΓ, r, hr, hrΓ, hsurj⟩ := hX.exists_holonomy S x
  let f : FundamentalGroup X x →* S.Γ := (pslIsometry.comp r).codRestrict S.Γ hrΓ
  let e : FundamentalGroup X x ≃* S.Γ := MulEquiv.ofBijective f
    ⟨fun a b hab => hr (pslIsometry_injective_of_moebius (congrArg Subtype.val hab)),
      fun g => let ⟨h, hh⟩ := hsurj g g.2; ⟨h, Subtype.ext hh⟩⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have := hM.t2Space
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have : Group.FG (FundamentalGroup X x) := hM.semilocallySimplyConnected.fundamentalGroup_fg x
  exact ⟨⟨_, _, S, e.toMonoidHom, e.symm.toMonoidHom,
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective, hΓ, hvol, e.symm_apply_apply⟩,
    fun w w' hw g hg hg' => LowDimensionalTopology.Chambers.smul_eq_one_of_two_planes hX
      (hX.not_isVirtuallyBoundary S hvol) S hvol hw hg hg'⟩

/-- A map that keeps two sets along the paths between two points respects equality of the lifts. -/
theorem of_map_eq_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {W : Set X} {W' : Set Y} {x z z' : X} {hz : z ∈ W} {hz' : z' ∈ W} (hw : φ z ∈ W')
    (hw' : φ z' ∈ W') (hφ : ∀ η : Path z z', (∀ t, η t ∈ W) → ∀ t, φ (η t) ∈ W')
    {p : Quotient x z} {p' : Quotient x z'} (h : Piece.of hz p = Piece.of hz' p') :
    Piece.of hw (p.map φ) = Piece.of hw' (p'.map φ) := by
  obtain ⟨η, hη, rfl⟩ := Piece.of_eq_of_iff.1 h
  exact Piece.of_eq_of_iff.2 ⟨η.map φ.continuous, hφ η hη, Canon.quotient_map_trans _ _ _⟩

/-- The action on a lift of the image of a point. -/
theorem map_smul_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    {W : Set Y} {x z : X} (hw : φ z ∈ W) (g : FundamentalGroup X x) (p : Quotient x z) :
    FundamentalGroup.map φ x g • Piece.of hw (p.map φ) =
      Piece.of hw ((g⁻¹.toPath.trans p).map φ) := by
  rw [Piece.smul_of, Canon.quotient_map_trans, ← map_inv]
  rfl

/-- **Outer pieces.**  A geometrically atoroidal piece with a boundary component that is no torus is
a retract of its colour cover, which is bounded by tori and hyperbolic of finite volume. -/
theorem isCuspedRetract_of_isGeomAtoroidal {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] (hX : Canon.IsOrientableManifold 3 X) (hirr : Manifold3.IsIrreducible X)
    (hg : IsGeomAtoroidal X) (hnt : ¬ manifoldBoundary 3 X ⊆ torusBoundary X) (x : X) :
    IsCuspedRetract (FundamentalGroup X x) (Piece x (torusBoundary X)) ∧
      Group.HasPairPowerQuotients
        fun w : Piece x (torusBoundary X) => stabilizer (FundamentalGroup X x) w := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have hbd : manifoldBoundary 3 X = TopManifold.boundary 3 X := hM.boundary_eq_other.symm
  have hmem : ∀ z, z ∈ torusBoundary X ↔ z ∈ TopManifold.boundary 3 X ∧
      Nonempty (connectedComponentIn (TopManifold.boundary 3 X) z ≃ₜ Circle × Circle) := fun z => by
    rw [← hbd]
    rfl
  have := hM.t2Space
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  obtain ⟨P, hsh, hmiss⟩ := Manifold3.exists_colourPattern X hM
  obtain ⟨x₀, hx₀, hx₀n⟩ := not_subset.1 hnt
  rw [hbd] at hx₀
  have hx₀n : IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x₀ ≃ₜ Circle × Circle) :=
    not_nonempty_iff.1 fun h => hx₀n ((hmem x₀).2 ⟨hx₀, h⟩)
  obtain ⟨W, _, p, hp, hps, _⟩ :=
    hM.semilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace
  have : LocallyPathConnectedSpace W := hp.isLocalHomeomorph.locallyPathConnectedSpace
  obtain ⟨S, hvol, -, -⟩ := Canon.CirclePattern.exists_mulEquiv_even hX hirr hg hsh hmiss
    ⟨x₀, hx₀, hx₀n⟩ hp hps
  obtain ⟨f, hf, -⟩ := hsh x₀ hx₀ hx₀n
  have hQ : IsToralPiece P.Cover := Manifold3.ColourPattern.isToralPiece_cover hX hirr hp hps hf
    fun z hz hd => by
      by_contra hne
      obtain ⟨g, -, y, hy, hyg⟩ := hsh z hz (not_nonempty_iff.1 hne)
      exact disjoint_left.1 (hd g) hy hyg
  -- the copy and the retraction respect the tori
  let j : C(X, P.Cover) := P.copy fun _ => false
  let ρ : C(P.Cover, X) := ⟨P.base, P.continuous_base⟩
  have hbQ : manifoldBoundary 3 P.Cover = P.base ⁻¹' P.rest := by
    rw [← P.boundary_cover hM, (TopManifold.IsTopologicalManifold.ofOther
      hQ.isIrreducible.1).boundary_eq_other]
  have hj : ∀ z ∈ torusBoundary X, j z ∈ manifoldBoundary 3 P.Cover := fun z hz => by
    obtain ⟨hz, hz'⟩ := (hmem z).1 hz
    rw [hbQ]
    have hoff : ∀ b, z ∉ P.colourSet b := fun b hb => by
      obtain ⟨f, -, hzf⟩ := P.mem_colourSet.1 hb
      exact disjoint_left.1 (hmiss z hz hz' f) (mem_connectedComponentIn hz) hzf
    exact subset_closure ⟨hz, fun h => h.elim (hoff _) (hoff _)⟩
  have hρ : ∀ {z q} (η : Path (j z) q), z ∈ torusBoundary X →
      (∀ t, η t ∈ manifoldBoundary 3 P.Cover) → ∀ t, ρ (η t) ∈ torusBoundary X :=
    fun {z q} η hz hη t => by
      obtain ⟨hz, hz'⟩ := (hmem z).1 hz
      have hsub : range (η.map ρ.continuous) ⊆ TopManifold.boundary 3 X := range_subset_iff.2
        fun t => P.rest_subset_boundary hM (hbQ.subset (hη t))
      have ht : ρ (η t) ∈ connectedComponentIn (TopManifold.boundary 3 X) z :=
        (isPreconnected_range (η.map ρ.continuous).continuous).subset_connectedComponentIn
          ⟨0, (η.map ρ.continuous).source⟩ hsub ⟨t, rfl⟩
      exact (hmem _).2 ⟨hsub ⟨t, rfl⟩, connectedComponentIn_eq ht ▸ hz'⟩
  have hback : ∀ {z : X} (q : Quotient x z), (q.map j).map ρ = q := fun q => by
    induction q using Path.Homotopic.Quotient.ind with | mk γ => rfl
  choose z hz q hw using fun w : Piece x (torusBoundary X) => w.exists_of
  let F : Piece x (torusBoundary X) → Piece (j x) (manifoldBoundary 3 P.Cover) :=
    fun w => Piece.of (hj _ (hz w)) ((q w).map j)
  let r : FundamentalGroup P.Cover (j x) →* FundamentalGroup X x := FundamentalGroup.map ρ (j x)
  have hri : ∀ h, r (FundamentalGroup.map j x h) = h := fun h =>
    congrArg FundamentalGroup.fromPath (hback h.toPath)
  have hF : Injective F := fun w w' h => by
    have h1 := of_map_eq_of_map ρ (hz w) (hz w') (fun η hη => hρ η (hz w) hη) h
    rw [hback, hback] at h1
    exact (hw w).symm.trans (h1.trans (hw w'))
  have hi : ∀ w, ∀ h ∈ stabilizer (FundamentalGroup X x) w,
      FundamentalGroup.map j x h ∈ stabilizer (FundamentalGroup P.Cover (j x)) (F w) :=
    fun w h hh => by
      refine (map_smul_of_map j (hj _ (hz w)) h (q w)).trans (of_map_eq_of_map j
        (hz := hz w) (hz' := hz w) _ _ (fun η hη t => hj _ (hη t)) ?_)
      rw [← Piece.smul_of, hw, hh]
  have hr : ∀ w, ∀ g ∈ stabilizer (FundamentalGroup P.Cover (j x)) (F w),
      r g ∈ stabilizer (FundamentalGroup X x) w := fun w g hg => by
    have h1 := (map_smul_of_map ρ (hz w) g ((q w).map j)).trans (of_map_eq_of_map ρ
      (hz := hj _ (hz w)) (hz' := hj _ (hz w)) _ (hz w) (fun η hη => hρ η (hz w) hη) hg)
    rw [hback] at h1
    exact (congrArg (r g • ·) (hw w)).symm.trans (h1.trans (hw w))
  exact ⟨(isCuspedRetract_of_isToralPiece hQ S hvol (j x)).of_retract hri hF hi,
    hasPairPowerQuotients_of_retract
      (hasPairPowerQuotients_planes (hQ.hasBoundaryQuotients S hvol (j x))) hri hi hr⟩

end UniversalPairing

end
