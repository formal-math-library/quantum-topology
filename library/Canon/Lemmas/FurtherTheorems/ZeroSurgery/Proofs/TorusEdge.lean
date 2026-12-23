/-
The edge of a piece whose filling has a spherical edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FillingParts

/-!
# The edge of a piece whose filling has a spherical edge

Filling one suture adds two to the Euler characteristic of the edge.  So if the edge of the filling
is a sphere, then that of the piece, if it is connected, is a torus.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_torusCollar`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- The Euler characteristics of the two parts of the edge add up. -/
private theorem hasEulerChar_edge {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SigmaCompactSpace N] (o : ManifoldOrientation (𝓡 3) N) (P : Piece N) :
    HasEulerChar P.edge
      (eulerCharacteristic (P.part false) + eulerCharacteristic (P.part true)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation o
  obtain ⟨a, ha⟩ := P.exists_hasEulerChar_rMinus hN
  obtain ⟨b, hb⟩ := P.exists_hasEulerChar_rPlus hN
  have hh := P.isCompactSide.contMDiff
  rw [show eulerCharacteristic (P.part false) = a from ha.eulerCharacteristic_eq,
    show eulerCharacteristic (P.part true) = b from hb.eulerCharacteristic_eq]
  refine IsLevelSplit.hasEulerChar (O := univ) (G := P.height) (s := P.sign)
    ⟨isOpen_univ, hh, P.contMDiff_sign, P.isCompact_edge, P.isCompact_rMinus.isClosed,
      P.isCompact_rPlus.isClosed, ?_, subset_univ _, fun _ _ => Iff.rfl,
      fun x _ hx => and_iff_right hx, fun x _ hx => and_iff_right hx, fun x hx => ?_⟩ ha hb
  · exact Set.ext fun x => ⟨fun h => h.elim And.left And.left,
      fun h => (le_total (P.sign x) 0).imp (And.intro h) (And.intro h)⟩
  · exact surjective_mfderiv_swap_pair (P.contMDiff_sign.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp)) (P.transverse x hx.1.1 (by
        rw [show P.sign x = 0 from le_antisymm hx.1.2 hx.2.2, abs_zero]
        exact zero_le_one))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  [IsManifold (𝓡 3) ∞ M] [SigmaCompactSpace M] {ι : SphereThree → M} {γ : ℝ → M}
  {P : Piece SphereThree} {Q : Piece M}

/-- **The edge is a torus.**  If the filling of one suture has a spherical edge, then the edge of
the piece, if it is connected, has a neighbourhood that is the product of a torus and a line. -/
theorem exists_torusCollar (o : ManifoldOrientation (𝓡 3) M) (hQ : IsFilling ι γ P Q)
    (hf : IsConnected P.filled) (hE : IsConnected P.edge)
    (hs : Nonempty (Q.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ e : Torus × ℝ → SphereThree, IsOpenEmbedding e ∧ (range fun x => e (x, 0)) = P.edge ∧
      ∀ p, (0 < P.height (e p) ↔ 0 < p.2) ∧ (P.height (e p) = 0 ↔ p.2 = 0) := by
  have hχ : HasEulerChar P.edge 0 := by
    obtain ⟨c, f, hc⟩ := exists_isOneCap hQ hf
    obtain ⟨d⟩ := hs
    have h1 := (hasEulerChar_edge o Q).unique (hasEulerChar_spaceSphere.of_homeomorph d.symm)
    have h2 := eulerCharacteristic_part_add_one (.sphere 3) hQ hc
    convert hasEulerChar_edge (.sphere 3) P using 1
    linarith [h2 false, h2 true]
  obtain ⟨g, hgp, hgz, ⟨m⟩⟩ := P.isCompactSide.exists_levelModel (.sphere 3)
  let φ : m.surface.carrier ≃ₜ P.edge :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hgz))
  have := isConnected_iff_connectedSpace.1 hE
  have : ConnectedSpace m.surface.carrier := φ.symm.surjective.connectedSpace φ.symm.continuous
  obtain ⟨k, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface m.surface
  obtain rfl : k = 1 := by
    have := ((StandardSurface.hasEulerChar_surface k).of_homeomorph
      (e.toHomeomorph.symm.trans φ)).unique hχ
    omega
  obtain ⟨t⟩ := exists_diffeomorph_surface_one
  let u : Torus ≃ₜ m.surface.carrier := t.toHomeomorph.trans e.toHomeomorph.symm
  have hpos (x) : 0 < P.height x ↔ 0 < g x := by
    simp only [lt_iff_le_and_ne', ne_eq, hgp, hgz]
  exact ⟨fun p => m.collar (u p.1, p.2), m.isOpenEmbedding.comp (u.isOpenEmbedding.prodMap .id),
    (u.surjective.range_comp fun x => m.collar (x, 0)).trans (m.range_zero.trans (Set.ext hgz)),
    fun p => ⟨(hpos _).trans (m.pos_iff _ _), (hgz _).symm.trans (m.zero_iff _ _)⟩⟩

end FurtherTheorems.ZeroSurgery
