import Canon.Bridge.Proofs.TuraevViro.CuspEuler
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# Pieces whose filling has a spherical edge

The filling of one suture adds a disc to each of the two parts of the edge, so the edge has Euler
characteristic zero when that of the filling is a sphere.

## Main results

* `FurtherTheorems.ZeroSurgery.hasEulerChar_edge_of_sphere`
* `FurtherTheorems.ZeroSurgery.exists_torusCollar`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- The edge has the Euler characteristics of its two parts together. -/
private theorem hasEulerChar_edge (o : ManifoldOrientation (𝓡 3) M) (Q : Piece M) :
    HasEulerChar Q.edge (eulerCharacteristic Q.rMinus + eulerCharacteristic Q.rPlus) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨a, b, ha, hb, h⟩ := exists_hasEulerChar_edgeSplit
    (isOrientableManifold_of_manifoldOrientation o) Q.isCompactSide Q.contMDiff_sign
    fun x hx hx' => Q.transverse x hx (by rw [hx', abs_zero]; exact zero_le_one)
  rw [show eulerCharacteristic Q.rMinus = a from ha.eulerCharacteristic_eq,
    show eulerCharacteristic Q.rPlus = b from hb.eulerCharacteristic_eq]
  exact h

/-- If the filling of one suture has a spherical edge, the edge of the piece has Euler
characteristic zero. -/
theorem hasEulerChar_edge_of_sphere (o : ManifoldOrientation (𝓡 3) M) (hQ : IsFilling ι γ P Q)
    (hI : Q.HasClassOutside) (hf : IsConnected P.filled)
    (hs : Nonempty (Q.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    HasEulerChar P.edge 0 := by
  obtain ⟨f⟩ := hs
  obtain ⟨a, ha⟩ := hf.nonempty
  let P' : Piece N := { P with
    filled := ∅
    filled_subset := empty_subset _
    filled_components := fun x hx => hx.elim }
  have hdem : IsDemotion P P' := ⟨rfl, rfl, empty_subset _, fun h => h ha⟩
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := hQ.exists_charts
  obtain ⟨Q', hQ', hside, hsign, hI'⟩ :=
    hQ.exists_demotion_charts hdem hI hch hconst hdisj hcov
  have hfill : P.filled = P'.filled ∪ connectedComponentIn P.sutures a := by
    rw [← Piece.connectedComponentIn_filled ha, hf.isPreconnected.connectedComponentIn ha]
    exact (empty_union _).symm
  have hside' := hside.trans (hQ.side_demotion_eq hdem hfill ha (notMem_empty a) hch hconst hdisj
    hcov)
  obtain ⟨hplus, hminus⟩ := (hch a ha).eulerCharacteristic_parts_eq o hQ' hdem hside' hsign
  have h2 := (hasEulerChar_edge o Q).unique (hasEulerChar_spaceSphere.of_homeomorph f.symm)
  have h0 : HasEulerChar Q'.edge 0 := by
    have := hasEulerChar_edge o Q'
    rwa [show eulerCharacteristic Q'.rMinus + eulerCharacteristic Q'.rPlus = 0 by omega] at this
  obtain ⟨U, hU, hPU, hιe, -, -⟩ := hQ'.exists_nhds
  obtain ⟨e', η, c, fp, fm, k, -, -, -, -, hedge, -⟩ := hQ'.exists_handles
  have himg : ι '' P.edge = Q'.edge := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hedge x hx fun z hz => hz.elim).1
    · obtain ⟨x, hx, rfl⟩ := (hQ'.side_eq_of_filled_eq_empty rfl).le (show y ∈ Q'.side from hy.ge)
      refine ⟨x, by_contra fun hx0 => ?_, rfl⟩
      exact (hQ'.height_pos_image (lt_of_le_of_ne hx (Ne.symm hx0))).ne' hy
  have hPe : P.edge ⊆ U := fun x hx => hPU (show 0 ≤ P.height x from hx.ge)
  have : CompactSpace P.edge := isCompact_iff_compactSpace.1 P.isCompact_edge
  have hι : Continuous fun x : P.edge => ι x :=
    hιe.continuous.comp (continuous_subtype_val.subtype_mk fun x => hPe x.2)
  have hιi : Injective fun x : P.edge => ι x := fun x y h => Subtype.ext
    (Subtype.mk.inj (hιe.injective (a₁ := ⟨x, hPe x.2⟩) (a₂ := ⟨y, hPe y.2⟩) h))
  exact h0.of_homeomorph ((hι.isClosedEmbedding hιi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr ((image_eq_range ι P.edge).symm.trans himg))).symm

/-- A connected edge of Euler characteristic zero is the middle of a torus collar. -/
theorem exists_torusCollar [SigmaCompactSpace N] (o : ManifoldOrientation (𝓡 3) N)
    (hc : IsConnected P.edge) (h : HasEulerChar P.edge 0) :
    ∃ e : (Circle × Circle) × ℝ → N, IsOpenEmbedding e ∧ (range fun x => e (x, 0)) = P.edge := by
  obtain ⟨g, -, hg, ⟨m⟩⟩ := P.isCompactSide.exists_levelModel o
  have hr : range (fun s => m.collar (s, 0)) = P.edge := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact (hg _).1 ((m.zero_iff s 0).2 rfl)
    · intro hx
      obtain ⟨⟨s, t⟩, rfl⟩ := m.zeros_subset ((hg x).2 hx)
      obtain rfl := (m.zero_iff s t).1 ((hg _).2 hx)
      exact ⟨s, rfl⟩
  have hemb : IsEmbedding fun s => m.collar (s, 0) :=
    m.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let q : m.surface.carrier ≃ₜ P.edge := hemb.toHomeomorph.trans (Homeomorph.setCongr hr)
  have : ConnectedSpace P.edge := isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace m.surface.carrier := q.symm.surjective.connectedSpace q.symm.continuous
  have : ConnectedSpace FlatTorus.orientedTorus.carrier :=
    circleProdHomeomorph.symm.surjective.connectedSpace circleProdHomeomorph.symm.continuous
  obtain ⟨d, -⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar (h.of_homeomorph q.symm)
    (hasEulerChar_circle_prod_circle.of_homeomorph circleProdHomeomorph.symm :
      HasEulerChar FlatTorus.orientedTorus.carrier 0)
  let r : Circle × Circle ≃ₜ m.surface.carrier :=
    circleProdHomeomorph.symm.trans d.toHomeomorph.symm
  refine ⟨fun x => m.collar (r x.1, x.2),
    m.isOpenEmbedding.comp (r.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, ?_⟩
  rw [← hr, ← r.surjective.range_comp fun s => m.collar (s, 0)]
  rfl

end FurtherTheorems.ZeroSurgery

end
