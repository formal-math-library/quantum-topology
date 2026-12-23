/-
The faces of a double on which all conjugation involutions are flips.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.CommonFlips

/-!
# Faces for all manifolds

A surface on which a diagram of a rational homology sphere is read has a double with two faces, off
any closed set that misses the basepoint: the boundary of the complement of a lens in the manifold.
On these faces the conjugation involutions of all manifolds with diagrams on the surface are flips.

## Main results

* `FurtherProofs.FloerNaturality.CommonDiagram.exists_hasFaces`: the faces.
-/

noncomputable section

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {f : Flavour} {F : BasedSurface} {P : BodyPair F}
  (E : CommonDiagram X f P)

namespace CommonDiagram

include E in
/-- The vertices over all sides are read, one of them on the given surface. -/
theorem exists_vertexReading (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {s : X.SpinClass} (hpos : ∀ n : FloerVertex X f s, 0 < n.diagram.genus) :
    ∃ (r : ∀ V : BasedSide X, VertexReading (vertexOver f s V)) (V : BasedSide X),
      (r V).surface = F := by
  let r V := (nonempty_vertexReading (hpos (vertexOver f s V))
    (SpinClass.spinGenerators_nonempty _ hY (hpos _) _)).some
  let V := (E.vertex s).side
  obtain ⟨θ, -⟩ := (r V).exists_diffeo (n := E.vertex s) (side_vertexOver V).symm
    (E.isDiagramPair s)
  classical
  refine ⟨Function.update r V ⟨F, _, _, (r V).isDiagramPair.map θ.symm⟩, V, ?_⟩
  rw [Function.update_self]

include E in
/-- **The faces.** -/
theorem exists_hasFaces (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {s : X.SpinClass} (hs : SmoothEulerStructure.conj s = s)
    (hpos : ∀ n : FloerVertex X f s, 0 < n.diagram.genus) {K : Set F} (hK : IsClosed K)
    (hw : F.point ∉ K) :
    ∃ (F' D : BasedSurface) (σ : F' → F) (O : Set F) (u : F → D) (v : F' → D)
      (p q : FundamentalGroup D D.point →* FundamentalGroup F F.point)
      (p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point) (U : Body D)
      (s₀ : Diffeo F.reverse F'), K ⊆ O ∧ HasFaces σ O u v p q p' q' U ∧ (∀ x, σ (s₀ x) = x) ∧
        (∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c) ∧
        ∀ {Y : BasedThreeManifold} {Q : BodyPair F} (E' : CommonDiagram Y f Q),
          Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier →
          (∀ {t : Y.SpinClass} (n : FloerVertex Y f t), 0 < n.diagram.genus) →
          Body.IsIn O Q.lower → Body.IsIn O Q.upper →
            ∀ {κ}, IsFlip σ O u v p q p' q' U (pairSurgeryModel f) ((pairMirrors f).all s₀ rfl) κ →
              E'.IsConjugation κ := by
  obtain ⟨r, V, rfl⟩ := E.exists_vertexReading hY hpos
  have H : HasSurfaceSystem f s := ⟨hpos, fun {n _ _ _} => IsSurfaceMap.areHomotopic (hpos n)⟩
  have hne := fun n : FloerVertex X f s => SpinClass.spinGenerators_nonempty n.diagram hY (hpos n) s
  let R := (pairReading f s).sideReading H hne r
  obtain ⟨L, c, d, hc, hKc, hd, hdL, hF⟩ := R.exists_lens_faces V hK hw
  obtain ⟨L', σ, ho⟩ := L.exists_isOpposite
  have hσ : ∀ y, R.incl V (σ y) = R.incl (otherSide V) y := ho.incl_eq
  obtain ⟨p, q, h⟩ := L.exists_isCollapse
  obtain ⟨p', q', h'⟩ := L.exists_isUpperCollapse hc hσ
  obtain ⟨u, v, hF, hu, hv⟩ := hF hσ h h'
  obtain ⟨d', hd', hp⟩ := (r V).isDiagramPair.exists_conjugate (s' := s) hY
    ((r V).isDiagramPair.isTorsion hY (hne _))
  obtain ⟨s₀, hs₀⟩ := (r (otherSide V)).exists_diffeo (n := conjugateVertex hs (vertexOver f s V))
    ((side_conjugateVertex hs _).trans ((congrArg otherSide (side_vertexOver V)).trans
      (side_vertexOver _).symm)) hp
  have hs₁ : ∀ x, σ (s₀ x) = x := fun x => by
    obtain ⟨z, rfl⟩ := (r V).chart.surjective x
    refine (R.isSmoothEmbedding V).isEmbedding.injective ((hσ _).trans ?_)
    exact (congrArg (fun x => R.incl (otherSide V) (s₀ x)) (hd' z)).symm.trans
      ((hs₀ _).trans ((r V).incl_chart z).symm)
  refine ⟨_, _, σ, {x | c < L.height x}, u, v, _, _, _, _, _, s₀, hKc, hF, hs₁,
    BodyPair.exists_upper (R.pair L.side), fun E' hY' hpos' hl hu' κ hκ =>
      E'.isConjugation_of_isFlip hY' hpos' hF (L₀ := L) (c := c) (θ₀ := .refl _) (θ₀' := .refl _)
        (Θ₀ := .refl _) ?_ hs₁ hl hu' hκ⟩
  have hr : ∀ {G G' : BasedSurface}
      (p : FundamentalGroup G G.point →* FundamentalGroup G' G'.point),
      p.comp (Diffeo.refl G).loops = (Diffeo.refl G').loops.comp p := fun p => by
    rw [Diffeo.loops_refl, Diffeo.loops_refl, MonoidHom.comp_id, MonoidHom.id_comp]
  exact ⟨hc, ⟨d, hd, hdL⟩, fun _ => .rfl, hu, hv, ⟨p, q, h, hr _, hr _⟩,
    ⟨σ, p', q', h', hσ, fun _ => rfl, hr _, hr _⟩, by rw [Diffeo.loops_refl, Subgroup.map_id]; rfl⟩

end CommonDiagram

end FurtherProofs.FloerNaturality

end
