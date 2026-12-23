/-
Marked bifold bundles over cobordisms are isomorphic.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UniqueMarked

/-!
# Marked bundles over cobordisms

The bundle of a marked connection over a cobordism with two ends is unique up to isomorphisms of
determinant one, if the cobordism and its singular surface have no closed components.  For the zeros
of a section of a bundle of quaternion algebras can be moved out along the ends.

## Main result

* `FarTopology.Excision.CobordismData.exists_isBundleIso_isCompatible`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ w₄ : Set W}

/-- **Marked bundles are isomorphic over the ends.** -/
private theorem CylindricalEnd.exists_isIsoOver {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}
    {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}
    {collar : ℝ × X.Y → W} {T T' : Set ℝ} (e : CylindricalEnd g a.metric collar T)
    (hT : T.Nonempty) (hA : ∀ i, Convex ℝ (a.atlas.domain i))
    (hw : ∀ t ∈ T, ∀ y, collar (t, y) ∈ w₄ ↔ y ∈ X.curve) {c c' : MarkedConnection A univ w₄}
    {α α' : MarkedConnection a.atlas univ X.curve} (h : e.IsAsymptotic c α T')
    (h' : e.IsAsymptotic c' α' T') :
    ∃ τ, IsIsoOver c.bundle c'.bundle (collar '' (T ×ˢ univ)) τ ∧
      c.spin.IsCompatible c'.spin (collar '' (T ×ˢ univ) ∩ (univ \ (S₄ ∪ w₄))) τ := by
  obtain ⟨σ, hσ, h1⟩ := Official.exists_isBundleIso_isCompatible a.metric a.bifold.isOriented hA
    a.field.isLocallyDouble X.isClosed_link X.isLinkLocus α α'
  obtain ⟨τ, hτ, h2⟩ := e.isPiece.exists_isIsoOver hT h.1 h'.1 hσ (L := c.spin) (L' := c'.spin)
    ⟨h.2.1, h.2.2.1⟩ ⟨h'.2.1, h'.2.2.1⟩ (subset_inter subset_rfl subset_rfl) h1
  refine ⟨τ, hτ, GaugeAnalysis.BifoldConnection.isCompatible_mono ?_ h2⟩
  rintro _ ⟨⟨⟨t, y⟩, ht, rfl⟩, hx⟩
  exact ⟨(t, y), ⟨ht.1, trivial, fun h => hx.2 (h.imp (e.isPiece.mem_iff ht.1).2
    (hw t ht.1 y).2)⟩, rfl⟩

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} [T2Space W] [LindelofSpace W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄) [Nonempty X.Y] [Nonempty X'.Y]
  {α α' : MarkedConnection a.atlas univ X.curve} {β β' : MarkedConnection b.atlas univ X'.curve}
  {c c' : MarkedConnection E.atlas univ w₄}

/-- **Marked bundles over cobordisms** are isomorphic. -/
theorem exists_isBundleIso_isCompatible (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) (hα' : E.leftEnd.IsAsymptotic c' α' (Iic (-2)))
    (hβ' : E.rightEnd.IsAsymptotic c' β' (Ici 2)) (hS : IsClosed S₄) (hw : IsClosed w₄)
    (hf : ∀ m ∈ w₄ \ S₄, IsFlatAt w₄ m)
    (hs : IsSlight 𝓘(ℝ, Coord 4) (proj ⁻¹' ((S₄ ∪ w₄)ᶜ : Set (Bifold E.atlas)) :
      Set (Cover 𝓘(ℝ, Coord 4) (Bifold E.atlas)))ᶜ)
    (hC : ∀ m, ∃ C : Set W, IsPreconnected C ∧ m ∈ C ∧
      (C ∩ (left '' (Iio (-1) ×ˢ univ) ∪ right '' (Ioi 1 ×ˢ univ))).Nonempty ∧
        ∀ y ∈ C, y ∈ S₄ ↔ m ∈ S₄) :
    ∃ σ, c.bundle.IsBundleIso c'.bundle σ ∧
      c.spin.IsCompatible c'.spin (univ \ (S₄ ∪ w₄)) σ := by
  have hd := E.complexField.isLocallyDouble
  choose O τ hO hm hτ hc using exists_isIsoOver_of_isLocallyDouble hd hS hw hf c c'
  obtain ⟨τ₁, hτ₁, hc₁⟩ := E.leftEnd.exists_isIsoOver ⟨-2, by norm_num⟩ E.convex_left
    E.meetsInCurves.1 hα hα'
  obtain ⟨τ₂, hτ₂, hc₂⟩ := E.rightEnd.exists_isIsoOver ⟨2, by norm_num⟩ E.convex_right
    E.meetsInCurves.2 hβ hβ'
  refine (E.bifoldEnds hα' hβ').exists_isBundleIso E.isOriented E.isConvex c'.isConnection hd
    (compl_eq_univ_sdiff (S₄ ∪ w₄) ▸ hs) (ι := W ⊕ Bool)
    (O := Sum.elim O fun k => if k then left '' (Iio (-1) ×ˢ univ) else right '' (Ioi 1 ×ˢ univ))
    (τ := Sum.elim τ fun k => if k then τ₁ else τ₂) ?_ (fun m => ⟨.inl m, hm m⟩) ?_ ?_ ?_ ?_
  · rintro (m | _ | _)
    exacts [hO m, E.rightEnd.isPiece.isOpen_image, E.leftEnd.isPiece.isOpen_image]
  · rintro (e | e)
    · exact ⟨.inr true, image_mono fun p hp => ⟨lt_neg.1 (by simpa using hp), trivial⟩⟩
    · exact ⟨.inr false, image_mono fun p hp => ⟨by simpa using hp, trivial⟩⟩
  · rintro (m | _ | _)
    exacts [hτ m, hτ₂, hτ₁]
  · rintro (m | _ | _)
    exacts [hc m, hc₂, hc₁]
  · intro m
    obtain ⟨C, hC, hm, ⟨x, hx, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩, h⟩ := hC m
    · exact ⟨C, hC, hm, ⟨.inl 0, _, hx, p, show (1 : ℝ) < -1 * p.1 by linarith [mem_Iio.1 hp.1],
        rfl⟩, h⟩
    · exact ⟨C, hC, hm, ⟨.inr 0, _, hx, p, show (1 : ℝ) < 1 * p.1 by linarith [mem_Ioi.1 hp.1],
        rfl⟩, h⟩

end CobordismData

end FarTopology.Excision
