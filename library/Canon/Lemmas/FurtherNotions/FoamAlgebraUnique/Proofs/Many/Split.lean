/-
Split diagrams keep what straight split diagrams keep.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.Lasagna.CabledHomology.TubeInvariance
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightenedSplit
import Canon.Lemmas.FurtherNotions.FoamAlgebraUnique.Many.Keeps
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Union
import Canon.Models.FurtherNotions.FoamAlgebra.DrawnSide
import Canon.Models.FurtherNotions.FoamAlgebra.SplitParts
import Canon.Models.FurtherNotions.FoamAlgebra.SplitUnionDiagram

/-!
# Split diagrams and submodules of a lasagna algebra

An isotopy carries a split diagram to a straight one between links that are drawn side by side.  So
submodules of the modules of a lasagna algebra which all diffeomorphisms of the sphere and the
straight split diagrams keep are kept by every split diagram.

## Main results

* `Lasagna.exists_straight_of_isSplit`: the straight diagram, and the values of both.
* `Lasagna.Theory.keeps_of_isSplit`: **split diagrams keep the submodules.**
-/

open Set Metric Knot FoamCat FurtherTheory.TreeChart Manifold
open FurtherNotions.FoamAlgebra FurtherProofs.SplitProduct
open scoped ContDiff DirectSum Manifold

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k : Type} [CommRing k] {N : ℕ}

/-- The sign of a side. -/
private def sideSign (b : Bool) : ℝ := if b then 1 else -1

/-- **A split diagram is carried to a straight one**, between links that are drawn side by side. -/
theorem exists_straight_of_isSplit (A : Theory.{0} k N) {L : Bool → SphereLink} {T : SphereLink}
    {E : Diagram L T} (hE : E.IsSplit) :
    ∃ (X : Bool → DrawnLink) (Z : DrawnLink) (V : Bool → SphereLink) (T' : SphereLink)
      (E' : Diagram V T') (γ : Bool → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
      (hγ : ∀ b, (sphereOrientation 3).Preserves (sphereOrientation 3) (γ b))
      (hg : (sphereOrientation 3).Preserves (sphereOrientation 3) g)
      (hL : ∀ b, (L b).IsMappedTo (γ b) (V b)) (hT : T.IsMappedTo g T'),
      (∀ b, IsVerticalLink (V b) (X b).link) ∧ IsVerticalLink T' Z.link ∧
      IsSplitUnion (X false) (X true) Z ∧ IsStraightSplit E' ∧
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
        DirectSum.of (fun p => A.space T' p) (E'.surface.degree N d)
            (A.evaluate E' d fun b => A.transport (γ b) (hγ b) _ _ (hL b) (d b) (v b)) =
          DirectSum.of (fun p => A.space T' p) (E.surface.degree N d)
            (A.transport g hg _ _ hT _ (A.evaluate E d v)) := by
  choose h hi hh using fun b => exists_centreShift (c := splitCentre b)
    (by rw [norm_splitCentre]; norm_num)
  obtain ⟨Θ, hΘ, hfix, hparts⟩ := exists_split_parts hE hh
  obtain ⟨-, θ, -, hθi, hθ⟩ := (hΘ.mono (subset_univ _)).exists_sphereEnd
  obtain ⟨P, hP, hPh, hTt, hTf⟩ := hparts θ hθ
  choose n M hM using fun b => exists_isSphereImage_of_notMem (K := P b) fun hp =>
    not_inSplitHemisphere_spherePole b (hPh b _ hp)
  have hMσ : ∀ b i t, (M b).toFun i t ∈ halfSpace (sideSign b) := fun b i t => by
    obtain ⟨h0, hs⟩ := side_of_inSplitHemisphere (x := (M b).toFun i t) (hPh b _ <| by
      rw [OrientedFramedLink.carrier, (hM b).1]
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩)
    cases b
    · simpa [halfSpace, sideSign] using lt_of_le_of_ne (not_lt.1 (of_decide_eq_false hs)) h0
    · simpa [halfSpace, sideSign] using of_decide_eq_true hs
  choose X G hG hX hXd hXm using fun b =>
    exists_drawnSide (by cases b <;> norm_num [sideSign]) (M b) (hMσ b)
  have hneg : ∀ x ∈ halfSpace (sideSign false), x 0 < 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hpos : ∀ x ∈ halfSpace (sideSign true), 0 < x 0 := fun x hx => by
    simpa [halfSpace, sideSign] using hx
  have hne : ∀ b, halfSpace (sideSign b) ⊆ {x | x 0 ≠ 0} := fun b x hx h0 => by
    simp [halfSpace, h0] at hx
  -- the two drawn links side by side
  obtain ⟨a, ha⟩ := exists_isBeside (X := X false) (Y := X true)
    ⟨0, Or.inl ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx)⟩⟩
    (fun i j s t h => lt_asymm (hneg _ (hX false (Link.mem_carrier.2 ⟨i, s, rfl⟩)))
      (h ▸ hpos _ (hX true (Link.mem_carrier.2 ⟨j, t, rfl⟩))))
    (fun j => by simpa [sideSign] using hXd false j) fun j => by simpa [sideSign] using hXd true j
  choose V hV using fun b => exists_isVerticalLink (X b)
  obtain ⟨T', hT'⟩ := exists_isVerticalLink a.toDrawnLink
  have hU := IsPair.tangents_framing ⟨ha.carrier_eq,
    ⟨⟨0, ha.sideBySide.1, ha.sideBySide.2.1⟩, ha.sideBySide.2.2⟩, ha.chart_left, ha.chart_right⟩
    (hV false) (hV true) hT'
  -- the isotopy
  have hGG := ((hG false).mono (hne _)).comp ((hG true).mono (hne _))
  obtain ⟨-, g, -, hgi, hg⟩ := (hGG.mono (subset_univ _)).exists_sphereEnd
  have hgM : ∀ b, (P b).IsMappedTo g (V b) := fun b =>
    hXm b (fun i t => by
      filter_upwards [(isOpen_halfSpace _).mem_nhds (hMσ b i t)] with x hx
      rw [hg]
      cases b
      · rw [(hG true).eq_of_notMem 1 fun h => lt_asymm (hpos x h) (hneg x hx)]
      · rw [(hG false).eq_of_notMem 1 fun h =>
          lt_asymm (hneg _ h) (hpos _ ((hG true).mapsTo 1 hx))]) (hM b) (hV b)
  choose K hKc hKx hzK hXK hK using fun b => exists_convex (X b).link.isCompact_carrier (hX b)
    (z := EuclideanSpace.single 0 (sideSign b)) (by cases b <;> norm_num [sideSign])
  have hT : T.IsMappedTo g T' :=
    ⟨by rw [hTt, image_union, (hgM false).1, (hgM true).1, hU.1],
      by rw [hTf, image_union, (hgM false).2, (hgM true).2, hU.2]⟩
  have hL : ∀ b, (L b).IsMappedTo ((h b).symm.trans (θ.trans g)) (V b) := fun b =>
    (isMappedTo_trans (hP b) (hgM b) :)
  obtain ⟨E', hE', hv⟩ := exists_straightened_transport A hE (T' := T') hKc hKx
    (fun b => ⟨_, hzK b⟩) (fun x hx => hneg x (hK _ x hx)) (fun x hx => hpos x (hK _ x hx))
    (fun b p hp => by
      obtain ⟨v, hv, rfl⟩ := hp
      rw [(hV b).1] at hv
      obtain ⟨i, t, c, -, rfl⟩ := hv
      exact ⟨(X b).link i t, hXK b (Link.mem_carrier.2 ⟨i, t, rfl⟩), rfl⟩)
    hi hh hΘ hGG hfix hθi hθ hgi hg hT hL
  exact ⟨X, a.toDrawnLink, V, T', E', _, g,
    fun b => preserves_of_isotopicRefl ((hi b).symm.trans (hθi.trans hgi)),
    preserves_of_isotopicRefl hgi, hL, hT, hV, hT',
    ⟨fun x hx => hneg x (hX false hx), fun x hx => hpos x (hX true hx), ha.carrier_eq,
      ha.sideBySide, ha.chart_left, ha.chart_right⟩, hE', hv _ _⟩

/-- **Split diagrams keep the submodules** which all diffeomorphisms of the sphere and the straight
split diagrams between links drawn side by side keep. -/
theorem Theory.keeps_of_isSplit (P : Theory.{0} k N) {G : ∀ K p, Submodule k (P.space K p)}
    (htr : ∀ g hg K K' (h : K.IsMappedTo g K') p x, x ∈ G K p →
      P.transport g hg K K' h p x ∈ G K' p)
    (hs : ∀ (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
      (_ : IsVerticalLink (L false) X.link) (_ : IsVerticalLink (L true) Y.link)
      (_ : IsVerticalLink T Z.link) (E : Diagram L T),
      IsSplitUnion X Y Z → IsStraightSplit E → P.Keeps G E)
    {L : Bool → SphereLink} {T : SphereLink} {E : Diagram L T} (hE : E.IsSplit) :
    P.Keeps G E := by
  obtain ⟨X, Z, V, T', E', γ, g, hγ, hg, hL, hT, hV, hZ, hU, hE', hval⟩ :=
    exists_straight_of_isSplit P hE
  apply keeps_of_order inferInstance
  intro d v hv
  have h1 := hs _ _ _ V T' (hV false) (hV true) hZ E' hU hE' d
    (fun b => P.transport (γ b) (hγ b) _ _ (hL b) (d b) (v b)) fun b => htr _ _ _ _ _ _ _ (hv b)
  have h2 : P.transport g hg _ _ hT _ (P.evaluate E d v) ∈ G T' _ :=
    mem_of_of_eq_smul 1 ((hval d v).symm.trans (one_smul _ _).symm) h1
  exact (congrArg (· ∈ G T _) (P.transport_transport_symm g.symm hg.diffeomorph_symm hg T' T
    hT.symm hT _ _)).mp (htr g.symm hg.diffeomorph_symm _ _ hT.symm _ _ h2)

end Lasagna

end
