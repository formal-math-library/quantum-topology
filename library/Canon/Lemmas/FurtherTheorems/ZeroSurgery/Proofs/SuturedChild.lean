/-
A taut decomposition of a piece with onto germs has onto germs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.CoherentLeaf
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ClosedSide
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ProductStructure
import Canon.Sutured.Floer.Proofs.FlowParts
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Proofs.Product.BasePiece
import Canon.Sutured.Floer.Proofs.Product.Induction

/-!
# A taut decomposition of a product is a product

A taut piece with sutures has an isolated flow, and onto germs if it has no two odd parts: this
holds in the double of its side and is read back along the embedding.  A piece with onto germs is
a product, so its sutured Floer homology has rank one and it has no two odd parts.  Two odd parts
of a child would give it two, so the taut children of a sheet have onto germs too.

## Main results

* `FurtherTheorems.ZeroSurgery.hasIsolatedFlow_and_isGermOnto_of_isTaut`
* `FurtherTheorems.ZeroSurgery.not_hasTwoParts_of_isProduct`
* `FurtherTheorems.ZeroSurgery.isConnected_edge_and_not_hasTwoParts`
* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isChild`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.Sutured FarFloer.FibredDetection FarFloer.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

section Copy

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}

/-- **A product has no two odd parts**: its sutured Floer homology has rank one. -/
theorem not_hasTwoParts_of_isProduct [Nonempty M] (hγ : γ.IsBalanced) (hp : γ.IsProduct)
    {h s : N → ℝ} {e : M → N} (hh : Chartwise.IsCompactSide h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hc : γ.IsSideCopy oN h s e) : ¬ HasTwoParts oN h s := by
  intro h2
  obtain ⟨E, _, G, hE, hG, hEG⟩ :=
    exists_hasGroupModTwo_two_le_finrank_of_hasTwoParts hγ hh hs hc h2
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  have hred := hasReductionModTwo_balanced γ
  obtain ⟨J, ⟨hJ, ⟨e⟩⟩, ⟨g⟩⟩ := ((hred E hE T or).and
    (hasGroup_int_of_isProduct hγ hp ((hasMoveInvariance_balanced γ).isKeptByMoves_hasGroup hred
      (.inr ⟨AddEquiv.refl ℤ⟩)) E hE T or)).exists_and (hEG T)
  have h2 := natCard_homologyModTwo_of_equiv_int hJ e
  have : Finite (E.homologyModTwo T J) := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have hfin : Module.Finite (ZMod 2) (E.homologyModTwo T J) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, g.finrank_eq] at h2
  have := Nat.pow_right_injective le_rfl (h2.trans (pow_one 2).symm)
  omega

end Copy

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {P Q : Piece N}

/-- A taut piece with sutures on every component of its edge has an isolated flow and, if it has no
two odd parts, onto germs. -/
theorem hasIsolatedFlow_and_isGermOnto_of_isTaut (hP : P.IsTaut) (hE : P.HasEdgeSutures)
    (hne : P.edge.Nonempty) : HasIsolatedFlow o P.height P.sign ∧
      (¬ HasTwoParts o P.height P.sign → IsGermOnto P.height P.sign) := by
  obtain ⟨N', _, _, _, _, _, _, o', Q, F, U, hU, hPU, hi, hd, hside, hnear, hQ, hQE, hQf, hQu, hQr,
    hQL⟩ := exists_closedSide o hP hE hne
  have : Nonempty N := hne.to_type
  obtain ⟨hflow, hgerm⟩ := hasIsolatedFlow_and_isGermOnto_of_base (o := o') hQ hQE hQf hQu hQr hQL
    fun R hR hRE _ hRu hRr hRno =>
      ⟨TautFlow.hasIsolatedFlow_of_noChain o' R hR hRE hRu hRr hRno,
        fun h => isGermOnto_of_noChain o' R hR hRE hRu hRr hRno h⟩
  refine ⟨TautFlow.hasIsolatedFlow_of_embedding P.continuous_height hU hi (fun x hx => (hd x hx).1)
    (fun x hx => (hd x hx).2) hPU hside hnear hflow, fun hno => ?_⟩
  exact IsGermOnto.of_embedding hU hi (fun x hx => (hd x hx).1) hPU hside
    (fun x hx => hnear.self_of_nhdsSet x hx) (hgerm fun H =>
      hno (TautFlow.hasTwoParts_of_embedding P.continuous_height hU hi (fun x hx => (hd x hx).1)
        (fun x hx => (hd x hx).2) hPU hside hnear H))

/-- A taut piece with a suture and onto germs has connected edge and no two odd parts. -/
theorem isConnected_edge_and_not_hasTwoParts (hP : P.IsTaut) (hne : P.sutures.Nonempty)
    (hg : IsGermOnto P.height P.sign) :
    IsConnected P.edge ∧ ¬ HasTwoParts o P.height P.sign := by
  obtain ⟨h1, h2⟩ := isGroupoidOnto_parts_of_isGermOnto P hg
  have hside := isPathConnected_side P
  have hp := (h2.isPathConnected hside).isConnected
  have hm := (h1.isPathConnected hside).isConnected
  obtain ⟨z, hz⟩ := hne
  have hE : IsConnected P.edge := P.rPlus_union_rMinus ▸
    IsConnected.union ⟨z, ⟨hz.1, hz.2.ge⟩, hz.1, hz.2.le⟩ hp hm
  refine ⟨hE, ?_⟩
  obtain ⟨M, _, _, _, _, _, oM, γ, e, hc⟩ :=
    _root_.Sutured.exists_sideCopy o P.isCompactSide P.contMDiff_sign P.transverse
  have hb : γ.IsBalanced := by
    refine hc.isBalanced (fun y hy => ?_) (fun y hy => ?_) hP.balanced
    · rw [P.isConnected.isPreconnected.connectedComponentIn hy]
      exact ⟨z, hz.1.ge, hz.1⟩
    · rw [show connectedComponentIn {x | P.height x = 0} y = P.edge from
        hE.isPreconnected.connectedComponentIn hy]
      exact ⟨z, hz⟩
  obtain ⟨hT, hprod⟩ := hasProductStructure_of_isGermOnto (c := 1) (by simpa using hc) one_pos hP hg
  obtain ⟨x, hx, hxz⟩ := hc.image_boundary.ge hz.1
  have : Nonempty M := ⟨x⟩
  refine not_hasTwoParts_of_isProduct hb ⟨hT, fun y hy => ?_, hprod⟩ P.isCompactSide
    P.contMDiff_sign hc
  obtain ⟨φ⟩ := hc.nonempty_partHomeomorph (.inl ⟨rfl, rfl⟩)
  have hR : IsConnected γ.rPlus := by
    have : ConnectedSpace P.rPlus := isConnected_iff_connectedSpace.1 hp
    let ψ : γ.rPlus ≃ₜ P.rPlus := φ.trans (Homeomorph.setCongr (by simp [Piece.rPlus]))
    exact isConnected_iff_connectedSpace.2
      (ψ.symm.surjective.connectedSpace ψ.symm.continuous)
  obtain ⟨i, -, -⟩ := mem_iUnion.1 (hc.mem_annuli_of_sign_eq_zero hx (hxz ▸ hz.2))
  rw [hR.isPreconnected.connectedComponentIn hy]
  exact ⟨γ.collar i (1, 1), (γ.mem_rPlus_iff i _).2 le_rfl,
    mem_iUnion.2 ⟨i, _, ⟨by norm_num, le_rfl⟩, rfl⟩⟩

/-- **A taut decomposition of a product is a product.** -/
theorem isGermOnto_of_isChild [ConnectedSpace N] {ψ : N → ℂ} (o : Manifold.Orientation (𝓡 3) N)
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hg : IsGermOnto P.height P.sign)
    (hψ : P.IsSheet ψ) (hm : P.MeetsEdge ψ) (hr : P.HasReachingRim ψ)
    (H : ∀ P', P.IsChild ψ P' → P'.IsTaut) (hQ : P.IsChild ψ Q) : IsGermOnto Q.height Q.sign := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨hE, hno⟩ := isConnected_edge_and_not_hasTwoParts (o := o) hP hne hg
  have hES : P.HasEdgeSutures := fun x hx => by
    rw [hE.isPreconnected.connectedComponentIn hx]
    exact hne.mono fun z hz => ⟨hz.1, hz⟩
  have key : ∀ P', P.IsChild ψ P' → HasIsolatedFlow o P'.height P'.sign ∧
      (¬ HasTwoParts o P'.height P'.sign → IsGermOnto P'.height P'.sign) := by
    rintro P' ⟨ε, hP'⟩
    refine hasIsolatedFlow_and_isGermOnto_of_isTaut (H P' ⟨ε, hP'⟩)
      (hP'.hasEdgeSutures (isOrientableManifold_of_manifoldOrientation o.toOther) hψ hm hES
        (hr.hasNoCoherentLeaf hψ))
      (P'.isCompactSide.nonempty_edge P'.isConnected.nonempty fun hu => ?_)
    obtain ⟨z, hz⟩ := hne
    exact (show 0 < P.height z from (hP'.side_subset (hu.ge (mem_univ z))).1).ne' hz.1
  obtain ⟨ε, hε⟩ := id hQ
  exact (key Q hQ).2 fun h => hno (hasTwoParts_of_child hψ hm hr hε
    (fun P' hP' => (key P' ⟨ε, hP'⟩).1) h)

end FurtherTheorems.ZeroSurgery

end
