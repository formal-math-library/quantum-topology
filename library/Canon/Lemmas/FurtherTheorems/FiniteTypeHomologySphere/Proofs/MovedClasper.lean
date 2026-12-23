/-
A clasper of a cobordism moved into a piece around it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.CommonPiece
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict

/-!
# Moving a clasper into a piece

Surgery on a cobordism along a clasper of one piece is surgery along a clasper of every other piece
which covers it.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_clasper_of_subset_range`.
-/

open Set Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open FiniteTypeFoundations FiniteTypeFoundations.Cobordism

/-- **A clasper moved into a piece which covers it.**  The two smooth structures need not agree; a
compactly supported homeomorphism of the first piece makes the clasper smooth in the second. -/
theorem exists_clasper_of_subset_range {g f : ℕ} {M : Cobordism g f} {Q R : M.InteriorPiece}
    {G : GraphClasper Q.space.orientation (∅ : Set Q.space.carrier)} (hc : IsConnected G.carrier)
    (ha : G.IsAllowable) {U : Set Q.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → Q.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hR : Q.map '' G.carrier ⊆ range R.map) :
    ∃ G₁ : GraphClasper R.space.orientation (∅ : Set R.space.carrier),
      IsConnected G₁.carrier ∧ G₁.IsAllowable ∧ G₁.numNodes = G.numNodes ∧
      ∃ (U₁ : Set R.space.carrier) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → R.space.carrier),
        G₁.IsSurgeryTube U₁ κ₁ ∧
          ∀ N, M.IsSurgeryAlong Q κ N → M.IsSurgeryAlong R κ₁ N := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.secondCountableTopology
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hQ := Q.isOrientedPiece.1
  have hRo := R.isOrientedPiece.1
  -- the common part of the two pieces
  let VQ : Opens Q.space.carrier := ⟨Q.map ⁻¹' range R.map, hRo.isOpen_range.preimage hQ.continuous⟩
  let W : Opens R.space.carrier := ⟨R.map ⁻¹' range Q.map, hQ.isOpen_range.preimage hRo.continuous⟩
  have hx : ∀ x : VQ, ∃ y : W, R.map y = Q.map x := fun ⟨x, y, hy⟩ => ⟨⟨y, x, hy.symm⟩, hy⟩
  choose e he using hx
  have hec : IsOpenEmbedding e := by
    refine .of_comp _ (hRo.comp W.isOpen.isOpenEmbedding_subtypeVal) ?_
    exact (funext he : (R.map ∘ Subtype.val) ∘ e = Q.map ∘ Subtype.val) ▸
      hQ.comp VQ.isOpen.isOpenEmbedding_subtypeVal
  let F : VQ ≃ₜ W := hec.isEmbedding.toHomeomorphOfSurjective fun ⟨y, x, hxy⟩ =>
    ⟨⟨x, y, hxy.symm⟩, Subtype.ext (hRo.injective ((he _).trans hxy))⟩
  have hsub : G.carrier ⊆ (VQ : Set Q.space.carrier) := fun x hx => hR (mem_image_of_mem _ hx)
  have hC : IsCompact (Subtype.val ⁻¹' G.carrier : Set VQ) :=
    VQ.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' G.isCompact_carrier
      fun x hx => ⟨⟨x, hsub hx⟩, rfl⟩
  obtain ⟨T, K, hK, hTK, hreg⟩ := exists_regular_on_compact F hC
  obtain ⟨Φ, hΦ, -, hΦm⟩ := (Q.openPart VQ).exists_homeomorph_extend T hK hTK
  -- the part of the moved piece on which the comparison is smooth
  let S : Opens VQ := ⟨{x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (T.trans F) x},
    isOpen_iff_eventually.2 fun _ ⟨Φ, hx, hΦ⟩ =>
      (Φ.open_source.eventually_mem hx).mono fun _ hy => ⟨Φ, hy, hΦ⟩⟩
  let O : Opens Q.space.carrier := ⟨Subtype.val '' (S : Set VQ),
    VQ.isOpen.isOpenMap_subtype_val _ S.isOpen⟩
  have hOV : ∀ x : O, (x : Q.space.carrier) ∈ VQ := fun x => by
    obtain ⟨y, -, hy⟩ := x.2
    exact hy ▸ y.2
  have hOS : ∀ x : O, (⟨x, hOV x⟩ : VQ) ∈ S := fun x => by
    obtain ⟨y, hy, hyx⟩ := x.2
    rwa [show (⟨x, hOV x⟩ : VQ) = y from Subtype.ext hyx.symm]
  let h : O → R.space.carrier := fun x => ((T.trans F) ⟨x, hOV x⟩ : W)
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h := fun x => by
    have h₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y : O => (⟨y, hOV y⟩ : VQ)) x :=
      Manifold.isLocalDiffeomorph_codRestrict_opens (Manifold.isLocalDiffeomorph_subtype_val O)
        VQ hOV x
    exact (h₁.comp (K := 𝓡 3) (P := W) (hOS x)).comp (K := 𝓡 3) (P := R.space.carrier)
      (Manifold.isLocalDiffeomorph_subtype_val W _)
  have hcsub : G.carrier ⊆ (O : Set Q.space.carrier) := fun x hx => ⟨⟨x, hsub hx⟩, hreg hx, rfl⟩
  obtain ⟨U₀, κ₀, hκ₀, hU₀⟩ := hκ.exists_isSurgeryTube_subset O.isOpen hcsub
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hN₁⟩ := exists_clasper_of_localDiffeomorph
    (P := Q.moved Φ hΦm) (R := R) O h hd
    (fun x => (he _).trans (hΦ (⟨x.1, hOV x⟩ : VQ)).symm) hc ha hκ₀ (hU₀.trans inter_subset_left)
  exact ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁,
    fun N hN => hN₁ N ((hN.of_isSurgeryTube hκ hκ₀).moved Φ hΦm)⟩

end FurtherTheorems.FiniteTypeHomologySphere

end
