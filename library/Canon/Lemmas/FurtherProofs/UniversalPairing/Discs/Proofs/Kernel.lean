/-
Cuts along discs keep the contractible loops.
-/
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Proofs.Capping
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CappingKernel
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.SameKernel

/-!
# Contractible loops after a cut along a disc

Two manifolds bounded by the same surface are cut along discs over the same annulus.  If the same
loops of the surface are contractible in both, then the same loops of the new surface are
contractible in the results: such a loop is moved off the two new points, and then it is a loop of
the old surface.

## Main results

* `UniversalPairing.IsDiscCut.sameKernel`.
-/

open Set Function Topology BordismB KneserMilnor
open FieldTheoryResults.UniversalPairing (boundaryInclusion)
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {S S' : ClosedOrientedManifold 2} {A B : SigmaManifold S} {A' B' : SigmaManifold S'}
  {k : Circle × ℝ → S.carrier} {d : Disc × ℝ → A.carrier} {d' : Disc × ℝ → B.carrier}
  {i : EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2) → S'.carrier}
  {e : S.carrier → S'.carrier} {j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → A'.carrier}
  {f : A.carrier → A'.carrier} {j' : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → B'.carrier}
  {f' : B.carrier → B'.carrier}

/-- A closed path of the surface off the core is contractible in the manifold exactly when it is
contractible in the cut manifold. -/
theorem IsDiscCut.homotopic_refl_iff (h : IsDiscCut A A' k d i e j f) {p : S.carrier}
    {γ : Path p p} (hγ : ∀ t, γ t ∉ k '' {q | q.2 = 0}) {q : S'.carrier} {δ : Path q q}
    (hδ : ∀ t, δ t = e (γ t)) :
    (γ.map (boundaryInclusion A).continuous).Homotopic (Path.refl _) ↔
      (δ.map (boundaryInclusion A').continuous).Homotopic (Path.refl _) := by
  have : ConnectedSpace Disc := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected (by simp)).isConnected
  exact h.isCapping.homotopic_refl_iff (ι := Unit) (E := fun _ => Disc) (c := fun _ => d)
    (fun _ => h.isThickDisc.isOpenEmbedding) (fun _ _ hne => absurd rfl hne) (by
      ext x
      simp only [iUnion_const]
      exact ⟨fun ⟨⟨u, t⟩, ht, hx⟩ => ⟨u, by rw [← hx, ← show t = 0 from ht]⟩,
        fun ⟨u, hx⟩ => ⟨(u, 0), rfl, hx⟩⟩) hγ hδ

/-- **Cuts along discs over the same annulus keep equality of the kernels.** -/
theorem IsDiscCut.sameKernel (h : IsDiscCut A A' k d i e j f) (h' : IsDiscCut B B' k d' i e j' f')
    (hAB : SameKernel A B) : SameKernel A' B' := by
  have hi : IsOpenEmbedding i := .of_continuous_injective_isOpenMap
    h.isCapped_boundary.isLocalDiffeomorph.contMDiff.continuous h.isCapped_boundary.injective
    h.isCapped_boundary.isLocalDiffeomorph.isOpenMap
  have hon : ∀ b, IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) => i (onSide b v) := by
    intro b
    cases b
    exacts [hi.comp .inr, hi.comp .inl]
  set Z := i '' centres 0 with hZ
  have hZf : Z.Finite := (toFinite {Sum.inl 0, Sum.inr 0}).image i
  have hmem : ∀ b v, i (onSide b v) ∈ Z ↔ v = 0 := fun b v => by
    rw [hZ, hi.injective.mem_set_image, onSide_mem_centres_iff]
  -- closed paths off the new points
  have key : ∀ {q : S'.carrier} (δ : Path q q), (∀ t, δ t ∉ Z) →
      ((δ.map (boundaryInclusion A').continuous).Homotopic (Path.refl _) ↔
        (δ.map (boundaryInclusion B').continuous).Homotopic (Path.refl _)) := by
    intro q δ hδ
    have hF := h.isCapped_boundary.isOpenEmbedding h.isBand.isClosed_core
    have hr : ∀ t, δ t ∈ range ((k '' {q | q.2 = 0})ᶜ.domRestrict e) := fun t => by
      rw [range_domRestrict, h.isCapped_boundary.image_compl]
      exact hδ t
    let g := hF.isEmbedding.toHomeomorph
    let γ : Path (g.symm ⟨q, δ.source ▸ hr 0⟩ : S.carrier) (g.symm ⟨q, δ.source ▸ hr 0⟩) :=
      { toFun := fun t => g.symm ⟨δ t, hr t⟩
        continuous_toFun := continuous_subtype_val.comp
          (g.symm.continuous.comp (δ.continuous.subtype_mk _))
        source' := by simp only [δ.source]
        target' := by simp only [δ.target] }
    have hγ : ∀ t, γ t ∉ k '' {q | q.2 = 0} := fun t => (g.symm ⟨δ t, hr t⟩).2
    have heγ : ∀ t, δ t = e (γ t) := fun t =>
      (congrArg Subtype.val (g.apply_symm_apply ⟨δ t, hr t⟩)).symm
    exact (h.homotopic_refl_iff hγ heγ).symm.trans
      ((sameKernel_iff.1 hAB _ γ).trans (h'.homotopic_refl_iff hγ heγ))
  -- closed paths at a point off the new ones
  have key' : ∀ q ∉ Z, ∀ l : FundamentalGroup S'.carrier q,
      FundamentalGroup.map (boundaryInclusion A') q l = 1 ↔
        FundamentalGroup.map (boundaryInclusion B') q l = 1 := by
    intro q hq l
    have hd : Pairwise (Disjoint on fun b => range fun v => i (onSide b v)) := by
      intro b b' hb
      refine disjoint_left.2 ?_
      rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
      exact hb (onSide_injective (hi.injective hw)).1.symm
    have hcov : ∀ x, x ∈ Zᶜ ∨ ∃ b, x ∈ range fun v => i (onSide b v) := by
      intro x
      by_cases hx : x ∈ Z
      · obtain ⟨z, -, rfl⟩ := hx
        obtain ⟨b, v, rfl⟩ := exists_onSide z
        exact .inr ⟨b, v, rfl⟩
      · exact .inl hx
    have hs : ∀ b, IsSimplyConnected (range fun v => i (onSide b v)) := fun b => by
      rw [← image_univ, (hon b).isEmbedding.isSimplyConnected_image]
      have : ContractibleSpace ↥(univ : Set (EuclideanSpace ℝ (Fin 2))) :=
        convex_univ.contractibleSpace univ_nonempty
      exact SimplyConnectedSpace.ofContractible _
    have hpc : ∀ b, IsPathConnected (Zᶜ ∩ range fun v => i (onSide b v)) := fun b => by
      have h1 := (isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : EuclideanSpace ℝ (Fin 2))).image
          (hon b).continuous
      convert h1 using 1
      ext x
      constructor
      · rintro ⟨hx, v, rfl⟩
        exact ⟨v, fun hv => hx ((hmem b v).2 hv), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨fun hx => hv ((hmem b v).1 hx), v, rfl⟩
    induction l using Quotient.inductionOn with
    | _ γ =>
      obtain ⟨δ, hδ, hγδ⟩ := FundamentalGroup.exists_homotopic_forall_mem
        hZf.isClosed.isOpen_compl (fun b => (hon b).isOpen_range) hd hcov hs hpc hq hq γ
      have hC : ∀ C : SigmaManifold S', FundamentalGroup.map (boundaryInclusion C) q
          (Quotient.mk _ γ) = 1 ↔ (δ.map (boundaryInclusion C).continuous).Homotopic
            (Path.refl _) := fun C =>
        (map_boundaryInclusion_eq_one_iff γ).trans
          ⟨(hγδ.map (boundaryInclusion C)).symm.trans, (hγδ.map (boundaryInclusion C)).trans⟩
      exact (hC A').trans ((key δ hδ).trans (hC B').symm)
  intro p l
  by_cases hp : p ∈ Z
  · obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨b, v, rfl⟩ := exists_onSide z
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    let β : Path (i (onSide b v)) (i (onSide b w)) :=
      (PathConnectedSpace.somePath v w).map (hon b).continuous
    have hC : ∀ C : SigmaManifold S', FundamentalGroup.map (boundaryInclusion C) _ l = 1 ↔
        FundamentalGroup.map (boundaryInclusion C) _
          (FundamentalGroup.fundamentalGroupMulEquivOfPath β l) = 1 := fun C => by
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, MulEquiv.map_eq_one_iff]
    exact (hC A').trans ((key' _ (fun h0 => hw ((hmem b w).1 h0)) _).trans (hC B').symm)
  · exact key' p hp l

end UniversalPairing
