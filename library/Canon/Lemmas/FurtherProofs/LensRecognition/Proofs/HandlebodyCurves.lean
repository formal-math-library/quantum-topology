/-
A handlebody is cut into a ball along null-homotopic curves of its surface.
-/
import Canon.Bridge.Proofs.Kuperberg.BoundingCircles
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.Links3.Proofs.Surface.SmoothCurve
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# Handlebodies cut along null-homotopic curves

Disjoint simple closed curves of the surface of a handlebody of genus `g`, `g` of them with
connected complement, each null-homotopic in the handlebody, bound disjoint discs that cut it into
a ball.  Some homeomorphism carries them to a smooth cut system, for which this is known.

## Main results

* `FurtherProofs.exists_saddleBands`
* `FurtherProofs.nonempty_cuttingMap_of_curves`
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs

/-- The three-sphere contains a smooth surface of each genus with a side that is a handlebody, in
which the cores of the saddle bands bound discs. -/
theorem exists_saddleBands (g : ℕ) :
    ∃ (H : HeegaardFlow orientedSphereThree) (m : H.MiddleSurface) (_ : m.SaddleBands)
      (_ : Fin g ≃ H.zeros 1), ConnectedSpace m.surface.carrier ∧
        Canon.IsHeegaardSplitting g (closure m.lowSide) m.lowSideᶜ ∧
        Surface.IsOfType m.surface.carrier g 0 0 := by
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨H, hH⟩ := exists_heegaardFlow_sphere g
  have hg : (H.zeros 1).card = g := by
    have := H.card_zeros_zero
    simp only [LinearZeroFlow.genus] at hH
    omega
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨B⟩ := m.nonempty_saddleBands
  have hs : Canon.IsHeegaardSplitting g (closure m.lowSide) m.lowSideᶜ :=
    hg ▸ SplittingNode.isHeegaardSplitting_lowSide ⟨H, m⟩
  have hj : IsEmbedding fun p => m.collar (p, (0 : ℝ)) :=
    (Continuous.isClosedEmbedding (m.isLocalDiffeomorph.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
      fun _ _ e => congrArg Prod.fst (m.injective e)).isEmbedding
  have hjr : (range fun p => m.collar (p, (0 : ℝ))) = closure m.lowSide ∩ m.lowSideᶜ := by
    rw [Bridge.closure_lowSide_inter_compl, m.closure_lowSide.1, prod_singleton, image_image,
      image_univ]
  exact ⟨H, m, B, (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hg)).symm,
    m.connectedSpace, hs, (Bridge.isHeegaardSplitting_ofOther hs).isOfType_inter.of_homeomorph
      (hj.toHomeomorph.trans (Homeomorph.setCongr hjr)).symm⟩

/-- **A handlebody is cut into a ball** along `g` disjoint curves of its surface with connected
complement if each of them is null-homotopic in the handlebody. -/
theorem nonempty_cuttingMap_of_curves {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    {U F : Set X} (hFU : F ⊆ U) (Φ : U ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    {c : Fin g → Set X} (hcF : ∀ i, c i ⊆ F)
    (hs : ∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c i : Set F))
    (hd : Pairwise fun i j => Disjoint (c i) (c j)) (hk : IsConnected (F \ ⋃ i, c i))
    (hn : ∀ i, ∃ f : C(Circle, U), f.Nullhomotopic ∧ Injective f ∧
      c i ⊆ range fun z => (f z : X)) :
    Nonempty (CuttingMap U F c) := by
  -- a smooth surface of the same genus with a maximal cut system
  obtain ⟨H, m, B, e, _, -, hm⟩ := exists_saddleBands g
  let a : CutVertex g m.surface.carrier := B.cutVertex e
  -- the surface of the handlebody
  have hF : Subtype.val '' manifoldBoundary 3 U = F := by
    rw [Bridge.image_manifoldBoundary_eq_of_homeomorph_handlebody Φ]
    exact Set.ext fun x => ⟨fun ⟨hx, hf⟩ => (hΦ ⟨x, hx⟩).2 hf,
      fun hx => ⟨hFU hx, (hΦ ⟨x, hFU hx⟩).1 hx⟩⟩
  have hfs := (Manifold3.isCompact_handlebody g).isClosed.frontier_subset
  have hFg : Surface.IsOfType F g 0 0 := by
    have hj : IsEmbedding fun y : frontier (Manifold3.handlebody g) =>
        (Φ.symm ⟨y, hfs y.2⟩ : X) :=
      IsEmbedding.subtypeVal.comp (Φ.symm.isEmbedding.comp (IsEmbedding.inclusion hfs))
    refine (Manifold3.isOfType_frontier_handlebody g).of_homeomorph
      (hj.toHomeomorph.trans (Homeomorph.setCongr (Subset.antisymm ?_ fun x hx => ?_)))
    · rintro _ ⟨y, rfl⟩
      exact (hΦ _).2 (by simp)
    · exact ⟨⟨Φ ⟨x, hFU hx⟩, (hΦ ⟨x, hFU hx⟩).1 hx⟩, by simp⟩
  -- the curves correspond to the cut system
  obtain ⟨φ, hφ⟩ := hm.exists_homeomorph_image_eq_of_cutCurves hFg (a := fun i => (a.curve i).range)
    (b := fun i => (Subtype.val ⁻¹' c i : Set F))
      (fun i => Published3.Links.SmoothDiagram.isSimpleClosedCurve_range _)
    a.isCutSystem.1 a.isCutSystem.2 hs (fun i j hij => (hd hij).preimage _) <| by
      have h : Subtype.val '' (⋃ i, (Subtype.val ⁻¹' c i : Set F))ᶜ = F \ ⋃ i, c i := by
        rw [← preimage_iUnion, ← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
      exact ⟨(image_nonempty (f := Subtype.val)).1 (h ▸ hk.nonempty),
        IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 (h ▸ hk.isPreconnected)⟩
  have hr : range (fun p => (φ p : X)) = F :=
    (φ.surjective.range_comp (Subtype.val : F → X)).trans Subtype.range_coe
  have hc : ∀ i, (fun p => (φ p : X)) '' (a.curve i).range = c i := fun i => by
    rw [← image_image (fun x : F => (x : X)), hφ i, Subtype.image_preimage_coe,
      inter_eq_right.2 (hcF i)]
  have P := a.nonempty_cuttingMap_of_nullhomotopic (Bridge.isHandlebody_iff_other.2 ⟨Φ⟩) hF
    (IsEmbedding.subtypeVal.comp φ.isEmbedding) hr fun i => by
      obtain ⟨f, hf, hfi, hfr⟩ := hn i
      exact ⟨f, hf, hfi, (hc i).le.trans hfr⟩
  simp only [comp_def, hc] at P
  exact P

end FurtherProofs

end
