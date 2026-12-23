/-
The triple and the plus group of a surgery on a binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BumpProduct
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CoreClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.HatGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TrivialGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.WoundClass

/-!
# The triple of a surgery on a binding

For a surgery on a binding with fibres of high genus the plus group is cyclic and some triple has a
product that is not zero (`BookFrame.hasNonzeroTriple`), once the least generator of the frames with
tips has the class of the book fields, and is a cycle that is no boundary.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold ContDiff Real ENNReal Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ}

/-- The plus group and the triple of a surgery on a binding, from the class of the least generator
and its class in homology. -/
theorem BookFrame.hasNonzeroTriple [Fact (1 ≤ (3 : ℝ≥0∞))] (B : BookFrame S)
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1})
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    (hcore : ∀ F, B.IsFrame F → ∀ N > 0, HasTipsBeside F (Fin.last B.number) N →
      ∀ A : C(B.Surface, Circle), (∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) →
      ∀ c, IsFrameAngle F (Fin.last B.number) A → IsLeastTuple F A c → ∃ n, 3 ≤ n ∧
        B.number + 1 < n ∧
        IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
          (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
          (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
          (fun j => B.inclusion (F.core j (c j))) (Manifold.VectorFieldClass.mk b hbr) ∧
        ∃ Z : Set B.Surface, Z.Finite ∧
          ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
            (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
            (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det),
            IsGenericAt (B.number + 1) φ Z → HasCoreClass (F.transport φ hφ) c n) :
    HasCyclicPlusGroup S ∧ HasNonzeroTriple S := by
  obtain ⟨A, c, hAρ, hA⟩ := B.exists_angle hρ
  have hcyc : HasCyclicPlusGroup S := by
    refine B.hasCyclicPlusGroup hρ hg fun F hF N hN htip A hAρ c hA hc x hx => ?_
    obtain ⟨n, hn, -, hcb, -⟩ := hcore F hF N hN htip A hAρ c hA hc
    exact hF.isGeneratorSpinClass_tip hρ hA hAρ hc hx hb hbr (hF.isGeneratorSpinClass_band hA
      hc.isCrossingTuple (by omega) hcb (Ioo_subset_Ico_self hx) ⟨by norm_num, by norm_num⟩)
      (Or.inl rfl)
  obtain ⟨N₀, hN₀⟩ := B.exists_forall_subsingleton_homology hρ hg
  obtain ⟨F, hF, htip⟩ := B.exists_isFrame hρ (N := N₀ + 1) (by omega)
  obtain ⟨hFA, hFc⟩ := hA F hF
  obtain ⟨n, hn, hd, hcb, Z, hZ, hv⟩ := hcore F hF _ N₀.succ_pos htip A hAρ c hFA hFc
  have hx := hF.isGeneratorSpinClass_bumpPoint hρ hFA hAρ hFc (n := n) (k := 0) (by omega) hb hbr
    hcb (Or.inl rfl)
  exact ⟨hcyc, hF.hasNonzeroTriple htip (by omega) hFA one_pos (by omega)
    (hF.hasNonzeroProduct_bump htip (by omega) hFA hFc hn hd hx
      (fun D hD => hcyc.nontrivial_homology hD) (fun s hs D hD hadm =>
        AnalyticDiagram.holdsForGenericPath_mono (hN₀ _ (by omega) F hF htip n (by omega) _
          (mk_turns_mem hFc.isCrossingTuple (k := 0) (by omega) (Or.inl rfl)) hx s hs D hD hadm)
            fun _ h => h.1) hZ hv)⟩

end FurtherProofs.ContactClass

end
