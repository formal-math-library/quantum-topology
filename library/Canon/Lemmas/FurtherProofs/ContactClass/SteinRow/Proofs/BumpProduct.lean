/-
The product of the wound triple of a frame of a surgery on a binding.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BumpHomology
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FramePlusGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.NonzeroTriple

/-!
# The product of the wound triple of a surgery on a binding

For a frame on the surface of a surgery on a binding, whose core circles and lower circles give the
generator of the contact class, the product of the wound triple is not zero on the class of the
fibration (`BookFrame.IsFrame.hasNonzeroProduct_bump`). The triple is carried to a surface of
complex structure so general that no holomorphic sphere meets a generator.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real ENNReal Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A larger set of generators. -/
theorem HasNonzeroProduct.mono [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
    {G G' : Set (D.Generator i j)} (h : HasNonzeroProduct D i j l G) (hG : G ⊆ G') :
    HasNonzeroProduct D i j l G' := by
  obtain ⟨hij, hjl, hil, Δ, P, Q, R, K, hP, hQ, hR, hK, x, z, hx, h⟩ := h
  exact ⟨hij, hjl, hil, Δ, P, Q, R, K, hP, hQ, hR, hK, x, z, hx.trans hG, h⟩

/-- Through no generator of two families of `g` circles, the first disjoint, that cross in `Z` only
there is a sphere that is not constant, once they are carried by `φ`. -/
def IsGenericAt {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] (g : ℕ) (φ : S → T) (Z : Set S) : Prop :=
  ∀ a b : Fin g → Circle → S, Pairwise (Disjoint on (range ∘ a)) →
    (∀ i j, range (a i) ∩ range (b j) ⊆ Z) →
    ∀ u v : ℂ → SymmetricProductSpace T g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ fun i => φ ∘ a i) ∩ torus (range ∘ fun j => φ ∘ b j) → ∀ z, u z = u 0

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The product of the wound triple is not zero on the class of the fibration. -/
theorem BookFrame.IsFrame.hasNonzeroProduct_bump [Fact (1 ≤ (3 : ℝ≥0∞))] (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hA : IsFrameAngle F (Fin.last B.number) A) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n : ℕ} (hn : 3 ≤ n) (hd : B.number + 1 < n)
    (hx : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 1))
      (fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) S.canonicalClass)
    (hne : ∀ D : AnalyticDiagram (-S.result.orientation), 0 < D.genus →
      D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
        Nontrivial (D.homology J Flavour.hat (D.spinGenerators S.canonicalClass)))
    (hex : ∀ s, IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n 0))
      (fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s →
      ∀ D : AnalyticDiagram (-S.result.orientation), 0 < D.genus → D.IsAdmissibleFor Flavour.hat s →
        D.HoldsForGenericPath fun J =>
          Subsingleton (D.homology J Flavour.hat (D.spinGenerators s)))
    {Z : Set B.Surface} (hZ : Z.Finite)
    (hv : ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
      (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
      (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det),
      IsGenericAt (B.number + 1) φ Z → HasCoreClass (F.transport φ hφ) c n) :
    HasNonzeroProduct ((F.isWoundProfile_bumpShift n).triple
      (F.bumpPoint_notMem (j := 1) (by omega))) 0 1 2
      (placedGenerators B.upperBodyᶜ B.placed S.canonicalClass) := by
  have hw := F.bumpPoint_notMem (n := n) (j := 1) (by omega)
  obtain ⟨ht, -⟩ := bumpPoint_height (n := n) (j := 1) (by omega)
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1} :=
    htip.isAdmissibleDiagram hN hA.range_inter_range ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcr := fun j (hj : (0 : Fin 3) ≠ j) => (F.bumpTriple n hw).finite_inter hj
  -- a surface without spheres at the generators
  obtain ⟨T, _, _, _, _, φ, hφ, hgen⟩ :=
    FloerTheory.GradingDefect.exists_diffeomorph_generic_of_isOfType B.isOfType
      ((hcr 1 (by decide)).union hZ)
  let F' := F.transport φ hφ
  have hw' := F'.bumpPoint_notMem (n := n) (j := 1) (by omega)
  have hwd : F'.wound (bumpShift n) = fun j => φ ∘ F.wound (bumpShift n) j :=
    wound_transport F φ hφ (isShift_bumpShift n)
  let ι : T → S.result.carrier := B.placed ∘ φ.symm
  have hι : ∀ x, ι (φ x) = B.placed x := fun x => congrArg B.placed (φ.symm_apply_apply x)
  have hιl : ∀ i, ι ∘ F'.lower i = B.placed ∘ F.lower i := fun i => funext fun u => hι _
  have hιw : ∀ i, ι ∘ F'.wound (bumpShift n) i = B.placed ∘ F.wound (bumpShift n) i := fun i => by
    rw [hwd]
    exact funext fun u => hι _
  have hD : ∀ j < 2, IsComplexHeegaardDiagram (reversed S.result).orientation (B.number + 1) 1
      B.lowerBody B.upperBody (fun i => ι ∘ F'.lower i) (fun i => ι ∘ F'.wound (bumpShift n) i)
      (fun _ => ι (F'.bumpPoint n j)) ι := fun j hj => by
    have h := hF.isComplexHeegaardDiagram (n := n) (w := F.bumpPoint n j) fun h =>
      F.bumpPoint_notMem (n := n) (j := j) (by omega) (Or.inl h)
    simp only [hιl, hιw, show ι (F'.bumpPoint n j) = B.placed (F.bumpPoint n j) from hι _]
    exact { isPointed := h.isPointed
            complexStructure := FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph
              φ.symm (BP.det_mfderiv_symm_pos φ hφ) h.complexStructure
            lower_isSmoothEmbedding := h.lower_isSmoothEmbedding
            upper_isSmoothEmbedding := h.upper_isSmoothEmbedding
            exists_crossing := h.exists_crossing }
  have hadm' : IsAdmissibleDiagram univ F'.lower F'.core {F'.bumpPoint n 1} := by
    have h := (isAdmissibleDiagram_image_iff φ.toHomeomorph.isEmbedding).2 hadm
    rwa [image_univ, φ.toHomeomorph.range_coe, image_singleton] at h
  have hs := hgen F.lower (F.wound (bumpShift n)) (F.isCurveFamily_lower.disjoint) fun i k =>
    (inter_subset_inter (subset_iUnion (fun i => range (F.lower i)) i)
      (subset_iUnion (fun k => range (F.wound (bumpShift n) k)) k)).trans subset_union_left
  have hcore := hv T φ hφ fun a b ha hab => hgen a b ha fun i k =>
    (hab i k).trans subset_union_right
  have hcl : ∀ z s, IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => ι ∘ F'.lower i)
      (fun i => ι ∘ F'.wound (bumpShift n) i) (ι (φ z))
      (fun j => ι (F'.wound (bumpShift n) j (F'.fallTuple n c 0 j))) s ↔
      IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
        (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z)
        (fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j))) s := fun z s => by
    have e : (fun j => ι (F'.wound (bumpShift n) j (F'.fallTuple n c 0 j))) =
        fun j => B.placed (F.wound (bumpShift n) j (F.fallTuple n c 0 j)) :=
      funext fun j => congrFun (hιw j) _
    simp only [hιl, hιw, hι, e]
  obtain ⟨G, hG, hG0, hGs⟩ := hasNonzeroProduct_bump_of_homology (M := reversed S.result) (F := F')
    hn hd hw' (hF.hasFarData.transport φ hφ) hadm' (hA.transport φ hφ)
    (hc.transport φ hφ) (H₁ := B.lowerBody) (H₂ := B.upperBody) (ι := ι) hD (hwd ▸ hs)
    ((hcl _ _).2 hx) hne (fun s h => hex s ((hcl _ _).1 h)) hcore
  have hφ' : IsOrientationPreservingOn φ.symm univ := fun x _ => BP.det_mfderiv_symm_pos φ hφ x
  have hcar : IsCarriedMulti (F'.bumpTriple n hw') (F.bumpTriple n hw) id φ.symm := by
    have hφs : ∀ a : Circle → B.Surface, φ.symm ∘ φ ∘ a = a := fun a =>
      funext fun u => φ.symm_apply_apply _
    refine ⟨surjective_id, rfl, rfl, rfl, fun i => ?_, fun _ _ => φ.symm_apply_apply _⟩
    fin_cases i
    · exact congrArg range (funext fun k => congrArg range (hφs (F.lower k)))
    · exact congrArg range (funext fun k => congrArg range
        ((congrArg (φ.symm ∘ ·) (congrFun hwd k)).trans (hφs _)))
    · exact congrArg range (funext fun k => congrArg range (hφs (F.core k)))
  refine ((hasNonzeroProduct_iff_of_isCarriedMulti injective_id hφ' hcar
    (F'.isAdmissible_bump one_pos (by omega) hadm') (by decide) (by decide) (by decide) hG).2
      hG0).mono ?_
  rintro y ⟨x, hxG, q, σ, hq, hy⟩
  obtain ⟨p, hp, hps⟩ := hGs x hxG
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hp.trans hq.symm)
  have hsplit := (hD 0 two_pos).complexStructure.isHeegaardSplitting
  have hcb : closure B.upperBodyᶜ = B.lowerBody := by
    rw [← MOV.interior_fst_eq hsplit]
    exact (MOV.closure_interior_fst (M := (reversed S.result).toClosed) hsplit).1
  refine ⟨⟨0, one_pos⟩, _, hy, ?_⟩
  have h := SpinClass.isGeneratorSpinClass_comp_perm (σ.trans τ) hps
  simp only [hιl, hιw] at h
  rw [hcb, compl_compl]
  exact hι _ ▸ h

end FurtherProofs.ContactClass

end
