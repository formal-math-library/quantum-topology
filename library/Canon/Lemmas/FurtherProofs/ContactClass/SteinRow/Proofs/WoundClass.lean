/-
The class of the wound generators over the least one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.ExteriorHomotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDomain
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameClass

/-!
# The class of the wound generators over the least one

On the manifold of the surgery the generators of the wound diagram over the least one have the
canonical class, if the least one has the class of the book in the manifold of the binding.  Their
fields are joined to the positive normal field off one disc, and their values on the fibre domain
agree.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.isGeneratorSpinClass_canonicalClass`: the class.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.isGeneratorSpinClass_tip`,
  `isGeneratorSpinClass_bumpPoint`: the class at the basepoints of the bumps.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 Manifold3.TunnelFilling HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)}

/-- **A wound generator over the least one has the canonical class**, if the least one has the class
of the book, and the basepoint in the band of the meridian is where the fibre function takes off
the turns of the generator. -/
theorem IsFrame.isGeneratorSpinClass_canonicalClass
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n k : ℕ} (hk : k < n) {q : ℝ × ℝ} (hq : |q.2| < 1)
    (hz : F.band F.μ q ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hf : ∀ a f, IsFibreFunction F (Fin.last B.number) A (bumpShift n) a f →
      f (F.band F.μ q) = -k)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    (hcb : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.band F.μ q))
      (fun j => B.inclusion (F.core j (c j))) (Manifold.VectorFieldClass.mk b hbr))
    {τ : Fin (B.number + 1) → Circle} (hτ : τ = F.fallTuple n c k ∨ τ = F.returnTuple n c k) :
    IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.band F.μ q))
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) S.canonicalClass := by
  have hz' : F.band F.μ q ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) :=
    fun h => hz (Or.inl h)
  have hD := hF.isComplexHeegaardDiagram hz'
  have hg := F.isWoundProfile_bumpShift n
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  -- a class of the generator
  obtain ⟨w, hw⟩ := SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram hD
  obtain ⟨e₀, he₀⟩ := F.isCrossingTuple_wound_iff.2 (Or.inl ⟨c, k, hc.isCrossingTuple, hk, hτ⟩)
  obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange hw
    hD.isPointed.isHeegaardSplitting.union_eq_univ
    (x := fun j => B.placed (F.wound (bumpShift n) j (τ j))) e₀ (Equiv.refl _)
    (fun j => (he₀ j).imp fun u hu => congrArg B.placed hu) (fun j => ⟨τ j, rfl⟩)
    (hD.isPointed.basepoint_mem 0).1
    (fun i hi => (hD.isPointed.basepoint_mem 0).2 (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))
    fun i hi => (hD.isPointed.basepoint_mem 0).2 (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  have hs := SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩
  -- the two fields
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame (-S.result.orientation)
  obtain ⟨u, hu, K₀, hus, ⟨m, hm, hm0, hm1⟩, hK, hl, hup⟩ := hF.exists_isJoinedOn_normal hb hbr he
    ho hc.isCrossingTuple hk hτ hz (fun i p hp h => i.castSucc_ne_last
      ((F.band_disjoint F.μ _ _ _ hq hp h).symm.trans hT.index_eq)) hs hcb
  -- the fibre domain
  obtain ⟨ς, hς⟩ := hF.exists_isBandAngle hρ hAρ
  obtain ⟨a, f, h⟩ := hς.exists_isFibreFunction hA hg.isShift fun t ht => bumpShift_eq_zero n ht
  obtain ⟨h1, h2⟩ := h.not_hasJump hA hg (by simp [bumpShift, bumpTurns_of_nonpos])
    (F.band F.μ q)
  have h3 := hF.hasChernPairing_fibre hρ hA hAρ h hz' hc hk hτ hs
  rw [show 2 - (B.number : ℤ) - 2 * k - 2 * f (F.band F.μ q) = 2 - B.number by
    rw [hf a f h]; ring] at h3
  have h4 := mk_eq_mk_of_frame (F := F) (F.isCurveFamily_wound hg.isShift) hD he ho S.normal.2.1 hu
    hm hm0 (fun q hq => (hm1 q hq).1) (fun q hq => (hm1 q hq).2) hK hl hup (h.isPeriodicDomain hA _)
    (θ₀ := 0) (hT.index_eq ▸ h1) (hT.index_eq ▸ h2)
    (hF.hasChernPairing_fibre_canonicalClass hA hAρ h hz') (hus ▸ h3)
  have h5 : S.canonicalClass = Manifold.VectorFieldClass.mk v hv := h4.trans hus
  exact h5 ▸ hs

/-- The class at the tip of one bump. -/
theorem IsFrame.isGeneratorSpinClass_tip
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    (hcb : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.band F.μ (x, 1 / 2)))
      (fun j => B.inclusion (F.core j (c j))) (Manifold.VectorFieldClass.mk b hbr))
    {τ : Fin (B.number + 1) → Circle} (hτ : τ = F.fallTuple 1 c 0 ∨ τ = F.returnTuple 1 c 0) :
    IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift 1) i) (B.placed (F.band F.μ (x, 1 / 2)))
      (fun j => B.placed (F.wound (bumpShift 1) j (τ j))) S.canonicalClass := by
  refine hF.isGeneratorSpinClass_canonicalClass hρ hA hAρ hc one_pos (by norm_num [abs_lt])
    (fun h => h.elim (hA.tip_notMem hx) fun h' => ?_)
    (fun a f h => by simpa using h.apply_tip hA hx) hb hbr hcb hτ
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h'
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [F.core_exp] at hu
  obtain rfl := F.band_disjoint j F.μ _ _ (by simp) (by norm_num [abs_lt]) hu
  have := ((F.isBand F.μ).injective _ _ (by simp) (by norm_num [abs_lt]) hu).1
  norm_num at this

/-- The class at the point with one more turn left than the generator has. -/
theorem IsFrame.isGeneratorSpinClass_bumpPoint
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n k : ℕ} (hk : k + 1 < n)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    (hcb : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n (k + 1)))
      (fun j => B.inclusion (F.core j (c j))) (Manifold.VectorFieldClass.mk b hbr))
    {τ : Fin (B.number + 1) → Circle} (hτ : τ = F.fallTuple n c k ∨ τ = F.returnTuple n c k) :
    IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n (k + 1)))
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) S.canonicalClass := by
  obtain ⟨ht, -⟩ := WindingFrame.bumpPoint_height hk
  exact hF.isGeneratorSpinClass_canonicalClass hρ hA hAρ hc ((Nat.lt_succ_self k).trans hk)
    (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (F.bumpPoint_notMem hk)
    (fun a f h => (h.apply_bumpPoint hA hk).trans (by simp)) hb hbr hcb hτ

end FurtherProofs.ContactClass.BookFrame

end
