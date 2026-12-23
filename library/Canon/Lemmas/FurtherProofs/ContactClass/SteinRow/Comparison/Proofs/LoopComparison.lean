/-
The surface of a surgery on a binding is compared with the pages of the open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.BookIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopBends
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopOrientation

/-!
# The surface of a surgery and the pages, near loops

Loops on the surface of a surgery on a binding that are dual to a family of circles are carried to
the page of the tunnels, by an isotopy that takes the complement of the tube with tunnels to a half
of the open book with a column off the loops.  There they cross the strips of the book once.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_comparison`: the isotopy.
-/

open Set Function Filter Metric Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FarFloer.LensSpace
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ} {B : BookFrame S}
  {F : WindingFrame B.Surface (B.number + 1)} {A : C(B.Surface, Circle)}

/-- **The loops of a disc family are carried to the page.**  There is a closed set `Z` off the last
lower circle so that for all loops that leave the sides of the tunnels off `Z` only, an isotopy
carries the surface near the loops to the page, with its orientation, where each loop crosses the
middle arc of its strip once and transversally.  The complement of the tube with tunnels goes to a
set that comes from the half of the book below the page by a bend off the loops. -/
theorem IsDiscFamily.exists_comparison (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    (hF : B.IsFrame F) (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) :
    ∃ Z : Set B.Surface, IsClosed Z ∧ Disjoint Z (range (F.lower (Fin.last B.number))) ∧
      ∀ (g : Fin B.number → ℝ → B.Surface) (w : B.Surface) (χ : ℂ → B.Surface)
        (a : Fin B.number × Bool → ℂ), IsLoopSystem (E := ℂ) g w χ a T →
        (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
          (∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧ (A (g k u) : ℂ).im < 0 ∧
          (g k u ∉ Z ∨ ∃ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
            B.inclusion (g k u) = B.tunnel k (sidePoint (h k) (Circle.exp s)))) →
        ∃ ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
          -- near the loops the surface goes to the page, with its orientation
          (∃ W : Set B.Surface, IsOpen W ∧ (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ W) ∧
            ∀ p ∈ W, ρ (ψ 1 (B.inclusion p)) = -1 ∧ ψ 1 (B.inclusion p) ∉ (⋃ i, range (K i)) ∧
              ∀ (a b : ℂ) (v : TangentSpace (𝓡 3) (ψ 1 (B.inclusion p))), 0 < (conj a * b).im →
                (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (ψ 1 (B.inclusion p)) v) = -Complex.I →
                IsPositiveTriple X.orientation (ψ 1 (B.inclusion p))
                  (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (B.inclusion q)) p a)
                  (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => ψ 1 (B.inclusion q)) p b) v) ∧
          -- the loops cross the strips of the book
          (∃ (T' : Knot.Tube K) (δ : ℝ) (F' : Fin B.number → ℝ × ℝ → X.carrier)
            (s₀ u₀ : Fin B.number → ℝ), IsStripBook X.orientation T' ρ δ F' ∧
            (∀ k, s₀ k ∈ Ioo (0 : ℝ) 1 ∧ u₀ k ∈ Ioo (0 : ℝ) 1 ∧
              F' k (s₀ k, 0) = ψ 1 (B.inclusion (g k (u₀ k)))) ∧
            (∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
              F' j (s, 0) = ψ 1 (B.inclusion (g k u)) → j = k ∧ u = u₀ k) ∧
            ∀ k (a : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => ψ 1 (B.inclusion (g k u))) (u₀ k)
              (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
                a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F' k) (s₀ k, 0) ((1 : ℝ), (0 : ℝ))) ∧
          -- the sides have common bends off the loops
          ∃ O : Set X.carrier, IsOpen O ∧
            (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ψ 1 (B.inclusion (g k u)) ∈ O) ∧
            ∀ C ⊆ O, IsClosed C → ∃ U, HandleCalculus.IsBendOff C
              {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < 0} U ∧
              IsMovedFixing C U (ψ 1 '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ) := by
  by_contra hgoal
  obtain ⟨Z, hZ, hZl, hcross⟩ := hV.exists_loopCrossings hF hAρ
  obtain ⟨H, g', c, r, hH, hs, hg, hg1, hg2, -, -, hc, hG, hGc, hψ⟩ := B.exists_bookIsotopy hB
  refine hgoal ⟨Z, hZ, hZl, fun g w χ a hgl hgu => ?_⟩
  have hAi : ∀ p, (A p : ℂ).im = (ρ (B.inclusion p)).im := fun p => by
    rw [hAρ, Complex.neg_im, Complex.conj_im, neg_neg]
  have hAc : Continuous fun p => (ρ (B.inclusion p)).im := by
    simp only [← hAi]
    exact Complex.continuous_im.comp (continuous_subtype_val.comp A.continuous)
  -- the loops
  set C : Set B.Surface := ⋃ k, g k '' Icc 0 1 with hC
  have hCc : IsCompact C := isCompact_iUnion fun k =>
    isCompact_Icc.image (hgl.contMDiff k).continuous
  have hmem : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ C := fun k u hu => mem_iUnion.2 ⟨k, u, hu, rfl⟩
  have hC0 : ∀ p ∈ C, (ρ (B.inclusion p)).im < 0 := fun p hp => by
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hp
    exact (hAi _).symm.trans_lt (hgu k u hu).2.1
  by_contra hgoal
  obtain ⟨η₁, hη₁, h1⟩ := hcross g w χ a hgl fun k u hu => (hgu k u hu).2
  obtain ⟨η₂, hη₂, h2⟩ := hV.exists_isBendOff hF hH hs hg hg1 hg2 hc hG hGc hCc hC0 <| by
    refine disjoint_left.2 fun p hp hpV => ?_
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hp
    exact (Fin.castSucc_lt_last k).ne' (((hgu k u hu).1 _).1 hpV).1
  obtain ⟨η₃, hη₃, h3⟩ : ∃ η > 0, ∀ p ∈ C, (ρ (B.inclusion p)).im < -η := by
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => absurd hp (h0 ▸ notMem_empty p)⟩
    · obtain ⟨q, hq, hmax⟩ := hCc.exists_isMaxOn h0 hAc.continuousOn
      have h3 := hC0 q hq
      exact ⟨-(ρ (B.inclusion q)).im / 2, div_pos (neg_pos.2 h3) zero_lt_two, fun p hp =>
        (hmax hp).trans_lt (lt_neg.2 (half_lt_self (neg_pos.2 h3)))⟩
  set η := min (min η₁ η₂) η₃ with hη
  obtain ⟨ψ, hψ, hU, hp⟩ := hψ η (lt_min (lt_min hη₁ hη₂) hη₃)
  obtain ⟨O, hO, hCO, hbend⟩ := h2 (ψ 1) (hp.mono ((min_le_left _ _).trans (min_le_right _ _)))
  refine hgoal ⟨ψ, hψ, ⟨{p | (ρ (B.inclusion p)).im < -η}, isOpen_lt hAc continuous_const,
    fun k u hu => (h3 _ (hmem k u hu)).trans_le (neg_le_neg (min_le_right _ _)), fun p hpη => ?_⟩,
    h1 (ψ 1) c hU (hp.mono ((min_le_left _ _).trans (min_le_left _ _))),
    O, hO, fun k u hu => hCO _ (hmem k u hu), fun D hDO hD => hU ▸ hbend D hDO hD⟩
  obtain ⟨h4, h5, h6, -⟩ := hp p (le_of_lt hpη)
  exact ⟨h4, h5, fun _ _ _ hab hv => B.isPositiveTriple_inclusion hψ hU h5 h6 hab hv⟩

end FurtherProofs.ContactClass.BookFrame
