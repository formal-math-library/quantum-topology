/-
The constant for four further insertions in a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedRate
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Alphabet
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterRate
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRests
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.DividedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SidePlaces

/-!
# The rate of a neck of genus two

Four further insertions in a neck of genus two multiply the numbers by a constant.  Its absolute
value is found from the solutions on tubes with one insertion and with opposite terms at the ends.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.hasRate`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] [ConnectedSpace N] {o₁ : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o₁} {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {δ : ℝ} {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}
  {M : SurfaceNeck} {Φ : ℝ × N → M.piece} {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)}
  {a : ℤˣ → (Fin 3 → ℤˣ) → ℤ}

/-- **The constant for four further insertions** in a neck of genus two is the product of the
numbers of solutions on tubes with one insertion and with opposite terms at the ends. -/
theorem SurfaceNeck.IsCylinder.hasRate (hM : M.IsCylinder Φ f.toFun) (hT : HasSignLevels T)
    (hTr : ∀ σ, (T σ).IsRegular ht V K₀)
    (hTf : ∀ σ, (T σ).term.IsFlatSystem (T σ).point (T σ).level) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hV' : V.Nonempty)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (ha : ∀ σ x, x 1 = x 0 → a σ x ≠ 0)
    (hp : ∀ (A : N → Matrix (Fin 4) (Fin 4) ℝ) (c : N → ℍ[ℝ]),
      (∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) →
      (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) →
      (∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c →
      (∀ y, c y * c y = -1) → (∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ σ,
        ∃ (p : NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ)) (η : p.solutions → ℤ),
          p.IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1] ∧
          p.IsRegular r (fun s => -s) (fun s => T (s * σ)) V
            (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
          p.HasSigns η ∧ ∀ x, x 1 = x 0 → ∑ v with p.point v 1 = x, η v = a σ x) :
    M.HasRate number (∏ σ, ∏ r, |a σ ![1, 1, r]| : ℤ) := by
  refine SurfaceNeck.hasRate_of_divided isInvariant_number fun X k hk hX => ?_
  obtain ⟨A, c, O, g, ε, ⟨hA, hA', hAg⟩, ⟨hc, hc', hcg⟩, hO⟩ := TwistedSpace.exists_isRest
    finrank_euclideanSpace_fin f.isFrame ht hX
    (hk.isCylinderMap_comp hM.isCylinderMap isOpen_univ) fun p => by
      obtain ⟨B, hB, hB'⟩ := hM.exists_matrix p
      exact hk.det_coeff_pos ((hM.isCylinderMap.contMDiffAt isOpen_univ trivial).mdifferentiableAt
        (by simp)) hB hB'
  obtain ⟨V', W, hVW, hVWG, hd, hu, h1⟩ := hO.exists_divided hX
  rw [hM.surjective.range_comp k] at hu h1
  refine ⟨V', W, hVW, hVWG, hd, hu, fun l hl hlk hlV => ?_⟩
  choose l' l₁ h2 h3 h4 using fun e => h1 (l e) (hlk e) (hlV e)
  -- the rests
  have hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame id f.toFun) univ :=
    isLocalFrameOn_sheetsFrame f.isFrame
  borelize (Sheets ℤˣ N)
  borelize (O.toPiece : Type)
  have hls : ∀ e, IsSeparated (l' e) := fun e => by
    have h5 : (l e).map Place.zeros = (l₁ e).map Place.zeros := by
      rw [← List.forall₂_eq_eq_eq]
      exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ((h4 e).imp fun _ _ h => h.1))
    rw [IsSeparated.of_injOn hO.isPartOn.injOn (fun p hp x hx => (h2 e p hp).1 hx.1) (h3 e),
      isSeparated_iff_pairwise_map, ← h5, ← isSeparated_iff_pairwise_map]
    exact hl e
  obtain ⟨n₁, h5⟩ := TwistedHalf.exists_forall_isRegular_family (Y := Bool × ℤˣ)
    (E := fun _ => ℤˣ) (L := fun _ => O) (φ := fun _ => Sheets.mk) (σ := fun _ s => s)
    (T := fun y s => T (if s = 1 then 1 else y.2)) (l := fun y => l' y.1) (fun _ => hf)
    (fun _ => isFrameEmbedding_sheetsMk id)
    (fun _ => (Equiv.refl _).bijective) (fun _ => isTwist_sheetsFrame ht)
    (fun _ _ => hTr _) hK₀ hδ hΨ hV hVG (fun _ => hO.exists_neck_mem hX) (fun y => hls y.1)
    fun y => h2 y.1
  obtain ⟨n₂, h6⟩ := hM.exists_alphabet hT hTr hTf hK₀ hδ hΨ hV hV' hVG hA hA' hAg hc hc' hcg
    (hp A c hA hA' hAg hc hc' hcg)
  obtain ⟨r₁, h5⟩ := h5 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨r₂, h6⟩ := h6 (max n₁ n₂) (le_max_right _ _)
  choose P C Z _ q z ξ w h5 using h5 (max r₁ r₂) (le_max_left _ _)
  obtain ⟨p, η, t, τ, ⟨h7, h8⟩, h9, h10, h11, h12, h13, h14⟩ := h6 (max r₁ r₂) (le_max_right _ _)
  obtain ⟨b, hb, h15⟩ := hM.exists_eq_mul hk (g := fun _ => g) (ε := fun _ => ε)
    (o := fun y => O.netPiece hf Sheets.mk (P y) (C y) (q y) (z y) (ξ y) (w y))
    (fun y => hO.netPiece hX hk hf fun p hp => (h2 y.1 p hp).1)
    h7 h8 hδ (SliceTerm.signFlow ht K₀ δ) (fun b => (hTr b).isLoopSum) h5 h9 h10 τ h11 h12 h13
    (fun σ x hx => h14 σ x hx ▸ ha σ x hx) (l := l) (l₁ := fun y => l₁ y.1) (fun y => h3 y.1)
    (fun y => h4 y.1) hl hlk
  refine ⟨b, ?_, fun e m => by exact_mod_cast h15 e m⟩
  rw [← Int.cast_abs, hb]
  exact congrArg Int.cast (Finset.prod_congr rfl fun σ _ => Finset.prod_congr rfl fun r _ => by
    rw [h14 σ _ rfl])

end FurtherProofs.PropertyP
