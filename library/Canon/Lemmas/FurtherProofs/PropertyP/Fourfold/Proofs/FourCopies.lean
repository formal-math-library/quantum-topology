/-
Four copies of the surface of a separating neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.EvenNet
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.EvenRest
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Alphabet
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterRate
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckColumn

/-!
# Four copies of the surface of a separating neck

Let a neck of genus two separate a twisted space, and let the complex structure be constant on the
neck.  Then the limits of all solutions are even at one end of the neck, and four insertions at
copies of the surface do not make the numbers zero.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isFourfold_number`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ChartedSpace ℂ R]
  [IsManifold 𝓘(ℝ, ℂ) ∞ R] {up low : ℂ → R} {α : Fin 2 → C(R, Circle)} {n n' : Fin 3 → R → ℝ}
  {u u' : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
  [MeasurableSpace (circleProductRoots α 0).Cover] [BorelSpace (circleProductRoots α 0).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover} {e f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α 0).Cover}
  {ht : IsTwist f.toFun pairTwist}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} {δ : ℝ}

open scoped Classical in
/-- **Four copies of the surface** of a separating neck of genus two do not make the numbers zero,
if the letters with different terms at their ends have numbers which are not zero. -/
theorem SurfaceNeck.exists_isFourfold_number (oR : Manifold.Orientation 𝓘(ℝ, ℂ) R)
    (hR : Surface.IsOfType R 2 0 0) (h : IsFramedDoubleTorus up low α n u)
    (he : e.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u))
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n' u')
    (hf : f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n' u'))
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' p q) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (K : SurfaceNeck) (hK : K.complexity = 2) :
    ∃ Φ, K.IsCylinder Φ f.toFun ∧ K.IsStandard Φ ∧
      ∀ ⦃T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)⦄, HasSignLevels T →
      ∀ hTr : ∀ σ, (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) q) K₀,
      (∀ σ, (T σ).term.IsFlatSystem (T σ).point (T σ).level) →
      (∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' p q ((T 1).point s) s g g') →
      (∀ s, ∃ n : ℤ, boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
          (connectionTerm ht f.isFrame ((hTr 1).isNeckSystem.isQuietSystem.isCritical s).1 +
            (T 1).term.operator ((hTr 1).isNeckSystem.isQuietSystem.isCritical s).1) =
              4 * n - Finset.card {k : Fin 2 | s (![1, 0] k) = -1}) →
      ∀ ⦃a : ℤˣ → (Fin 3 → ℤˣ) → ℤ⦄, (∀ σ x, x 1 = x 0 → a σ x ≠ 0) →
      (∀ (A : (circleProductRoots α 0).Cover → Matrix (Fin 4) (Fin 4) ℝ)
        (c : (circleProductRoots α 0).Cover → ℍ[ℝ]),
        (∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) →
        (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) →
        (∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c →
        (∀ y, c y * c y = -1) → (∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ σ,
          ∃ (p : NetPiece (Fin n) _ ℤˣ (Fin 3 → ℤˣ)) (η : p.solutions → ℤ),
            p.IsTube f.toFun A c [fun z => conj (K.plane (Φ z)) + 1] ∧
            p.IsRegular r (fun s => -s) (fun s => T (s * σ)) (lowStrip (Fin 2 → ℤˣ) q)
              (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
            p.HasSigns η ∧ ∀ x, x 1 = x 0 → ∑ v with p.point v 1 = x, η v = a σ x) →
      ∀ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄ (hk : Piece.IsPart k),
        Piece.CarriesField k (fun _ => unitI) X.complexField → K.IsSeparating k → X.IsConnected →
        K.IsFourfold number hk := by
  obtain ⟨Φ, hΦ, hΦs, hrest⟩ := K.exists_isRest_even oR hR h he hn hf hK
  refine ⟨Φ, hΦ, hΦs, fun T hT hTr hTf hTs hTδ a ha hL X k hk hkJ hs hX => ?_⟩
  obtain ⟨A, c, O, g, ε, M, j, ⟨hA, hA', hAg⟩, ⟨hc, hc', hcg⟩, hO, hM, hE⟩ := hrest hk hkJ hs hX
  -- the neck
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α 0).Cover := { toNonempty := ⟨p 0⟩ }
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  have hV : IsOpen (lowStrip (Fin 2 → ℤˣ) q) := isOpen_lowStrip hN.isSheet_low fun g =>
    (ht.contMDiff_smul g).continuous
  have hV' : (lowStrip (Fin 2 → ℤˣ) q).Nonempty :=
    ⟨q (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩
  have hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ lowStrip (Fin 2 → ℤˣ) q, g • y ∈ lowStrip (Fin 2 → ℤˣ) q :=
    fun g y hy => smul_mem_lowStrip g hy
  -- the two sides
  let W (s : ℤˣ) : Set X.toPiece := (fun x => g (j s x)) '' {x | (M s).neckTime x < 1 / 2}
  have hW : ∀ s, IsOpen (W s) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W s, g • x ∈ W s := fun s => by
    have : Nonempty (M s).toPiece := ⟨(M s).neck (1, p 0)⟩
    obtain ⟨i, hi, -⟩ := (hO.isPartOn_part hM s).exists_inverse
    exact ⟨hi.isOpen, fun g x hx => hi.smul_mem g hx⟩
  have hWk : (range k)ᶜ ⊆ W 1 ∪ W (-1) := fun x hx => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hO.compl_range_subset_iUnion hM fun hx' =>
      hx (range_comp_subset_range _ _ hx'))
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [.inl hs, .inr hs]
  refine ⟨W 1, W (-1), ⟨(hW 1).1, (hW (-1)).1⟩, ⟨(hW 1).2, (hW (-1)).2⟩,
    hO.disjoint_parts hM (by decide), hWk, fun l hl hlk hlW h0 => ?_⟩
  obtain ⟨n₁, h1⟩ := hΦ.exists_alphabet hT hTr hTf hK₀ hδ hΨ hV hV' hVG hA hA' hAg hc hc' hcg
    (hL A c hA hA' hAg hc hc' hcg)
  obtain ⟨n₂, h2⟩ := hO.exists_netPiece_even (T := fun _ => T 1) hM hX hk hN.toIsGenusTwoNeck
    hN.toIsNeckTwist (fun _ => hTr 1) hK₀ hTs hTδ (hE ht (by simpa using hδ 1)) hδ hΨ hV hVG hl
    fun p hp => (hlW p hp).elim (fun h => ⟨1, h⟩) fun h => ⟨-1, h⟩
  obtain ⟨r₁, h1⟩ := h1 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨r₂, h2⟩ := h2 (max n₁ n₂) (le_max_right _ _)
  obtain ⟨p, η, t, τ, ⟨hp, hq⟩, hpr, hqr, hτ, hpp, hη, hη'⟩ := h1 (max r₁ r₂) (le_max_left _ _)
  obtain ⟨y, g', hy, hyr, hye, l', l₁, hll', hl₁, hl₁'⟩ := h2 (max r₁ r₂) (le_max_right _ _)
  obtain ⟨Q, hQ, hQ0, h3⟩ := hΦ.exists_letterMatrices (Y := Unit) (k := fun _ => k)
    (o := fun _ => y) (σ := fun _ => 1) (fun _ => hk) (fun _ => hy) hp hq hδ
    (SliceTerm.signFlow ht K₀ δ) (fun b => (hTr b).isLoopSum) (fun _ => by simpa using hyr) hpr hqr
    τ hτ hpp hη fun σ x hx => (hη' σ x hx).trans_ne (ha σ x hx)
  obtain ⟨η', h3⟩ := h3 ()
  have h4 := (h3 l' l₁ hl₁ hl₁' ((hll'.pairwise_iff fun h => h.symm).2 hl) fun p hp =>
    hlk p (hll'.subset hp)).1 rfl
  rw [← number_perm (hll'.append_left _)]
  refine four_ne_zero_of_zero_ne_zero (n := fun m => number X (K.places hk m ++ l')) hQ h4
    (fun s => (hQ0 s).1) (fun v _ => (hye v).symm) ?_
  rwa [number_perm (hll'.append_left _)]

end FurtherProofs.PropertyP
