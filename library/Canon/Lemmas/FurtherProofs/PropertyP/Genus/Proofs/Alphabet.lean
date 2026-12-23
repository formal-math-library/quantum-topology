/-
All letters and tubes for a neck of genus two with two opposite terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Letters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TurnedLetters
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LetterSigns

/-!
# The letters of a neck of genus two

The term at each end of a tube is one of two opposite terms.  For each pair of them there is a
letter, a tube with a surface of genus two in the middle, and for each of them there is a tube
without a surface.  The letters with different terms at the ends are given.

## Main results

* `FurtherProofs.PropertyP.NetPiece.IsTube.degree_eq`: the degree of a tube in a net.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_alphabet`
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
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} {δ : ℝ}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The degree of a tube in a net** is the sum of the flows which belong to its ends. -/
theorem NetPiece.IsTube.degree_eq {ϑ K : Type} [Finite K] [Nonempty K] {h : List (ℝ × N → ℂ)}
    {p : NetPiece ϑ N ℤˣ K} (hp : p.IsTube f.toFun A c h) (ht₁ : IsTwist p.frame pairTwist)
    {T : NeckTerm f.isFrame K} (hTf : T.term.IsFlatSystem T.point T.level)
    (hT : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV' : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) :
    (p.half.degree δ : ℝ) = ∑ s, SliceTerm.signFlow ht K₀ δ (-s) := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  obtain ⟨o', ⟨e, he, he'⟩, hF'⟩ := exists_orientedFrame p.isFrame
  obtain rfl : e = p.frame := hF'
  obtain ⟨τ, w, hw, -⟩ := hp.exists_isTube
  obtain ⟨S', X, -, -, h1, h2, -⟩ := NeckTerm.exists_copies (g := ⟨p.frame, he, he'⟩)
    (σ := fun s : ℤˣ => -s) (ht₁ := ht₁) (T := fun _ => T) hp.hasEnds.isFrameEmbedding
    (TwistedHalf.IsTube.bijective_slices (f := f) (g := ⟨p.frame, he, he'⟩) hw) fun _ => hT
  simp only [← hneg] at h1 h2
  exact hw.degree_eq (g := ⟨p.frame, he, he'⟩)
    (fun s z => by rw [hneg]; exact hp.hasEnds.turn_eq s z)
    (fun s => by simpa only [hneg] using hp.hasEnds.isFrameEmbedding s) hTf hT.isLoopSum hV hVG h1
    h2 hV' hδ hK₀ ht₁

open scoped Classical in
/-- **All letters and tubes** for two opposite terms `T σ`, if the letters with different terms at
the ends are given. -/
theorem SurfaceNeck.IsCylinder.exists_alphabet {κ : Type*} [Finite κ]
    {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
    {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {a : ℤˣ → (Fin 3 → ℤˣ) → ℤ}
    (hM : M.IsCylinder Φ f.toFun) (hT : HasSignLevels T) (hTr : ∀ σ, (T σ).IsRegular ht V K₀)
    (hTf : ∀ σ, (T σ).term.IsFlatSystem (T σ).point (T σ).level) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hV' : V.Nonempty)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (hp : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ σ,
      ∃ (p : NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ)) (η : p.solutions → ℤ),
        p.IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1] ∧
        p.IsRegular r (fun s => -s) (fun s => T (s * σ)) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
        p.HasSigns η ∧ ∀ x, x 1 = x 0 → ∑ v with p.point v 1 = x, η v = a σ x) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀,
      ∃ (p : ℤˣ × ℤˣ → NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ)) (η : ∀ k, (p k).solutions → ℤ)
        (t : ℤˣ → NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ)) (τ : ∀ b, (Fin 3 → ℤˣ) ≃ (t b).solutions),
        ((∀ k, (p k).IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1]) ∧
          ∀ b, (t b).IsTube f.toFun A c []) ∧
        (∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (if s = 1 then k.1 else k.2)) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - (p k).half.degree δ)) ∧
        (∀ b, (t b).IsRegular r (fun s => -s) (fun _ => T b) V
          (-∑ s, SliceTerm.signFlow ht K₀ δ s - (t b).half.degree (-δ))) ∧
        (∀ b x, (t b).point (τ b x) = fun _ => x) ∧
        (∀ k v, (p k).point v 1 1 = (p k).point v 1 0 ∧
          (p k).point v (-1) = nextSigns k.1 k.2 ((p k).point v 1)) ∧
        (∀ σ, (p (σ, -σ)).HasSigns (η (σ, -σ))) ∧
        ∀ σ x, x 1 = x 0 → ∑ v with (p (σ, -σ)).point v 1 = x, η (σ, -σ) v = a σ x := by
  obtain ⟨n₁, h1⟩ := hM.isMiddleSurface.exists_letters (Y := ℤˣ × ℤˣ) (A := fun _ => A)
    (c := fun _ => c)
    (T := fun k s => T (if s = 1 then k.1 else k.2)) (fun _ => hA) (fun _ => hA') (fun _ => hAg)
    (fun _ => hc) (fun _ => hc') (fun _ => hcg) (fun _ _ => hTf _) (fun _ _ => hTr _) hK₀ hδ hΨ hV
    hV' hVG
  obtain ⟨n₂, h2⟩ := hp
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨r₁, h1⟩ := h1 n (le_of_max_le_left hn)
  obtain ⟨r₂, h2⟩ := h2 n (le_of_max_le_right hn)
  refine ⟨max r₁ r₂, fun r hr => ?_⟩
  obtain ⟨p₀, h1⟩ := h1 r (le_of_max_le_left hr)
  have h3 : ∀ k : ℤˣ × ℤˣ, ∃ (p : NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ)) (η : p.solutions → ℤ),
      p.IsTube f.toFun A c [fun z => conj (M.plane (Φ z)) + 1] ∧
      p.IsRegular r (fun s => -s) (fun s => T (if s = 1 then k.1 else k.2)) V
        (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - p.half.degree δ) ∧
      (k.2 = -k.1 → p.HasSigns η ∧ ∀ x, x 1 = x 0 → ∑ v with p.point v 1 = x, η v = a k.1 x) := by
    rintro ⟨σ, σ'⟩
    by_cases h : σ' = -σ
    · subst h
      obtain ⟨p, η, h3, h4, h5⟩ := h2 r (le_of_max_le_right hr) σ
      refine ⟨p, η, h3, ?_, fun _ => h5⟩
      have h6 : (fun s => T (s * σ)) = fun s => T (if s = 1 then σ else -σ) := funext fun s => by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp
      exact h6 ▸ h4
    · obtain ⟨h3, h4, h5⟩ := h1 (σ, σ')
      exact ⟨p₀ (σ, σ'), 0, h3, h5.symm ▸ h4, fun h' => (h h').elim⟩
  choose p η hp hpr hη using h3
  choose t τ ht' htr hτ using fun b => NetPiece.exists_isTube (ϑ := Fin n) hA hA' hAg hc hc' hcg
    (hTf b) (hTr b) hK₀ hδ hV hV' hVG r
  refine ⟨p, η, t, τ, ⟨hp, ht'⟩, hpr, htr, hτ, fun k v => ?_, fun σ => (hη (σ, -σ) rfl).1,
    fun σ => (hη (σ, -σ) rfl).2⟩
  obtain ⟨S, X, -, ⟨ht₁, -⟩, -⟩ := id (hpr k)
  obtain ⟨w, j, hw, hl⟩ := (hp k).exists_isTube
  have h3 := hpr k
  rw [(hp k).degree_eq ht₁ (hTf 1) (hTr 1) hK₀ hδ hV hV' hVG, sub_self] at h3
  exact hT.eq_nextSigns (σ := fun s => if s = 1 then k.1 else k.2) (hp k).hasEnds hw.card_eq
    hl.length_eq.symm h3 v

end FurtherProofs.PropertyP
