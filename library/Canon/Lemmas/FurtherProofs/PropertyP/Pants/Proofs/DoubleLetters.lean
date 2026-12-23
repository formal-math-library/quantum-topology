/-
The number of solutions on the double of the pants.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.DoubleNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Letters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RingSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.DoubleHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.PantsPiece

/-!
# The double of the pants with letters

Two copies of the product of pants and a double torus, and a part in the middle for each of the
three ends, are joined by six tubes.  The number of solutions is not zero for some numbers of
surfaces in these tubes.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_number_double_ne_zero`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The letters lead from each critical point to the trivial one in less than four steps. -/
private theorem existsUnique_nextSigns : ∀ {p : Fin 3 → ℤˣ}, p 1 = p 0 →
    ∃! n : Fin 4, (nextSigns 1 1)^[n] p = 1 := by
  unfold ExistsUnique
  decide

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}
  {P : ∀ (l : Fin 3) (s : ℤˣ), TwistedHalf
    (sheetsFrame (fun _ => s) ((circleProductRoots α l).liftFrame (circleProductFrame n u)))
    (fun y => ((s : ℤ) : ℝ) • circleRotation α l n (Sheets.proj y))
    fun y : Sheets ℤˣ (circleProductRoots α l).Cover => circleNormal α l n (Sheets.proj y)}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {b : S → ℍ[ℝ]} {O : TwistedHalf F B b}
  {φ : ∀ a, DoubleSlices α a → S} {W : TwistedHalf (fun i y => -F i y) (fun y => -B y) b}
  {χ : ℤˣ → Sheets ℤˣ (endRoots α).Cover → S} {τ : W.toPiece → ℝ}
  {w : OpenPartialHomeomorph (ℝ × Sheets ℤˣ (endRoots α).Cover) W.toPiece} {X : TwistedSpace}
  {i : OpenPartialHomeomorph O.toPiece X} {k : OpenPartialHomeomorph W.toPiece X} {T : ℝ}

/-- **The number of solutions on the double of the pants** is not zero for some numbers of surfaces
in the six tubes.  The part `P l (-1)` in the middle may be closed up by `P l 1`. -/
theorem IsFramedDoubleTorus.exists_number_double_ne_zero (h : IsFramedDoubleTorus up low α n u)
    [∀ l s, PreconnectedSpace (P l s).toPiece] {κ : Fin 3 → ℝ} (hκ : ∀ l, κ l ≠ 0)
    (hR : ∀ l, HasRingNumbers (P l)
      fun z => neckRadius (κ l * z.1) * ((circleProductRoots α l).proj z.2).1 + 1)
    {j : ∀ a, (doubleHalf h.isStableFrame (fun l => P l (-1)) a).toPiece → O.toPiece}
    (hO : O.IsSum (doubleHalf h.isStableFrame fun l => P l (-1)) φ j)
    (hW : W.IsTube (sheetsFrame (fun _ => 1) ((endRoots α).liftFrame (endSlicesFrame n u)))
      (fun y => endRotation n ((endRoots α).proj (Sheets.proj y)))
      (fun y => normalField n ((endRoots α).proj (Sheets.proj y)).proj.2) χ τ w)
    (hχ : ∀ s y, χ 1 (Sheets.mk s y) = φ (.inl s) y)
    (hχ' : ∀ s l y, χ (-1) (Sheets.mk s (endInclusion α l y)) = φ (.inr l) (Sheets.mk s y))
    (hX : O.IsUnion W X i k T) (hXc : X.IsConnected) :
    ∃ (m : Fin 3 × ℤˣ → ℕ) (p : List (Place X.toPiece)), (∀ q, 3 ≤ m q) ∧
      HasLetters (fun q z => k (w (z.1, Sheets.mk q.2 (endInclusion α q.1 z.2))))
        (fun q z => neckRadius (κ q.1 * z.1) * ((circleProductRoots α q.1).proj z.2).1 + 1) m p ∧
      number X p ≠ 0 := by
  have hn := h.isStableFrame
  -- the slices
  let _ : ∀ l, MeasurableSpace (circleProductRoots α l).Cover := fun _ => borel _
  have : ∀ l, BorelSpace (circleProductRoots α l).Cover := fun _ => ⟨rfl⟩
  let _ : ∀ a, MeasurableSpace (DoubleSlices α a) := fun _ => borel _
  have : ∀ a, BorelSpace (DoubleSlices α a) := fun _ => ⟨rfl⟩
  let _ : MeasurableSpace (endRoots α).Cover := borel _
  have : BorelSpace (endRoots α).Cover := ⟨rfl⟩
  let _ : ∀ l, MeasurableSpace (Sheets ℤˣ (circleProductRoots α l).Cover) := fun _ => borel _
  have : ∀ l, BorelSpace (Sheets ℤˣ (circleProductRoots α l).Cover) := fun _ => ⟨rfl⟩
  let _ : MeasurableSpace (pantsHalf α hn).toPiece := borel _
  have : BorelSpace (pantsHalf α hn).toPiece := ⟨rfl⟩
  have : ∀ a, Nonempty (DoubleSlices α a) := fun
    | .inl _ => inferInstanceAs (Nonempty (endRoots α).Cover)
    | .inr l => inferInstanceAs (Nonempty (Sheets ℤˣ (circleProductRoots α l).Cover))
  choose _ _ _ _ hN _ using h.exists_isFramedNeck
  have : ∀ l, ConnectedSpace (circleProductRoots α l).Cover := fun l =>
    { (hN l).preconnectedSpace with toNonempty := inferInstance }
  have hf (l : Fin 3) : ∃ (o : Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover) (h₁ : _)
      (h₂ : _) (f : OrientedFrame o),
        f = ⟨(circleProductRoots α l).liftFrame (circleProductFrame n u), h₁, h₂⟩ := by
    obtain ⟨o, ⟨f, h₁, h₂⟩, hf⟩ := exists_orientedFrame (RootData.isLocalFrameOn_liftFrame
      (a := circleProductRoots α l) (isLocalFrameOn_circleProductFrame hn))
    obtain rfl : f = _ := hf
    exact ⟨o, h₁, h₂, _, rfl⟩
  choose o hf₁ hf₂ _ _ using hf
  let f (l : Fin 3) : OrientedFrame (o l) := ⟨_, hf₁ l, hf₂ l⟩
  have ht (l : Fin 3) : IsTwist (f l).toFun pairTwist := RootData.isTwist _ _
  have hp (l : Fin 3) : ContMDiff (𝓡 3) (𝓡 3) ∞ (circleProductRoots α l).proj :=
    RootData.contMDiff_proj
  have hp' (l : Fin 3) := (CircleProduct.toProd R).contMDiff.comp (hp l)
  -- the data
  choose μ hμ hδ using fun l => exists_forall_injective_sign (ht l)
  obtain ⟨δ, hδ₀, hδμ⟩ := Pi.exists_forall_pos_add_lt hμ
  replace hδ := fun l => hδ l δ ⟨hδ₀, ((zero_add δ).symm.trans_lt (hδμ l)).le⟩
  obtain ⟨V, E, hE, n₁, h1⟩ := h.exists_pantsPiece (f := f) (ht := ht) (fun _ => rfl)
    (fun _ => zero_mem_symmOps) (δ := δ) (fun l => by simpa using hδ l 1)
  choose hEl hEr hΨ hV hV' hVG using hE
  choose _ _ Ψ hΨ using hΨ
  choose n₂ h2 using fun l => exists_ringPieces (P := P l) (T := E l 1)
    (isMiddleSurface_neckRadius (hκ l)
      (x := fun y : (circleProductRoots α l).Cover => ((circleProductRoots α l).proj y).1)
      (contMDiff_circle_coe.comp (contMDiff_fst.comp (hp' l))) (fun _ _ => rfl)
      fun _ => Circle.norm_coe _)
    (fun i k => (contMDiff_endRotation hn i k).comp
      ((EndSlices.isLocalDiffeomorph_copy l).contMDiff.comp (hp l)))
    (fun _ => endRotation_mem hn _) (fun _ _ => rfl)
    (hn.contMDiff_normalField.comp (contMDiff_snd.comp (hp' l)))
    (fun _ => hn.normalField_mul_self _) (fun _ _ => rfl) (hEr l 1).2 (hEr l 1).1 zero_mem_symmOps
    (hδ l) (hΨ l) (hV l) (hV' l) (hVG l)
  obtain ⟨m, hm₁, hm₂⟩ := ((eventually_ge_atTop n₁).and (eventually_all.2 fun l =>
    eventually_ge_atTop (n₂ l))).exists
  obtain ⟨Q, C, r₁, h1⟩ := h1 m hm₁
  choose r₂ h2 using fun l => h2 l m (hm₂ l)
  obtain ⟨r, hr₁, hr₂⟩ := ((eventually_ge_atTop r₁).and (eventually_all.2 fun l =>
    eventually_ge_atTop (r₂ l))).exists
  obtain ⟨p₀, hp₀, hpr₀, hp₁⟩ : ∃ p : MixedPiece (Fin m) (fun l => (circleProductRoots α l).Cover)
      (Fin 3 → ℤˣ), p.HasHalf (pantsHalf α hn) (endInclusion α) ∧ p.IsRegular r 1 (fun l => E l 1) V
        (∑ l, SliceTerm.signFlow (ht l) 0 δ 1 - p.half.degree δ) ∧ p.HasOneSign 1 := by
    obtain ⟨Z, _, k₁, z, ξ, w₁, hg, h1⟩ := h1 r hr₁
    exact ⟨_, ⟨_, _, hg, Q, C, Z, _, k₁, z, ξ, w₁, rfl⟩, h1⟩
  choose p a t σ hp hpr ha har ha₀ hq hqr hσ using fun l => h2 l r (hr₂ l)
  have hx (l : Fin 3) (v) : (a l).point v 1 1 = (a l).point v 1 0 ∧
      (a l).point v (-1) = nextSigns 1 1 ((a l).point v 1) := by
    obtain ⟨τ, j, hj, hj'⟩ := (ha l).exists_isTube
    exact (hEl l).eq_nextSigns (σ := fun _ => 1) (ha l).hasEnds hj.card_eq hj'.length_eq.symm
      (har l) v
  have hpe (l : Fin 3) (s : ℤˣ) : (p l s).HasEnds (fun _ => (f l).toFun) (fun _ => s)
      (fun _ => circleRotation α l n) fun _ => circleNormal α l n :=
    MixedPiece.HasHalf.hasEnds_sheets (f := f l) (P := P l) (hp l s)
  replace har := fun l => (ha₀ l).symm ▸ har l
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  choose S' ρ hS' hρ hρ₄ hρ₀ using fun l => HasRingNumbers.exists_wordSum_eq (f := f l) (P := P l)
    (hR l) (hp l) (ha l) (hq l) (hδ l) (SliceTerm.signFlow (ht l) 0 δ) (hpr l) (har l) (hqr l)
    (hσ l) hU
  -- the double
  let ψ : ∀ (a : Bool ⊕ Fin 3) (e : DoubleEnd (Fin 3) a),
      (circleProductRoots α (doubleJoint (Fin 3) ⟨a, e⟩).1.1).Cover →
        DoubleSlices α (tubeEnd.symm.sumCongr (Equiv.refl _) a)
    | .inl _ => endInclusion α
    | .inr l => fun b => Sheets.mk (tubeEnd.symm b)
  obtain ⟨φ', j', h3, h4⟩ := hO.exists_isSum_half (p := doublePiece p₀ fun l => p l (-1)) (ψ := ψ)
    (by
      rintro (b | l)
      exacts [hp₀, hp l (-1)])
  let π (i : Fin 3 × Bool) (y : (circleProductRoots α i.1).Cover) : Sheets ℤˣ (endRoots α).Cover :=
    Sheets.mk (tubeEnd.symm i.2) (endInclusion α i.1 y)
  suffices H : ∃ (m : Fin 3 × Bool → ℕ) (p : List (Place X.toPiece)), (∀ q, 3 ≤ m q) ∧
      HasLetters (fun q z => k (w (z.1, π q z.2)))
        (fun q z => neckRadius (κ q.1 * z.1) * ((circleProductRoots α q.1).proj z.2).1 + 1) m p ∧
      number X p ≠ 0 by
    obtain ⟨m, p, hm, hp, h0⟩ := H
    exact ⟨_, p, fun _ => hm _,
      HasLetters.comp_equiv (e := (Equiv.refl (Fin 3)).prodCongr tubeEnd) hp, h0⟩
  refine PropertyP.exists_number_double_ne_zero (next := nextSigns 1 1) (k₀ := 1) h3 hW (π := π)
    (fun i => ?_) ⟨?_, fun z => ?_⟩ (fun _ _ => rfl) (fun _ _ => rfl) (fun a e y => ?_) hX hXc
    hp₀.places_eq (fun l => (hp l (-1)).places_eq) ?_ (fun l => hpe l (-1)) (fun l => hpe l 1) ha hq
    (fun l => (hEr l 1).1.isLoopSum) hδ (fun l => SliceTerm.signFlow (ht l) 0 δ) hpr₀
    (fun l => hpr l (-1)) (fun l => hpr l 1) har hqr hσ hU (fun l v => (hx l v).2)
    (fun l v => existsUnique_nextSigns (hx l v).1) (by decide) hp₀.card_eq hp₁ hS' hρ hρ₄ hρ₀
  · have h5 := isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ)
      (f := (endRoots α).liftFrame (endSlicesFrame n u)) (fun _ : ℤˣ => 1) (tubeEnd.symm i.2)
    simp only [Units.val_one, Int.cast_one, one_smul] at h5
    exact h5.comp (isFrameEmbedding_endInclusion α i.1)
  · rintro ⟨⟨l, b⟩, y⟩ ⟨⟨l', b'⟩, y'⟩ h
    obtain rfl : b = b' := tubeEnd.symm.injective (congrArg Sheets.index h)
    cases bijective_endInclusion.1 (a₁ := ⟨l, y⟩) (a₂ := ⟨l', y'⟩) (congrArg Sheets.proj h)
    rfl
  · obtain ⟨⟨l, y⟩, hy⟩ := bijective_endInclusion.2 (Sheets.proj z)
    exact ⟨⟨(l, tubeEnd (Sheets.index z)), y⟩,
      congrArg₂ Sheets.mk (tubeEnd.symm_apply_apply _) hy⟩
  · rw [h4]
    rcases a with b | l
    exacts [(hχ _ _).symm, (hχ' _ _ _).symm]
  · exact hp₀.hasEnds (fun l => by simpa using isFrameEmbedding_endInclusion α l)
      bijective_endInclusion (fun l y => by
        rw [Pi.one_apply, Units.val_one, Int.cast_one, one_smul]
        rfl) fun _ _ => rfl

end FurtherProofs.PropertyP
