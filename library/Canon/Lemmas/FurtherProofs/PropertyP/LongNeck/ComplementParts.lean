/-
Parts of the rest of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClopenParts
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap

/-!
# Parts of the rest of a twisted space

A half without torus ends is cut out of a twisted space, and the rest of the space falls into parts.
Then the other half is the disjoint union of halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_isSum`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {S E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S]
  [MulAction (Fin 2 → ℤˣ) S] {f f' : Fin 3 → (y : S) → TangentSpace J y}
  {A A' : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]}

/-- **The rest of a twisted space falls into parts** if the space without the half which is cut out
is the disjoint union of the open sets `V a`. -/
theorem TwistedHalf.IsComplement.exists_isSum {L : TwistedHalf f A c} {R : TwistedHalf f' A' c}
    {X : TwistedSpace} {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece}
    (hL : L.IsComplement l φ) {α : Type*} {K : α → Type} [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] [∀ a, Nonempty (K a)]
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {χ : ∀ a, K a → S}
    (hχ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e a) f (χ a))
    (hχs : ∀ y, ∃ a z, χ a z = y) {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
    (hB : ∀ a y, A (χ a y) = B a y) (hb : ∀ a y, c (χ a y) = b a y) {V : α → Set X.toPiece}
    (hV : ∀ a, IsOpen (V a)) (hVG : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ V a, g • x ∈ V a)
    (hVe : ∀ x ∉ φ '' {x | R.neckTime x ≤ 1 / 4}, ∃! a, x ∈ V a)
    (hχV : ∀ a, ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, φ (R.neck (t, χ a y)) ∈ V a) :
    ∃ (M : ∀ a, TwistedHalf (e a) (B a) (b a)) (j : ∀ a, (M a).toPiece → L.toPiece)
      (X' : TwistedSpace) (F : X'.toPiece → X.toPiece) (i : OpenPartialHomeomorph L.toPiece X')
      (k : OpenPartialHomeomorph R.toPiece X'), L.IsSum M χ j ∧ L.IsUnion R X' i k 1 ∧
      (Piece.IsPart F ∧ Surjective F ∧ ∃ K, IsCompact K ∧
        ∀ x ∉ K, ∀ i, mfderiv (𝓡 4) (𝓡 4) F x (X'.frame i x) = X.frame i (F x)) ∧
      (∀ x, l x ∉ range φ → F (i x) = l x) ∧ (∀ x, R.neckTime x < 1 / 2 → F (k x) = φ x) ∧
      ∀ a x, (M a).neckTime x < 7 / 4 → F (i (j a x)) ∈ V a := by
  obtain ⟨X', F, i, k, hX', ⟨hF, hFs, -, hFK⟩, hFi, hFk⟩ := hL.exists_isUnion 1 le_rfl
  obtain ⟨σ, hσ⟩ := hX'.exists_isLongNeck
  have hLc : Continuous L.neckTime := L.isNeckTimeFunction.contMDiff.continuous
  have hi (x) : x ∈ i.source ↔ L.neckTime x < 2 * 1 := hσ.left.mem_source_iff
  -- the points of the neck
  have h1 : ∀ t ∈ Ioo (3 / 2 : ℝ) (7 / 4), ∀ a y, F (i (L.neck (t, χ a y))) ∈ V a :=
    fun t ht a y => by
      rw [hX'.apply_neck t _ (by linarith [ht.1]) (by linarith [ht.2]), hFk _ (by
        rw [R.isProductEnd.height _ (show (0 : ℝ) < 2 * 1 - t by linarith [ht.2])]
        linarith [ht.1])]
      exact hχV a _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ y
  have h2 : ∀ x, L.neckTime x < 7 / 4 → F (i x) ∉ φ '' {x | R.neckTime x ≤ 1 / 4} := by
    rintro x hx ⟨z, hz, hzx⟩
    have hz' : R.neckTime z ≤ 1 / 4 := hz
    rw [← hFk z (by linarith)] at hzx
    obtain ⟨t, ht, y, rfl, rfl⟩ := hX'.exists_neck_eq (by linarith) (by linarith)
      (hF.injective hzx).symm
    rw [L.isProductEnd.height (t, y) ht.1] at hx
    rw [R.isProductEnd.height (2 * 1 - t, y) (by linarith [ht.2])] at hz'
    linarith
  -- the parts
  let U (a : α) : Set L.toPiece := {x | L.neckTime x < 7 / 4 ∧ F (i x) ∈ V a} ∪
    L.neck '' (Ioi (3 / 2) ×ˢ range (χ a))
  have h3 : ∀ a, ∀ x ∈ U a, L.neckTime x < 7 / 4 → F (i x) ∈ V a := by
    rintro a x (hx | ⟨⟨t, -⟩, ⟨ht, y, rfl⟩, rfl⟩) hx'
    · exact hx.2
    · have ht' : (3 / 2 : ℝ) < t := ht
      rw [L.isProductEnd.height (t, χ a y) (by linarith)] at hx'
      exact h1 t ⟨ht', hx'⟩ a y
  have hχi : ∀ {a a' y y'}, χ a y = χ a' y' → a = a' := fun {a a' y y'} h => by
    have h4 := h1 (13 / 8) (by norm_num) a y
    refine (hVe _ (h2 _ ?_)).unique h4 (h ▸ h1 (13 / 8) (by norm_num) a' y')
    rw [L.isProductEnd.height (13 / 8, χ a y) (by norm_num)]
    norm_num
  have hUo : ∀ a, IsOpen (U a) := fun a => by
    refine .union ?_ (L.neck.isOpen_image_of_subset_source (isOpen_Ioi.prod
      (hχ a).isLocalDiffeomorph.isOpenMap.isOpen_range) ?_)
    · have h4 := (i.continuousOn.mono fun x hx => (hi x).2 (lt_of_lt_of_le
        (show L.neckTime x < 7 / 4 from hx) (by norm_num))).isOpen_inter_preimage
        (isOpen_lt hLc continuous_const) ((hV a).preimage hF.contMDiff.continuous)
      exact h4
    · rintro ⟨t, y⟩ ⟨ht, -⟩
      exact L.isProductEnd.isProductPart.mem_source (show (0 : ℝ) < t by
        linarith [show (3 / 2 : ℝ) < t from ht])
  have hUe : ∀ x, ∃! a, x ∈ U a := fun x => by
    by_cases hx : L.neckTime x < 7 / 4
    · obtain ⟨a, ha, ha'⟩ := hVe _ (h2 x hx)
      exact ⟨a, .inl ⟨hx, ha⟩, fun a' hxa => ha' a' (h3 a' x hxa hx)⟩
    · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x
        (show 0 < L.neckTime x by linarith [not_lt.1 hx])
      obtain ⟨a, z, rfl⟩ := hχs y
      refine ⟨a, .inr ⟨(L.neckTime x, χ a z), ⟨show 3 / 2 < L.neckTime x by linarith [not_lt.1 hx],
        z, rfl⟩, hy⟩, ?_⟩
      rintro a' (h4 | ⟨⟨t, -⟩, ⟨ht, z', rfl⟩, rfl⟩)
      · exact (hx h4.1).elim
      · have ht' : (3 / 2 : ℝ) < t := ht
        have h5 := L.neck.injOn (L.isProductEnd.isProductPart.mem_source (p := (_, χ a z))
          (show (0 : ℝ) < _ by linarith [not_lt.1 hx])) (L.isProductEnd.isProductPart.mem_source
            (p := (t, χ a' z')) (show (0 : ℝ) < t by linarith)) hy
        exact hχi (Prod.ext_iff.1 h5).2.symm
  have hUG : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ U a, g • x ∈ U a := by
    rintro a g x (hx | ⟨⟨t, -⟩, ⟨ht, y, rfl⟩, rfl⟩)
    · refine .inl ⟨(L.isNeckTimeFunction.smul g x).trans_lt hx.1, ?_⟩
      have h4 : F (i (g • x)) = g • F (i x) := (congrArg F (hσ.left.map_smul g x
        (by linarith [hx.1]))).trans (hF.map_smul g _)
      exact h4 ▸ hVG a g _ hx.2
    · have ht' : (3 / 2 : ℝ) < t := ht
      refine .inr ⟨(t, χ a (g • y)), ⟨ht, _, rfl⟩, ?_⟩
      rw [(hχ a).map_smul]
      exact L.isProductEnd.smul g t _ (by linarith)
  have hUc : ∀ a, IsClopen (U a) := fun a => by
    refine ⟨⟨?_⟩, hUo a⟩
    have h4 : (U a)ᶜ = ⋃ (a') (_ : a' ≠ a), U a' := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      obtain ⟨a', h4, h5⟩ := hUe x
      exact ⟨fun h => ⟨a', fun h6 => h (h6 ▸ h4), h4⟩, fun ⟨a₁, h6, h7⟩ h8 =>
        h6 ((h5 _ h7).trans (h5 _ h8).symm)⟩
    rw [h4]
    exact isOpen_iUnion fun a' => isOpen_iUnion fun _ => hUo a'
  obtain ⟨M, j, hM, hjU⟩ := L.exists_isSum_of_isOpen hχ hχs hB hb hUo hUG hUe fun a y => by
    have h4 : IsPreconnected (L.neck '' (Ioi 0 ×ˢ {χ a y})) :=
      ((isPreconnected_Ioi.prod isPreconnected_singleton).image _
        (L.isProductEnd.contMDiffOn.continuousOn.mono (by
          rw [L.isProductEnd.source_eq]
          exact prod_mono_right (subset_univ _))))
    have h5 (t : ℝ) (ht : 0 < t) : L.neck (t, χ a y) ∈ L.neck '' (Ioi 0 ×ˢ {χ a y}) :=
      mem_image_of_mem _ ⟨ht, rfl⟩
    exact h4.subset_isClopen (hUc a) ⟨L.neck (2, χ a y), h5 2 two_pos,
      .inr ⟨(2, χ a y), ⟨show (3 / 2 : ℝ) < 2 by norm_num, y, rfl⟩, rfl⟩⟩ (h5 1 one_pos)
  exact ⟨M, j, X', F, i, k, hM, hX', ⟨hF, hFs, hFK⟩, hFi, hFk, fun a x hx =>
    h3 a _ (hjU a ▸ mem_range_self x) ((hM.neckTime_eq a x).trans_lt hx)⟩

end FurtherProofs.PropertyP
