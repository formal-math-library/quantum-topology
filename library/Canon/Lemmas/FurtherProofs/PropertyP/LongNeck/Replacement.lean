/-
A part of a twisted space is replaced by another one along a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision

/-!
# Replacement

A half is cut out of a twisted space and another half is put in its place.  The old space and the
new one are the same off the halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isUnion`: the union of two halves.
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_isPartOn`: the replacement.
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.isEmbedding_restrict`: the frame and the
  complex structure stay off the halves.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Identifications of framed manifolds are embeddings of open subsets. -/
theorem Piece.isPartOn_of_identification {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {j : OpenPartialHomeomorph X Y} (hj : IsFrameIdentification X.frame Y.frame j) {U : Set X}
    (hUo : IsOpen U) (hU : U ⊆ j.source) (hUg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hjg : ∀ (g : G), ∀ x ∈ U, j (g • x) = g • j x) : IsPartOn j U :=
  (isPartOn_iff_isPart_restrict (U := ⟨U, hUo⟩) (hU := hUg)).2
    (isEmbedding_of_identification hj (fun _ h => hU h) hjg).isPart

section

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {L R R' X X' Y : Piece G q}
  {i : OpenPartialHomeomorph L X} {k : OpenPartialHomeomorph R X} {s : L → ℝ} {s' : R → ℝ}
  {σ : X → ℝ} {T b : ℝ}

/-- The left half without the end of the neck is the space without a part of the right half. -/
theorem IsLongNeck.image_left (h : IsLongNeck G L.frame R.frame X.frame i k s s' σ T) (hb : 0 ≤ b)
    (hb' : b < 2 * T) : i '' {x | s x < 2 * T - b} = (k '' {x | s' x ≤ b})ᶜ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h1 : s x < 2 * T - b := hx
    have h2 : s' y ≤ b := hy
    have h3 := h.left.apply_eq x (by linarith)
    have h4 := h.right.apply_eq y (by linarith)
    rw [hyx] at h4
    linarith
  · intro hz
    by_cases h1 : σ z < T - b
    · have h2 : z ∈ i.target := by
        rw [h.left.target_eq]
        exact h1.trans_le (by linarith)
      have h3 := i.map_target h2
      rw [h.left.source_eq] at h3
      have h4 := h.left.apply_eq _ h3
      rw [i.right_inv h2] at h4
      exact ⟨i.symm z, show s (i.symm z) < _ by linarith, i.right_inv h2⟩
    · have h2 : z ∈ k.target := by
        rw [h.right.target_eq]
        show -σ z < T
        linarith
      have h3 := k.map_target h2
      rw [h.right.source_eq] at h3
      have h4 := h.right.apply_eq _ h3
      rw [k.right_inv h2] at h4
      exact absurd ⟨k.symm z, show s' (k.symm z) ≤ _ by linarith, k.right_inv h2⟩ hz

/-- The left half without the end of the neck as a part of the space. -/
theorem IsLongNeck.isPartOn (h : IsLongNeck G L.frame R.frame X.frame i k s s' σ T) (hb : 0 ≤ b) :
    Piece.IsPartOn i {x | s x < 2 * T - b} := by
  have h1 : ∀ x, s x < 2 * T - b → s x < 2 * T := fun x hx => hx.trans_le (by linarith)
  exact Piece.isPartOn_of_identification h.left.identification
    (isOpen_lt h.time_left.contMDiff.continuous continuous_const)
    (fun x hx => h.left.source_eq.superset (h1 x hx))
    (fun g x hx => (h.time_left.smul g x).trans_lt hx) fun g x hx => h.left.map_smul g x (h1 x hx)

/-- If two spaces have the same left half, then they are the same off the right halves. -/
theorem IsLongNeck.exists_isPartOn [Nonempty L]
    (h : IsLongNeck G L.frame R.frame X.frame i k s s' σ T) {i' : OpenPartialHomeomorph L X'}
    {k' : OpenPartialHomeomorph R' X'} {s'' : R' → ℝ} {σ' : X' → ℝ}
    (h' : IsLongNeck G L.frame R'.frame X'.frame i' k' s s'' σ' T) {F : X → Y}
    (hF : Piece.IsPart F) (hFs : Function.Surjective F) (hb : 0 ≤ b) (hb' : b < 2 * T) {φ : R → Y}
    (hφ : ∀ x, s' x ≤ b → F (k x) = φ x) :
    ∃ ι : Y → X', Piece.IsPartOn ι (φ '' {x | s' x ≤ b})ᶜ ∧
      ι '' (φ '' {x | s' x ≤ b})ᶜ = (k' '' {x | s'' x ≤ b})ᶜ ∧
      ∀ x, s x < 2 * T - b → ι (F (i x)) = i' x := by
  obtain ⟨r, hr, hr'⟩ :=
    ((Piece.isPartOn_univ.2 hF).comp (h.isPartOn hb) fun _ _ => trivial).exists_inverse
  have h1 : F ∘ i '' {x | s x < 2 * T - b} = (φ '' {x | s' x ≤ b})ᶜ := by
    rw [image_comp, h.image_left hb hb', image_compl_eq ⟨hF.injective, hFs⟩, image_image]
    exact congrArg _ (image_congr hφ)
  have h2 : r '' (φ '' {x | s' x ≤ b})ᶜ = {x | s x < 2 * T - b} := by
    rw [← h1]
    exact LeftInvOn.image_image hr'
  rw [h1] at hr
  refine ⟨i' ∘ r, (h'.isPartOn hb).comp hr (mapsTo_iff_image_subset.2 h2.subset), ?_, fun x hx =>
    congrArg i' (hr' x hx)⟩
  rw [image_comp, h2, h'.image_left hb hb']

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- Two halves have a union along a neck of any length. -/
theorem TwistedHalf.exists_isUnion [Nonempty N] (L : TwistedHalf f A c)
    (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X), L.IsUnion R X i k T := by
  obtain ⟨X, i, k, σ, h, h1, h2⟩ := exists_isNeckFamily (fun _ : Unit => L) (fun _ : Unit => R) hT
  exact ⟨X () (), i () (), k () (), hT, ⟨σ () (), h.isLongNeck () ()⟩, h.apply_eq () (),
    fun x hx => (h1 () () x hx).2, fun x hx => (h2 () () x hx).2⟩

/-- **Replacement**: the half `R` is cut out of `X` and `R'` is put in its place. -/
theorem TwistedHalf.IsComplement.exists_isPartOn [Nonempty N] {L : TwistedHalf f A c}
    {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace} {l : L.toPiece → X.toPiece}
    {φ : R.toPiece → X.toPiece} (hL : L.IsComplement l φ) {i : OpenPartialHomeomorph L.toPiece X'}
    {k : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ} (h : L.IsUnion R' X' i k T) :
    ∃ ι : X.toPiece → X'.toPiece, Piece.IsPartOn ι (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ ∧
      ι '' (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ = (k '' {x | R'.neckTime x ≤ 1 / 4})ᶜ ∧
      (∀ x, l x ∉ range φ → ι (l x) = i x) ∧
      ∀ t ∈ Ioo (1 / 4 : ℝ) (1 / 2), ∀ y, ι (φ (R.neck (t, y))) = k (R'.neck (t, y)) := by
  have hT := h.one_le
  obtain ⟨X₀, F, i₀, k₀, h₀, ⟨hF, hFs, -⟩, hFi, hFk⟩ := hL.exists_isUnion T hT
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ₀, hσ₀⟩ := h₀.exists_isLongNeck
  have : Nonempty L.toPiece := ⟨L.neck (1, Classical.arbitrary N)⟩
  obtain ⟨ι, h1, h2, h3⟩ := IsLongNeck.exists_isPartOn (X := X₀.toPiece) (X' := X'.toPiece) hσ₀ hσ
    hF hFs (b := 1 / 4) (by norm_num) (by linarith) fun x hx => hFk x (by linarith)
  refine ⟨ι, h1, h2, fun x hx => ?_, fun t ht y => ?_⟩
  · rw [← hFi x hx]
    exact h3 x ((hL.neckTime_eq x hx).trans_lt (by linarith))
  · have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 2 * T - t := by linarith [ht.2]
    have h4 := h₀.apply_neck (2 * T - t) y ht1 (by linarith)
    have h5 := h.apply_neck (2 * T - t) y ht1 (by linarith)
    rw [sub_sub_cancel] at h4 h5
    rw [← hFk _ ((R.isProductEnd.height (t, y) ht0).trans_lt ht.2), ← h4, ← h5]
    exact h3 _ ((L.isProductEnd.height (2 * T - t, y) ht1).trans_lt (by linarith [ht.1]))

/-- Off the half which is cut out the frame and the complex structure stay. -/
theorem TwistedHalf.IsComplement.isEmbedding_restrict {L : TwistedHalf f A c}
    {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace} {l : L.toPiece → X.toPiece}
    {φ : R.toPiece → X.toPiece} (hL : L.IsComplement l φ) {i : OpenPartialHomeomorph L.toPiece X'}
    {k : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ} (h : L.IsUnion R' X' i k T)
    {ι : X.toPiece → X'.toPiece} {V : Opens X.toPiece} (hι : Piece.IsPartOn ι V)
    (hιl : ∀ x, l x ∉ range φ → ι (l x) = i x) (hV : Disjoint (V : Set X.toPiece) (range φ)) :
    Piece.IsEmbedding (X := X.toPiece.restrict V fun g _ => hι.smul_mem g) (fun x : V => ι x) ∧
      ∀ x ∈ V, X'.complexField (ι x) = X.complexField x := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have h1 (x) (hx : x ∈ V) : ∃ y, l y = x ∧ y ∈ i.source ∧ l y ∉ range φ := by
    obtain ⟨y, rfl⟩ := hL.compl_subset (disjoint_left.1 hV hx)
    refine ⟨y, rfl, ?_, disjoint_left.1 hV hx⟩
    rw [hσ.left.source_eq]
    exact (hL.neckTime_eq y (disjoint_left.1 hV hx)).trans_lt (by linarith)
  refine ⟨⟨hι.isPart_restrict.injective, hι.isPart_restrict.contMDiff, hι.isPart_restrict.map_smul,
    fun a (x : V) => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl, hyi, hyφ⟩ := h1 x hx
    have h2 : ι ∘ l =ᶠ[𝓝 y] i := by
      filter_upwards [hL.isPart.contMDiff.continuous.continuousAt.eventually
        (V.2.mem_nhds hx)] with z hz using hιl z (disjoint_left.1 hV hz)
    have h3 := (hι.contMDiffAt hx).mdifferentiableAt (n := ∞) (by simp)
    have h4 := mfderiv_comp_apply y h3 ((hL.isPart.contMDiff y).mdifferentiableAt (by simp))
      (L.toPiece.frame a y)
    rw [h2.mfderiv_eq, hL.mfderiv_frame a y hyφ] at h4
    refine (congrArg (fun B => B (X.frame a (l y))) (Piece.mfderiv_restrict (x := ⟨l y, hx⟩)
      h3)).trans (h4.symm.trans ?_)
    exact (hσ.left.identification.mfderiv_eq y hyi a).trans
      (congrArg (fun z => (X'.frame a z : EuclideanSpace ℝ (Fin 4))) (hιl y hyφ).symm)
  · obtain ⟨y, rfl, hyi, hyφ⟩ := h1 x hx
    rw [hιl y hyφ, h.complexField_left y hyi, hL.complexField_eq y hyφ]

end FurtherProofs.PropertyP
