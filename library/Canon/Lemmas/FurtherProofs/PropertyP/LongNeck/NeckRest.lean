/-
Twisted spaces without a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedExcision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ComplementNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ManyNecks

/-!
# Twisted spaces without a neck

A neck is taken out of a twisted space.  The rest is a half, and a chain of tubes may be put in the
place of the neck.  The number of solutions on the new space is that of the old one, up to a sign
which does not depend on the chain.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsRest`: the rest of a twisted space.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isRest`: necks may be taken out.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_number_rest`: a chain in the place of the
  neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_places`: surfaces off the neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : N) → TangentSpace J y} {B₀ : N → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : N → ℍ[ℝ]}

variable (f₁ A c) in
/-- The half `O` is the twisted space `X` without the neck with the coordinates `Ψ`: up to the frame
`X` is the union of `O` and a tube with the slices `φ` at its ends.  The map `g` is the inclusion of
`O` off its neck, and the numbers of `X` and of the union differ by the sign `ε`. -/
def TwistedHalf.IsRest (O : TwistedHalf e₀ B₀ b₀) (φ : ℤˣ → Q → N) (X : TwistedSpace)
    (Ψ : ℝ × Q → X.toPiece) (g : O.toPiece → X.toPiece) (ε : ℤˣ) : Prop :=
  ∃ (R : TwistedHalf (fun i y => -e₀ i y) (fun y => -B₀ y) b₀) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × Q) R.toPiece) (X' : TwistedSpace)
    (i : OpenPartialHomeomorph O.toPiece X') (k : OpenPartialHomeomorph R.toPiece X')
    (F : X'.toPiece → X.toPiece), R.IsTube f₁ A c φ τ j ∧ O.IsUnion R X' i k 1 ∧
      (Piece.IsPart F ∧ Surjective F ∧ ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
        number X l' = ε * number X' l) ∧ (range Ψ)ᶜ ⊆ g '' {x | O.neckTime x < 1 / 2} ∧
      (∀ x, O.neckTime x < 1 / 2 → F (i x) = g x) ∧ ∀ t y, |t| < 2 → F (k (j (t, y))) = Ψ (t, y)

/-- The rest of a space, off its neck, is a part of the space. -/
theorem TwistedHalf.IsRest.isPartOn {O : TwistedHalf e₀ B₀ b₀} {φ : ℤˣ → Q → N} {X : TwistedSpace}
    {Ψ : ℝ × Q → X.toPiece} {g : O.toPiece → X.toPiece} {ε : ℤˣ} (h : O.IsRest f₁ A c φ X Ψ g ε) :
    Piece.IsPartOn g {x | O.neckTime x < 1 / 2} := by
  obtain ⟨R, τ, j, X', i, k, F, -, hX', ⟨hF, -, -⟩, -, hFg, -⟩ := h
  obtain ⟨σ, hσ⟩ := hX'.exists_isLongNeck
  have h1 := (IsLongNeck.isPartOn (L := O.toPiece) (X := X'.toPiece) hσ (le_refl 0)).mono
    (isOpen_lt O.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun g x hx => (O.isNeckTimeFunction.smul g x).trans_lt hx)
    fun x (hx : O.neckTime x < 1 / 2) => show O.neckTime x < 2 * 1 - 0 by linarith
  exact ((Piece.isPartOn_univ.2 hF).comp h1 (mapsTo_univ _ _)).congr fun x hx => (hFg x hx).symm

/-- **Surfaces off the neck** lie in the rest of the space. -/
theorem TwistedHalf.IsRest.exists_places {O : TwistedHalf e₀ B₀ b₀} {φ : ℤˣ → Q → N}
    {X : TwistedSpace} {Ψ : ℝ × Q → X.toPiece} {g : O.toPiece → X.toPiece} {ε : ℤˣ}
    (h : O.IsRest f₁ A c φ X Ψ g ε) {l : List (Place X.toPiece)}
    (hl : ∀ p ∈ l, Disjoint p.zeros (range Ψ)) :
    ∃ (l' : List (Place O.toPiece)) (l₁ : List (Place X.toPiece)),
      (∀ p ∈ l', p.region ⊆ {x | O.neckTime x < 1 / 2}) ∧ List.Forall₂ (Place.IsImage g) l' l₁ ∧
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ := by
  have h1 := h.isPartOn
  obtain ⟨R, τ, j, X', i, k, F, -, -, -, h2, -⟩ := h
  exact h1.exists_places fun p hp x hx => h2 (disjoint_left.1 (hl p hp) hx)

section Chain

variable {ι S : Type} {N : ι → Type} [∀ a, TopologicalSpace (N a)] [∀ a, ChartedSpace H' (N a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (N a)] {m : ι → ℕ} [TopologicalSpace S] [ChartedSpace H' S]
  [MulAction (Fin 2 → ℤˣ) S] {f : ∀ a, Fin 3 → (y : N a) → TangentSpace J y}
  {u u' : Fin 3 → (y : S) → TangentSpace J y} {U U' : S → Matrix (Fin 4) (Fin 4) ℝ} {v : S → ℍ[ℝ]}
  {P : Option (Σ a, Fin (m a)) → Type} [∀ a, TopologicalSpace (P a)] [∀ a, ChartedSpace H' (P a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (P a)] {e : ∀ a, Fin 3 → (y : P a) → TangentSpace J y}
  {B : ∀ a, P a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, P a → ℍ[ℝ]}
  {P' : (Σ a, Fin (m a + 1)) → Type} [∀ r, TopologicalSpace (P' r)] [∀ r, ChartedSpace H' (P' r)]
  [∀ r, MulAction (Fin 2 → ℤˣ) (P' r)] {e' : ∀ r, Fin 3 → (y : P' r) → TangentSpace J y}
  {B' : ∀ r, P' r → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ r, P' r → ℍ[ℝ]}
  {L : TwistedHalf u U v} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, P a → S}
  {jL : ∀ a, (M a).toPiece → L.toPiece}
  {R : TwistedHalf u' U' v} {M' : ∀ r, TwistedHalf (e' r) (B' r) (b' r)} {φ' : ∀ r, P' r → S}
  {jR : ∀ r, (M' r).toPiece → R.toPiece} {π : ∀ a, N a → Q}
  {χ : ∀ a, ℤˣ → N a.1 → P (some a)} {τ : ∀ a, (M (some a)).toPiece → ℝ}
  {w : ∀ a, OpenPartialHomeomorph (ℝ × N a.1) (M (some a)).toPiece}
  {χ' : ∀ r, ℤˣ → N r.1 → P' r} {τ' : ∀ r, (M' r).toPiece → ℝ}
  {w' : ∀ r, OpenPartialHomeomorph (ℝ × N r.1) (M' r).toPiece} {φ₁ : ℤˣ → Q → P none}
  {X Z : TwistedSpace} {Ψ : ℝ × Q → X.toPiece} {g : (M none).toPiece → X.toPiece} {ε : ℤˣ}
  {i : OpenPartialHomeomorph L.toPiece Z} {k : OpenPartialHomeomorph R.toPiece Z} {T : ℝ}

/-- **A chain of tubes in the place of a neck.**  The union `Z` consists of the rest of the space
`X` and of chains of tubes. -/
theorem TwistedHalf.IsSum.exists_number_rest [Finite ι] [Nonempty (P none)] (hL : L.IsSum M φ jL)
    (hR : R.IsSum M' φ' jR) (hπ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (f a) f₁ (π a))
    (hπb : Bijective fun p : Σ a, N a => π p.1 p.2)
    (hw : ∀ a, (M (some a)).IsTube (f a.1) (fun y => A (π a.1 y)) (fun y => c (π a.1 y)) (χ a) (τ a)
      (w a))
    (hw' : ∀ r, (M' r).IsTube (f r.1) (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) (χ' r) (τ' r)
      (w' r))
    (h1 : ∀ a y, φ' ⟨a, 0⟩ (χ' _ 1 y) = φ none (φ₁ 1 (π a y)))
    (h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ (χ' _ (-1) y) = φ none (φ₁ (-1) (π a y)))
    (h3 : ∀ a p y, φ' ⟨a, p.castSucc⟩ (χ' _ (-1) y) = φ (some ⟨a, p⟩) (χ _ 1 y))
    (h4 : ∀ a p y, φ' ⟨a, p.succ⟩ (χ' _ 1 y) = φ (some ⟨a, p⟩) (χ _ (-1) y))
    (hX : X.IsConnected) (h : (M none).IsRest f₁ A c φ₁ X Ψ g ε) (hZ : L.IsUnion R Z i k T) :
    Z.IsConnected ∧ ∃ F : Z.toPiece → X.toPiece, Piece.IsPart F ∧ Surjective F ∧
      (∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
        number X l' = ε * number Z l) ∧
      (∀ x, (M none).neckTime x < 1 / 2 → F (i (jL none x)) = g x) ∧
      ∀ a t y, |t| < T + 3 → F (i (jL (some a) (w a (t, y)))) =
        Ψ (2 / (2 * m a.1 * (T + 2) + 1) *
          (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), π a.1 y) := by
  obtain ⟨R₁, τ₁, j₁, X', i₁, k₁, F₁, hR₁, hX', ⟨hF₁, hF₁s, hF₁n⟩, -, hF₁g, hF₁Ψ⟩ := h
  obtain ⟨F, hF, hFs, hFn, hF1, hF2⟩ :=
    hL.exists_number_chain hR hπ hπb hw hw' hR₁ h1 h2 h3 h4 hX' hZ
  have hZc : Z.IsConnected := (hF.isConnected_iff hFs).2 ((hF₁.isConnected_iff hF₁s).2 hX)
  refine ⟨hZc, F₁ ∘ F, hF₁.comp hF, hF₁s.comp hFs, fun l l' hl hll' => ?_, fun x hx => ?_,
    fun a t y ht => ?_⟩
  · have h5 : List.Forall₂ (Place.IsImage F) l (l.map (Place.map hF)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
    rw [hF₁n _ _ ((IsSeparated.of_isImage hF h5).1 hl)
      (List.forall₂_map_left_iff.2 (hll'.imp fun _ _ hp => hp.of_comp hF)), hFn hZc _ _ hl h5]
  · exact (congrArg F₁ (hF1 x hx)).trans (hF₁g x hx)
  · refine (congrArg F₁ (hF2 a t y ht)).trans (hF₁Ψ _ _ ?_)
    have h5 := abs_chainTime_odd_add_le a.2 hZ.one_le ht
    have h6 : 0 ≤ 2 * m a.1 * (T + 2) := by
      have := hZ.one_le
      positivity
    rw [abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith

end Chain

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ Q] [J.Boundaryless] [CompactSpace Q] [T2Space Q]
  [Nonempty Q]

/-- **A neck is taken out** of a twisted space.  It is a product after a change of the frame. -/
theorem IsProductPart.exists_isRest (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f₁ univ) (ht : IsTwist f₁ pairTwist) {X Y : TwistedSpace}
    (hX : X.IsConnected) {i₁ : X.toPiece → Y.toPiece} (hi : Piece.IsPart i₁) (his : Surjective i₁)
    {K₁ : Set X} (hK₁ : IsCompact K₁)
    (hiK : ∀ x ∉ K₁, ∀ m, mfderiv (𝓡 4) (𝓡 4) i₁ x (X.frame m x) = Y.frame m (i₁ x))
    {Ψ : ℝ × Q → X.toPiece} {τ₁ : Y → ℝ} {j₁ : OpenPartialHomeomorph (ℝ × Q) Y}
    (hj₁ : IsProductPart (Fin 2 → ℤˣ) f₁ Y.frame (Ioo (-12) 12) τ₁ A j₁)
    (hjΨ : ∀ p, j₁ p = i₁ (Ψ p))
    (hc : ∀ t ∈ Ioo (-12) 12, ∀ y, Y.complexField (j₁ (t, y)) = c y) :
    ∃ (O : TwistedHalf (sheetsFrame id f₁) (lineEndTurn A) fun y => c (Sheets.proj y))
      (g : O.toPiece → X.toPiece) (ε : ℤˣ), O.IsRest f₁ A c Sheets.mk X Ψ g ε := by
  have h0 : (0 : ℝ) ∈ Ioo (-12 : ℝ) 12 := by norm_num
  have hcY : (fun y => Y.complexField (j₁ (0, y))) = c := funext fun y => hc 0 h0 y
  have hc1 : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c := hcY ▸ Y.isComplexField.contMDiff.comp fun y =>
    (hj₁.contMDiffAt (p := (0, y)) h0).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hc2 : ∀ y, c y * c y = -1 := fun y => hc 0 h0 y ▸ Y.isComplexField.mul_self _
  have hc3 : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y := fun g y => by
    rw [← hc 0 h0, ← hc 0 h0, hj₁.smul g 0 y h0, Y.isComplexField.smul]
  obtain ⟨R, τ, j, hR⟩ := TwistedHalf.exists_isLine hE hf ht hj₁.contMDiff_turn hj₁.turn_mem
    (fun g y => hj₁.turn_smul Y.isLocalFrameOn Y.isTwist ht g h0 y) hc1 hc2 hc3
  have hR' : R.IsTube f₁ A c Sheets.mk τ j :=
    ⟨hR.isProductPart, hR.card_eq, hR.neckTime_eq, fun s t y _ => hR.neck_mk s t y,
      hR.complexField_eq⟩
  obtain ⟨O, l, hO⟩ := hR'.exists_isComplement hj₁ isOpen_Ioo hc Subset.rfl
  obtain ⟨X', F, i, k, hU, ⟨hF, hFs, -, K, hK, hFK⟩, hFi, hFk⟩ := hO.exists_isUnion 1 le_rfl
  have : Nonempty X.toPiece := ⟨Ψ (0, Classical.arbitrary Q)⟩
  obtain ⟨G, hG, hGi, hiG⟩ := hi.exists_symm his
  have hY := (hi.isConnected_iff his).1 hX
  obtain ⟨ε₁, h1⟩ := isInvariant_number.part hX hi his ⟨_, hK₁, fun x hx => ⟨1, one_mem _, fun m =>
    (hiK x hx m).trans (by simp [Matrix.one_apply]; rfl)⟩⟩
  obtain ⟨ε₂, h2⟩ := isInvariant_number.part ((hF.isConnected_iff hFs).2 hY) hF hFs ⟨K, hK,
    fun x hx => ⟨1, one_mem _, fun m => (hFK x hx m).trans (by simp [Matrix.one_apply]; rfl)⟩⟩
  refine ⟨O, fun x => G (F (i x)), ε₁ * ε₂, R, τ, j, X', i, k, G ∘ F, hR', hU,
    ⟨hG.comp hF, hGi.surjective.comp hFs, fun a a' ha haa' => ?_⟩, fun x hx => ?_, fun x _ => rfl,
    fun t y ht => ?_⟩
  · have h3 : List.Forall₂ (Place.IsImage i₁) a' (a'.map (Place.map hi)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hi)
    have h4 : List.Forall₂ (Place.IsImage F) a (a'.map (Place.map hi)) := by
      refine List.forall₂_map_right_iff.2 (haa'.imp fun p p' hp => ?_)
      have h4 := p'.isImage_map hi
      refine ⟨h4.region_eq.trans ?_, fun x hx => ?_⟩
      · rw [hp.region_eq, image_image]
        exact image_congr fun x _ => hiG (F x)
      · refine Eq.trans ?_ (hp.apply_eq x hx)
        refine Eq.trans ?_ (h4.apply_eq _ (hp.region_eq.superset ⟨x, hx, rfl⟩))
        exact congrArg (p'.map hi).toFun (hiG (F x)).symm
    have h5 := (h1 _ _ ((IsSeparated.of_isImage (hG.comp hF) haa').1 ha) h3).symm.trans
      (h2 _ _ ha h4)
    rw [Units.val_mul, mul_assoc, ← h5, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  · have h3 : i₁ x ∉ range fun x => j₁ (3 * tubeTime ((j.symm x).1 / 3), (j.symm x).2) := by
      rintro ⟨y, hy⟩
      exact hx ⟨_, hi.injective ((hjΨ _).symm.trans hy)⟩
    obtain ⟨y, hy⟩ := hO.compl_subset h3
    refine ⟨y, (hO.neckTime_eq y (hy ▸ h3)).trans_lt (by norm_num), ?_⟩
    exact (congrArg G ((hFi y (hy ▸ h3)).trans hy)).trans (hGi x)
  · have h3 : |t / 3| ≤ 3 := by
      rw [abs_div, abs_of_pos (three_pos (α := ℝ))]
      linarith
    have h4 : R.neckTime (j (t, y)) < 1 / 2 := by
      rw [hR'.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
      linarith
    have h5 := hFk _ h4
    rw [hR'.symm_coord, tubeTime_eq_self h3, mul_div_cancel₀ t three_ne_zero] at h5
    exact (congrArg G (h5.trans (hjΨ _))).trans (hGi _)

/-- **A neck is taken out** of a twisted space. -/
theorem TwistedSpace.exists_isRest (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f₁ univ) (ht : IsTwist f₁ pairTwist) {X : TwistedSpace}
    (hX : X.IsConnected) {Ψ : ℝ × Q → X.toPiece}
    (hΨ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Ψ) (hpos : ∀ p : ℝ × Q, 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Ψ p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Ψ p (cylinderFrame f₁ i p))).det) :
    ∃ (A : Q → Matrix (Fin 4) (Fin 4) ℝ) (c : Q → ℍ[ℝ])
      (O : TwistedHalf (sheetsFrame id f₁) (lineEndTurn A) fun y => c (Sheets.proj y))
      (g : O.toPiece → X.toPiece) (ε : ℤˣ),
      ((∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k) ∧
        (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
        ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) ∧
      (ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c ∧ (∀ y, c y * c y = -1) ∧
        ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y) ∧
      O.IsRest f₁ A c Sheets.mk X Ψ g ε := by
  obtain ⟨Y, i₁, -, hi, his, hiK, τ₁, A, j₁, hj₁, hjΨ, hc⟩ :=
    X.exists_isProductPart_frame hΨ hf ht hpos 12
  obtain ⟨O, g, ε, hO⟩ := hj₁.exists_isRest hE hf ht hX hi his (hΨ.isCompact_image _ _) hiK hjΨ
    fun t ht y => hc t (Ioo_subset_Icc_self ht) y
  have h1 : ContMDiff J (𝓡 4) ∞ fun y => Ψ (0, y) :=
    (contMDiffOn_univ.1 (hΨ.contMDiffOn.mono fun _ _ => trivial)).comp
      (contMDiff_const.prodMk contMDiff_id)
  exact ⟨A, fun y => X.complexField (Ψ (0, y)), O, g, ε, ⟨hj₁.contMDiff_turn, hj₁.turn_mem,
    fun g y => hj₁.turn_smul Y.isLocalFrameOn Y.isTwist ht g
      (by norm_num : (0 : ℝ) ∈ Ioo (-12 : ℝ) 12) y⟩,
    ⟨X.isComplexField.contMDiff.comp h1, fun y => X.isComplexField.mul_self _, fun g y =>
      (congrArg X.complexField (hΨ.smul g 0 y trivial)).trans (X.isComplexField.smul g _)⟩, hO⟩

end FurtherProofs.PropertyP
