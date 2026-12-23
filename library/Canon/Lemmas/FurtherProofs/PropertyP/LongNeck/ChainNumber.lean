/-
The number of solutions on spaces with chains of tubes in their necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StretchLaw
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Chain
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StretchMap

/-!
# Numbers for chains of tubes

The number of solutions on a union of two halves does not depend on the length of the neck.  The
same holds if the neck is cut into a chain of tubes, and all of them are made longer.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_number_eq`: the length of a neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_number_chain`: chains of tubes.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Length

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T r : ℝ}
  {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R.toPiece X'} {T' : ℝ}

/-- **The length of a neck does not matter** for the number of solutions. -/
theorem IsUnion.exists_number_eq (h : L.IsUnion R X i k T) (h' : L.IsUnion R X' i' k' T')
    (hr : r < 1) : ∃ φ : X.toPiece → X'.toPiece, Piece.IsPart φ ∧ Surjective φ ∧
      (X.IsConnected → ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage φ) l l' →
        number X' l' = number X l) ∧
      (∀ z, L.neckTime z < r → φ (i z) = i' z) ∧ ∀ z, R.neckTime z < r → φ (k z) = k' z := by
  obtain ⟨φ, e', K, ⟨hφ, he', ht'⟩, ⟨hK, hKe⟩, hP, hc, hi, hk⟩ := h.exists_isFrameDiffeo h' hr
  have h1 : ∀ x, frameMatrix he' X.frame x = (frameMatrix X.isLocalFrameOn e' x)⁻¹ := fun x =>
    (Matrix.inv_eq_right_inv (frameMatrix_mul_symm X.isLocalFrameOn he' x)).symm
  have h2 : ∀ x m, mfderiv (𝓡 4) (𝓡 4) φ x (X.frame m x) =
      ∑ j, frameMatrix he' X.frame x m j • X'.frame j (φ x) := fun x m => by
    conv_lhs => rw [← sum_frameMatrix_smul he' X.frame m x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hφ.mfderiv_eq]
  have h3 : Piece.IsPart (X := X.toPiece) (Y := X'.toPiece) φ :=
    ⟨φ.injective, φ.contMDiff, hφ.map_smul, fun x => ⟨_, h1 x ▸ (hP x).inv.det_pos, h2 x⟩⟩
  refine ⟨φ, h3, φ.surjective, fun hX l l' hl hll' => ?_, hi, hk⟩
  refine h3.number_eq hX φ.surjective ⟨K, hK, fun x hx m => ?_⟩
    (fun x => ⟨_, h1 x ▸ (hP x).inv, h2 x⟩) hc hl hll'
  exact (congrArg (mfderiv (𝓡 4) (𝓡 4) φ x) (hKe x hx m)).symm.trans (hφ.mfderiv_eq x m)

end Length

variable {Q E' H' ι : Type} {N : ι → Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [∀ a, TopologicalSpace (N a)]
  [∀ a, ChartedSpace H' (N a)] [∀ a, MulAction (Fin 2 → ℤˣ) (N a)] [TopologicalSpace Q]
  [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) Q] {f : ∀ a, Fin 3 → (y : N a) → TangentSpace J y}
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {m : ι → ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace H' S] [MulAction (Fin 2 → ℤˣ) S]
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
  {w' : ∀ r, OpenPartialHomeomorph (ℝ × N r.1) (M' r).toPiece}
  {R₁ : TwistedHalf (fun i y => -e none i y) (fun y => -B none y) (b none)} {φ₁ : ℤˣ → Q → P none}
  {τ₁ : R₁.toPiece → ℝ} {j₁ : OpenPartialHomeomorph (ℝ × Q) R₁.toPiece}
  {X Z : TwistedSpace} {i₁ : OpenPartialHomeomorph (M none).toPiece X}
  {k₁ : OpenPartialHomeomorph R₁.toPiece X} {i : OpenPartialHomeomorph L.toPiece Z}
  {k : OpenPartialHomeomorph R.toPiece Z} {T T' : ℝ}

/-- **The number of solutions on a space with chains of tubes.**  In the union `Z` the neck `a` is a
chain of `2 m a + 1` tubes, which are in turn parts of `R` and of `L`.  In the union `X` it is one
tube. -/
theorem IsSum.exists_number_chain [Finite ι] [Nonempty (P none)] (hL : L.IsSum M φ jL)
    (hR : R.IsSum M' φ' jR) (hπ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (f a) f₁ (π a))
    (hπb : Bijective fun p : Σ a, N a => π p.1 p.2)
    (hw : ∀ a, (M (some a)).IsTube (f a.1) (fun y => A (π a.1 y)) (fun y => c (π a.1 y)) (χ a) (τ a)
      (w a))
    (hw' : ∀ r, (M' r).IsTube (f r.1) (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) (χ' r) (τ' r)
      (w' r))
    (hR₁ : R₁.IsTube f₁ A c φ₁ τ₁ j₁)
    (h1 : ∀ a y, φ' ⟨a, 0⟩ (χ' _ 1 y) = φ none (φ₁ 1 (π a y)))
    (h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ (χ' _ (-1) y) = φ none (φ₁ (-1) (π a y)))
    (h3 : ∀ a p y, φ' ⟨a, p.castSucc⟩ (χ' _ (-1) y) = φ (some ⟨a, p⟩) (χ _ 1 y))
    (h4 : ∀ a p y, φ' ⟨a, p.succ⟩ (χ' _ 1 y) = φ (some ⟨a, p⟩) (χ _ (-1) y))
    (hX : (M none).IsUnion R₁ X i₁ k₁ T') (hZ : L.IsUnion R Z i k T) :
    ∃ F : Z.toPiece → X.toPiece, Piece.IsPart F ∧ Surjective F ∧
      (Z.IsConnected → ∀ l l', IsSeparated l → List.Forall₂ (Place.IsImage F) l l' →
        number X l' = number Z l) ∧
      (∀ x, (M none).neckTime x < 1 / 2 → F (i (jL none x)) = i₁ x) ∧
      ∀ a t y, |t| < T + 3 → F (i (jL (some a) (w a (t, y)))) =
        k₁ (j₁ (2 / (2 * m a.1 * (T + 2) + 1) *
          (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), π a.1 y)) := by
  have hT := hZ.one_le
  obtain ⟨X', i', k', h'⟩ := (M none).exists_isUnion R₁ hT
  obtain ⟨F, hF, hFs, hFK, hFD, hFc, hF1, hF2⟩ :=
    hL.exists_isPart_chain hR hπ hπb hw hw' hR₁ h1 h2 h3 h4 h' hZ
  obtain ⟨ψ, hψ, hψs, hψn, hψ1, hψ2⟩ := h'.exists_number_eq hX (r := 1 / 2) (by norm_num)
  refine ⟨ψ ∘ F, hψ.comp hF, hψs.comp hFs, fun hZc l l' hl hll' => ?_, fun x hx => ?_,
    fun a t y ht => ?_⟩
  · have h5 : List.Forall₂ (Place.IsImage F) l (l.map (Place.map hF)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
    rw [hψn ((hF.isConnected_iff hFs).1 hZc) _ _ ((IsSeparated.of_isImage hF h5).1 hl)
      (List.forall₂_map_left_iff.2 (hll'.imp fun _ _ hp => hp.of_comp hF))]
    exact hF.number_eq hZc hFs hFK hFD hFc hl h5
  · exact (congrArg ψ (hF1 x (by linarith))).trans (hψ1 x hx)
  · refine (congrArg ψ (hF2 a t y ht)).trans (hψ2 _ ?_)
    have h5 := abs_chainTime_odd_add_le a.2 hT ht
    have h6 : (0 : ℝ) ≤ 2 * m a.1 * (T + 2) := by positivity
    rw [hR₁.neckTime_coord, lineEndTime_lt_iff (by norm_num), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 / (2 * m a.1 * (T + 2) + 1)), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    linarith

end FurtherProofs.PropertyP.TwistedHalf
