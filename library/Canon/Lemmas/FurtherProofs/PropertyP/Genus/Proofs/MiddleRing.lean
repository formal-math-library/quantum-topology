/-
Rings which are closed up by the middle parts of doubles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.HoledUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TubeLength
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.MiddlePart

/-!
# Rings with a middle part

The middle part of a double is the product of the line with a three-manifold, without an odd torus
and with a reflection at one of the two ends.  A ring is cut open along its neck, and the two new
ends are joined with those of the middle part by tubes.  The result is a part of the ring, and the
numbers of the two spaces agree up to a sign.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_number_ring`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {Z : TwistedSpace} {Ψ : ℝ × N → Z.toPiece} {ε : ℤˣ}
  {O : TwistedHalf (sheetsFrame id f) (lineEndTurn A) fun y => c (Sheets.proj y)}
  {g : O.toPiece → Z.toPiece}
  {W L : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
    fun y => c (Sheets.proj y)} {τ : W.toPiece → ℝ}
  {k₀ : OpenPartialHomeomorph (ℝ × N) W.toPiece} {m : Fin 2 → ℤ}
  {φ : (torusHalf (.whole 1) m).toPiece → W.toPiece} {j₀ : L.toPiece → W.toPiece}
  {ψ : (torusHalf .punctured m).toPiece → L.toPiece} {ρ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {b : ℝ≥0}
  {P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s) f)
    (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y)}
  {κ : (P 1).toPiece → O.toPiece} {ι : (P (-1)).toPiece → L.toPiece}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] {e : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {v : S → ℍ[ℝ]} {U : TwistedHalf e B v}
  {χ : ℤˣ → Sheets ℤˣ N → S} {l : ∀ s, (P s).toPiece → U.toPiece}
  {R : TwistedHalf (fun i y => -e i y) (fun y => -B y) v} {τ' : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × Sheets ℤˣ N) R.toPiece} {X : TwistedSpace}
  {i : OpenPartialHomeomorph U.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- **A ring which is closed up by the middle part of a double.** -/
theorem IsRest.exists_number_ring (hO : O.IsRest f A c Sheets.mk Z Ψ g ε) (hZ : Z.IsConnected)
    (hL : IsHoledLine c W τ k₀ φ L j₀ ψ)
    (hV : O.IsTurned (P 1) (copyDiffeomorph ρ (-1)) (b + 2) κ)
    (hM : L.IsTurned (P (-1)) (copyDiffeomorph ρ (-1)) b ι) (hU : U.IsSum P χ l)
    (hR : R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
      (fun y => c (Sheets.proj y)) χ τ' j) (h : U.IsUnion R X i k T) (hX : X.IsConnected) :
    ∃ (G : X.toPiece → Z.toPiece) (θ : ℤˣ → ℝ → ℝ) (ε' : ℤˣ), Piece.IsPart G ∧
      (∀ s, ContDiff ℝ ∞ (θ s) ∧ ∀ t, 0 < ((s : ℤ) : ℝ) * deriv (θ s) t) ∧
      (∀ t y, |t| < 2 → G (k (j (t, y))) =
        Ψ (θ (Sheets.index y) t, Sheets.proj (copyDiffeomorph ρ (-1) y))) ∧
      ∀ a a', IsSeparated a → List.Forall₂ (Place.IsImage G) a a' →
        (∀ p ∈ a, p.zeros ⊆ (fun x => k (j x)) '' {x | |x.1| < 2}) →
          number X a = ε' * number Z a' := by
  have hT := h.one_le
  -- the two halves without tubes
  obtain ⟨X₁, i₁, k₁, h₁⟩ : ∃ (X₁ : TwistedSpace) (i₁ : OpenPartialHomeomorph (P 1).toPiece X₁)
      (k₁ : OpenPartialHomeomorph (P (-1)).toPiece X₁),
      (P 1).IsUnion (P (-1)) X₁ i₁ k₁ (2 * T + 2) := by
    have key : ∀ e B (Q : TwistedHalf e B fun y : Sheets ℤˣ N => c (Sheets.proj y)),
        e = (fun i y => -sheetsFrame (fun _ => (1 : ℤˣ)) f i y) →
        B = (fun y => -((((1 : ℤˣ) : ℤ) : ℝ) • A (Sheets.proj y))) →
        ∃ (X₁ : TwistedSpace) (i₁ : OpenPartialHomeomorph (P 1).toPiece X₁)
          (k₁ : OpenPartialHomeomorph Q.toPiece X₁), (P 1).IsUnion Q X₁ i₁ k₁ (2 * T + 2) := by
      rintro _ _ Q rfl rfl
      exact (P 1).exists_isUnion Q (by linarith)
    exact key _ _ (P (-1)) (funext₂ fun i y => by simp [sheetsFrame]) (funext fun y => by simp)
  have : Nonempty S := ⟨χ 1 (Sheets.mk 1 (Classical.arbitrary N))⟩
  obtain ⟨F₁, ε₁, hF₁, hF₁s, hF₁j, -, -, hF₁n⟩ := h.exists_number_joined hX hU
    (by simpa using hR) h₁
  -- the ring with a long tube
  obtain ⟨R₁, τ₁, j₁, X', i', k', F, hR₁, h', ⟨hF, hFs, hFn⟩, -, -, hFΨ⟩ := hO
  have hW : W.IsTube f A c Sheets.mk τ k₀ := ⟨hL.isLine.isProductPart, hL.isLine.card_eq,
    hL.isLine.neckTime_eq, fun s t y _ => hL.isLine.neck_mk s t y, hL.isLine.complexField_eq⟩
  obtain ⟨X₂, i₂, k₂, h₂⟩ := O.exists_isUnion W (T := 2 * T + 6 + b) (by linarith [b.2])
  obtain ⟨F₃, ε₃, hF₃, hF₃s, -, hF₃k, hF₃n⟩ := h₂.exists_number_tube h'
    ((hF.isConnected_iff hFs).2 hZ) hW hR₁ (by linarith [b.2])
  have hX₂ : X₂.IsConnected := (hF₃.isConnected_iff hF₃s).2 ((hF.isConnected_iff hFs).2 hZ)
  obtain ⟨i₃, k₃, h₃, ⟨-, hi₃⟩, -⟩ := h₂.exists_later (b := 0) (b' := 0) (T' := 2 * T + 4 + b)
    (by linarith [b.2]) (by push_cast; ring)
  obtain ⟨i₄, k₄, h₄, ⟨-, hi₄⟩, -⟩ := h₃.exists_later (b := b) (b' := b) (T' := 2 * T + 2)
    (by linarith) (by ring)
  -- the middle part is a part of the tube
  have hφ (x) : (W.later 0).neckTime (φ x) = -1 := by
    refine lateTime_of_nonpos ?_
    rw [NNReal.coe_zero, sub_zero, hL.isLine.neckTime_eq]
    exact not_lt.1 fun h1 => by linarith [lineEndTime_pos_iff.1 h1, hL.abs_time_le x]
  have hM' := hM.isWithoutTorus (R := W.later 0) hL.isLine.card_eq hL.isPart hL.carriesField hφ
    hL.isHoled (copyDiffeomorph ρ (-1)).surjective
  obtain ⟨F₂, ε₂, hF₂, hF₂i, -, hF₂n⟩ := h₁.exists_number_withoutTorus (L' := (O.later 0).later b)
    (R := W.later 0) (σ := copyDiffeomorph ρ (-1)) ((hF₁.isConnected_iff hF₁s).1 hX) h₄ hX₂
    hV.isPart hV.surjective hV.isIsometricFar hM' (copyDiffeomorph ρ (-1)).surjective
    (fun t y ht => by
      rw [hV.apply_neck t y ht, later_neck, later_neck, later_neck]
      congr 2
      push_cast
      ring) fun t y ht => by
      rw [comp_apply, hM.apply_neck t y ht, later_neck, later_neck,
        hL.isHoled.apply_neck _ _ (by positivity)]
  have hV₁ {t : ℝ} (y) (ht : |t| < 2) :
      (P 1).neckTime ((P 1).neck (t + (2 * T + 2), y)) < 2 * (2 * T + 2) := by
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    exact ((P 1).isProductEnd.height _ (show 0 < t + (2 * T + 2) by linarith)).trans_lt
      (show t + (2 * T + 2) < _ by linarith)
  have hG {t : ℝ} (y) (ht : |t| < 2) : F (F₃ (F₂ (F₁ (k (j (t, y)))))) =
      Ψ ((((Sheets.index y : ℤˣ) : ℤ) : ℝ) * (2 / (4 * T + 11 + 2 * b)) * (t - (2 * T + 8 + b)),
        Sheets.proj (copyDiffeomorph ρ (-1) y)) := by
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    have hb := b.2
    have h1 : |(((Sheets.index y : ℤˣ) : ℤ) : ℝ) * (t - (2 * T + 8 + b))| ≤ 2 * T + 10 + b := by
      rw [abs_mul, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (Sheets.index y).isUnit, Int.cast_one,
        one_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := h₂.apply_neck_eq hW (t := t + (2 * T + 2) + 2 + (b + 2 : ℝ≥0))
      (by push_cast; linarith) (by push_cast; linarith) (Sheets.index y)
      (Sheets.proj (copyDiffeomorph ρ (-1) y))
    rw [show -(((Sheets.index y : ℤˣ) : ℤ) : ℝ) * (2 * (2 * T + 6 + b) + 2 -
      (t + (2 * T + 2) + 2 + (b + 2 : ℝ≥0))) =
        (((Sheets.index y : ℤˣ) : ℤ) : ℝ) * (t - (2 * T + 8 + b)) by push_cast; ring] at h2
    rw [hF₁j t y (by linarith), hF₂i _ (hV₁ y ht), hi₄, hi₃, hV.apply_neck _ _ (by linarith),
      later_neck]
    refine (congrArg (fun z => F (F₃ z)) h2).trans ?_
    rw [hF₃k _ _ (by linarith), hFΨ _ _ ?_]
    · congr 2
      ring
    · rw [abs_mul, abs_of_pos (div_pos two_pos (by linarith)), div_mul_eq_mul_div,
        div_lt_iff₀ (by linarith)]
      linarith
  have hs (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have him {Y Y' : TwistedSpace} {F : Y.toPiece → Y'.toPiece} (hF : Piece.IsPart F) (a) :
      List.Forall₂ (Place.IsImage F) a (a.map (Place.map hF)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
  refine ⟨((F ∘ F₃) ∘ F₂) ∘ F₁, fun s t => ((s : ℤ) : ℝ) * (2 / (4 * T + 11 + 2 * b)) *
    (t - (2 * T + 8 + b)), ε * ε₃ * ε₂ * ε₁, ((hF.comp hF₃).comp hF₂).comp hF₁, fun s =>
    ⟨contDiff_const.mul (contDiff_id.sub contDiff_const), fun t => ?_⟩, fun t y ht => hG y ht,
    fun a a' ha haa' hat => ?_⟩
  · have h1 : deriv (fun t => ((s : ℤ) : ℝ) * (2 / (4 * T + 11 + 2 * b)) *
        (t - (2 * T + 8 + b))) t = ((s : ℤ) : ℝ) * (2 / (4 * T + 11 + 2 * b)) := by simp
    rw [h1, ← mul_assoc, hs, one_mul]
    positivity
  · have ha₁ := (IsSeparated.of_isImage hF₁ (him hF₁ a)).1 ha
    have ha₂ := (IsSeparated.of_isImage hF₂ (him hF₂ _)).1 ha₁
    have ha₃ := (IsSeparated.of_isImage hF₃ (him hF₃ _)).1 ha₂
    have h1 := List.forall₂_map_left_iff.2 (haa'.imp fun _ _ hp => hp.of_comp hF₁)
    have h2 := List.forall₂_map_left_iff.2 (h1.imp fun _ _ hp => hp.of_comp hF₂)
    have h3 := List.forall₂_map_left_iff.2 (h2.imp fun _ _ hp => hp.of_comp hF₃)
    rw [hFn _ _ ha₃ h3, hF₃n _ _ ha₂ (him hF₃ _), hF₂n _ _ ha₁ (him hF₂ _) ?_,
      hF₁n _ _ ha (him hF₁ _)]
    · rw [show (ε : ℤ) * (ε₃ * (ε₂ * (ε₁ * number X a))) = ↑(ε * ε₃ * ε₂ * ε₁) * number X a by
        push_cast; ring, ← mul_assoc, Int.units_coe_mul_self, one_mul]
    · simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      rw [(p.isImage_map hF₁).zeros_eq]
      rintro _ ⟨_, hx, rfl⟩
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hat p hp hx
      exact ⟨_, hV₁ y ht, (hF₁j t y (ht.trans (by norm_num))).symm⟩

end FurtherProofs.PropertyP.TwistedHalf
