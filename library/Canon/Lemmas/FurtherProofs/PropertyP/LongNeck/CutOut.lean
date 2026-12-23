/-
The sides of necks in a twisted space as halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FrameRotation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Chain
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# The sides of necks as halves

An open part of a twisted space is bounded by the middles of necks.  Up to its frame it is a half.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsCutOut M V Ψ p`: the half `M` is the part `V` of a space.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isCutOut`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {g : Y → Z} {f : X → Y} {x : X}

/-- A map which respects the frames does not change a rotation. -/
theorem isRotationAt_comp_iff (hg : MDifferentiableAt (𝓡 4) (𝓡 4) g (f x))
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f x)
    (h : ∀ i, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = Y.frame i (f x)) :
    IsRotationAt (g ∘ f) x ↔ IsRotationAt g (f x) := by
  refine exists_congr fun A => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [mfderiv_comp_apply x hg hf, h]
  rfl

/-- The composition of two rotations which are defined near a point. -/
theorem IsRotationAt.comp_of_mdifferentiableAt (hg' : MDifferentiableAt (𝓡 4) (𝓡 4) g (f x))
    (hf' : MDifferentiableAt (𝓡 4) (𝓡 4) f x) (hg : IsRotationAt g (f x)) (hf : IsRotationAt f x) :
    IsRotationAt (g ∘ f) x := by
  obtain ⟨A, hA, hA'⟩ := hf
  obtain ⟨B, hB, hB'⟩ := hg
  refine ⟨A * B, mul_mem hA hB, fun i => ?_⟩
  rw [mfderiv_comp_apply x hg' hf', hA', map_sum]
  simp only [_root_.map_smul, hB']
  exact sum_smul_sum_smul A B _ i

end Piece

variable {ι N T E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N]

namespace TwistedHalf

section Side

variable {f : Fin 3 → (y : Sheets T N) → TangentSpace J y}
  {A : Sheets T N → Matrix (Fin 4) (Fin 4) ℝ} {c : Sheets T N → ℍ[ℝ]}

/-- The half `M` is the open part `V` of the piece `X`, up to its frame.  The part is bounded by the
middles of the necks `Ψ l`, whose times are positive in it and grow when one goes away from the
middle.  The map `p` is defined on the half up to the time `7 / 4` of the neck. -/
structure IsCutOut (M : TwistedHalf f A c) {X : Piece (Fin 2 → ℤˣ) pairTwist} (V : Set X)
    (Ψ : T → ℝ × N → X) (p : M.toPiece → X) : Prop where
  isPartOn : Piece.IsPartOn p {x | M.neckTime x < 7 / 4}
  mem (x : M.toPiece) : M.neckTime x < 7 / 4 → p x ∈ V
  apply_neck (t : ℝ) (l : T) (y : N) : 3 / 2 < t → t < 7 / 4 →
    p (M.neck (t, Sheets.mk l y)) = Ψ l (4 - t, y)
  eq_neck (x : M.toPiece) (t : ℝ) (l : T) (y : N) : M.neckTime x < 7 / 4 → 0 < t → t < 5 / 2 →
    p x = Ψ l (t, y) → x = M.neck (4 - t, Sheets.mk l y)
  exists_eq (x : X) : x ∈ V → (∃ z, M.neckTime z < 7 / 4 ∧ p z = x) ∨
    ∃ l t y, 0 < t ∧ t < 5 / 2 ∧ Ψ l (t, y) = x
  exists_isCompact : ∃ C, IsCompact C ∧ ∀ x, M.neckTime x < 7 / 4 → p x ∉ C →
    Piece.IsRotationAt p x

end Side

variable {f₀ : Fin 3 → (y : Sheets ι N) → TangentSpace J y}
  {A₀ : Sheets ι N → Matrix (Fin 4) (Fin 4) ℝ} {c₀ : Sheets ι N → ℍ[ℝ]}
  {f f' : Fin 3 → (y : Sheets (ι × ℤˣ) N) → TangentSpace J y}
  {A A' : Sheets (ι × ℤˣ) N → Matrix (Fin 4) (Fin 4) ℝ} {c : Sheets (ι × ℤˣ) N → ℍ[ℝ]}
  {α : Type*} {T : α → Type} {e : ∀ a, Fin 3 → (y : Sheets (T a) N) → TangentSpace J y}
  {B : ∀ a, Sheets (T a) N → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, Sheets (T a) N → ℍ[ℝ]}
  {g : ∀ a, T a → ι × ℤˣ} {L : TwistedHalf f A c} {R : TwistedHalf f' A' c}
  {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {m : ∀ a, (M a).toPiece → L.toPiece}
  {τ : R.toPiece → ℝ} {j : OpenPartialHomeomorph (ℝ × Sheets ι N) R.toPiece}
  {X : Piece (Fin 2 → ℤˣ) pairTwist} {X' : TwistedSpace} {F : X'.toPiece → X}
  {i : OpenPartialHomeomorph L.toPiece X'} {k : OpenPartialHomeomorph R.toPiece X'}
  {Φ : ι → ℝ × N → X} {V : α → Set X}

/-- The sign and the size of a number. -/
private theorem units_mul_cancel {s s' : ℤˣ} {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t')
    (h : -((s : ℤ) : ℝ) * t = -((s' : ℤ) : ℝ) * t') : s = s' ∧ t = t' := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
    simp at h ⊢ <;> linarith

/-- **The parts of a space which is cut along necks** are halves, up to their frames. -/
theorem IsUnion.isCutOut (hX : L.IsUnion R X' i k 1)
    (hM : L.IsSum M (fun a => Sheets.map (g a) id) m)
    (hR : R.IsTube f₀ A₀ c₀ (fun s => Sheets.map (fun a => (a, s)) id) τ j)
    (hF : Piece.IsPart F) (hFs : Surjective F)
    (hFK : ∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt F x)
    (hFk : ∀ t y, |t| < 5 / 2 → F (k (j (t, y))) = Φ (Sheets.index y) (t, Sheets.proj y))
    (hFV : ∀ a x, (M a).neckTime x < 7 / 4 → F (i (m a x)) ∈ V a)
    (hgs : ∀ k, ∃ a l, g a l = k) (hVd : ∀ a a' x, x ∈ V a → x ∈ V a' → a = a')
    (hVe : ∀ a c y, Φ c (0, y) ∉ V a)
    (hgV : ∀ a l, ∀ t : ℝ, 0 < t → ∀ y, Φ (g a l).1 (-(((g a l).2 : ℤ) : ℝ) * t, y) ∈ V a) (a : α) :
    (M a).IsCutOut (V a) (fun l p => Φ (g a l).1 (-(((g a l).2 : ℤ) : ℝ) * p.1, p.2))
      fun x => F (i (m a x)) := by
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  have hs (s : ℤˣ) (t : ℝ) : |-((s : ℤ) : ℝ) * t| = |t| := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 (a) (t : ℝ) (l y) (ht : 0 < t) : m a ((M a).neck (t, Sheets.mk l y)) =
      L.neck (t, Sheets.mk (g a l) y) := (hM.neck_eq a t _ ht).symm
  have h2 (t : ℝ) (l : ι × ℤˣ) (y) (ht : 0 < t) : R.neck (t, Sheets.mk l y) =
      j (-((l.2 : ℤ) : ℝ) * (t + 2), Sheets.mk l.1 y) := hR.neck_eq l.2 t (Sheets.mk l.1 y) ht
  refine ⟨?_, hFV a, fun t l y ht ht' => ?_, fun x t l y hx ht ht' hxt => ?_, fun x hx => ?_, ?_⟩
  · have h3 : Piece.IsPartOn (X := L.toPiece) (Y := X'.toPiece) i
        {x | L.neckTime x < 2 * 1 - 1 / 4} :=
      IsLongNeck.isPartOn (L := L.toPiece) (R := R.toPiece) (X := X'.toPiece) hσ (by norm_num)
    have h4 := (Piece.isPartOn_univ.2 (hM.isEmbedding a).isPart).mono
      (isOpen_lt (M a).isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun g x hx => ((M a).isNeckTimeFunction.smul g x).trans_lt hx)
      (subset_univ {x | (M a).neckTime x < 7 / 4})
    exact (Piece.isPartOn_univ.2 hF).comp (h3.comp h4 fun x hx =>
      (hM.neckTime_eq a x).trans_lt (lt_of_lt_of_eq hx (by norm_num))) (mapsTo_univ _ _)
  · have h3 : 2 * 1 - t + 2 = 4 - t := by ring
    show F (i (m a _)) = _
    rw [h1 a t l y (by linarith), hX.apply_neck t _ (by linarith) (by linarith),
      h2 _ _ _ (by linarith), h3]
    refine hFk _ _ ?_
    rw [hs, abs_of_pos] <;> linarith
  · rw [← show _ = Φ (g a l).1 (-(((g a l).2 : ℤ) : ℝ) * t, y) from
      hFk (-(((g a l).2 : ℤ) : ℝ) * t) (Sheets.mk (g a l).1 y) (by rwa [hs, abs_of_pos ht])] at hxt
    obtain ⟨t', ⟨ht1, ht2⟩, ⟨l', y'⟩, h3, h4⟩ := hX.exists_neck_eq (x := m a x)
      ((hM.neckTime_eq a x).trans_lt (by linarith)) ((hR.neckTime_coord _ _).trans_lt
        ((lineEndTime_lt_iff (by norm_num)).2 (by rw [hs, abs_of_pos ht]; linarith)))
        (hF.injective hxt)
    have h5 := (h2 (2 * 1 - t') l' y' (by linarith)).symm.trans h4
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (j.injOn (hR.isProductPart.mem_source (mem_univ _))
      (hR.isProductPart.mem_source (mem_univ _)) h5)
    obtain ⟨h8, h9⟩ := units_mul_cancel (by linarith) ht h6
    have h10 : l' = g a l := Prod.ext (congrArg Sheets.index h7) h8
    have h11 : y' = y := congrArg Sheets.proj h7
    refine (hM.isEmbedding a).injective (h3.symm.trans ?_)
    rw [h1 a _ l y (by linarith), ← h10, ← h11, show 4 - t = t' by linarith]
    rfl
  · obtain ⟨x, rfl⟩ := hFs x
    by_cases hx' : x ∈ k '' {x | R.neckTime x ≤ 1 / 4}
    · obtain ⟨w, hw, rfl⟩ := hx'
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective w
      have ht : |t| < 5 / 2 := ((lineEndTime_le_iff (by norm_num)).1
        ((hR.neckTime_coord t y).symm.trans_le hw)).trans_lt (by norm_num)
      rw [hFk t y ht] at hx ⊢
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hVe a _ _ hx
      obtain ⟨s, hst⟩ : ∃ s : ℤˣ, -((s : ℤ) : ℝ) * |t| = t := by
        rcases lt_or_gt_of_ne ht0 with h | h
        · exact ⟨1, by simp [abs_of_neg h]⟩
        · exact ⟨-1, by simp [abs_of_pos h]⟩
      obtain ⟨a', l, hl⟩ := hgs (Sheets.index y, s)
      have h3 := hgV a' l |t| (abs_pos.2 ht0) (Sheets.proj y)
      rw [hl] at h3
      obtain rfl := hVd a a' _ hx (hst ▸ h3)
      exact .inr ⟨l, |t|, Sheets.proj y, abs_pos.2 ht0, ht, by simp only [hl, hst]⟩
    · have h3 := IsLongNeck.image_left (L := L.toPiece) (R := R.toPiece) (X := X'.toPiece) hσ
        (b := 1 / 4) (by norm_num) (by norm_num)
      obtain ⟨z, hz, rfl⟩ := h3.superset hx'
      obtain ⟨⟨a', z⟩, rfl⟩ := hM.bijective.2 z
      have h4 : (M a').neckTime z < 7 / 4 :=
        (hM.neckTime_eq a' z).symm.trans_lt (lt_of_lt_of_eq hz (by norm_num))
      obtain rfl := hVd a a' _ hx (hFV a' z h4)
      exact .inl ⟨z, h4, rfl⟩
  · obtain ⟨K, hK, hFK⟩ := hFK
    refine ⟨F '' K, hK.image hF.contMDiff.continuous, fun x hx hxK => ?_⟩
    have h3 : m a x ∈ i.source := hσ.left.source_eq.superset
      ((hM.neckTime_eq a x).trans_lt (by linarith))
    have h4 := hσ.left.identification.mdifferentiableAt h3
    have h5 := ((hM.isEmbedding a).contMDiff x).mdifferentiableAt (n := ∞) (by simp)
    refine (Piece.isRotationAt_comp_iff (X := (M a).toPiece) (Y := X'.toPiece)
      (f := fun x => i (m a x)) (hF.contMDiff.mdifferentiable (by simp) _) (h4.comp x h5)
      fun l => ?_).2 (hFK _ fun h => hxK ⟨_, h, rfl⟩)
    refine (mfderiv_comp_apply x h4 h5 _).trans ?_
    rw [(hM.isEmbedding a).mfderiv_frame]
    exact hσ.left.identification.mfderiv_eq _ h3 l

end TwistedHalf

end FurtherProofs.PropertyP
