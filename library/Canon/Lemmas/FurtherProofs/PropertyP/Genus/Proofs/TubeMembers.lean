/-
Points of unions which belong to tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ContinuedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.FilledEdge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClosedRest
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.MiddlePart

/-!
# Tubes in unions

The ends of a half of a twisted space are joined by tubes.  The half is the disjoint union of other
halves.  We find the points of the tubes which belong to one of them.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isCylinderMap`: the tubes are cylinders.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_neck_eq_of_isSum`: their common points with
  a member of the half.
* `FurtherProofs.PropertyP.IsFilledIn.exists_eq`: the points of halves whose tori are filled.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledLine.apply_neck`: the turned necks of the parts in
  the middle.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Tube

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : N) → TangentSpace J y} {B₀ : N → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : N → ℍ[ℝ]}
  {O : TwistedHalf e₀ B₀ b₀} {R : TwistedHalf (fun i y => -e₀ i y) (fun y => -B₀ y) b₀}
  {χ : ℤˣ → Q → N} {τ : R.toPiece → ℝ} {w : OpenPartialHomeomorph (ℝ × Q) R.toPiece}
  {X : TwistedSpace} {i : OpenPartialHomeomorph O.toPiece X}
  {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {α : Type*} {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {P : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N} {j : ∀ a, (P a).toPiece → O.toPiece}

namespace TwistedHalf

/-- The tubes of a union are cylinders. -/
theorem IsUnion.isCylinderMap (h : O.IsUnion R X i k T) (hR : R.IsTube f₁ A c χ τ w) :
    IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) (Ioo (-(2 * T + 2)) (2 * T + 2)) fun z => k (w z) := by
  have hT := h.one_le
  refine (h.symm.isInside.isPartOn).isCylinderMap_comp (X := R.toPiece) (Y := X.toPiece)
    (hR.isProductPart.isCylinderMap.mono (subset_univ _)) isOpen_Ioo fun z hz => ?_
  show R.neckTime (w z) < 2 * T
  rw [hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
  exact abs_lt.2 hz

/-- The slices of the members of a sum are disjoint. -/
theorem IsSum.eq_of_slice_eq (hO : O.IsSum P φ j) {a a' : α} {y : K a} {y' : K a'}
    (h : φ a y = φ a' y') : a = a' := by
  have h1 := hO.neck_eq a 1 y one_pos
  rw [h, hO.neck_eq a' 1 y' one_pos] at h1
  exact (congrArg Sigma.fst (hO.bijective.injective (a₁ := ⟨a', _⟩) (a₂ := ⟨a, _⟩) h1)).symm

/-- The points of a union which belong to a tube and to a member of the half. -/
theorem IsUnion.exists_neck_eq_of_isSum (h : O.IsUnion R X i k T) (hO : O.IsSum P φ j)
    (hR : R.IsTube f₁ A c χ τ w) {a : α} {p : (P a).toPiece} {t : ℝ} {z : Q}
    (hp : (P a).neckTime p < 2 * T) (ht : |t| < 2 * T + 2) (hpt : i (j a p) = k (w (t, z))) :
    ∃ (s : ℤˣ) (r : ℝ) (y : K a), 0 < r ∧ r < 2 * T ∧ φ a y = χ s z ∧ (P a).neck (r, y) = p ∧
      t = -((s : ℤ) : ℝ) * (2 * T + 2 - r) := by
  have hT := h.one_le
  obtain ⟨r, hr, y, h1, h2⟩ := h.exists_neck_eq ((hO.neckTime_eq a p).trans_lt hp) (by
    rw [hR.neckTime_coord, lineEndTime_lt_iff (by linarith)]
    exact ht) hpt
  obtain ⟨s, z', rfl⟩ := hR.exists_end_eq y
  rw [hR.neck_eq s _ z' (by linarith [hr.2])] at h2
  have h3 := congrArg w.symm h2
  rw [hR.symm_coord, hR.symm_coord] at h3
  obtain ⟨h3, rfl⟩ := Prod.ext_iff.1 h3
  have h4 : (P a).neckTime p = r := by
    rw [← hO.neckTime_eq, ← h1]
    exact O.isProductEnd.height (r, _) hr.1
  obtain ⟨y, hy⟩ := (P a).isProductEnd.isNeckEnd.exists_eq p (h4.symm ▸ hr.1)
  rw [h4] at hy
  refine ⟨s, r, y, hr.1, hr.2, ?_, hy, ?_⟩
  · have h5 := hO.neck_eq a r y hr.1
    rw [hy, ← h1] at h5
    exact congrArg Prod.snd (O.neck.injOn (O.isProductEnd.mem_source (p := (r, φ a y)) hr.1)
      (O.isProductEnd.mem_source (p := (r, χ s _)) hr.1) h5)
  · rw [← show -((s : ℤ) : ℝ) * (2 * T - r + 2) = t from h3]
    ring

end TwistedHalf

end Tube

section Filled

variable {β : Type} {E H E' H' : Type} {N N' : β → Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [∀ b, TopologicalSpace (N b)]
  [∀ b, ChartedSpace H (N b)] [∀ b, MulAction (Fin 2 → ℤˣ) (N b)]
  {f : ∀ b, Fin 3 → (y : N b) → TangentSpace J y} {A : ∀ b, N b → Matrix (Fin 4) (Fin 4) ℝ}
  {c : ∀ b, N b → ℍ[ℝ]} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [∀ b, TopologicalSpace (N' b)] [∀ b, ChartedSpace H' (N' b)]
  [∀ b, MulAction (Fin 2 → ℤˣ) (N' b)] {f' : ∀ b, Fin 3 → (y : N' b) → TangentSpace J' y}
  {A' : ∀ b, N' b → Matrix (Fin 4) (Fin 4) ℝ} {c' : ∀ b, N' b → ℍ[ℝ]}
  {M : ∀ b, TwistedHalf (f' b) (A' b) (c' b)} {R : ∀ b, TwistedHalf (f b) (A b) (c b)}
  {X Y : TwistedSpace} {B : ℝ} {d : β → ℝ} {κ : ∀ b, (M b).toPiece → X.toPiece}
  {γ : ∀ b, (M b).toPiece → (R b).toPiece} {S : Set β} {F : X.toPiece → Y.toPiece}
  {e : ∀ b, (R b).toPiece → Y.toPiece}

/-- The points of the old space which belong to a whole half. -/
theorem IsFilledIn.exists_eq (h : IsFilledIn B d κ γ S F e) {b : β} (hb : b ∈ S)
    (hM : (R b).IsWithoutTorus (M b) (d b) (γ b)) (hB : 0 < B) {x : X.toPiece} {w : (R b).toPiece}
    (hw : (R b).neckTime w < B + d b) (hx : F x = e b w) :
    ∃ p, (M b).neckTime p < B ∧ γ b p = w ∧ κ b p = x := by
  obtain ⟨p, rfl⟩ : w ∈ range (γ b) := by
    by_contra h1
    exact h.range_eq.subset ⟨x, rfl⟩ (mem_iUnion₂.2 ⟨b, hb, w, h1, hx.symm⟩)
  have h1 := (hM.neckTime_lt_iff p hB).1 hw
  exact ⟨p, h1, rfl, h.isPart.injective ((h.apply_eq b p hb h1).trans hx.symm)⟩

end Filled

section Line

variable {N N' E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [Nonempty N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {m : Fin 2 → ℤ}
  {R L : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
    fun y => c (Sheets.proj y)} {τ : R.toPiece → ℝ} {k : OpenPartialHomeomorph (ℝ × N) R.toPiece}
  {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece} {j : L.toPiece → R.toPiece}
  {ψ : (torusHalf .punctured m).toPiece → L.toPiece} [TopologicalSpace N'] [ChartedSpace H' N']
  [MulAction (Fin 2 → ℤˣ) N'] {f' : Fin 3 → (y : N') → TangentSpace J y}
  {A' : N' → Matrix (Fin 4) (Fin 4) ℝ} {c' : N' → ℍ[ℝ]} {M : TwistedHalf f' A' c'}
  {ρ : N' → Sheets ℤˣ N} {b : ℝ≥0} {ι : M.toPiece → L.toPiece}

/-- The neck of the turned half in the product of the line with the slices. -/
theorem TwistedHalf.IsHoledLine.apply_neck (h : IsHoledLine c R τ k φ L j ψ)
    (hM : L.IsTurned M ρ b ι) {t : ℝ} (ht : 0 < t) {y : N'} {s : ℤˣ} {z : N}
    (hy : ρ y = Sheets.mk s z) : j (ι (M.neck (t, y))) = k (-((s : ℤ) : ℝ) * (t + b + 6), z) := by
  have hb := b.2
  rw [hM.apply_neck t y ht, later_neck, hy]
  refine (h.isHoled.apply_neck _ _ (by positivity)).trans ?_
  rw [later_neck, h.isLine.neck_mk, NNReal.coe_zero]
  congr 3
  ring

end Line

end FurtherProofs.PropertyP
