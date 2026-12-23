/-
Holes of a cylinder which are inserted after others.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TimeMap

/-!
# Inserted holes

The holes of one cylinder are squeezed into a short time after the holes of another one.  The parts
of the new cylinder before, between and after the two ends of this time are parts of the old ones,
if the products of the maps of the holes are squares.

## Main results

* `FurtherProofs.PropertyP.insertedHoles`: the new holes.
* `FurtherProofs.PropertyP.IsStack.exists_map_before`,
  `FurtherProofs.PropertyP.IsStack.exists_map_between`,
  `FurtherProofs.PropertyP.IsStack.exists_map_after`: the three parts.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b : N → ℂ} {L₁ L₀ L : List (ℝ × (N → ℂ))} {U : Set (ℝ × N)} {s r δ ε : ℝ}

/-- The holes of a list in a shorter time, from the time `s` on: the times `-1` and `1` become `s`
and `s + 2 r`. -/
def insertedHoles {N : Type*} (L : List (ℝ × (N → ℂ))) (s r : ℝ) : List (ℝ × (N → ℂ)) :=
  L.map fun h => (s + (h.1 + 1) * r, h.2)

section Holes

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem map_snd_insertedHoles : (insertedHoles L₀ s r).map Prod.snd = L₀.map Prod.snd := by
  simp [insertedHoles]

/-- The new holes lie between the two ends of the new time. -/
theorem IsStack.mem_insertedHoles (H₀ : IsStack a b L₀) (hr : 0 < r) (hεr : ε ≤ r)
    (hs₀ : ∀ h ∈ L₀, ε ≤ (1 - h.1) * r) {h : ℝ × (N → ℂ)} (hh : h ∈ insertedHoles L₀ s r) :
    s + ε ≤ h.1 ∧ h.1 ≤ s + 2 * r - ε ∧ IsCircleMap h.2 := by
  obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hh
  have h1 := (H₀.hole h' hh').1
  have h2 := hs₀ h' hh'
  refine ⟨?_, ?_, (H₀.hole h' hh').2⟩
  · nlinarith [h1.1]
  · show s + (h'.1 + 1) * r ≤ s + 2 * r - ε
    linarith

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The new holes have increasing times if the old ones have. -/
theorem pairwise_insertedHoles (hr : 0 < r) (h : L₀.Pairwise fun h h' => h.1 < h'.1) :
    (insertedHoles L₀ s r).Pairwise fun h h' => h.1 < h'.1 :=
  List.pairwise_map.2 (h.imp fun h => by
    show s + (_ + 1) * r < s + (_ + 1) * r
    gcongr)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem stackHole_append (p : ℝ × N) :
    stackHole (L₁ ++ L) p = stackHole L₁ p * stackHole L p := by
  simp [stackHole]

/-- Earlier holes do not matter if the product of their maps is a square. -/
theorem isSquareTimes_one_earlier
    (h : IsSquareTimes univ (fun _ => 1) fun y => (L.map fun h => h.2 y).prod) {t : ℝ × N → ℝ}
    (ht : ContinuousOn t U) (hL : ∀ h ∈ L, IsCircleMap h.2 ∧ ∀ p ∈ U, h.1 < t p) :
    IsSquareTimes U (fun _ => 1) fun p => stackHole L (t p, p.2) :=
  (h.comp_univ (y := Prod.snd) continuous_snd.continuousOn).trans
    (isSquareTimes_earlierHoles ht continuous_snd.continuousOn hL)

/-- The function of the holes before the last ones. -/
theorem isSquareTimes_stackHole_append_left (hL : ∀ h ∈ L, IsCircleMap h.2)
    (hU : ∀ p ∈ U, ∀ h ∈ L, p.1 < h.1) : IsSquareTimes U (stackHole (L₁ ++ L)) (stackHole L₁) := by
  obtain ⟨r, hr, h⟩ := (isSquareTimes_stackHole (U := U) continuous_fst.continuousOn
    continuous_snd.continuousOn fun h hh => ⟨hL h hh, fun q hq => hU q hq h hh⟩).symm
  refine ⟨r, hr, fun q hq => ⟨(h q hq).1, ?_⟩⟩
  have h1 : 1 = r q ^ 2 * stackHole L q := (h q hq).2
  rw [stackHole_append]
  linear_combination stackHole L₁ q * h1

/-- The function of the holes after the first ones, if the product of the maps of these is a
square. -/
theorem isSquareTimes_stackHole_append_right (hL₁ : ∀ h ∈ L₁, IsCircleMap h.2)
    (h₁ : IsSquareTimes univ (fun _ => 1) fun y => (L₁.map fun h => h.2 y).prod)
    (hU : ∀ p ∈ U, ∀ h ∈ L₁, h.1 < p.1) : IsSquareTimes U (stackHole (L₁ ++ L)) (stackHole L) := by
  obtain ⟨r, hr, h⟩ := (isSquareTimes_one_earlier (U := U) h₁ continuous_fst.continuousOn
    fun h hh => ⟨hL₁ h hh, fun q hq => hU q hq h hh⟩).symm
  refine ⟨r, hr, fun q hq => ⟨(h q hq).1, ?_⟩⟩
  have h1 : 1 = r q ^ 2 * stackHole L₁ q := (h q hq).2
  rw [stackHole_append]
  linear_combination stackHole L q * h1

end Holes

/-! ### The parts of the new cylinder -/

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)}

/-- **The part before the new holes** is a part of the old cylinder. -/
theorem IsStack.exists_map_before (H : IsStack a b (L₁ ++ L)) (H₁ : IsStack a b L₁)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) (hL : ∀ h ∈ L, s ≤ h.1)
    {O : Opens ((H.cylinder hf).piece.relabel σ)} (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O)
    (hOs : ∀ x ∈ O, ((H.cylinder hf).base x).1 < s) :
    ∃ m : ((H.cylinder hf).piece.relabel σ).restrict O hO → (H₁.cylinder hf).piece.relabel σ,
      Piece.IsPart m ∧ Piece.CarriesField m (fun x : O => v ((H.cylinder hf).base x.1).2)
        (fun x => v ((H₁.cylinder hf).base x).2) ∧
      ∀ x : O, (H₁.cylinder hf).base (m x) = (H.cylinder hf).base x.1 := by
  obtain ⟨m, hm, hmv, hmb⟩ := H.exists_timeMap H₁ hf hv hv1 (c := 1) (τ := 0) one_pos
    (V := (H.cylinder hf).part ⊓ ⟨Prod.fst ⁻¹' Iio s, isOpen_Iio.preimage continuous_fst⟩) (σ := σ)
    (fun q hq => ⟨hq.1, by simpa using hq.1.1.1⟩)
    (by
      simpa using isSquareTimes_stackHole_append_left
        (fun h hh => (H.hole h (List.mem_append_right _ hh)).2) fun q hq h hh =>
          lt_of_lt_of_le hq.2 (hL h hh)) hO fun x hx => ⟨HoledCylinder.base_mem _, hOs x hx⟩
  exact ⟨m, hm, hmv, fun x => (hmb x).trans (by rw [one_mul, add_zero])⟩

/-- **The part after the new holes** is a later part of the old cylinder. -/
theorem IsStack.exists_map_after (H : IsStack a b (L₁ ++ L)) (H₁ : IsStack a b L₁)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1)
    (h₁ : IsSquareTimes univ (fun _ => 1) fun y => (L₁.map fun h => h.2 y).prod)
    (h₀ : IsSquareTimes univ (fun _ => 1) fun y => (L.map fun h => h.2 y).prod) (hδ : 0 ≤ δ)
    (hs : -1 ≤ s) (hL₁ : ∀ h ∈ L₁, h.1 ≤ s) (hL : ∀ h ∈ L, h.1 ≤ s + δ)
    {O : Opens ((H.cylinder hf).piece.relabel σ)} (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O)
    (hOs : ∀ x ∈ O, s + δ < ((H.cylinder hf).base x).1) :
    ∃ m : ((H.cylinder hf).piece.relabel σ).restrict O hO → (H₁.cylinder hf).piece.relabel σ,
      Piece.IsPart m ∧ Piece.CarriesField m (fun x : O => v ((H.cylinder hf).base x.1).2)
        (fun x => v ((H₁.cylinder hf).base x).2) ∧
      ∀ x : O, (H₁.cylinder hf).base (m x) =
        (((H.cylinder hf).base x.1).1 - δ, ((H.cylinder hf).base x.1).2) := by
  have hLc : ∀ h ∈ L, IsCircleMap h.2 := fun h hh => (H.hole h (List.mem_append_right _ hh)).2
  have hL₁c : ∀ h ∈ L₁, IsCircleMap h.2 := fun h hh => (H₁.hole h hh).2
  obtain ⟨m, hm, hmv, hmb⟩ := H.exists_timeMap H₁ hf hv hv1 (c := 1) (τ := -δ) one_pos
    (V := (H.cylinder hf).part ⊓ ⟨Prod.fst ⁻¹' Ioi (s + δ), isOpen_Ioi.preimage continuous_fst⟩)
    (σ := σ) (fun q hq => ⟨hq.1, by
      have h1 : q.1 ∈ Ioo (-1 : ℝ) 1 := hq.1.1.1
      have h2 : s + δ < q.1 := hq.2
      exact ⟨by linarith, by linarith [h1.2]⟩⟩)
    ((isSquareTimes_stackHole_append_right hL₁c h₁ fun q hq h hh =>
      lt_of_le_of_lt (by linarith [hL₁ h hh]) hq.2).trans ((isSquareTimes_one_earlier h₀
        continuous_fst.continuousOn fun h hh => ⟨hLc h hh, fun q hq =>
          lt_of_le_of_lt (hL h hh) hq.2⟩).symm.trans
            (isSquareTimes_one_earlier h₁ (by fun_prop) fun h hh => ⟨hL₁c h hh, fun q hq => by
              have h2 : s + δ < q.1 := hq.2
              linarith [hL₁ h hh]⟩)))
    hO fun x hx => ⟨HoledCylinder.base_mem _, hOs x hx⟩
  exact ⟨m, hm, hmv, fun x => (hmb x).trans (by rw [one_mul]; rfl)⟩

/-- **The part with the new holes** is the cylinder from which they come. -/
theorem IsStack.exists_map_between (H : IsStack a b (L₁ ++ insertedHoles L₀ s r))
    (H₀ : IsStack a b L₀) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1)
    (h₁ : IsSquareTimes univ (fun _ => 1) fun y => (L₁.map fun h => h.2 y).prod) (hr : 0 < r)
    (hL₁ : ∀ h ∈ L₁, h.1 ≤ s)
    {O : Opens ((H.cylinder hf).piece.relabel σ)} (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O)
    (hOs : ∀ x ∈ O, ((H.cylinder hf).base x).1 ∈ Ioo s (s + 2 * r)) :
    ∃ m : ((H.cylinder hf).piece.relabel σ).restrict O hO → (H₀.cylinder hf).piece.relabel σ,
      Piece.IsPart m ∧ Piece.CarriesField m (fun x : O => v ((H.cylinder hf).base x.1).2)
        (fun x => v ((H₀.cylinder hf).base x).2) ∧
      ∀ x : O, (H₀.cylinder hf).base (m x) =
        (r⁻¹ * (((H.cylinder hf).base x.1).1 - s) - 1, ((H.cylinder hf).base x.1).2) := by
  have hLc : ∀ h ∈ insertedHoles L₀ s r, IsCircleMap h.2 := fun h hh =>
    (H.hole h (List.mem_append_right _ hh)).2
  have hφ : ∀ t, r⁻¹ * t + (-1 - r⁻¹ * s) = r⁻¹ * (t - s) - 1 := fun t => by ring
  have hφs : StrictMono fun t => r⁻¹ * t + (-1 - r⁻¹ * s) := fun t t' h =>
    add_lt_add_left (mul_lt_mul_of_pos_left h (inv_pos.2 hr)) _
  have hLL : List.Forall₂ (fun h h' => h.2 = h'.2 ∧ r⁻¹ * h.1 + (-1 - r⁻¹ * s) = h'.1)
      (insertedHoles L₀ s r) L₀ :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun h _ => ⟨rfl, by field_simp; ring⟩)
  obtain ⟨m, hm, hmv, hmb⟩ := H.exists_timeMap H₀ hf hv hv1 (τ := -1 - r⁻¹ * s) (inv_pos.2 hr)
    (V := (H.cylinder hf).part ⊓
      ⟨Prod.fst ⁻¹' Ioo s (s + 2 * r), isOpen_Ioo.preimage continuous_fst⟩)
    (σ := σ) (fun q hq => ⟨hq.1, by
      have h1 := hφs hq.2.1
      have h2 := hφs hq.2.2
      have h3 : r⁻¹ * (s + 2 * r) + (-1 - r⁻¹ * s) = 1 := by
        field_simp
        ring
      exact ⟨by linarith, by linarith⟩⟩)
    ((isSquareTimes_stackHole_append_right (fun h hh => (H.hole h (List.mem_append_left _ hh)).2)
      h₁ fun q hq h hh => lt_of_le_of_lt (hL₁ h hh) hq.2.1).trans (isSquareTimes_timeChange
        (φ := fun t => r⁻¹ * t + (-1 - r⁻¹ * s)) (by fun_prop) hφs hLL hLc fun q hq h0 =>
          hq.1.2 ((stackHole_append q).trans (mul_eq_zero_of_right _ h0))))
    hO fun x hx => ⟨HoledCylinder.base_mem _, hOs x hx⟩
  exact ⟨m, hm, hmv, fun x => (hmb x).trans (by rw [hφ])⟩

end FurtherProofs.PropertyP
