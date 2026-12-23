/-
The quiet system of the slices of the product of a torus and the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FlatTori
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietParts

/-!
# The quiet system of the slices of the product of a torus and the plane

The slices far out in the product of a torus and a covering of the plane are copies of the
three-torus.  On each copy there are two flat connections, so that the flat connections on all
copies belong to the patterns of signs.  They are regular without perturbation, and the charges of
the solutions between them are even.

## Main result

* `FurtherProofs.PropertyP.exists_isQuietSystem_halfTori`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsHalfTorusUnion

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {κ ι : Type*} [Finite ι] {p : κ → (Fin 3 → ℝ) → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (h : IsHalfTorusUnion p f)
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {σ : ι → κ → ℤˣ}
  {u : ι → κ → (Fin 3 → ℝ) → ℍ[ℝ]} {x : ι → Fin 3 → N → ℍ[ℝ]}
  (hu : ∀ j k, IsSignedTurn (σ j k) (u j k)) (hxu : ∀ j, IsTurned p (u j) (x j))

include h hu hxu

/-- **The flat connections are a quiet system** if the three-manifold is connected. -/
theorem isQuietSystem [ConnectedSpace N] (hσ : Function.Surjective σ)
    (hx : ∀ j, IsConnection (𝓡 3) pairTwist (x j)) :
    (0 : SliceTerm he pairTwist).IsQuietSystem x := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  refine SliceTerm.isQuietSystem (P := InstantonFloer.Closed.loopFreeFamily e) (π := 0)
    (fun A _ => gradient_loopFreeFamily 0 A) h.isTwist (fun j => ⟨hx j, fun i y => ?_⟩)
    (fun _ => rfl) (fun j => h.isRegular he (hu j) (hxu j) (hx j)) fun A hA => ?_
  · exact (add_zero _).trans (h.curvature_eq_zero he (hu j) (hxu j) (hx j) _ _ y)
  · obtain ⟨τ, v, hv, hvA⟩ := h.exists_isTurned_of_curvature_eq_zero he hA.1 fun i j y =>
      hA.curvature_eq_zero (fun _ => rfl) i j
    obtain ⟨j, rfl⟩ := hσ τ
    exact ⟨j, h.isGaugeEquivalent hv (hu j) hvA (hxu j)⟩

/-- **The flat connections are steep**, with the levels zero. -/
theorem isSteep (hσ : Function.Injective σ) (hx : (0 : SliceTerm he pairTwist).IsQuietSystem x) :
    (0 : SliceTerm he pairTwist).IsSteep x fun _ => 0 := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  have h0 : ∀ A, (0 : SliceTerm he pairTwist).function A = 0 := fun A => by
    have h1 : ∀ B, (0 : SliceTerm he pairTwist).toFun B = 0 := fun _ => rfl
    simp [SliceTerm.function, h1]
  choose n hn using fun j => h.exists_chernSimons_eq (hu j) (hxu j) (hx.isCritical j).1
  refine hx.isSteep h.isTwist (fun j l hjl => hσ (h.eq_of_isGaugeEquivalent (hu j) (hu l) (hxu j)
    (hxu l) hjl)) (β := 0) (fun A _ => by simp [h0]) fun j l m hm => ?_
  have h2 : (Nat.card (Fin 2 → ℤˣ) : ℝ) = 4 := by simp
  rw [h0, h0, sub_zero, hn, hn, h2] at hm
  rw [hn, hn, h2]
  have h3 : (0 : ℝ) < n l - n j + 2 * m := by
    have h4 := pos_of_mul_pos_right hm (by positivity)
    linarith
  have h4 : (1 : ℤ) ≤ n l - n j + 2 * m := by exact_mod_cast h3
  have h5 : (1 : ℝ) ≤ n l - n j + 2 * m := by exact_mod_cast h4
  linarith

end IsHalfTorusUnion

/-- **The quiet system of the slices.** -/
theorem exists_isQuietSystem_halfTori (k : ℕ) [NeZero k] [MeasurableSpace (HalfTori k)]
    [BorelSpace (HalfTori k)] :
    ∃ x : (rootsOfUnity k ℂ → ℤˣ) → Fin 3 → HalfTori k → ℍ[ℝ],
      (0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist).IsQuietSystem x ∧
      (0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist).IsSteep x (fun _ => 0) ∧ x 1 = 0 ∧
      (∀ ε, ∃ u : rootsOfUnity k ℂ → (Fin 3 → ℝ) → ℍ[ℝ], ∀ ζ, IsSignedTurn (ε ζ) (u ζ) ∧
        ∀ i y, x ε i (Sheets.mk ζ (HalfTorus.mk y)) =
          (u ζ y)⁻¹ * fderiv ℝ (u ζ) y (Pi.single i 1)) ∧
      ∀ ε ε', IsGaugeEquivalent (slicesFrame k) pairTwist (x ε) (x ε') → ε = ε' := by
  let _ : MeasurableSpace HalfTorus := borel _
  have : BorelSpace HalfTorus := ⟨rfl⟩
  have : ConnectedSpace HalfTorus := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  obtain ⟨u, hu1, hu⟩ := exists_isSignedTurn
  have h := isHalfTorusUnion_halfTorus
  choose x hx hxu using fun σ => h.exists_isTurned fun _ => hu σ
  have hxq := h.isQuietSystem HalfTorus.isLocalFrameOn_frame (fun σ _ => hu σ) hxu
    (fun τ => ⟨τ (), funext fun _ => rfl⟩) hx
  obtain ⟨X, hX, hXx⟩ := SliceTerm.exists_isQuietSystem_union
    (S := (0 : SliceTerm (isLocalFrameOn_slicesFrame k) pairTwist)) isFrameEmbedding_mk
    Function.bijective_id (fun _ _ _ _ => rfl) fun _ => hxq
  have h' := isHalfTorusUnion_halfTori (k := k)
  have hXu : ∀ ε, IsTurned (fun ζ x => Sheets.mk ζ (HalfTorus.mk x)) (fun ζ => u (ε ζ)) (X ε) :=
    fun ε ζ i y => (hXx ε ζ i _).trans (hxu (ε ζ) () i y)
  have hXs := fun (ε : rootsOfUnity k ℂ → ℤˣ) ζ => hu (ε ζ)
  refine ⟨X, hX, h'.isSteep _ hXs hXu Function.injective_id hX, ?_,
    fun ε => ⟨_, fun ζ => ⟨hXs ε ζ, fun i => hXu ε ζ i⟩⟩,
    fun ε ε' => h'.eq_of_isGaugeEquivalent (hXs ε) (hXs ε') (hXu ε) (hXu ε')⟩
  funext i z
  obtain ⟨ζ, y, rfl⟩ := h'.exists_eq z
  refine (hXu 1 ζ i y).trans ?_
  simp [hu1]

end FurtherProofs.PropertyP
