/-
Joined necks in the coordinates of a product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField

/-!
# Necks of genus two as products

A neck of genus two is the product of the line and a framed three-manifold.  Joined necks and
necks which carry the complex structure of a twisted space are described in these coordinates.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_isJoin`: joined necks.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_turn`: the frame and the complex
  structure.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck.IsCylinder

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {K : SurfaceNeck} {Φ : ℝ × N → K.piece} (hK : K.IsCylinder Φ f)

include hK

omit [IsManifold (𝓡 3) ∞ N] in
/-- **Joined necks in the coordinates of a product**: the time of the product may run in the other
direction. -/
theorem exists_isJoin {X Y : Piece (Fin 2 → ℤˣ) pairTwist} {I J : Type} {e : J → K.piece → X}
    {π : I × Bool → J} {c : I → K.piece → Y} {V : Opens X}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : X.restrict V hV → Y}
    (h : Piece.IsJoin (fun x => Real.log ‖K.plane x‖) e π c ι) :
    ∃ (τ : K.piece → ℝ) (s : Equiv.Perm Bool), (∀ p, τ (Φ p) = p.1) ∧
      (∀ y, τ y = 0 ↔ Real.log ‖K.plane y‖ = 0) ∧
      Piece.IsJoin τ e (fun k => π (k.1, s k.2)) c ι := by
  obtain ⟨a, θ, ha, hθ, hΦ⟩ := hK.exists_plane_eq
  have h1 : ∀ p, (surjInv hK.surjective (Φ p)).1 = p.1 := fun p => congrArg Prod.fst
    (hK.isCylinderMap.injOn trivial trivial (surjInv_eq hK.surjective (Φ p)))
  have h2 : ∀ p, Real.log ‖K.plane (Φ p)‖ = 2 * Real.sigmoid (a * p.1) - 1 := fun p => by
    rw [hΦ, norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_of_nonneg (neckRadius_pos _).le,
      neckRadius, Real.log_exp]
  have h3 : ∀ t, 0 < 2 * Real.sigmoid t - 1 ↔ 0 < t := fun t => by
    rw [← Real.sigmoid_lt_iff (b := t), Real.sigmoid_zero]
    constructor <;> intro h <;> linarith
  have h4 : ∀ t, 2 * Real.sigmoid t - 1 < 0 ↔ t < 0 := fun t => by
    rw [← Real.sigmoid_lt_iff (a := t), Real.sigmoid_zero]
    constructor <;> intro h <;> linarith
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm Bool, ∀ x b, x ∈ Piece.half (P := K.piece)
      (fun y => (surjInv hK.surjective y).1) b ↔
        x ∈ Piece.half (P := K.piece) (fun x => Real.log ‖K.plane x‖) (s b) := by
    rcases ha.lt_or_gt with ha | ha
    · refine ⟨Equiv.boolNot, fun x b => ?_⟩
      obtain ⟨p, rfl⟩ := hK.surjective x
      cases b <;> simp [Piece.half, h1, h2, h3, h4, mul_pos_iff, mul_neg_iff, ha, ha.not_gt]
    · refine ⟨1, fun x b => ?_⟩
      obtain ⟨p, rfl⟩ := hK.surjective x
      cases b <;> simp [Piece.half, h1, h2, h3, h4, mul_neg_iff, ha, ha.not_gt]
  have h5 : ∀ y, (surjInv hK.surjective y).1 = 0 ↔ Real.log ‖K.plane y‖ = 0 := fun y => by
    refine not_iff_not.1 ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, hb⟩ := Piece.exists_mem_half (P := K.piece)
        (τ := fun y => (surjInv hK.surjective y).1) h
      exact Piece.ne_zero_of_mem_half ((hs y b).1 hb)
    · obtain ⟨b, hb⟩ := Piece.exists_mem_half (P := K.piece) (τ := fun x => Real.log ‖K.plane x‖) h
      exact Piece.ne_zero_of_mem_half ((hs y (s.symm b)).2 (by rwa [s.apply_symm_apply]))
  refine ⟨fun y => (surjInv hK.surjective y).1, s, h1, h5, fun b => h.injective (s b),
    h.isPart_old, h.disjoint_old, fun j x => (h.mem_iff j x).trans ⟨?_, ?_⟩, ?_, h.isPart,
    h.isPart_new, h.disjoint_new, fun k x hx hx' => h.apply_eq (k.1, s k.2) x hx ((hs _ _).1 hx'),
    fun y => ?_⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨(k.1, s.symm k.2), by simpa, (hs _ _).2 (by simpa)⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨(k.1, s k.2), hk, (hs _ _).1 hx⟩
  · simpa only [h5] using h.isOpen_rest
  · simpa only [h5] using h.mem_range_iff y

/-- **The frame and the complex structure of necks of one type** in the coordinates of the
product. -/
theorem exists_turn (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (ht : IsTwist f pairTwist) {F : Fin 4 → (x : K.piece) → TangentSpace (𝓡 4) x}
    (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
    {u : K.piece → ℍ[ℝ]} {J : Type} {X : TwistedSpace} {e : J → K.piece → X.toPiece}
    (he : ∀ j, Piece.IsPart (e j)) (hu : ∀ j,
      Piece.CarriesField (X := K.piece.reframe hF hFt) (e j) u X.complexField) :
    ∃ (A : N → Matrix (Fin 4) (Fin 4) ℝ) (b : N → ℍ[ℝ]),
      (∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) ∧
      (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      (∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧
      (∀ y, b y * b y = -1) ∧ (∀ (g : Fin 2 → ℤˣ) y, b (g • y) = b y) ∧
      ∀ j ⦃R : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : R → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄,
        IsProductPart (Fin 2 → ℤˣ) f R.frame univ τ A k →
          Piece.IsPart (fun x => e j (Φ (k.symm x))) ∧
          Piece.CarriesField (fun x => e j (Φ (k.symm x))) (fun x => b (k.symm x).2)
            X.complexField := by
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨l⟩⟩
  · exact ⟨fun _ => 1, fun _ => unitI, fun i k => contMDiff_const, fun _ => one_mem _,
      fun _ _ => rfl, contMDiff_const, fun _ => unitI_mul_self, fun _ _ => rfl, hJ.elim⟩
  have hp : ∀ j, Piece.IsPart (X := K.piece.reframe hF hFt) (e j) := fun j =>
    (hu j).choose_spec.1.isPart (he j).injective (he j).contMDiff (he j).map_smul
  have hu' : Piece.IsField (X := K.piece.reframe hF hFt) u := (hu l).isField (hp l) X.isField
  have hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame f i p) =
        ∑ j, A i j • F j (Φ p) := fun p => by
    obtain ⟨A, hA, hA'⟩ := hK.exists_matrix p
    obtain ⟨B, hB, hB'⟩ := (he l).exists_matrix (Φ p)
    obtain ⟨C, hC, hC'⟩ := (hp l).exists_matrix (Φ p)
    replace hC' : ∀ i, mfderiv (𝓡 4) (𝓡 4) (e l) (Φ p) (F i (Φ p)) =
      ∑ j, C i j • X.toPiece.frame j (e l (Φ p)) := hC'
    refine ⟨A * (B * C⁻¹), ?_, fun i => ((he l).bijective_mfderiv (Φ p)).1 ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      positivity
    · rw [hA', map_sum, map_sum]
      simp only [_root_.map_smul, hB', hC', sum_smul_sum_smul]
      rw [mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ hC.ne'.isUnit, mul_one]
  obtain ⟨A, hA1, hA2, hA3, hA⟩ := IsCylinderMap.exists_carriesField (P := K.piece.reframe hF hFt)
    hK.isCylinderMap hf ht hpos hu'
  refine ⟨A, fun y => u (Φ (0, y)), hA1, hA2, hA3, ?_, fun y => hu'.mul_self _, fun g y => ?_,
    fun j R τ k hk => ?_⟩
  · exact hu'.contMDiff.comp ((contMDiffOn_univ.1 (hK.isCylinderMap.contMDiffOn.mono
      fun _ _ => trivial)).comp (contMDiff_const.prodMk contMDiff_id))
  · exact (congrArg u (hK.isCylinderMap.smul g 0 y trivial)).trans (hu'.smul g _)
  · exact ⟨(hp j).comp (hA hk).1, (hu j).comp (hA hk).2 (hp j) (hA hk).1⟩

end FurtherProofs.PropertyP.SurfaceNeck.IsCylinder
