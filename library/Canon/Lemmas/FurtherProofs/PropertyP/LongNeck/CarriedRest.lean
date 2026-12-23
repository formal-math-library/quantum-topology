/-
Necks of a twisted space with a given frame and a given complex structure are taken out.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedExcision
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckPaths

/-!
# The rest of a neck with a given complex structure

A neck is taken out of a twisted space.  If the inclusion of the neck carries the complex structure
of a product with given rotations of the frame, then the rest has these at its ends.

## Main result

* `FurtherProofs.PropertyP.TwistedSpace.exists_isRest_of_carriesField`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **A neck is taken out** of a twisted space.  The rotations `A` of the frame and the complex
structure `c` of the neck are given. -/
theorem TwistedSpace.exists_isRest_of_carriesField {X : TwistedSpace} (hX : X.IsConnected)
    (hE : Module.finrank ℝ E' = 3) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    {Ψ : ℝ × N → X.toPiece} (hΨ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Ψ)
    (hΨA : ∀ ⦃P : Piece (Fin 2 → ℤˣ) pairTwist⦄ ⦃τ : P → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) P⦄,
      IsProductPart (Fin 2 → ℤˣ) f P.frame univ τ A k → Piece.IsPart (fun x => Ψ (k.symm x)) ∧
        Piece.CarriesField (fun x => Ψ (k.symm x)) (fun x => c (k.symm x).2) X.complexField)
    (hend : ∀ x ∉ Ψ '' {p | p.1 = 0}, ∀ t, ∃ y, t < X.time y ∧
      JoinedIn (Ψ '' {p | p.1 = 0})ᶜ x y) :
    ∃ (O : TwistedHalf (sheetsFrame id f) (lineEndTurn A) fun y => c (Sheets.proj y))
      (g : O.toPiece → X.toPiece) (ε : ℤˣ), O.IsRest f A c Sheets.mk X Ψ g ε := by
  obtain ⟨R, τ, j, hR⟩ := TwistedHalf.exists_isLine hE hf ht hA hA' hAg hc hc' hcg
  have hR' : R.IsTube f A c Sheets.mk τ j :=
    ⟨hR.isProductPart, hR.card_eq, hR.neckTime_eq, fun s t y _ => hR.neck_mk s t y,
      hR.complexField_eq⟩
  have h3 (p) : Ψ (j.symm (j p)) = Ψ p := congrArg Ψ (hR'.symm_coord p)
  have h4 {r : ℝ} (hr : 0 < r) :
      (fun x => Ψ (j.symm x)) '' {x | R.neckTime x ≤ r} = Ψ '' {p | |p.1| ≤ r + 2} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, y, rfl⟩ := hR'.coord_surjective z
      exact ⟨(t, y), (lineEndTime_le_iff hr).1 ((hR'.neckTime_coord t y).symm.trans_le hz),
        (h3 _).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨j p, (hR'.neckTime_coord p.1 p.2).trans_le ((lineEndTime_le_iff hr).2 hp), h3 p⟩
  have h6 : R.complexField = fun x => c (j.symm x).2 := by
    funext x
    obtain ⟨t, y, rfl⟩ := hR'.coord_surjective x
    rw [hR'.complexField_eq, hR'.symm_coord]
  obtain ⟨h1, h2⟩ := hΨA hR.isProductPart
  obtain ⟨Y, h, φ, O, l, hh, hhs, ⟨K, hK, hKh⟩, hhφ, hO⟩ :=
    X.exists_isComplement_of_carriesField R hR'.card_eq h1 (h6 ▸ h2) (by
      rw [h4 (by norm_num)]
      exact X.exists_joinedIn_compl hΨ hend _)
  obtain ⟨X', F, i, k, hU, ⟨hF, hFs, -, K', hK', hFK⟩, hFi, hFk⟩ := hO.exists_isUnion 1 le_rfl
  have h7 : ∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt (h ∘ F) x := by
    refine ⟨K' ∪ F ⁻¹' K, hK'.union ((hF.isOpenEmbedding.isInducing.isCompact_preimage_iff
      (by simp [hFs.range_eq])).2 hK), fun x hx => (Piece.isRotationAt_comp_iff
        (hh.contMDiff.mdifferentiable (by simp) _) (hF.contMDiff.mdifferentiable (by simp) _)
          (hFK x fun h => hx (.inl h))).2 (hKh (F x) fun h => hx (.inr h))⟩
  obtain ⟨ε, hε⟩ := isInvariant_number.part (((hh.comp hF).isConnected_iff (hhs.comp hFs)).2 hX)
    (hh.comp hF) (hhs.comp hFs) h7
  refine ⟨O, fun x => h (F (i x)), ε, R, τ, j, X', i, k, h ∘ F, hR', hU,
    ⟨hh.comp hF, hhs.comp hFs, hε⟩, fun x hx => ?_, fun x _ => rfl, fun t y ht => ?_⟩
  · obtain ⟨y, rfl⟩ := hhs x
    have h8 : y ∉ range φ := by
      rintro ⟨z, rfl⟩
      rw [hhφ] at hx
      exact hx (mem_range_self _)
    obtain ⟨z, rfl⟩ := hO.compl_subset h8
    exact ⟨z, (hO.neckTime_eq z h8).trans_lt (by norm_num), congrArg h (hFi z h8)⟩
  · refine (congrArg h (hFk _ ?_)).trans ((hhφ _).trans (h3 (t, y)))
    rw [hR'.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
    linarith

end FurtherProofs.PropertyP
