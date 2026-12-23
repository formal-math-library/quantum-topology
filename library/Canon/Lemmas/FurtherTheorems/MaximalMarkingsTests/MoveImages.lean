/-
Homeomorphisms of a surface permute its maximal markings and keep the moves between them.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image

/-!
# Moves and homeomorphisms

The pictures which define the moves may be drawn on a surface by any chart.  So a homeomorphism of
the surface carries every move to a move of the same kind.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_perm_image`: a homeomorphism which fixes the boundary acts on
  the maximal markings, and two of them are joined by a move exactly when their images are.
-/

open scoped Manifold ContDiff
open Set Surface.Planar FurtherTheory BordismPresentation
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} (h : homeoGroup X.orientation (∅ : Set S))

/-- A change of a distinguished edge goes to one. -/
theorem IsZMove.image (hMN : IsZMove M N) : IsZMove (image h M) (image h N) := by
  obtain ⟨hc, hp, he, A, hA, B, hB, hd⟩ := hMN
  have hi : Function.Injective fun A : Set S => (h : S ≃ₜ S) '' A :=
    (h : S ≃ₜ S).injective.image_injective
  refine ⟨by rw [curves_image, curves_image, hc], by rw [points_image, points_image, hp],
    by rw [edges_image, edges_image, he], (h : S ≃ₜ S) '' A, ?_, (h : S ≃ₜ S) '' B, ?_, ?_⟩
  · rw [distinguished_image]
    exact mem_image_of_mem _ hA
  · rw [distinguished_image]
    exact fun hB' => hB (hi.mem_set_image.1 hB')
  · rw [distinguished_image, distinguished_image, hd, image_insert_eq, image_sdiff hi,
      image_singleton]

/-- A half twist of a trinion goes to one. -/
theorem IsBMove.image (hMN : IsBMove M N) : IsBMove (image h M) (image h N) := by
  obtain ⟨φ, hU, hM, hN⟩ := hMN
  exact ⟨(h : S ≃ₜ S) ∘ φ, image_comp (h : S ≃ₜ S) φ _ ▸ agreeOutside_image h hU,
    isDrawnBelow_image h hM, isDrawnBelow_image h hN⟩

/-- An exchange of meridian and longitude goes to one. -/
theorem IsSMove.image [T2Space S] (hMN : IsSMove M N) : IsSMove (image h M) (image h N) := by
  obtain ⟨c, hc, φ, hφ, hl, hr, s, t, hs, ht, hi⟩ := hMN
  refine ⟨(h : S ≃ₜ S) '' c, curves_image h M ▸ mem_image_of_mem _ hc, (h : S ≃ₜ S) ∘ φ,
    isDrawnBelow_image h hφ, mem_image_of_mem _ hl, mem_image_of_mem _ hr, h * s * h⁻¹,
    h * t * h⁻¹, Markings.isLeftDehnTwist_conj h hs, ?_, ?_⟩
  · rw [image_comp]
    exact Markings.isLeftDehnTwist_conj h ht
  · have := ((isImage_image h N).symm.trans hi).trans (isImage_image h M)
    simpa [mul_assoc] using this

/-- A homeomorphism carries a maximal marking, up to isotopy, to a maximal one. -/
theorem exists_toMarkingClass_eq_image (a : MaximalMarkingClass X) :
    ∃ b : MaximalMarkingClass X, ∀ M : Marking X,
      a.toMarkingClass = ⟦M⟧ → b.toMarkingClass = ⟦image h M⟧ := by
  obtain ⟨_, N, rfl, hN⟩ := a
  refine ⟨⟨_, image h N, rfl, fun U hU => ?_⟩, fun M hM =>
    Quotient.sound (equiv_image h (Quotient.exact hM))⟩
  rw [curves_image] at hU
  obtain ⟨V, hV, rfl⟩ := exists_piece_of_image h hU
  obtain ⟨n, hn, hT⟩ := hN V hV
  exact ⟨n, hn, hT.of_homeomorph ((h : S ≃ₜ S).image V)⟩

/-- **Homeomorphisms act on the maximal markings and keep their moves.** -/
theorem exists_perm_image [T2Space S] : ∃ π : Equiv.Perm (MaximalMarkingClass X),
    (∀ a (M N : Marking X), a.toMarkingClass = ⟦M⟧ → Marking.IsImage (h : S ≃ₜ S) M N →
      (π a).toMarkingClass = ⟦N⟧) ∧
    ∀ e, (e.map π ∈ cutMoves X ↔ e ∈ cutMoves X) ∧ (e.map π ∈ moves X ↔ e ∈ moves X) := by
  choose π hπ using fun h => exists_toMarkingClass_eq_image (X := X) h
  have hinv : ∀ h a, π h⁻¹ (π h a) = a := fun h a => by
    obtain ⟨M, hM⟩ := Quotient.exists_rep a.toMarkingClass
    have := hπ h⁻¹ _ _ (hπ h a M hM.symm)
    rw [← eq_image h⁻¹ (isImage_image h M).symm, hM] at this
    exact Subtype.ext this
  have hjoin : ∀ {r : Marking X → Marking X → Prop},
      (∀ h M N, r M N → r (image h M) (image h N)) → ∀ h e, e ∈ joinedPairs r →
        e.map (π h) ∈ joinedPairs r := by
    rintro r hr h _ ⟨a, b, rfl, M, N, hMN, hM, hN⟩
    exact ⟨π h a, π h b, Sym2.map_mk _ _ _, _, _, hr h M N hMN, (hπ h a M hM.symm).symm,
      (hπ h b N hN.symm).symm⟩
  have hiff : ∀ {T : Set (Sym2 (MaximalMarkingClass X))},
      (∀ h, ∀ e ∈ T, e.map (π h) ∈ T) → ∀ e, e.map (π h) ∈ T ↔ e ∈ T := fun hT e => by
    refine ⟨fun he => ?_, hT h e⟩
    have := hT h⁻¹ _ he
    rwa [Sym2.map_map, show π h⁻¹ ∘ π h = id from funext (hinv h), Sym2.map_id, id] at this
  have hcut : ∀ h, ∀ e ∈ cutMoves X, e.map (π h) ∈ cutMoves X := hjoin fun h M N hMN =>
    hMN.imp (·.image h) (·.imp (isFMove_image h) (isAMove_image h))
  refine ⟨⟨π h, π h⁻¹, hinv h, fun a => by simpa using hinv h⁻¹ a⟩, fun a M N hM hMN => ?_,
    fun e => ⟨hiff hcut e, hiff (fun h e he => ?_) e⟩⟩
  · rw [eq_image h hMN]
    exact hπ h a M hM
  · exact he.imp (hcut h e) (hjoin (fun h M N hMN => hMN.imp (·.image h) (·.image h)) h e)

end FurtherTheorems.MaximalMarkings
