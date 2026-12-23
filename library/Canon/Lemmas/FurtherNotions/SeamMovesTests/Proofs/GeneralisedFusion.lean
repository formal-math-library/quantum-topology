/-
Associativity moves between markings by stars are paths of two generalised F-moves.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.RefiningSteps
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.FusionPath
import Canon.Lemmas.FurtherNotions.SeamMovesTests.SecondMove

/-!
# Associativity moves and generalised F-moves

A generalised F-move of Bakalov and Kirillov is an F-move with Z-moves before and after it, so it
leaves the distinguished edges free.  In a sphere with four holes two markings with different cuts
into pairs of pants are joined by an associativity move, up to their distinguished edges, exactly
when two generalised F-moves, one of them backwards, join them.

## Main result

* `FurtherNotions.SeamMoves.exists_isAssociativityMove_iff`
-/

open scoped Manifold ContDiff
open Surface.Planar FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X}

/-- In a sphere with four holes the associativity moves between markings by stars with one cut are
the A-moves of maximal markings. -/
theorem isAssociativityMove_iff_of_fourHoles (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1) :
    IsAssociativityMove M M' ↔ IsAMove M M' := by
  constructor
  · rintro ⟨φ, hφ, hφ', ho⟩
    have hM' := ncard_curves_eq_one hM hφ hφ' ho
    exact ⟨φ, ho, by simpa using isDrawnBelow_of_hasCutAt hS hM (.inl rfl) (by simpa using hφ),
      by simpa using isDrawnBelow_of_hasCutAt hS hM' (.inr rfl) (by simpa using hφ')⟩
  · rintro ⟨φ, ho, h₁, h₂⟩
    have h₁ : FurtherNotions.HasCutAt M φ (-1 : ℝ) := cut_of_isDrawnBelow (.inl rfl) (by simpa using h₁)
    have h₂ : FurtherNotions.HasCutAt M' φ (1 : ℝ) := cut_of_isDrawnBelow (.inr rfl) (by simpa using h₂)
    exact ⟨φ, by simpa using h₁, by simpa using h₂, ho⟩

/-- **Associativity moves are the paths `F⁻¹F`**, up to isotopy and the choice of the distinguished
edges.  Let `M` and `M'` be different markings by stars of a sphere with four holes, each with one
cut into two pairs of pants.  An associativity move joins them exactly when generalised F-moves lead
from both to one marking. -/
theorem exists_isAssociativityMove_iff [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    (hM : M.curves.ncard = 1) (hM' : M'.curves.ncard = 1)
    (hU : ∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3)
    (hU' : ∀ U, IsCutComponent I M'.curves U → IsOfType U 0 0 3) (hne : ¬ IsSame M M') :
    (∃ N N', IsSame M N ∧ IsSame M' N' ∧ (IsAssociativityMove N N' ∨ IsAssociativityMove N' N)) ↔
      ∃ K, (∃ P Q, IsSame M P ∧ IsFMove P Q ∧ IsSame Q K) ∧
        ∃ P Q, IsSame M' P ∧ IsFMove P Q ∧ IsSame Q K := by
  change _ ↔ ∃ K, Refines M K ∧ Refines M' K
  have hcard : ∀ {M N : Marking X}, M.curves.ncard = 1 → IsSame M N → N.curves.ncard = 1 := by
    intro M N hM hMN
    obtain ⟨g, -, hc, -⟩ := isSame_iff.1 hMN
    rw [← hc, curves_image, Set.ncard_image_of_injective _
      (g : S ≃ₜ S).injective.image_injective, hM]
  constructor
  · have key : ∀ {N N' : Marking X}, N.curves.ncard = 1 → IsAssociativityMove N N' →
        ∃ K, Refines N K ∧ Refines N' K := fun hN h => by
      obtain ⟨L, -, h₁, h₂⟩ := ((isAssociativityMove_iff_of_fourHoles hS hN).1 h).exists_isFMove
      exact ⟨L, h₁, h₂⟩
    rintro ⟨N, N', hN, hN', h | h⟩
    · obtain ⟨K, h₁, h₂⟩ := key (hcard hM hN) h
      exact ⟨K, h₁.congr hN (.refl K), h₂.congr hN' (.refl K)⟩
    · obtain ⟨K, h₁, h₂⟩ := key (hcard hM' hN') h
      exact ⟨K, h₂.congr hN (.refl K), h₁.congr hN' (.refl K)⟩
  · rintro ⟨K, h, h'⟩
    have := X.t2Space
    have size_eq : ∀ {M : Marking X}, (∀ U, IsCutComponent I M.curves U → IsOfType U 0 0 3) →
        size M = 0 := fun hU => size_eq_zero_iff.2 fun U h => ⟨3, le_rfl, hU U h⟩
    -- the other marking has no cuts, so its only piece has four boundary circles
    have hcut : ∀ {M : Marking X}, M.curves.ncard = 1 → Refines M K → ∃ R a φ i j,
        FurtherTheorems.MaximalMarkings.HasCutAt K R a φ i j M ∧ a.card = 3 ∧
          φ '' openHoledDisc R a = I.interior S := fun {M} hM h => by
      obtain ⟨R, a, φ, i, j, h⟩ | ⟨U, N, hMN, hU₀, hN⟩ := h.exists_cut
      · obtain ⟨b, r, N, hN, hMN, -⟩ := id h
        obtain ⟨-, -, -, -, hφ, -⟩ := hN.covers hS (hcard hM hMN)
        have h₁ := h.isLowerChart.isOfType
        rw [hφ] at h₁
        have := (h₁.type_unique (hS.interior I X.finrank_eq_two)).2.2
        exact ⟨R, a, φ, i, j, h, by omega, hφ⟩
      · obtain ⟨x, hx, rfl⟩ := hN.isCutComponent
        exact (K.not_isOfType_piece hS (by norm_num) hx hU₀).elim
    obtain ⟨R, a, φ, i, j, h, ha, hφ⟩ := hcut hM h
    obtain ⟨_, _, _, _, _, h', -, hφ'⟩ := hcut hM' h'
    obtain ⟨i', j', h'⟩ := h'.exists_hasCutAt h.isLowerChart (hφ'.trans hφ.symm)
    -- both cuts surround two of three holes in a row
    obtain ⟨D, hD⟩ := h.isLowerChart.exists_hasCutAt (i := 0) (j := 2) (by omega)
    have h₁ := hD.size_add
    have h₂ := h.size_add
    have h₃ := h'.size_add
    have h₄ := h.add_le
    have h₅ := h'.add_le
    rw [size_eq hU] at h₂
    rw [size_eq hU'] at h₃
    obtain rfl : j = 2 := by omega
    obtain rfl : j' = 2 := by omega
    have hii : i ≠ i' := fun e => hne (h.isSame (e ▸ h'))
    have key : ∀ {M M' : Marking X}, FurtherTheorems.MaximalMarkings.HasCutAt K R a φ 0 2 M →
        FurtherTheorems.MaximalMarkings.HasCutAt K R a φ 1 2 M' → M.curves.ncard = 1 →
        ∃ N N', IsSame M N ∧ IsSame M' N' ∧ IsAssociativityMove N N' := fun h h' hM => by
      obtain ⟨b, r, N, hN, hMN, hl, hi⟩ := h
      obtain ⟨b', r', N', hN', hMN', hl', hi'⟩ := h'
      obtain ⟨L, L', hL, hL', hA⟩ :=
        hN.exists_isAMove hN' ha (Finset.card_eq_zero.1 hl) hi hl' hi'
      exact ⟨L, L', hMN.trans hL, hMN'.trans hL',
        (isAssociativityMove_iff_of_fourHoles hS (hcard hM (hMN.trans hL))).2 hA⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 ∨ i = 1 ∧ i' = 0 := by omega
    · obtain ⟨N, N', hN, hN', h⟩ := key h h' hM
      exact ⟨N, N', hN, hN', .inl h⟩
    · obtain ⟨N', N, hN', hN, h⟩ := key h' h hM'
      exact ⟨N, N', hN, hN', .inr h⟩

end FurtherNotions.SeamMoves
