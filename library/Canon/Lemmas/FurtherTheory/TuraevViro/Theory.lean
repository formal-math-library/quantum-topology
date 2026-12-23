import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismStateSum
import Canon.Lemmas.FurtherTheory.TuraevViro.GradedVectorSpaces

/-!
# The Turaev–Viro theory in other bases

The Turaev–Viro theory can be computed in any bases of the state spaces of the triangles.  For the
complex vector spaces graded by a finite group, with the associator twisted by a 3-cocycle, it is
Dijkgraaf–Witten theory.

* `FurtherTheory.stateSum_eq_matrix`: the state sum of a bordism.
* `FurtherTheory.isTuraevViroTQFT_iff_computes`: the theory in given bases.
* `FurtherTheory.isTuraevViroTQFT_dwTQFT`: the theory of graded vector spaces.
-/

open CategoryTheory MonoidalCategory DefectTQFT TensorCat FurtherTheory.StateSumBases

universe u v u₁

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- The state sum of a bordism is the one in Mathlib's bases. -/
theorem stateSum_eq_matrix (hC : IsFiniteSemisimpleSpherical k C)
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂) :
    t.stateSum S = (basisCoordinates S fun _ _ _ => Module.finBasis k _).matrix t :=
  BordismStateSum.stateSum_eq_relativeStateSum t hC hS hdim

variable (S) in
/-- **The Turaev–Viro theory in given bases** of the state spaces of the triangles. -/
theorem isTuraevViroTQFT_iff_computes (b : TriangleBases k C)
    (T : BordismB.TQFT 2 (ModuleCat.{u} k)) :
    IsTuraevViroTQFT S T ↔ (IsFiniteSemisimpleSpherical k C ∧
      IsAdditiveSpherical.categoryDim k C ≠ 0 ∧
      ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) ∧
      (basisCoordinates S b).Computes T := by
  constructor
  · rintro ⟨hC, hdim, hS, ι, hinj, hrange, hmap, hunit, hmul⟩
    refine ⟨⟨hC, hdim, hS⟩, Coordinates.Computes.change ?_
      (basisChange S (fun _ _ _ => Module.finBasis k _) b)⟩
    refine ⟨ι, hinj, fun X τ W t ht => ?_, fun X Y W τ₁ τ₂ t y => ?_, hunit,
      fun X Y τ₁ τ₂ τ f₁ f₂ h a a' c hc => hmul X Y τ₁ τ₂ τ f₁ f₂ h a a' c hc.1 hc.2⟩
    · exact (hrange X τ W t ht).trans (by rw [stateSum_eq_matrix hC hdim hS]; rfl)
    · exact (hmap X Y W τ₁ τ₂ t y).trans (by rw [stateSum_eq_matrix hC hdim hS]; rfl)
  · rintro ⟨⟨hC, hdim, hS⟩, h⟩
    obtain ⟨ι, hinj, hrange, hmap, hunit, hmul⟩ := h.change
      (basisChange S b fun _ _ _ => Module.finBasis k _)
    refine ⟨hC, hdim, hS, ι, hinj, fun X τ W t ht => ?_, fun X Y W τ₁ τ₂ t y => ?_, hunit,
      fun X Y τ₁ τ₂ τ f₁ f₂ h a a' c hc hc' => hmul X Y τ₁ τ₂ τ f₁ f₂ h a a' c ⟨hc, hc'⟩⟩
    · exact (hrange X τ W t ht).trans (by rw [stateSum_eq_matrix hC hdim hS]; rfl)
    · exact (hmap X Y W τ₁ τ₂ t y).trans (by rw [stateSum_eq_matrix hC hdim hS]; rfl)

section GaugeTheory

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle}
  (hα : groupCohomology.IsMulCocycle₃B α) {n : ℕ} (f : Fin n ≃ G)

/-- **The Turaev–Viro theory of graded vector spaces is Dijkgraaf–Witten theory.** -/
theorem isTuraevViroTQFT_dwTQFT :
    IsTuraevViroTQFT (GradedLines.family (invertedCocycle α hα) f) (FiniteGauge.dwTQFT α hα) :=
  (isTuraevViroTQFT_iff_computes _ (fun _ _ _ => Module.finBasis ℂ _) _).2
    ⟨⟨VecG.isFiniteSemisimpleSpherical, GradedLines.categoryDim_ne_zero _,
      GradedLines.existsUnique_iso_family _ f⟩, computes_dwTQFT hα f _⟩

end GaugeTheory

end FurtherTheory

end
