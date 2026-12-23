import Canon.Lemmas.InfinityCat.GenerationDetects.Boxes
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UnderObjectsSlice
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows and transport along edges

Let `c ⟶ G d` be a universal arrow and `f` an edge of the source of `G`.  If composition with `f`
is an equivalence on the maps out of `d`, then composition with `G f` is one on the maps out of
`c`.  Both are transports in left fibrations over the source of `G`, the objects under `d` and the
objects under `c` along `G`, and these have the same objects under the universal arrow up to
trivial fibrations.

## Main results

* `InfinityCat.IsUniversalArrow.solvesBoxes_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open HomInitial (endMap)

variable {S S' M C D : SSet.{u}}

/-- Extension of sections over an edge passes to retracts over the base. -/
theorem SolvesBoxes.of_comp_eq_id {π : S ⟶ D} {π' : M ⟶ D} {e : Δ[1] ⟶ D} (h : SolvesBoxes π' e)
    (s : S ⟶ M) (r : M ⟶ S) (hsr : s ≫ r = 𝟙 S) (hr : r ≫ π = π') : SolvesBoxes π e := by
  have hs : s ≫ π' = π := by rw [← hr, reassoc_of% hsr]
  intro B A a b ha hb hab
  obtain ⟨l, hla, hlb, hl⟩ := h A (a ≫ s) (b ≫ s) (by rw [Category.assoc, hs, ha])
    (by rw [Category.assoc, hs, hb]) (by rw [reassoc_of% hab])
  exact ⟨l ≫ r, by rw [reassoc_of% hla, hsr, Category.comp_id],
    by rw [reassoc_of% hlb, hsr, Category.comp_id], by rw [Category.assoc, hr, hl]⟩

/-- Sections of a base change over an edge are sections over the image of the edge. -/
theorem SolvesBoxes.of_isPullback {t : S' ⟶ S} {π' : S' ⟶ D} {π : S ⟶ C} {g : D ⟶ C}
    (sq : IsPullback t π' π g) {e : Δ[1] ⟶ D} (h : SolvesBoxes π' e) : SolvesBoxes π (e ≫ g) := by
  intro B A a b ha hb hab
  obtain ⟨l, hla, hlb, hl⟩ := h A (sq.lift a (fst _ _ ≫ e) (by rw [ha, Category.assoc]))
    (sq.lift b (endMap 1 B ≫ fst _ _ ≫ e) (by rw [hb]; simp only [Category.assoc]))
    (sq.lift_snd _ _ _) (sq.lift_snd _ _ _) (sq.hom_ext
      (by rw [Category.assoc, sq.lift_fst, Category.assoc, sq.lift_fst, hab])
      (by
        rw [Category.assoc, sq.lift_snd, Category.assoc, sq.lift_snd]
        simp [endMap]))
  refine ⟨l ≫ t, ?_, ?_, ?_⟩
  · rw [reassoc_of% hla, sq.lift_fst]
  · rw [reassoc_of% hlb, sq.lift_fst]
  · rw [Category.assoc, sq.w, reassoc_of% hl]

/-- Extension of sections over an edge passes along trivial fibrations over the base. -/
theorem SolvesBoxes.of_trivialFibration {π : S ⟶ D} {π' : M ⟶ D} {e : Δ[1] ⟶ D}
    (h : SolvesBoxes π' e) (hπ : leftFibrations π) {φ : S ⟶ M} (hφ : trivialFibrations φ)
    (hφπ : φ ≫ π' = π) : SolvesBoxes π e := by
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over φ fun n => hφ ∂Δ[n].ι (.infer_property _)
  obtain ⟨H, -, H₀, H₁, hH⟩ := IsInitialOver.exists_cylinder_lift (π := φ) (⊥ : S.Subcomplex)
    (fst _ _ ≫ Subcomplex.isInitialBot.to S) (g₀ := φ ≫ s) (g₁ := 𝟙 S)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _) (fst _ _ ≫ φ)
    (by ext d ⟨⟨_, hx⟩, _⟩; exact hx.elim)
    (by rw [Category.assoc, hs, Category.comp_id, ι₀_fst_assoc])
    (by rw [Category.id_comp, ι₁_fst_assoc]) fun k c _ n σ τ hστ _ => by
      have := hφ ∂Δ[n + 1].ι (.infer_property _)
      have sq : CommSq σ ∂Δ[n + 1].ι φ τ := ⟨hστ⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  exact SolvesBoxes.of_retract hπ φ s H hφπ (by rw [← hφπ, reassoc_of% hs]) H₀ H₁
    (by rw [← hφπ, reassoc_of% hH]) h

variable [Quasicategory C] [Quasicategory D]

open underObjects in
/-- **Universal arrows and edges.**  For a universal arrow `c ⟶ G d`, sections of the slice under
`c` over the image of an edge extend when those of the slice under `d` over the edge do. -/
theorem IsUniversalArrow.solvesBoxes_comp {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) {f : Δ[1] ⟶ D}
    (h : SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) f) :
    SolvesBoxes (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) (f ≫ G) := by
  have := quasicategory G c
  obtain ⟨Θ, _, hΘ⟩ := exists_isIso_pullback_altSlice (𝟙 D) d
  obtain ⟨Θ', _, hΘ'⟩ := exists_isIso_pullback_altSlice G c
  have h₁ : SolvesBoxes (base (𝟙 D) ((base G c).app _ (ofEdge e))) f := by
    rw [base_ofEdge]
    refine h.of_comp_eq_id (Θ ≫ pullback.fst _ _)
      (pullback.lift (𝟙 _) (altSlice.forget _) (by rw [Category.id_comp, Category.comp_id]) ≫ inv Θ)
      ?_ ?_
    · have e : pullback.fst (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) (𝟙 D) ≫
          pullback.lift (𝟙 _) (altSlice.forget _) (by rw [Category.id_comp, Category.comp_id]) =
            𝟙 _ := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, Category.id_comp, Category.comp_id])
        (by rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.condition,
          Category.comp_id])
      rw [Category.assoc, reassoc_of% e, IsIso.hom_inv_id]
    · rw [Category.assoc, ← hΘ, IsIso.inv_hom_id_assoc, pullback.lift_snd]
  have h₂ : SolvesBoxes (base (𝟙 _) (ofEdge e) ≫ base G c) f :=
    h₁.of_trivialFibration ((leftFibrations_base _ _).comp (leftFibrations_base _ _))
      (trivialFibrations_postcomp (leftFibrations_base G c) _) (mk_base _ _ _ _)
  have hΦ := trivialFibrations_base_of_isStronglyInitial (isStronglyInitial_of_isUniversalArrow he)
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over _ fun n => hΦ ∂Δ[n].ι (.infer_property _)
  refine SolvesBoxes.of_isPullback (IsPullback.of_hasPullback (altSlice.forget _) G)
    (h₂.of_comp_eq_id (inv Θ' ≫ s) (base _ _ ≫ Θ') ?_ ?_)
  · rw [Category.assoc, reassoc_of% hs, IsIso.inv_hom_id]
  · rw [Category.assoc, hΘ']

end InfinityCat
