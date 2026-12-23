import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov
import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Filtrations with exact complexes of graded pieces

A homological functor vanishes on an object with a finite filtration if it takes the complex of
graded pieces to exact complexes.

## Main results

* `FurtherNotions.WebsterWilliamson.isPostnikov`: the filtration cuts the complex of graded pieces into
  distinguished triangles.
* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_isGradedComplex`: an object with only one graded
  piece.
* `FurtherNotions.WebsterWilliamson.isZero_shift_obj`
-/

open CategoryTheory Limits Pretriangulated WebsterWilliamson StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {F : C} {K : CochainComplex C ℤ}

/-- The complex of graded pieces of a filtration is cut into distinguished triangles by the shifted
steps. -/
theorem isPostnikov (h : IsGradedComplex F K) : IsPostnikov K F := by
  obtain ⟨T, i, g, δ, hT, hd, a, b, ha, hb, ⟨e⟩⟩ := h
  let σ (p : ℤ) := shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)
  let ρ (p : ℤ) : T p ≅ ((T p)⟦p⟧)⟦-p⟧ := (shiftFunctorCompIsoId C p (-p) (by lia)).symm.app (T p)
  choose v hv using fun p ↦ (shiftFunctor C (-p)).map_surjective ((ρ p).inv ≫ g p)
  choose u hu using fun p ↦ (shiftFunctor C (-p)).map_surjective
    (δ p ≫ (ρ (p + 1)).hom⟦(1 : ℤ)⟧' ≫ (σ p).inv.app ((T (p + 1))⟦p + 1⟧))
  have hw (p : ℤ) : ∃ w : (T (p + 1))⟦p + 1⟧ ⟶ ((T p)⟦p⟧)⟦(1 : ℤ)⟧,
      Triangle.mk (v p) (u p) w ∈ distTriang C := by
    obtain ⟨w, hw⟩ := (shiftFunctor C (-p)).map_surjective ((-p).negOnePow •
      ((σ p).hom.app ((T (p + 1))⟦p + 1⟧) ≫ (ρ (p + 1)).inv⟦(1 : ℤ)⟧' ≫
        (-(shiftFunctor C 1).map (i p)) ≫ (ρ p).hom⟦(1 : ℤ)⟧' ≫
          (shiftFunctorComm C 1 (-p)).inv.app ((T p)⟦p⟧)))
    refine ⟨w, (Triangle.shift_distinguished_iff _ (-p)).1 ?_⟩
    let ε : (K.X p)⟦-p⟧ ≅ (K.X p)⟦-p⟧ :=
      ⟨(-p).negOnePow • 𝟙 _, (-p).negOnePow • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
    refine isomorphic_distinguished _ (rot_of_distTriang _ (hT p)) _ (Triangle.isoMk _ _ (ρ p).symm
      ε ((σ p).app _ ≪≫ (shiftFunctor C (1 : ℤ)).mapIso (ρ (p + 1)).symm) ?_ ?_ ?_)
    · change ((-p).negOnePow • (shiftFunctor C (-p)).map (v p)) ≫ ((-p).negOnePow • 𝟙 _) =
        (ρ p).inv ≫ g p
      simp [hv, smul_smul]
    · change ((-p).negOnePow • (shiftFunctor C (-p)).map (u p)) ≫ (σ p).hom.app _ ≫
        (ρ (p + 1)).inv⟦(1 : ℤ)⟧' = ((-p).negOnePow • 𝟙 _) ≫ δ p
      simp [hu, ← Functor.map_comp]
    · change ((-p).negOnePow • (shiftFunctor C (-p)).map w ≫
        (shiftFunctorComm C 1 (-p)).hom.app ((T p)⟦p⟧)) ≫ (ρ p).inv⟦(1 : ℤ)⟧' =
          ((σ p).hom.app _ ≫ (shiftFunctor C 1).map (ρ (p + 1)).inv) ≫
            (-(shiftFunctor C 1).map (i p))
      simp [hw, smul_smul, ← Functor.map_comp]
  choose w hw using hw
  have hi (p : ℤ) (hp : p < a) : IsIso (i p) :=
    (Triangle.isZero₃_iff_isIso₁ _ (hT p)).1 ((shiftFunctor C (-p)).map_isZero (ha p hp))
  refine ⟨fun p ↦ (T p)⟦p⟧, v, u, w, hw, fun p ↦ (shiftFunctor C (-p)).map_injective ?_,
    ⟨b, fun p hp ↦ (shiftFunctor C p).map_isZero (hb p hp)⟩, a - 1, fun p hp ↦ ⟨ha p (by lia), ?_⟩⟩
  · have h := (σ p).inv.naturality (v (p + 1))
    dsimp at h
    rw [Functor.map_comp, hu, Category.assoc, Category.assoc, ← h, hv, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_assoc, reassoc_of% (hd p), Iso.hom_inv_id_app]
    exact Category.comp_id _
  · have hF (p : ℤ) (hp : p ≤ a) : Nonempty (T p ≅ F) := by
      induction p, hp using Int.leInductionDown with
      | base => exact ⟨e⟩
      | pred p hp ih =>
        obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
        rw [add_sub_cancel_right]
        have := hi p (by lia)
        exact ih.map ((asIso (i p)).symm ≪≫ ·)
    exact (hF p (by lia)).map (shiftFunctor C p).mapIso

/-- An object with a finite filtration that has only one graded piece is this piece. -/
theorem nonempty_iso_of_isGradedComplex (h : IsGradedComplex F K) {p : ℤ}
    (hK : ∀ q ≠ p, IsZero (K.X q)) : Nonempty (F ≅ (K.X p)⟦-p⟧) := by
  obtain ⟨T, i, g, δ, hT, -, a, b, ha, hb, ⟨e⟩⟩ := h
  have hi (q : ℤ) (hq : q ≠ p) : IsIso (i q) :=
    (Triangle.isZero₃_iff_isIso₁ _ (hT q)).1 ((shiftFunctor C (-q)).map_isZero (hK q hq))
  have h₀ (q : ℤ) (hq : q ≤ max b (p + 1)) (hq' : p < q) : IsZero (T q) := by
    induction q, hq using Int.leInductionDown with
    | base => exact hb _ (le_max_left _ _)
    | pred q hq ih =>
      have := hi (q - 1) hq'.ne'
      have := (asIso (i (q - 1))).symm
      rw [sub_add_cancel] at this
      exact (ih (by lia)).of_iso this
  have h₁ : IsZero (T (p + 1)) := h₀ _ (le_max_right _ _) (by lia)
  have h₂ := (Triangle.isZero₁_iff_isIso₂ _ (hT p)).1 h₁
  have hF (q : ℤ) (hq : q ≤ p) : Nonempty (T q ≅ (K.X p)⟦-p⟧) := by
    induction q, hq using Int.leInductionDown with
    | base => exact ⟨@asIso _ _ _ _ _ h₂⟩
    | pred q hq ih =>
      have := hi (q - 1) (by lia)
      have := (asIso (i (q - 1))).symm
      rw [sub_add_cancel] at this
      exact ih.map (this ≪≫ ·)
  obtain hp | hp := le_or_gt a p
  · exact (hF a hp).map (e.symm ≪≫ ·)
  · have h₃ : IsZero (T a) := (le_total a (max b (p + 1))).elim (h₀ a · hp)
      fun h ↦ hb a ((le_max_left _ _).trans h)
    exact ⟨e.symm ≪≫ h₃.iso ((shiftFunctor C (-p)).map_isZero (ha p hp))⟩

variable {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- **Filtrations with exact complexes of graded pieces.** A homological functor vanishes on an
object with a finite filtration if it takes the complex of graded pieces to exact complexes. -/
theorem isZero_shift_obj (h : IsGradedComplex F K)
    (hK : ∀ j : ℤ, (((H.shift j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic)
    (j : ℤ) : IsZero ((H.shift j).obj F) := by
  obtain ⟨S, v, u, w, hT, hd, ⟨b, hb⟩, a, ha⟩ := isPostnikov h
  have hv (p : ℤ) : ∀ j : ℤ, Mono ((H.shift j).map (v p)) := by
    obtain hp | hp := le_total b p
    · exact fun j ↦ ((H.shift j).map_isZero (hb p hp)).mono _
    induction p, hp using Int.leInductionDown with
    | base => exact fun j ↦ ((H.shift j).map_isZero (hb b le_rfl)).mono _
    | pred p hp ih =>
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
      rw [add_sub_cancel_right]
      intro j
      let G := H.shift (j - 1)
      have := ih (j - 1)
      have h₀ : v (p + 1) ≫ K.d (p + 1) (p + 1 + 1) = 0 := by
        rw [← hd, ← Category.assoc]
        exact (congrArg (· ≫ _) (comp_distTriang_mor_zero₁₂ _ (hT (p + 1)))).trans zero_comp
      obtain ⟨Y, π, _, x, hx⟩ := ((HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp)
        (by simp)).1 (hK (j - 1) (p + 1))).exact_up_to_refinements (G.map (v (p + 1)))
        ((G.map_comp _ _).symm.trans ((congrArg _ h₀).trans (G.map_zero _ _)))
      have hu : Epi (G.map (u p)) := epi_of_epi_fac <| (cancel_mono (G.map (v (p + 1)))).1 <|
        (Category.assoc x _ _).trans ((congrArg (x ≫ ·)
          ((G.map_comp _ _).symm.trans (congrArg _ (hd p)))).trans hx.symm)
      exact (H.homologySequence_mono_shift_map_mor₁_iff _ (hT p) (j - 1) j (by lia)).2
        ((H.homologySequence_epi_shift_map_mor₂_iff _ (hT p) (j - 1) j (by lia)).1 hu)
  obtain ⟨h₁, ⟨e⟩⟩ := ha a le_rfl
  have := hv a (j - a)
  exact ((IsZero.of_mono ((H.shift (j - a)).map (v a)) ((H.shift (j - a)).map_isZero h₁)).of_iso
    ((H.shift (j - a)).mapIso e.symm)).of_iso ((H.shiftIso a (j - a) j (by lia)).symm.app F)

end FurtherNotions.WebsterWilliamson
