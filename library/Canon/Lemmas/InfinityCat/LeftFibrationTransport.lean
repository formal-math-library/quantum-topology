import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Base changes of a left fibration along equivalent maps

An invertible transformation between two maps into the base of a left fibration lifts from either
end, and two lifts with a common end are joined by vertical paths.  So the base changes along the
two maps are equivalent over the source, compatibly up to equivalence with their maps to the
total space.

## Main results

* `SSet.leftFibrations.exists_isEquivalenceOver_of_invertibleTransformation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat (IsInvertibleTransformation)

namespace SSet.leftFibrations

variable {Y B P : SSet.{u}} {q : Y ⟶ B}

/-- Two lifts of a homotopy with the same start end in points joined by a vertical path. -/
theorem exists_verticalPath_of_start (hq : leftFibrations q) (H H' : P ⊗ Δ[1] ⟶ Y)
    (h : H ≫ q = H' ≫ q) (h₀ : ι₀ ≫ H = ι₀ ≫ H') :
    ∃ γ : P ⟶ VerticalPath q, γ ≫ VerticalPath.source q = ι₁ ≫ H ∧
      γ ≫ VerticalPath.target q = ι₁ ≫ H' := by
  obtain ⟨Φ, hΦ, -, -⟩ := (hq.leftFibrations_ends).exists_homotopy_lift
    (⊥ : P.Subcomplex).ι (pullback.lift H H' h)
    (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ ι₀ ≫ H ≫ VerticalPath.refl q) (ι₀ ≫ H ≫ VerticalPath.refl q)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, VerticalPath.ends_fst,
          VerticalPath.refl_source, Category.comp_id]
      · simp only [Category.assoc, pullback.lift_snd, VerticalPath.ends_snd,
          VerticalPath.refl_target, Category.comp_id, h₀])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  exact ⟨ι₁ ≫ Φ,
    by rw [Category.assoc, ← VerticalPath.ends_fst, reassoc_of% hΦ, pullback.lift_fst],
    by rw [Category.assoc, ← VerticalPath.ends_snd, reassoc_of% hΦ, pullback.lift_snd]⟩

/-- Lifts from the end `1` along an invertible transformation, in the order of `⊗`. -/
theorem exists_lift_from_one [Quasicategory B] (hq : leftFibrations q) (G : P ⊗ Δ[1] ⟶ B)
    (hG : IsInvertibleTransformation G) (w : P ⟶ Y) (hw : w ≫ q = ι₁ ≫ G) :
    ∃ L : P ⊗ Δ[1] ⟶ Y, ι₁ ≫ L = w ∧ L ≫ q = G := by
  have e₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P) ≫ (β_ (Δ[1] : SSet.{u}) P).hom =
      ι₁ := by
    ext <;> rfl
  obtain ⟨l, -, hl, hlq⟩ := hq.exists_homotopy_lift_one (⊥ : P.Subcomplex) ((β_ _ _).hom ≫ G)
    (snd _ _ ≫ (⊥ : P.Subcomplex).ι ≫ w) w
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
    (by rw [reassoc_of% e₁, hw]) fun b => by
      have e : lift (𝟙 (Δ[1] : SSet.{u})) (const b) ≫ (β_ (Δ[1] : SSet.{u}) P).hom =
          lift (const b) (𝟙 _) := by
        ext <;> rfl
      rw [reassoc_of% e]
      exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hG b)
  refine ⟨(β_ _ _).hom ≫ l, ?_, ?_⟩
  · have e : ι₁ ≫ (β_ P (Δ[1] : SSet.{u})).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P) := by
      ext <;> rfl
    rw [reassoc_of% e, hl]
  · rw [Category.assoc, hlq, SymmetricCategory.symmetry_assoc]

/-- Two lifts of an invertible transformation with the same end start at points joined by a
vertical path. -/
theorem exists_verticalPath_of_end [Quasicategory B] (hq : leftFibrations q)
    (H H' : P ⊗ Δ[1] ⟶ Y) (h : H ≫ q = H' ≫ q) (h₁ : ι₁ ≫ H = ι₁ ≫ H')
    (hH : IsInvertibleTransformation (H ≫ q)) :
    ∃ γ : P ⟶ VerticalPath q, γ ≫ VerticalPath.source q = ι₀ ≫ H ∧
      γ ≫ VerticalPath.target q = ι₀ ≫ H' := by
  have hqq : leftFibrations (pullback.fst q q ≫ q) :=
    leftHornInclusions.rlp.comp_mem _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback q q).flip hq) hq
  have := hqq.innerFibration
  have : Quasicategory (pullback q q) := quasicategory_of_innerFibration (pullback.fst q q ≫ q)
  obtain ⟨Φ, -, hΦ⟩ := (hq.leftFibrations_ends).exists_lift_from_one
    (pullback.lift H H' h) (fun k => (InfinityCat.isInvertibleEdge_iff_edge _).2
      (hqq.isInvertibleEdge_of_map (by
        have := (InfinityCat.isInvertibleEdge_iff_edge _).1 (hH k)
        change B.IsInvertibleEdge ((pullback.fst q q ≫ q).app _
          (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ pullback.lift H H' h)))
        rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst_assoc]
        exact this)))
    (ι₁ ≫ H ≫ VerticalPath.refl q) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, VerticalPath.ends_fst,
          VerticalPath.refl_source, Category.comp_id]
      · simp only [Category.assoc, pullback.lift_snd, VerticalPath.ends_snd,
          VerticalPath.refl_target, Category.comp_id, h₁])
  exact ⟨ι₀ ≫ Φ,
    by rw [Category.assoc, ← VerticalPath.ends_fst, reassoc_of% hΦ, pullback.lift_fst],
    by rw [Category.assoc, ← VerticalPath.ends_snd, reassoc_of% hΦ, pullback.lift_snd]⟩

variable {N P' : SSet.{u}} {g g' : N ⟶ B}

/-- Vertical paths in the total space give natural equivalences into a base change. -/
theorem areNaturallyEquivalentOver_of_verticalPath [Quasicategory N] (hq : leftFibrations q)
    {a : P ⟶ Y} {π : P ⟶ N} (sq : IsPullback a π q g) {F F' : P ⟶ P} (hF : F ≫ π = π)
    (hF' : F' ≫ π = π) (γ : P ⟶ VerticalPath q) (h₀ : γ ≫ VerticalPath.source q = F ≫ a)
    (h₁ : γ ≫ VerticalPath.target q = F' ≫ a) :
    InfinityCat.AreNaturallyEquivalentOver π F F' := by
  have hπ : leftFibrations π :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hq
  have := hπ.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration π
  have hγ : γ ≫ VerticalPath.proj q = π ≫ g := by
    rw [← VerticalPath.source_comp, ← Category.assoc, h₀, Category.assoc, sq.w,
      ← Category.assoc, hF]
  let K : P ⊗ Δ[1] ⟶ P := sq.lift (γ ▷ Δ[1] ≫ VerticalPath.ev q) (fst _ _ ≫ π) (by
    rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, hγ, Category.assoc])
  have hK : K ≫ π = fst _ _ ≫ π := sq.lift_snd _ _ _
  refine InfinityCat.areNaturallyEquivalentOver_of_transformation K ?_ ?_ ?_ fun k =>
    (InfinityCat.isInvertibleEdge_iff_edge _).2 (hπ.isInvertibleEdge_of_map ?_)
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← VerticalPath.comp_source, h₀]
    · rw [Category.assoc, hK, ι₀_fst_assoc, hF]
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← VerticalPath.comp_target, h₁]
    · rw [Category.assoc, hK, ι₁_fst_assoc, hF']
  · rw [hK, hF]
  · change N.IsInvertibleEdge (π.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ K)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hK, InfinityCat.component_fst_comp]
    exact (InfinityCat.isInvertibleEdge_iff_edge (Edge.id _)).1 (InfinityCat.isInvertibleEdge_id _)

/-- **Base changes along equivalent maps are equivalent**, over the source and, up to an
invertible transformation, over the total space. -/
theorem exists_isEquivalenceOver_of_invertibleTransformation [Quasicategory B] [Quasicategory N]
    (hq : leftFibrations q) (G : N ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ G = g) (h₁ : ι₁ ≫ G = g')
    (hG : IsInvertibleTransformation G) {a : P ⟶ Y} {π : P ⟶ N} (sq : IsPullback a π q g)
    {a' : P' ⟶ Y} {π' : P' ⟶ N} (sq' : IsPullback a' π' q g') :
    ∃ e, InfinityCat.IsEquivalenceOver π π' e ∧
      InfinityCat.AreNaturallyEquivalent a (e ≫ a') := by
  have := hq.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have hGπ : ∀ {W : SSet.{u}} (φ : W ⟶ N), IsInvertibleTransformation (φ ▷ Δ[1] ≫ G) :=
    fun {W} φ k => by
      rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact hG _
  obtain ⟨H, hH, -, hH₀⟩ := hq.exists_homotopy_lift (⊥ : P.Subcomplex).ι (π ▷ Δ[1] ≫ G)
    (fst _ _ ≫ (⊥ : P.Subcomplex).ι ≫ a) a
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by rw [ι₀_comp_assoc, h₀, sq.w])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  obtain ⟨L, hL₁, hL⟩ := hq.exists_lift_from_one (π' ▷ Δ[1] ≫ G) (hGπ π') a'
    (by rw [ι₁_comp_assoc, h₁, sq'.w])
  let e : P ⟶ P' := sq'.lift (ι₁ ≫ H) π (by rw [Category.assoc, hH, ι₁_comp_assoc, h₁])
  let e' : P' ⟶ P := sq.lift (ι₀ ≫ L) π' (by rw [Category.assoc, hL, ι₀_comp_assoc, h₀])
  have he : e ≫ π' = π := sq'.lift_snd _ _ _
  have he' : e' ≫ π = π' := sq.lift_snd _ _ _
  have hea : e ≫ a' = ι₁ ≫ H := sq'.lift_fst _ _ _
  have he'a : e' ≫ a = ι₀ ≫ L := sq.lift_fst _ _ _
  refine ⟨e, ⟨he, e', he', ?_, ?_⟩, H, hH₀, hea.symm, fun x =>
    (InfinityCat.isInvertibleEdge_iff_edge _).2 (hq.isInvertibleEdge_of_map ?_)⟩
  · obtain ⟨γ, hγ₀, hγ₁⟩ := hq.exists_verticalPath_of_end H (e ▷ Δ[1] ≫ L)
      (by rw [hH, Category.assoc, hL, ← comp_whiskerRight_assoc, he])
      (by rw [ι₁_comp_assoc, hL₁, hea]) (hH ▸ hGπ π)
    refine hq.areNaturallyEquivalentOver_of_verticalPath sq (Category.id_comp _)
      (by rw [Category.assoc, he', he]) γ ?_ ?_
    · rw [hγ₀, hH₀, Category.id_comp]
    · rw [hγ₁, ι₀_comp_assoc, ← he'a, Category.assoc]
  · obtain ⟨γ, hγ₀, hγ₁⟩ := hq.exists_verticalPath_of_start (e' ▷ Δ[1] ≫ H) L
      (by rw [hL, Category.assoc, hH, ← comp_whiskerRight_assoc, he'])
      (by rw [ι₀_comp_assoc, hH₀, he'a])
    refine hq.areNaturallyEquivalentOver_of_verticalPath sq' (by rw [Category.assoc, he, he'])
      (Category.id_comp _) γ ?_ ?_
    · rw [hγ₀, ι₁_comp_assoc, Category.assoc, hea]
    · rw [hγ₁, hL₁, Category.id_comp]
  · change B.IsInvertibleEdge (q.app _ (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hH]
    exact (InfinityCat.isInvertibleEdge_iff_edge _).1 (hGπ π x)

end SSet.leftFibrations
