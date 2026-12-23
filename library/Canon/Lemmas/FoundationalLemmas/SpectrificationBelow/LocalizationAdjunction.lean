import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.Comparison
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.SSet.KanHomotopy

/-!
# The adjunction `(L_n, ι_n)` of quasi-categories

In a quasi-category with finite limits the localization `L_n`, read as a functor to the spectra
below `n`, is left adjoint to their inclusion in the prespectrum objects, as functors of
quasi-categories: the unit, the counit and the two triangles are constant on `Q_n`, and such
transformations extend from their ends as all values there have pullback squares below `n`.

## Main results

* `exists_triangle_over_restriction`: triangles of transformations constant on `Q_n`.
* `exists_adjunction_of_isLocalizationBelow`: the adjunction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet FoundationalLemmas.Spectrification InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {n : ℤ}

/-- **Triangles over `Q_n`.**  Three transformations of prespectrum objects that are constant on
`Q_n` and form the edges of a triangle bound one, if all their values have pullback squares below
`n`. -/
theorem exists_triangle_over_restriction {K : SSet.{u}}
    (c : K ⟶ (ihom (nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}))).obj C)
    (g₀ g₁ g₂ : K ⊗ Δ[1] ⟶ (prespectrumObjects C : SSet.{u}))
    (e₀₁ : ι₁ ≫ g₀ = ι₁ ≫ g₁) (e₀₂ : ι₀ ≫ g₀ = ι₁ ≫ g₂) (e₁₂ : ι₀ ≫ g₁ = ι₀ ≫ g₂)
    (r₀ : g₀ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C = fst _ _ ≫ c)
    (r₁ : g₁ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C = fst _ _ ≫ c)
    (r₂ : g₂ ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion n)).app C = fst _ _ ≫ c)
    (hg₀ : ∀ w, HasPullbackSquaresBelow n (homOfVertex (g₀.app _ w).1))
    (hg₂ : ∀ w, HasPullbackSquaresBelow n (homOfVertex (g₂.app _ w).1)) :
    ∃ τ : K ⊗ Δ[2] ⟶ (prespectrumObjects C : SSet.{u}),
      (K ◁ stdSimplex.δ 2) ≫ τ = g₂ ∧ (K ◁ stdSimplex.δ 0) ≫ τ = g₀ ∧
        (K ◁ stdSimplex.δ 1) ≫ τ = g₁ := by
  obtain ⟨G, hG⟩ := boundary.exists_desc (n := 0)
    (X := (ihom K).obj (prespectrumObjects C : SSet.{u})) ![curry g₀, curry g₁, curry g₂] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> first
        | exact absurd hjk (by decide)
        | (apply uncurry_injective
           simp [uncurry_natural_left, KanHomotopy.whiskerLeft_δ_zero,
             KanHomotopy.whiskerLeft_δ_one, e₀₁, e₀₂, e₁₂]))
  have hf : ∀ i : Fin 3, (K ◁ boundary.ι i) ≫ uncurry G = ![g₀, g₁, g₂] i := fun i ↦ by
    rw [← uncurry_natural_left, hG]
    fin_cases i <;> exact uncurry_curry _
  have : Mono (K ◁ (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    exact Prod.ext (show a = a' from congrArg Prod.fst h)
      (Subtype.ext (show b.1 = b'.1 from congrArg Prod.snd h))
  obtain ⟨τ, hτ, -⟩ := exists_extension_over_restriction (K ◁ (∂Δ[2] : Δ[2].Subcomplex).ι)
    (fun w ↦ ⟨(w.1, ⟨w.2, by simp [boundary_obj_eq_univ]⟩), rfl⟩) (uncurry G) (fst _ _ ≫ c)
    (by
      apply curry_injective
      refine boundary.hom_ext fun i ↦ ?_
      simp only [← curry_natural_left]
      refine congrArg curry ?_
      rw [reassoc_of% (hf i)]
      simp only [whiskerLeft_fst_assoc]
      fin_cases i
      · exact r₀
      · exact r₁
      · exact r₂)
    (fun k w w' _ _ ↦ by
      obtain ⟨x, v⟩ := w'
      obtain ⟨j, rfl⟩ : ∃ j, boundaryVertex 1 j = v :=
        ⟨stdSimplex.obj₀Equiv v.1, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
      have key : ∀ (i : Fin 3) (l : Fin 2),
          (uncurry G).app _ (x, boundaryVertex 1 (i.succAbove l)) =
            (![g₀, g₁, g₂] i).app _ (x, stdSimplex.obj₀Equiv.symm l) := fun i l ↦ by
        rw [← hf i]
        exact (congrArg (fun v ↦ (uncurry G).app _ (x, v))
          (boundary_ι_app_vertex (n := 1) i l)).symm
      fin_cases j
      · exact (key 2 0).symm ▸ hg₂ _
      · exact (key 2 1).symm ▸ hg₂ _
      · exact (key 0 1).symm ▸ hg₀ _)
  have h : ∀ i : Fin 3, (K ◁ stdSimplex.δ i) ≫ τ = ![g₀, g₁, g₂] i := fun i ↦ by
    rw [← boundary.ι_ι, whiskerLeft_comp, Category.assoc, hτ, hf]
  exact ⟨τ, h 2, h 0, h 1⟩

/-- **`(L_n, ι_n)` is an adjunction of quasi-categories.**  A localization, read as a functor to
the full subcategory of the prespectrum objects with pullback squares below `n`, is left adjoint
to its inclusion. -/
theorem exists_adjunction_of_isLocalizationBelow (hC : SSet.HasFiniteColimits C.op)
    [hP : Quasicategory (prespectrumObjects C : SSet.{u})]
    {L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}
    (h : IsLocalizationBelow C n L) :
    ∃ F : (⟨_, hP⟩ : SSet.QCat.{u}) ⟶ fullQCat ⟨_, hP⟩ {Z | ∀ i < n, IsPullbackSquareOf C
        ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
        ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))},
      F.hom ≫ (fullQCatι _ _).hom = L ∧ Nonempty (InfinityCat.Adjunction F (fullQCatι _ _)) := by
  let P : Set ((prespectrumObjects C : SSet.{u}) _⦋0⦌) := {Z | ∀ i < n, IsPullbackSquareOf C
    ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
    ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))}
  let S : (prespectrumObjects C : SSet.{u}).Subcomplex := InfinityCat.fullSubcomplex _ P
  have hS : ∀ z : (S : SSet.{u}) _⦋0⦌, HasPullbackSquaresBelow n (homOfVertex z.1.1) := fun z ↦
    (hasPullbackSquaresBelow_iff n _).2 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2)
  have hLS : Subcomplex.range L ≤ S := InfinityCat.range_le_fullSubcomplex L fun x ↦
    (hasPullbackSquaresBelow_iff n _).1 (hasPullbackSquaresBelow_value hC h le_rfl x)
  let F : (prespectrumObjects C : SSet.{u}) ⟶ (S : SSet.{u}) := Subcomplex.lift L hLS
  have hF : F ≫ S.ι = L := Subcomplex.lift_ι _ _
  have hL := h.2.1
  obtain ⟨η, η₀, η₁, ηr⟩ := exists_natTrans_unit hC h
  obtain ⟨ε, ε₀, ε₁, εr⟩ := exists_natTrans_over_restriction (n := n) (S.ι ≫ L) S.ι
    (by rw [Category.assoc, hL]) hS
  rw [Category.assoc, hL] at εr
  have hεS : Subcomplex.range ε ≤ S := InfinityCat.range_le_fullSubcomplex ε fun w ↦ by
    rcases prod_stdSimplex_one_vertex w with e | e <;> rw [e]
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ε₀]
      exact (hasPullbackSquaresBelow_iff n _).1 (hasPullbackSquaresBelow_value hC h le_rfl _)
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ε₁]
      exact (hasPullbackSquaresBelow_iff n _).1 (hS _)
  let ε' : (S : SSet.{u}) ⊗ Δ[1] ⟶ (S : SSet.{u}) := Subcomplex.lift ε hεS
  have hε : ε' ≫ S.ι = ε := Subcomplex.lift_ι _ _
  refine ⟨ObjectProperty.homMk F, hF, ⟨{
    unit := η
    counit := ε'
    ι₀_unit := η₀
    ι₁_unit := η₁.trans hF.symm
    ι₀_counit := (cancel_mono S.ι).1 (by
      change (ι₀ ≫ ε') ≫ S.ι = (S.ι ≫ F) ≫ S.ι
      rw [Category.assoc, hε, ε₀, Category.assoc, hF])
    ι₁_counit := (cancel_mono S.ι).1 (by
      change (ι₁ ≫ ε') ≫ S.ι = 𝟙 _ ≫ S.ι
      rw [Category.assoc, hε, ε₁, Category.id_comp])
    left_triangle := ?_
    right_triangle := ?_ }⟩⟩
  · obtain ⟨τ, h₂, h₀, h₁⟩ := exists_triangle_over_restriction
      ((prespectrumObjects C).ι ≫ (pre (belowInclusion.{u} n)).app C)
      ((F ▷ Δ[1]) ≫ ε) (fst _ _ ≫ L) (η ≫ L)
      (by simp [ι₁_comp_assoc, ε₁, hF])
      (by simp [ι₀_comp_assoc, ε₀, reassoc_of% η₁, reassoc_of% hF])
      (by simp [reassoc_of% η₀])
      (by simp [εr, reassoc_of% hF, hL])
      (by simp [hL])
      (by simp [hL, ηr])
      (fun w ↦ (hS (ε'.app _ ((F ▷ Δ[1]).app _ w))))
      (fun w ↦ hasPullbackSquaresBelow_value hC h le_rfl (η.app _ w))
    have hτS : Subcomplex.range τ ≤ S := InfinityCat.range_le_fullSubcomplex τ fun w ↦ by
      obtain ⟨x, v⟩ := w
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      refine (hasPullbackSquaresBelow_iff n _).1 ?_
      fin_cases j
      · have e := congrArg (·.app _ (x, stdSimplex.obj₀Equiv.symm 0)) h₂
        exact e.symm ▸ hasPullbackSquaresBelow_value hC h le_rfl _
      · have e := congrArg (·.app _ (x, stdSimplex.obj₀Equiv.symm 1)) h₂
        exact e.symm ▸ hasPullbackSquaresBelow_value hC h le_rfl _
      · have e := congrArg (·.app _ (x, stdSimplex.obj₀Equiv.symm 1)) h₀
        exact e.symm ▸ hS (ε'.app _ _)
    refine ⟨Subcomplex.lift τ hτS, ?_, ?_, ?_⟩ <;> refine (cancel_mono S.ι).1 ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (h₂.trans ((congrArg (η ≫ ·) hF).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (h₀.trans ((congrArg (_ ≫ ·) hε).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (h₁.trans ((congrArg (_ ≫ ·) hF).symm.trans (Category.assoc _ _ _).symm)))
  · obtain ⟨τ, h₂, h₀, h₁⟩ := exists_triangle_over_restriction
      (S.ι ≫ (prespectrumObjects C).ι ≫ (pre (belowInclusion.{u} n)).app C)
      ε (fst _ _ ≫ S.ι) ((S.ι ▷ Δ[1]) ≫ η)
      (by simp [ε₁]) (by simp [ι₁_comp_assoc, ε₀, η₁])
      (by simp [ι₀_comp_assoc, η₀])
      εr (by simp) (by simp [ηr])
      (fun w ↦ hS (ε'.app _ w))
      (fun w ↦ by
        rcases prod_stdSimplex_one_vertex w with e | e <;> rw [e]
        · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι₀_comp_assoc, η₀]
          exact hS _
        · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ι₁_comp_assoc, η₁]
          exact hasPullbackSquaresBelow_value hC h le_rfl _)
    exact ⟨τ, h₂, h₀.trans hε.symm, h₁⟩

end FoundationalLemmas.SpectrificationBelow

end
