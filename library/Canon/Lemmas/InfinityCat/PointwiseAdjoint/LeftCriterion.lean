import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.InitialOverInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftFamily
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftUnderObjects
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionFamilies
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Left adjoints of restriction of coCartesian sections are computed pointwise

Let `q : X ⟶ S` be a coCartesian fibration, `g : B ⊗ Z ⟶ S`, `t` a vertex of `Z` and `a : A ⟶ B`.
Restriction along `a` of the coCartesian sections over `g (-, t)` has a left adjoint as soon as,
for each coCartesian section `F` over `A`, the compatible families of arrows out of `F` over the
commas of `a` have fibrewise initial objects, and these are carried to initial objects along
coCartesian edges: at each vertex of `B` a left adjoint, compatible with base change (compare
Lurie, *Higher topos theory*, Propositions 4.3.2.17 and 5.2.4.2).

The section of initial objects gives a vertex under `F`; a boundary of objects under `F` that
starts there gives a boundary of families, whose values at the first vertex are initial as they
are equivalent to those of the section, so it fills.

## Main results

* `InfinityCat.sectionUnder.isStronglyInitial_of_values`: initial values give a strongly initial
  object; `InfinityCat.sectionUnder.exists_isStronglyInitial_values`: its existence.
* `InfinityCat.exists_isLeftAdjoint_restrict_of_pointwise`: the left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {A B X S Z : SSet.{u}} {q : X ⟶ S} {g : B ⊗ Z ⟶ S} {g' : A ⊗ Z ⟶ S} {t : Z _⦋0⦌}
  {a : A ⟶ B}

namespace sectionUnder

variable {N : SSet.{u}} {p : N ⟶ B} {toX : N ⟶ X}
  {G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
    (fibre (coCartesianSectionsProj q g') t : SSet.{u})}
  {c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌} {F : A ⟶ N}
  (hsq : IsPullback toX p q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g))
  (hga : a ▷ Z ≫ g = g') (hFp : F ≫ p = a) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
  (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
    fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
  (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
    fst A T ≫ F ≫ toX)

include hsq hga hFp hFe hG hc

/-- **An object under a section whose family has initial values is strongly initial.** -/
theorem isStronglyInitial_of_values [Quasicategory B] (hq : IsCoCartesianFibration q)
    {v : (underObjects G c) _⦋0⦌} {Φs : B ⊗ Δ[0] ⟶ N} (hΦs : Φs ≫ p = fst B Δ[0])
    (hΦsX : Φs ≫ toX = fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c))
    (fs : Over.mk Φs ⟶ arrowsPushforward p a F)
    (hfs : sectionArrows.arrow (arrowsPushforward.restrict hΦs fs) ≫ toX =
      paramCylinder A Δ[0] ≫ fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)))
    (hinit : ∀ b : B _⦋0⦌, IsInitialOver (arrowsPushforwardProj p a F)
      (fs.left.app _ ((b, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌))) :
    IsStronglyInitial v := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback hsq
  have hpe := isCoCartesianEdge_toX hsq hq
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  let r := (arrowsPushforward p a F).hom
  have hΦse : ∀ (e : B _⦋1⦌) (y : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φs.app _ (e, (Δ[0] : SSet.{u}).σ 0 y)) := fun e y => (hpe _).1 (by
    change IsCoCartesianEdge q ((Φs ≫ toX).app _ _)
    rw [hΦsX]
    exact fibreSections.isCoCartesianEdge_family _ e y)
  intro n σ hσ
  obtain ⟨Φ, hΦ, w, hΦX, hw, hwX⟩ := exists_families hsq hga hFp hG hc σ
  let k : (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1] := SSet.const (boundaryVertex n 0)
  have hk : k ≫ σ = SSet.yonedaEquiv.symm v := by
    rw [const_comp, hσ, ← SSet.yonedaEquiv_symm_zero]
  have hkΦ : B ◁ k ≫ Φ = Φs := by
    refine hsq.hom_ext ?_ ?_
    · rw [Category.assoc, hΦX, ← fibreSections.family_comp, ← Category.assoc, hk, hΦsX]
    · rw [Category.assoc, hΦ, whiskerLeft_fst, hΦs]
  have hΦe : ∀ (e : B _⦋1⦌) y, IsCoCartesianEdge p (Φ.app _ (e, (∂Δ[n + 1] : SSet.{u}).σ 0 y)) :=
    fun e y => (hpe _).1 (by
      change IsCoCartesianEdge q ((Φ ≫ toX).app _ _)
      rw [hΦX]
      exact fibreSections.isCoCartesianEdge_family _ e y)
  obtain ⟨fσ, hfσ⟩ := arrowsPushforward.exists_family hp hFp hFe hΦ hΦe w hw
  let f₀ : Over.mk Φs ⟶ arrowsPushforward p a F := Over.homMk (B ◁ k ≫ fσ.left) (by
    rw [Category.assoc, Over.w fσ]
    exact hkΦ)
  have hkw : A ◁ k ≫ w = arrowsPushforward.restrict hΦs fs := by
    refine arrows_hom_ext hsq hFp hΦs ?_ (arrowsPushforward.restrict_proj hΦs fs) ?_
    · rw [Category.assoc, hw, whiskerLeft_endPoint k hkΦ hΦ hΦs]
    · rw [sectionArrows.arrow_comp, Category.assoc, hwX, ← Category.assoc, paramCylinder_naturality,
        Category.assoc, ← fibreSections.family_comp, ← underObjects.homotopy_comp, hk, hfs]
  have hinit₀ : ∀ b : B _⦋0⦌, IsInitialOver (arrowsPushforwardProj p a F)
      (fσ.left.app _ (b, boundaryVertex n 0)) := fun b => by
    obtain ⟨e, he⟩ := arrowsPushforward.exists_invertible_edge hp hFp hFe hΦs hΦse fs f₀
      (by rw [arrowsPushforward.restrict_comp k hkΦ hΦ hΦs fσ f₀ rfl, hfσ, hkw])
      (b, stdSimplex.obj₀Equiv.symm 0)
    have hr : SSet.leftFibrations r := leftFibrations_arrowsPushforward hFp hFe
    have := hr.innerFibration
    have : InnerFibration (arrowsPushforwardProj p a F) :=
      ⟨innerFibrations.comp_mem _ _ hr.innerFibration.mem hp.1.mem⟩
    have : Quasicategory (arrowsPushforward p a F).left := quasicategory_of_innerFibration r
    exact IsInitialOver.of_invertible_edge e he (hinit b)
  -- the filler
  obtain ⟨σS, hσS⟩ := exists_hom_sections (π := arrowsPushforwardProj p a F) (u := 𝟙 B) fσ.left
    (by
      rw [Category.comp_id, ← Category.assoc, Over.w fσ]
      exact hΦ)
  obtain ⟨τ, hτ⟩ := isStronglyInitial_sections (σS.app _ (boundaryVertex n 0)) (fun b => by
    rw [show (σS.app _ (boundaryVertex n 0)).1 =
        (σS ≫ (sections _ (𝟙 B)).ι).app _ (boundaryVertex n 0) from rfl,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, hσS]
    exact hinit₀ b) n σS rfl
  let Ψ : B ⊗ Δ[n + 1] ⟶ (arrowsPushforward p a F).left :=
    MonoidalClosed.uncurry (τ ≫ (sections _ (𝟙 B)).ι)
  have hΨ : B ◁ ∂Δ[n + 1].ι ≫ Ψ = fσ.left := by
    rw [← hσS, ← hτ, Category.assoc, MonoidalClosed.uncurry_natural_left]
  let Φ' : B ⊗ Δ[n + 1] ⟶ N := Ψ ≫ r
  have hΦ' : Φ' ≫ p = fst B Δ[n + 1] := by
    have h := uncurry_sections_comp τ
    rw [Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  have hΦ'Φ : B ◁ ∂Δ[n + 1].ι ≫ Φ' = Φ := by
    rw [← Category.assoc, hΨ]
    exact Over.w fσ
  have hΦ'e : ∀ (e : B _⦋1⦌) y, IsCoCartesianEdge p (Φ'.app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 y)) :=
    fun e y => by
      obtain ⟨y', rfl⟩ : ∃ y', (∂Δ[n + 1].ι).app _ y' = y :=
        ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩, rfl⟩
      have h := hΦe e y'
      rw [← hΦ'Φ] at h
      exact h
  let f' : Over.mk Φ' ⟶ arrowsPushforward p a F := Over.homMk Ψ rfl
  obtain ⟨ρ, hρφ, hρw⟩ := exists_underObjects hsq hq hga hFp hFe hG hc Φ' hΦ' hΦ'e (arrowsPushforward.restrict hΦ' f')
    (arrowsPushforward.restrict_proj hΦ' f')
  refine ⟨ρ, underObjects.hom_ext (fibreSections.hom_ext ?_) (fibreSections.hom_ext ?_)⟩
  · rw [Category.assoc, fibreSections.family_comp, hρφ, ← Category.assoc, hΦ'Φ, hΦX]
  · have : Epi (paramCylinder A (∂Δ[n + 1] : SSet.{u})) := ⟨fun u u' h => by
      rw [← Category.id_comp u, ← cylinderParam_paramCylinder, Category.assoc, h,
        reassoc_of% cylinderParam_paramCylinder]⟩
    refine (cancel_epi (paramCylinder A (∂Δ[n + 1] : SSet.{u}))).1 ?_
    rw [underObjects.homotopy_comp, fibreSections.family_comp, ← Category.assoc,
        ← paramCylinder_naturality, Category.assoc, hρw, ← hwX, ← hfσ,
        arrowsPushforward.restrict_comp ∂Δ[n + 1].ι hΦ'Φ hΦ' hΦ f' fσ hΨ,
        sectionArrows.arrow_comp, Category.assoc]

/-- **From fibrewise initial objects, a strongly initial object under a section, its family having
fibrewise initial values.** -/
theorem exists_isStronglyInitial_values [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hinit : ∀ y, ∃ z, (arrowsPushforwardProj p a F).app _ z = y ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p a F) (𝟙 B) z)
    (hbc : ∀ (z z' : (arrowsPushforward p a F).left _⦋0⦌) (e : Edge z z'),
      IsFibrewiseInitialOver (arrowsPushforwardProj p a F) (𝟙 B) z →
        IsCoCartesianEdge p ((arrowsPushforward p a F).hom.app _ e.edge) →
          IsFibrewiseInitialOver (arrowsPushforwardProj p a F) (𝟙 B) z') :
    ∃ (v : (underObjects G c) _⦋0⦌) (Φs : B ⊗ Δ[0] ⟶ N) (hΦs : Φs ≫ p = fst B Δ[0])
      (fs : Over.mk Φs ⟶ arrowsPushforward p a F),
      IsStronglyInitial v ∧
      Φs ≫ toX = fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c) ∧
      sectionArrows.arrow (arrowsPushforward.restrict hΦs fs) ≫ toX = paramCylinder A Δ[0] ≫
        fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)) ∧
      ∀ b : B _⦋0⦌, IsFibrewiseInitialOver (arrowsPushforwardProj p a F) (𝟙 B)
        (fs.left.app _ ((b, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback hsq
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  obtain ⟨s, hs, hsinit, hscc⟩ := exists_initialSection hp hFp hFe hinit hbc
  let r := (arrowsPushforward p a F).hom
  let Φs : B ⊗ Δ[0] ⟶ N := fst B Δ[0] ≫ s ≫ r
  have hΦs : Φs ≫ p = fst B Δ[0] := by
    rw [Category.assoc, show (s ≫ r) ≫ p = 𝟙 B from (Category.assoc _ _ _).trans hs,
      Category.comp_id]
  let fs : Over.mk Φs ⟶ arrowsPushforward p a F :=
    Over.homMk (fst B Δ[0] ≫ s) (Category.assoc _ _ _)
  obtain ⟨v, hvφ, hvw⟩ := exists_underObjects hsq hq hga hFp hFe hG hc Φs hΦs
    (fun e _ => hscc e) (arrowsPushforward.restrict hΦs fs)
    (arrowsPushforward.restrict_proj hΦs fs)
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  exact ⟨v, Φs, hΦs, fs, isStronglyInitial_of_values hsq hga hFp hFe hG hc hq hΦs hvφ.symm fs
    hvw.symm (fun b => isInitialOver_arrowsPushforwardProj hp hFp hFe
      fun z' e he => hbc _ z' e (hsinit b) he), hvφ.symm, hvw.symm, hsinit⟩

end sectionUnder

/-- **The pointwise left adjoint of restriction of coCartesian sections.** -/
theorem exists_isLeftAdjoint_restrict_of_pointwise [Quasicategory B]
    (hq : IsCoCartesianFibration q) (hga : a ▷ Z ≫ g = g')
    [hC : Quasicategory (fibre (coCartesianSectionsProj q g') t : SSet.{u})]
    [hD : Quasicategory (fibre (coCartesianSectionsProj q g) t : SSet.{u})]
    (G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g') t : SSet.{u}))
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hinit : ∀ F : A ⟶ pullback q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g),
      F ≫ sectionsBase q g t = a → (∀ e, IsCoCartesianEdge (sectionsBase q g t) (F.app _ e)) →
      ∀ y, ∃ z, (arrowsPushforwardProj (sectionsBase q g t) a F).app _ z = y ∧
        IsFibrewiseInitialOver (arrowsPushforwardProj (sectionsBase q g t) a F) (𝟙 B) z)
    (hbc : ∀ F : A ⟶ pullback q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g),
      F ≫ sectionsBase q g t = a → (∀ e, IsCoCartesianEdge (sectionsBase q g t) (F.app _ e)) →
      ∀ (z z' : (arrowsPushforward (sectionsBase q g t) a F).left _⦋0⦌) (e : Edge z z'),
        IsFibrewiseInitialOver (arrowsPushforwardProj (sectionsBase q g t) a F) (𝟙 B) z →
        IsCoCartesianEdge (sectionsBase q g t)
          ((arrowsPushforward (sectionsBase q g t) a F).hom.app _ e.edge) →
        IsFibrewiseInitialOver (arrowsPushforwardProj (sectionsBase q g t) a F) (𝟙 B) z') :
    ∃ L : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩, IsLeftAdjoint L.hom G := by
  refine exists_isLeftAdjoint_of_underObjects (C := ⟨_, hC⟩) (D := ⟨_, hD⟩)
    (ObjectProperty.homMk G) fun c => ?_
  change ∃ v : (underObjects G c) _⦋0⦌, IsStronglyInitial v
  have sq := IsPullback.of_hasPullback q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g)
  obtain ⟨F, hFp, hFe, hc⟩ := sectionUnder.exists_section sq hq hga c
  obtain ⟨v, -, -, -, hv, -⟩ := sectionUnder.exists_isStronglyInitial_values sq hga hFp hFe hG hc hq
    (hinit F hFp hFe) (hbc F hFp hFe)
  exact ⟨v, hv⟩

end InfinityCat
