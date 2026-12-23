/-
The union of two foams.
-/
import Canon.DefectTQFT.Orbifold.Sum
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Drawn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Removal
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Triangulation
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam

/-!
# The union of two foams

Two bordisms without outgoing ends, with ribbon graphs that are drawn on foams: the disjoint union
of the ribbon graphs is drawn on the disjoint union of the foams, and the value of the union is the
product of the values.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isDrawnFoam_union`: the union of two foams is a foam.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR Function MonoidalCategory Set
open FieldTheoryResults.Orbifold (copyMarks map_copyMarks volumeFactor_of_parts)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Ribbonisations do not depend on how the sets of marked points are written. -/
private theorem isRibbonisation_copyMarks {E E' : BordismB.ExtendedSurface}
    {W : BordismB E.surface E'.surface} {m n : Set (MarkedPoint C E.surface)}
    {m' n' : Set (MarkedPoint C E'.surface)} {fm : m.Finite} {im : m.InjOn MarkedPoint.pt}
    {fm' : m'.Finite} {im' : m'.InjOn MarkedPoint.pt} {fn : n.Finite}
    {jn : n.InjOn MarkedPoint.pt} {fn' : n'.Finite} {jn' : n'.InjOn MarkedPoint.pt}
    {G : CobordismGraph (S := ⟨E, m, fm, im⟩) (S' := ⟨E', m', fm', im'⟩) W} (e : m = n)
    (e' : m' = n') {τ : OrderedTriangulation E.surface} {τ' : OrderedTriangulation E'.surface}
    {t : BordismTriangulation W τ τ'} {l : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : t.toTriangulation.Simplex 3 → Arrow C}
    (h : D.IsRibbonisation (R := ⟨E, m, fm, im⟩) (R' := ⟨E', m', fm', im'⟩) t l γ a G) :
    D.IsRibbonisation (R := ⟨E, n, fn, jn⟩) (R' := ⟨E', n', fn', jn'⟩) t l γ a
      (copyMarks G e e') := by
  subst e e'
  exact h

variable {S₁ S₁' S₂ S₂' : DecoratedSurface D.CrossingObject} {G₁ : Skeleton S₁} {G₁' : Skeleton S₁'}
  {G₂ : Skeleton S₂} {G₂' : Skeleton S₂'} {H : Skeleton (S₁.sum S₂)} {H' : Skeleton (S₁'.sum S₂')}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The punctures of the union of two skeleta. -/
private theorem marks_sum (e : G₁.surface.sum G₂.surface = H.surface) :
    (G₁.surface.sum G₂.surface).marks = H.surface.marks := by
  change DecoratedSurface.mk _ _ _ _ = DecoratedSurface.mk _ _ _ _ at e
  injection e

variable {W₁ : BordismB S₁.surface S₁'.surface} {W₂ : BordismB S₂.surface S₂'.surface}

/-- Two foams side by side, between the skeleta of the union. -/
private def unionFoam (e : G₁.surface.sum G₂.surface = H.surface)
    (e' : G₁'.surface.sum G₂'.surface = H'.surface)
    (Γ₁ : CobordismGraph (S := G₁.surface) (S' := G₁'.surface) W₁)
    (Γ₂ : CobordismGraph (S := G₂.surface) (S' := G₂'.surface) W₂) :
    CobordismGraph (S := H.surface) (S' := H'.surface) (W₁.sum W₂) :=
  copyMarks (Γ₁.juxtapose Γ₂ gap_mem) (marks_sum e) (marks_sum e')

variable {Γ₁ : CobordismGraph (S := G₁.surface) (S' := G₁'.surface) W₁}
  {Γ₂ : CobordismGraph (S := G₂.surface) (S' := G₂'.surface) W₂} {r : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The product of the values of two foams is the value of their union. -/
private theorem tensor_map_unionFoam (Z : RTTheory k θ r)
    (e : G₁.surface.sum G₂.surface = H.surface) (e' : G₁'.surface.sum G₂'.surface = H'.surface)
    (n₁ n₂ : ℤ) :
    (Z.map (⟨W₁, Γ₁, n₁⟩ : DecoratedCobordism G₁.surface G₁'.surface) ⊗ₘ
        Z.map (⟨W₂, Γ₂, n₂⟩ : DecoratedCobordism G₂.surface G₂'.surface)) ≫ (Z.μ _ _).hom ≫
          eqToHom (congrArg Z.obj e') =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫
        Z.map (⟨W₁.sum W₂, unionFoam e e' Γ₁ Γ₂, n₁ + n₂⟩ :
          DecoratedCobordism H.surface H'.surface) := by
  have hu : DecoratedCobordism.IsDisjointUnion
      (⟨W₁, Γ₁, n₁⟩ : DecoratedCobordism G₁.surface G₁'.surface)
      (⟨W₂, Γ₂, n₂⟩ : DecoratedCobordism G₂.surface G₂'.surface)
      ⟨W₁.sum W₂, Γ₁.juxtapose Γ₂ gap_mem, n₁ + n₂⟩ :=
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, Γ₁.figure_juxtapose_fst Γ₂ gap_mem,
      Γ₁.figure_juxtapose_snd Γ₂ gap_mem, rfl⟩
  have hm := map_copyMarks Z (E := S₁.toExtendedSurface.sum S₂.toExtendedSurface)
    (E' := S₁'.toExtendedSurface.sum S₂'.toExtendedSurface) (Γ₁.juxtapose Γ₂ gap_mem)
    (fn := H.surface.finite_marks) (jn := H.surface.injOn_pt) (fn' := H'.surface.finite_marks)
    (jn' := H'.surface.injOn_pt) (marks_sum e) (marks_sum e') e e' (n₁ + n₂)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (CategoryStruct.comp · _) (Z.isGraphTQFT.1.μ_natural _ _ _ hu)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp (Z.μ _ _).hom) hm)

variable [MonoidalCategory D.CrossingObject] [RightRigidCategory D.CrossingObject]
  (L : (CrossingObject.forget D).LaxMonoidal)

variable {t₁ : BordismTriangulation W₁ G₁.triangulation G₁'.triangulation}
  {t₂ : BordismTriangulation W₂ G₂.triangulation G₂'.triangulation}
  {R₁ : CobordismGraph (S := S₁) (S' := S₁') W₁} {R₂ : CobordismGraph (S := S₂) (S' := S₂') W₂}

/-- **The union of two foams is a foam**, and its value is the product of their values. -/
theorem exists_isDrawnFoam_union (Z : RTTheory k θ r) [IsEmpty S₁'.surface.carrier]
    [IsEmpty S₂'.surface.carrier]
    (hH : ∃ a b, OrderedTriangulation.IsSum (X := S₁.surface) (Y := S₂.surface) H.triangulation
      G₁.triangulation G₂.triangulation a b)
    (e : G₁.surface.sum G₂.surface = H.surface) (e' : G₁'.surface.sum G₂'.surface = H'.surface)
    (h₁ : IsDrawnFoam L t₁ R₁ Γ₁) (h₂ : IsDrawnFoam L t₂ R₂ Γ₂) :
    ∃ (t : BordismTriangulation (W₁.sum W₂) H.triangulation H'.triangulation)
      (R : CobordismGraph (S := S₁.sum S₂) (S' := S₁'.sum S₂') (W₁.sum W₂))
      (Γ : CobordismGraph (S := H.surface) (S' := H'.surface) (W₁.sum W₂)),
      IsDrawnFoam L t R Γ ∧ D.volumeFactor t = D.volumeFactor t₁ * D.volumeFactor t₂ ∧
      ∀ n₁ n₂ : ℤ, DecoratedCobordism.IsDisjointUnion (⟨W₁, R₁, n₁⟩ : DecoratedCobordism S₁ S₁')
        (⟨W₂, R₂, n₂⟩ : DecoratedCobordism S₂ S₂')
        (⟨W₁.sum W₂, R, n₁ + n₂⟩ : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')) ∧
        (Z.map (⟨W₁, Γ₁, n₁⟩ : DecoratedCobordism G₁.surface G₁'.surface) ⊗ₘ
            Z.map (⟨W₂, Γ₂, n₂⟩ : DecoratedCobordism G₂.surface G₂'.surface)) ≫ (Z.μ _ _).hom ≫
              eqToHom (congrArg Z.obj e') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj e) ≫
            Z.map (⟨W₁.sum W₂, Γ, n₁ + n₂⟩ : DecoratedCobordism H.surface H'.surface) := by
  obtain ⟨a, b, hab⟩ := hH
  obtain ⟨t, α, β, hP₁, hP₂, hv⟩ := exists_isPart_sum (τ' := H'.triangulation) hab t₁ t₂
  refine ⟨t, R₁.juxtapose R₂ gap_mem, unionFoam e e' Γ₁ Γ₂, ?_,
    volumeFactor_of_parts (S₁ := S₁.toExtendedSurface) (S₁' := S₁'.toExtendedSurface)
      (S₂ := S₂.toExtendedSurface) (S₂' := S₂'.toExtendedSurface) hP₁ hP₂ hv, fun n₁ n₂ =>
    ⟨⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, R₁.figure_juxtapose_fst R₂ gap_mem,
      R₁.figure_juxtapose_snd R₂ gap_mem, rfl⟩, tensor_map_unionFoam Z e e' n₁ n₂⟩⟩
  obtain ⟨line₁, point₁, x₁, f₁, a₁, d₁, r₁, n₁, c₁, l₁, q₁⟩ := h₁
  obtain ⟨line₂, point₂, x₂, f₂, a₂, d₂, r₂, n₂, c₂, l₂, q₂⟩ := h₂
  let S (d : ℕ) := Equiv.ofBijective _ (bijective_mapSimplex hP₁ hP₂ hv d)
  let line := finSumFinEquiv.symm.toEmbedding.trans ((line₁.sumMap line₂).trans (S 2).toEmbedding)
  let point := finSumFinEquiv.symm.trans ((point₁.sumCongr point₂).trans (S 3))
  let x (F : t.toTriangulation.Simplex 2) := Sum.elim x₁ x₂ ((S 2).symm F)
  let f (s : t.toTriangulation.Simplex 3) := Sum.elim f₁ f₂ ((S 3).symm s)
  let a (s : t.toTriangulation.Simplex 3) := Sum.elim a₁ a₂ ((S 3).symm s)
  have hS₁ (d) (s : t₁.toTriangulation.Simplex d) : (S d).symm (hP₁.mapSimplex s) = .inl s :=
    (S d).symm_apply_eq.2 rfl
  have hS₂ (d) (s : t₂.toTriangulation.Simplex d) : (S d).symm (hP₂.mapSimplex s) = .inr s :=
    (S d).symm_apply_eq.2 rfl
  have hx₁ (F) : x (hP₁.mapSimplex F) = x₁ F := congrArg (Sum.elim x₁ x₂) (hS₁ 2 F)
  have hx₂ (F) : x (hP₂.mapSimplex F) = x₂ F := congrArg (Sum.elim x₁ x₂) (hS₂ 2 F)
  have hf₁ (s) : f (hP₁.mapSimplex s) = f₁ s := congrArg (Sum.elim f₁ f₂) (hS₁ 3 s)
  have hf₂ (s) : f (hP₂.mapSimplex s) = f₂ s := congrArg (Sum.elim f₁ f₂) (hS₂ 3 s)
  have ha₁ (s) : a (hP₁.mapSimplex s) = a₁ s := congrArg (Sum.elim a₁ a₂) (hS₁ 3 s)
  have ha₂ (s) : a (hP₂.mapSimplex s) = a₂ s := congrArg (Sum.elim a₁ a₂) (hS₂ 3 s)
  have hl₁ (ρ) : line (Fin.castAdd _ ρ) = hP₁.mapSimplex (line₁ ρ) :=
    congrArg (fun y => S 2 (y.map line₁ line₂)) (finSumFinEquiv_symm_apply_castAdd ρ)
  have hl₂ (ρ) : line (Fin.natAdd _ ρ) = hP₂.mapSimplex (line₂ ρ) :=
    congrArg (fun y => S 2 (y.map line₁ line₂)) (finSumFinEquiv_symm_apply_natAdd ρ)
  have hp₁ (c) : point (Fin.castAdd _ c) = hP₁.mapSimplex (point₁ c) :=
    congrArg (fun y => S 3 (y.map point₁ point₂)) (finSumFinEquiv_symm_apply_castAdd c)
  have hp₂ (c) : point (Fin.natAdd _ c) = hP₂.mapSimplex (point₂ c) :=
    congrArg (fun y => S 3 (y.map point₁ point₂)) (finSumFinEquiv_symm_apply_natAdd c)
  have hD₁ := isDrawnPart_juxtapose_left R₁ R₂
  have hD₂ := isDrawnPart_juxtapose_right R₁ R₂
  have hq := isRibbonisation_juxtapose (R₁ := G₁.surface) (R₁' := G₁'.surface) (R₂ := G₂.surface)
    (R₂' := G₂'.surface) (m := fun F => lineLabel (x F)) (γ := D.discLabel t) hP₁ hP₂ hv
    (fun F => congrArg lineLabel (hx₁ F)) (fun F => congrArg lineLabel (hx₂ F))
    (fun e => congrArg D.psiPow (hP₁.dualWeight_image e.1))
    (fun e => congrArg D.psiPow (hP₂.dualWeight_image e.1)) ha₁ ha₂ q₁ q₂
  refine ⟨line, point, x, f, a, isAlongDual_juxtapose hP₁ hP₂ hv hl₁ hl₂ hp₁ hp₂ d₁ d₂,
    fun ρ => ?_, fun F hF => ?_, fun c => ?_, fun s => ?_,
    isRibbonisation_copyMarks (marks_sum e) (marks_sum e') hq⟩
  · induction ρ using Fin.addCases with
    | left ρ => exact (congrArg x (hl₁ ρ)).trans ((hx₁ _).trans ((r₁ ρ).trans
        (congrArg some (hD₁.ribbon ρ).symm)))
    | right ρ => exact (congrArg x (hl₂ ρ)).trans ((hx₂ _).trans ((r₂ ρ).trans
        (congrArg some (hD₂.ribbon ρ).symm)))
  · obtain ⟨F | F, rfl⟩ := (S 2).surjective F
    · exact (hx₁ F).trans (n₁ F fun ⟨ρ, h⟩ => hF ⟨Fin.castAdd _ ρ, h ▸ hl₁ ρ⟩)
    · exact (hx₂ F).trans (n₂ F fun ⟨ρ, h⟩ => hF ⟨Fin.natAdd _ ρ, h ▸ hl₂ ρ⟩)
  · induction c using Fin.addCases with
    | left c => exact (congrArg f (hp₁ c)).trans ((hf₁ _).trans ((c₁ c).trans (hD₁.coupon c).symm))
    | right c => exact (congrArg f (hp₂ c)).trans ((hf₂ _).trans ((c₂ c).trans (hD₂.coupon c).symm))
  · obtain ⟨s | s, rfl⟩ := (S 3).surjective s
    · change IsPointLabel L (t.sign (hP₁.mapSimplex s)) (fun i => x ((hP₁.mapSimplex s).face i))
        (f (hP₁.mapSimplex s)) (a (hP₁.mapSimplex s))
      simpa only [hP₁.sign_eq s (hP₁.mapSimplex s) rfl, hP₁.face_mapSimplex, hx₁, hf₁, ha₁]
        using l₁ s
    · change IsPointLabel L (t.sign (hP₂.mapSimplex s)) (fun i => x ((hP₂.mapSimplex s).face i))
        (f (hP₂.mapSimplex s)) (a (hP₂.mapSimplex s))
      simpa only [hP₂.sign_eq s (hP₂.mapSimplex s) rfl, hP₂.face_mapSimplex, hx₂, hf₂, ha₂]
        using l₂ s

end FurtherTheorems.GeneralisedOrbifolds

end
