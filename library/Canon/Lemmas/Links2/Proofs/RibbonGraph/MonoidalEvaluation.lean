/-
The monoidal structure of the evaluation functor on ribbon diagrams.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.EvaluationFunctor
import Canon.Published2.TangleCalculus

/-!
# The evaluation functor as a braided monoidal functor

The proofs evaluate ribbon diagrams over the square by a functor on the category of these diagrams
(`RibbonGraphB.IsCentredEvaluation.functor`) and give it a braided monoidal structure.  The official
functor of Reshetikhin and Turaev on the category of ribbon graphs is braided monoidal by
`Published2.TangleCalculus.braided`.  Its objects are rows of signed colours, and every object of
the first category is isomorphic to one that a row gives.  The structures agree: that of the proofs
is the only one which the comparison of the values of rows carries to the official one.

## Main definitions and results

* `Published2.Links.RibbonGraph.IsOfCalculus`: the structure is carried to the official one.
* `Published2.Links.RibbonGraph.eq_coreMonoidal_iff`,
  `Published2.Links.RibbonGraph.eq_functorMonoidal_iff`: the monoidal structures.
* `Published2.Links.RibbonGraph.eq_functorBraided_iff`: the braided monoidal structures.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonGraphB

noncomputable section

namespace Published2.Links.RibbonGraph

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  (k : Type w) [CommRing k] [Linear k V] [MonoidalLinear k V]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [Linear k V]
  [MonoidalLinear k V] in
/-- Every centred boundary is isomorphic to the boundary of a row. -/
theorem exists_rowObject_iso (A : (RibbonCat.centred k V).FullSubcategory) :
    ∃ X, Nonempty (rowObject k X ≅ A) := by
  refine RibbonCat.induction_points_centred k (motive := fun A => ∃ X, Nonempty (rowObject k X ≅ A))
    ⟨FreeMonoidalCategory.unit, ⟨Iso.refl _⟩⟩ ?_ ?_ A
  · rintro ⟨P, hP'⟩ B X d hP ⟨Y, ⟨i⟩⟩
    obtain rfl : P = boundary (.of (X, d)) := Boundary.eq_of_pts_eq hP
    exact ⟨.tensor (.of (X, d)) Y, ⟨Iso.refl (rowObject k (.of (X, d))) ⊗ᵢ i⟩⟩
  · rintro A B ⟨j⟩ ⟨X, ⟨i⟩⟩
    exact ⟨X, ⟨i ≪≫ j⟩⟩

variable {r : TensorCat.RibbonStructure V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B → (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation r.twist ev)

/-- The comparison of the evaluation of a row with the object of the row takes the lax monoidal
structure `Φ` of the evaluation functor to the monoidal structure of the functor of Reshetikhin and
Turaev: it takes the unit morphism to the unit morphism and, for any two rows, the tensorator to the
tensorator. -/
def IsOfCalculus (Φ : (hev.functor k).LaxMonoidal) : Prop :=
  Φ.ε ≫ (rowEval FreeMonoidalCategory.unit).hom = Functor.LaxMonoidal.ε r.tangleCalculus ∧
    ∀ X Y : GraphCat V,
      Φ.μ (rowObject k X) (rowObject k Y) ≫ (rowEval (FreeMonoidalCategory.tensor X Y)).hom =
        ((rowEval X).hom ⊗ₘ (rowEval Y).hom) ≫ Functor.LaxMonoidal.μ r.tangleCalculus X Y

/-- The monoidal structure of the proofs is carried to that of the calculus. -/
theorem isOfCalculus_functorMonoidal :
    IsOfCalculus k hev (hev.functorMonoidal k).toLaxMonoidal := by
  constructor
  · show eqToHom Boundary.evalObj_empty.symm ≫
      eqToHom (congrArg tensorList (map_ptObj_pointList_boundary .unit)) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    exact eqToHom_trans _ _
  · intro X Y
    exact (evalObjTensor_comp_rowEval X Y).trans (Category.comp_id _).symm

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- At most one lax monoidal structure is carried to that of the calculus. -/
theorem IsOfCalculus.eq {Φ Ψ : (hev.functor k).LaxMonoidal} (hΦ : IsOfCalculus k hev Φ)
    (hΨ : IsOfCalculus k hev Ψ) : Φ = Ψ := by
  refine Functor.LaxMonoidal.ext ((cancel_mono (rowEval FreeMonoidalCategory.unit).hom).1
    (hΦ.1.trans hΨ.1.symm)) (funext fun A => funext fun B => ?_)
  obtain ⟨X, ⟨i⟩⟩ := exists_rowObject_iso k A
  obtain ⟨Y, ⟨j⟩⟩ := exists_rowObject_iso k B
  have h := (Iso.cancel_iso_hom_right _ _ (rowEval (.tensor X Y))).1
    ((hΦ.2 X Y).trans (hΨ.2 X Y).symm)
  have e := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ (hev.functor k) Φ _ _ _ _ i.hom j.hom
  have e' := @Functor.LaxMonoidal.μ_natural _ _ _ _ _ _ (hev.functor k) Ψ _ _ _ _ i.hom j.hom
  exact (cancel_epi ((hev.functor k).map i.hom ⊗ₘ (hev.functor k).map j.hom)).1
    (e.trans ((congrArg (· ≫ _) h).trans e'.symm))

/-- **The monoidal structure of the evaluation functor**, given by its comparison isomorphisms, is
the only one that is carried to that of the functor of Reshetikhin and Turaev. -/
theorem eq_coreMonoidal_iff (Φ : (hev.functor k).CoreMonoidal) :
    Φ = hev.coreMonoidal k ↔ IsOfCalculus k hev Φ.toLaxMonoidal := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact isOfCalculus_functorMonoidal k hev
  · have e := h.eq k hev (isOfCalculus_functorMonoidal k hev)
    have h1 : Φ.εIso = (hev.coreMonoidal k).εIso :=
      Iso.ext (congrArg (fun L : (hev.functor k).LaxMonoidal => L.ε) e)
    have h2 : Φ.μIso = (hev.coreMonoidal k).μIso := funext fun A => funext fun B =>
      Iso.ext (congrArg (fun L : (hev.functor k).LaxMonoidal => L.μ A B) e)
    generalize hev.coreMonoidal k = Ψ at h1 h2
    cases Φ
    cases Ψ
    cases h1
    cases h2
    rfl

/-- **The monoidal structure of the evaluation functor** is the only one that is carried to that of
the functor of Reshetikhin and Turaev. -/
theorem eq_functorMonoidal_iff (Φ : (hev.functor k).Monoidal) :
    Φ = hev.functorMonoidal k ↔ IsOfCalculus k hev Φ.toLaxMonoidal := by
  refine ⟨?_, fun h => Functor.Monoidal.toLaxMonoidal_injective _
    (h.eq k hev (isOfCalculus_functorMonoidal k hev))⟩
  rintro rfl
  exact isOfCalculus_functorMonoidal k hev

/-- **The braided monoidal structure of the evaluation functor** is the only one that is carried to
that of the functor of Reshetikhin and Turaev. -/
theorem eq_functorBraided_iff (Φ : (hev.functor k).Braided) :
    Φ = hev.functorBraided k ↔ IsOfCalculus k hev Φ.toLaxMonoidal := by
  refine ⟨?_, fun h => Functor.Braided.toMonoidal_injective _
    ((eq_functorMonoidal_iff k hev _).2 h)⟩
  rintro rfl
  exact isOfCalculus_functorMonoidal k hev

end Published2.Links.RibbonGraph
