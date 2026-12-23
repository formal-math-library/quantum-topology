import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.LinearFunctors.ExtendingSections
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.FurtherNotions.ModuleFunctors.SectionTransformations

/-!
# Families of sections that extend a given one

The maps over a base `S` with a property that restrict to a given map `ψ` form an ∞-category.  Its
families of objects are maps of two variables over the base, constant where `ψ` gives them, and
its equivalences are the pointwise ones.

## Main results

* `InfinityCat.exists_family_sectionsExtending`: the families.
* `InfinityCat.quasicategory_sectionsExtending`: the ∞-category.
* `InfinityCat.areNaturallyEquivalent_sectionsExtending`: equivalences of families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A map carries invertible edges to invertible edges. -/
theorem isInvertibleEdge_map {X Y : SSet.{u}} (f : X ⟶ Y) {e : X _⦋1⦌}
    (he : IsInvertibleEdge (Edge.mk' e)) : IsInvertibleEdge (Edge.mk' (f.app _ e)) := by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := he
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map f) rfl
    ⟨g.map f, l.map f, ⟨(σ.map f).ofEq rfl rfl (by rw [Edge.map_id])⟩,
      ⟨(τ.map f).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩

variable {A M E S K : SSet.{u}} {π : E ⟶ S} {m : M ⟶ S} {i : A ⟶ M} {Q : (M ⟶ E) → Prop}
  {ψ : A ⟶ E}

/-- A family of maps that extend `ψ` lies over the base. -/
theorem uncurry_sectionsExtending_comp (a : K ⟶ (sectionsExtending π m i Q ψ : SSet.{u})) :
    uncurry (a ≫ (sectionsExtending π m i Q ψ).ι) ≫ π = fst _ _ ≫ m :=
  uncurry_sections_comp (a ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))

/-- A family of maps that extend `ψ` restricts to `ψ`. -/
theorem whiskerRight_uncurry_sectionsExtending
    (a : K ⟶ (sectionsExtending π m i Q ψ : SSet.{u})) :
    i ▷ K ≫ uncurry (a ≫ (sectionsExtending π m i Q ψ).ι) = fst _ _ ≫ ψ := by
  have h : (a ≫ (sectionsExtending π m i Q ψ).ι) ≫ (MonoidalClosed.pre i).app E =
      SSet.const (homVertexEquiv A E ψ) := by
    have := fibre_ι_comp ((MonoidalClosed.pre i).app E) (homVertexEquiv A E ψ)
    exact (congrArg ((a ≫ Subcomplex.homOfLE inf_le_right) ≫ ·) this).trans (comp_const _ _)
  rw [← SectionKan.uncurry_pre, h, ← KanExtension.curry_fst_comp, MonoidalClosed.uncurry_curry]

/-- A map of two variables over the base that restricts to `ψ` is a family of maps that extend
`ψ`, if its values at the vertices have the property. -/
theorem exists_family_sectionsExtending (G : M ⊗ K ⟶ E) (hG : G ≫ π = fst _ _ ≫ m)
    (hi : i ▷ K ≫ G = fst _ _ ≫ ψ) (hQ : ∀ k : K _⦋0⦌, Q (lift (𝟙 M) (SSet.const k) ≫ G)) :
    ∃ a : K ⟶ (sectionsExtending π m i Q ψ : SSet.{u}),
      uncurry (a ≫ (sectionsExtending π m i Q ψ).ι) = G := by
  obtain ⟨b, hb⟩ := exists_hom_sectionsWith G hG hQ
  have hle : Subcomplex.range (b ≫ (sectionsWith π m Q).ι) ≤ sectionsExtending π m i Q ψ := by
    refine le_inf ?_ (range_le_fibre _ _ _ ?_)
    · rintro d _ ⟨k, rfl⟩
      exact (b.app d k).2
    · refine MonoidalClosed.uncurry_injective ?_
      rw [SectionKan.uncurry_pre, hb, hi, ← KanExtension.curry_fst_comp,
        MonoidalClosed.uncurry_curry]
  exact ⟨Subcomplex.lift _ hle, by rw [Subcomplex.lift_ι, hb]⟩

variable (π m i Q) in
/-- Restriction along a monomorphism of the maps over the base with a property. -/
noncomputable abbrev restrictSectionsAlong :
    (sectionsWith π m Q : SSet.{u}) ⟶ sectionsWith π (i ≫ m) fun _ => True :=
  sectionsPrecomposition rfl fun _ _ _ => trivial

/-- It is an inner fibration. -/
instance innerFibration_restrictSectionsAlong [InnerFibration π] [Mono i] :
    InnerFibration (restrictSectionsAlong π m i Q) :=
  FieldTheoryResults.DefectTriple.innerFibration_restrict (q := π) i rfl
    (A := {x | Q ((homVertexEquiv M E).symm x)}) (B := {_x | True}) fun _ _ _ => trivial

/-- The maps that extend `ψ` are an ∞-category. -/
theorem quasicategory_sectionsExtending [InnerFibration π] [Mono i] (hψ : ψ ≫ π = i ≫ m) :
    Quasicategory (sectionsExtending π m i Q ψ : SSet.{u}) := by
  obtain ⟨r, -⟩ := exists_sectionsExtending_iso (π := π) (QM := Q) (QA := fun _ => True)
    (a := i ≫ m) rfl (fun _ _ _ => trivial) hψ trivial
  have := innerFibration_restrictSectionsAlong (π := π) (m := m) (i := i) (Q := Q)
  exact quasicategory_of_iso r.symm

/-- A transformation of maps that extend `ψ` is invertible if its components are. -/
theorem isInvertibleEdge_sectionsExtending [InnerFibration π] [Quasicategory S] [Mono i]
    (hψ : ψ ≫ π = i ≫ m) (e : (sectionsExtending π m i Q ψ : SSet.{u}) _⦋1⦌)
    (he : IsInvertibleTransformation (uncurry (yonedaEquiv.symm e ≫
      (sectionsExtending π m i Q ψ).ι))) : IsInvertibleEdge (Edge.mk' e) := by
  have := quasicategory_of_innerFibration π
  obtain ⟨r, hr⟩ := exists_sectionsExtending_iso (π := π) (QM := Q) (QA := fun _ => True)
    (a := i ≫ m) rfl (fun _ _ _ => trivial) hψ trivial
  have hf := FurtherNotions.isInvertibleEdge_sectionsWith (π := π) (m := m) (P := Q)
    (Edge.mk' (r.hom.app _ e).1) (by
      rw [yonedaEquiv_symm_comp] at he ⊢
      refine (congrArg (fun x => IsInvertibleTransformation (uncurry (yonedaEquiv.symm x)))
        ?_).mpr he
      exact congrArg (fun φ => φ.app _ e) hr)
  obtain ⟨e₁, he₁, he⟩ := exists_invertible_fibre_edge (q := restrictSectionsAlong π m i Q) hf
    (s := sectionsWithVertex ψ hψ trivial) ((congrArg (fun φ => φ.app _ (r.hom.app _ e))
      (fibre_ι_comp (restrictSectionsAlong π m i Q) _)).trans (const_app_one _ _))
  obtain rfl : e₁ = r.hom.app _ e := Subtype.ext he₁
  exact isInvertibleEdge_of_edge_eq (congrArg (fun φ => φ.app _ e) r.hom_inv_id)
    (isInvertibleEdge_map r.inv he)

/-- Families of maps that extend `ψ` are equivalent as soon as the maps of two variables are
equivalent over the base by a transformation that is constant where they are given by `ψ`. -/
theorem areNaturallyEquivalent_sectionsExtending [InnerFibration π] [Quasicategory S] [Mono i]
    (hψ : ψ ≫ π = i ≫ m) {F : Fin 2 → (K ⟶ (sectionsExtending π m i Q ψ : SSet.{u}))}
    (Θ : (M ⊗ K) ⊗ Δ[1] ⟶ E)
    (hF : ∀ j, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Θ =
      uncurry (F j ≫ (sectionsExtending π m i Q ψ).ι))
    (hπ : Θ ≫ π = fst _ _ ≫ fst _ _ ≫ m) (hi : i ▷ K ▷ Δ[1] ≫ Θ = fst _ _ ≫ fst _ _ ≫ ψ)
    (hΘ : IsInvertibleTransformation Θ) : AreNaturallyEquivalent (F 0) (F 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_family_sectionsExtending (π := π) (m := m) (Q := Q) (ψ := ψ) (i := i)
    ((α_ M K Δ[1]).inv ≫ Θ) (by rw [Category.assoc, hπ]; simp)
    (congrArg ((α_ A K Δ[1]).inv ≫ ·) hi) (fun v => by
      obtain ⟨x, t⟩ := v
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      have e : lift (𝟙 M) (SSet.const (X := M)
          (show (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (x, stdSimplex.obj₀Equiv.symm j))) ≫
            (α_ M K Δ[1]).inv ≫ Θ =
          lift (𝟙 M) (SSet.const x) ≫ uncurry (F j ≫ (sectionsExtending π m i Q ψ).ι) := by
        rw [← hF]
        ext d k
        rfl
      rw [e, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (sectionsWith_vertex ((F j ≫ Subcomplex.homOfLE inf_le_left).app _ x)).2)
  have hΦj : ∀ j : Fin 2,
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Φ = F j := fun j => by
    refine (cancel_mono (sectionsExtending π m i Q ψ).ι).1 (MonoidalClosed.uncurry_injective ?_)
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hΦ, ← hF]
    ext d k
    rfl
  refine ⟨Φ, hΦj 0, hΦj 1, fun x => isInvertibleEdge_sectionsExtending hψ _ fun k => ?_⟩
  refine isInvertibleEdge_of_edge_eq (congrArg yonedaEquiv ?_)
    (hΘ (show (M ⊗ K : SSet.{u}) _⦋0⦌ from (k, x)))
  rw [Equiv.symm_apply_apply, Category.assoc, MonoidalClosed.uncurry_natural_left, hΦ]
  ext d t
  rfl

end InfinityCat
