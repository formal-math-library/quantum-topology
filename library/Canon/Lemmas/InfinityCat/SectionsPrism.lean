import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Simplices of coCartesian sections as prisms

For `q : X ⟶ S` and `M : P ⟶ S` an `n`-simplex of the coCartesian sections of `q` over `M` is a
map `P ⊗ Δ[n] ⟶ X` over `M` whose restriction to each vertex of `Δ[n]` sends edges of `P` to
coCartesian edges.  Faces are restrictions, and restricting sections along `w` composes with `w`.

## Main definitions and results

* `InfinityCat.sectionPrism`: the prism of a simplex.
* `InfinityCat.exists_sectionPrism`: every such prism comes from a simplex.
* `InfinityCat.sectionPrism_restrict`: restriction along a map.
* `InfinityCat.sectionMap`: the map of an object.
* `InfinityCat.exists_sectionEdge_prism`, `InfinityCat.nonempty_compStruct_of_prism`: morphisms and
  composites from prisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {P Q X S : SSet.{u}} {q : X ⟶ S} {g : P ⊗ Δ[0] ⟶ S} {n : ℕ}

/-- The prism of a simplex of coCartesian sections. -/
noncomputable def sectionPrism (x : (coCartesianSections q g : SSet.{u}) _⦋n⦌) :
    P ⊗ Δ[n] ⟶ X :=
  familyOf (SSet.yonedaEquiv.symm x)

/-- The prism of a simplex lies over the base of the sections. -/
theorem sectionPrism_comp {M : P ⟶ S} (hg : g = fst _ _ ≫ M)
    (x : (coCartesianSections q g : SSet.{u}) _⦋n⦌) : sectionPrism x ≫ q = fst _ _ ≫ M := by
  subst hg
  refine (uncurry_coCartesianFamilies_comp _).trans ?_
  rw [whiskerLeft_fst_assoc]

/-- The prism of a face is the face of the prism. -/
theorem sectionPrism_δ (x : (coCartesianSections q g : SSet.{u}) _⦋n + 1⦌) (i : Fin (n + 2)) :
    sectionPrism ((coCartesianSections q g : SSet.{u}).δ i x) =
      P ◁ stdSimplex.δ i ≫ sectionPrism x := by
  rw [sectionPrism, sectionPrism, familyOf, familyOf, ← MonoidalClosed.uncurry_natural_left,
    ← yonedaEquiv_symm_δ, Category.assoc]

/-- A simplex of coCartesian sections is determined by its prism. -/
theorem sectionPrism_injective {x y : (coCartesianSections q g : SSet.{u}) _⦋n⦌}
    (h : sectionPrism x = sectionPrism y) : x = y :=
  SSet.yonedaEquiv.symm.injective
    (coCartesianFamilies_hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The value of a prism at a vertex is a coCartesian section. -/
theorem isCoCartesianEdge_sectionPrism (x : (coCartesianSections q g : SSet.{u}) _⦋n⦌)
    (v : (Δ[n] : SSet.{u}) _⦋0⦌) (e : P _⦋1⦌) :
    IsCoCartesianEdge q ((lift (𝟙 P) (SSet.const v) ≫ sectionPrism x).app _ e) := by
  rw [NatTrans.comp_app_apply, lift_id_const_app_one]
  exact isCoCartesianEdge_uncurry_coCartesianFamilies _ e v

/-- A prism over the base whose values at the vertices are coCartesian sections is the prism of
a simplex. -/
theorem exists_sectionPrism {M : P ⟶ S} (hg : g = fst _ _ ≫ M) (σ : P ⊗ Δ[n] ⟶ X)
    (hσ : σ ≫ q = fst _ _ ≫ M)
    (he : ∀ (v : (Δ[n] : SSet.{u}) _⦋0⦌) (e : P _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 P) (SSet.const v) ≫ σ).app _ e)) :
    ∃ x : (coCartesianSections q g : SSet.{u}) _⦋n⦌, sectionPrism x = σ := by
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianFamilies (q := q) (g := g) σ
    (stdSimplex.isTerminalObj₀.from _) (by rw [hσ, hg, whiskerLeft_fst_assoc])
    fun e v => by
      have := he v e
      rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at this
  exact ⟨SSet.yonedaEquiv h, by rw [sectionPrism, Equiv.symm_apply_apply]; exact hh⟩

/-- Restriction of sections along a map composes their prisms with it. -/
theorem sectionPrism_restrict (w : Q ⟶ P) (x : (coCartesianSections q g : SSet.{u}) _⦋n⦌) :
    sectionPrism ((coCartesianSectionsRestrict q g w).app _ x) =
      w ▷ Δ[n] ≫ sectionPrism x := by
  have e : coCartesianSectionsRestrict q g w ≫
      (coCartesianSections q (w ▷ Δ[0] ≫ g)).ι ≫ fst _ _ =
        ((coCartesianSections q g).ι ≫ fst _ _) ≫ (MonoidalClosed.pre w).app X := by
    rw [coCartesianSectionsRestrict, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
      Category.assoc]
  rw [sectionPrism, sectionPrism, familyOf, familyOf, ← yonedaEquiv_symm_app, Category.assoc, e,
    ← Category.assoc, MonoidalClosed.uncurry_pre_app]

/-- The map of an object of the coCartesian sections. -/
noncomputable def sectionMap (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) : P ⟶ X :=
  lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ sectionPrism x

/-- The prism of an object is its map, read on the constant prism. -/
theorem fst_sectionMap (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    fst P Δ[0] ≫ sectionMap x = sectionPrism x := by
  rw [sectionMap, ← Category.assoc]
  refine (congrArg (· ≫ sectionPrism x) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An object of the coCartesian sections is determined by its map. -/
theorem sectionMap_injective {x y : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (h : sectionMap x = sectionMap y) : x = y :=
  sectionPrism_injective (by rw [← fst_sectionMap, h, fst_sectionMap])

/-- The map of an object lies over the base. -/
theorem sectionMap_comp {M : P ⟶ S} (hg : g = fst _ _ ≫ M)
    (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) : sectionMap x ≫ q = M := by
  rw [sectionMap, Category.assoc, sectionPrism_comp hg, lift_fst_assoc, Category.id_comp]

/-- The map of an object sends edges to coCartesian edges. -/
theorem isCoCartesianEdge_sectionMap (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌)
    (e : P _⦋1⦌) : IsCoCartesianEdge q ((sectionMap x).app _ e) :=
  isCoCartesianEdge_sectionPrism x _ e

/-- A coCartesian section is the map of an object. -/
theorem exists_sectionMap {M : P ⟶ S} (hg : g = fst _ _ ≫ M) (s : P ⟶ X) (hs : s ≫ q = M)
    (he : ∀ e : P _⦋1⦌, IsCoCartesianEdge q (s.app _ e)) :
    ∃ x : (coCartesianSections q g : SSet.{u}) _⦋0⦌, sectionMap x = s := by
  have hl : ∀ v : (Δ[0] : SSet.{u}) _⦋0⦌,
      lift (𝟙 P) (SSet.const v) ≫ fst P Δ[0] ≫ s = s := fun v => by
    rw [lift_fst_assoc, Category.id_comp]
  obtain ⟨x, hx⟩ := exists_sectionPrism hg (fst P Δ[0] ≫ s) (by rw [Category.assoc, hs])
    fun v e => by rw [hl]; exact he e
  exact ⟨x, by rw [sectionMap, hx, hl]⟩

/-- Restriction of sections along a map composes their maps with it. -/
theorem sectionMap_restrict (w : Q ⟶ P) (x : (coCartesianSections q g : SSet.{u}) _⦋0⦌) :
    sectionMap ((coCartesianSectionsRestrict q g w).app _ x) = w ≫ sectionMap x := by
  rw [sectionMap, sectionPrism_restrict, ← fst_sectionMap, whiskerRight_fst_assoc,
    lift_fst_assoc, Category.id_comp]

/-- The start of the prism of a morphism is the map of its source. -/
theorem ι₀_sectionPrism {x y : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    ι₀ ≫ sectionPrism f.edge = sectionMap x := by
  refine Eq.trans ?_ (congrArg sectionMap f.src_eq)
  rw [sectionMap, sectionPrism_δ, whiskerLeft_δ_eq_fst_ι 1 0 (by decide), Category.assoc,
    lift_fst_assoc, Category.id_comp]
  rfl

/-- The end of the prism of a morphism is the map of its target. -/
theorem ι₁_sectionPrism {x y : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (f : Edge x y) :
    ι₁ ≫ sectionPrism f.edge = sectionMap y := by
  refine Eq.trans ?_ (congrArg sectionMap f.tgt_eq)
  rw [sectionMap, sectionPrism_δ, whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc,
    lift_fst_assoc, Category.id_comp]
  rfl

/-- A homotopy over the constant one between two coCartesian sections is a morphism. -/
theorem exists_sectionEdge_prism {M : P ⟶ S} (hg : g = fst _ _ ≫ M)
    (x y : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (h : P ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = sectionMap x) (h₁ : ι₁ ≫ h = sectionMap y) (hq : h ≫ q = fst _ _ ≫ M) :
    ∃ f : Edge x y, sectionPrism f.edge = h := by
  obtain ⟨z, hz⟩ := exists_sectionPrism hg h hq fun v e => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j
    · refine cast (congrArg (fun φ : P ⟶ X => IsCoCartesianEdge q (φ.app _ e)) h₀.symm) ?_
      exact isCoCartesianEdge_sectionMap x e
    · refine cast (congrArg (fun φ : P ⟶ X => IsCoCartesianEdge q (φ.app _ e)) h₁.symm) ?_
      exact isCoCartesianEdge_sectionMap y e
  refine ⟨Edge.mk z (sectionPrism_injective ?_) (sectionPrism_injective ?_), hz⟩
  · rw [sectionPrism_δ, hz, whiskerLeft_δ_eq_fst_ι 1 0 (by decide), Category.assoc,
      ← fst_sectionMap]
    exact congrArg (fst P Δ[0] ≫ ·) h₀
  · rw [sectionPrism_δ, hz, whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc,
      ← fst_sectionMap]
    exact congrArg (fst P Δ[0] ≫ ·) h₁

/-- A prism over the constant one whose sides are the prisms of three morphisms composes them. -/
theorem nonempty_compStruct_of_prism {M : P ⟶ S} (hg : g = fst _ _ ≫ M)
    {x y z : (coCartesianSections q g : SSet.{u}) _⦋0⦌} (f : Edge x y) (f' : Edge y z)
    (h : Edge x z) (σ : P ⊗ Δ[2] ⟶ X) (hσ : σ ≫ q = fst _ _ ≫ M)
    (h₂ : P ◁ stdSimplex.δ 2 ≫ σ = sectionPrism f.edge)
    (h₀ : P ◁ stdSimplex.δ 0 ≫ σ = sectionPrism f'.edge)
    (h₁ : P ◁ stdSimplex.δ 1 ≫ σ = sectionPrism h.edge) :
    Nonempty (Edge.CompStruct f f' h) := by
  have hv : ∀ (i : Fin 3) (v : (Δ[1] : SSet.{u}) _⦋0⦌),
      lift (𝟙 P) (SSet.const ((stdSimplex.δ i).app _ v)) ≫ σ =
        lift (𝟙 P) (SSet.const v) ≫ P ◁ stdSimplex.δ i ≫ σ := fun i v => by
    rw [lift_whiskerLeft_assoc, const_comp]
  have hsec : ∀ (i : Fin 3) (v : (Δ[1] : SSet.{u}) _⦋0⦌) (e : P _⦋1⦌),
      (∃ (a b : (coCartesianSections q g : SSet.{u}) _⦋0⦌) (k : Edge a b),
        P ◁ stdSimplex.δ i ≫ σ = sectionPrism k.edge) →
      IsCoCartesianEdge q
        ((lift (𝟙 P) (SSet.const ((stdSimplex.δ i).app _ v)) ≫ σ).app _ e) := by
    rintro i v e ⟨a, b, k, hk⟩
    rw [hv, hk]
    exact isCoCartesianEdge_sectionPrism _ v e
  obtain ⟨s, hs⟩ := exists_sectionPrism hg σ hσ fun v e => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨i, k, hik⟩ : ∃ (i : Fin 3) (k : Fin 2), (i = 0 ∨ i = 2) ∧ i.succAbove k = j := by
      fin_cases j
      · exact ⟨2, 0, Or.inr rfl, rfl⟩
      · exact ⟨2, 1, Or.inr rfl, rfl⟩
      · exact ⟨0, 1, Or.inl rfl, rfl⟩
    refine cast (congrArg (fun v : (Δ[2] : SSet.{u}) _⦋0⦌ => IsCoCartesianEdge q
      ((lift (𝟙 P) (SSet.const v) ≫ σ).app _ e)) ?_)
      (hsec i (stdSimplex.obj₀Equiv.symm k) e ?_)
    · apply SSet.stdSimplex.ext
      intro l
      exact hik.2
    · rcases hik.1 with rfl | rfl
      · exact ⟨_, _, _, h₀⟩
      · exact ⟨_, _, _, h₂⟩
  refine ⟨Edge.CompStruct.mk s (sectionPrism_injective ?_) (sectionPrism_injective ?_)
    (sectionPrism_injective ?_)⟩
  · rw [sectionPrism_δ, hs, h₂]
  · rw [sectionPrism_δ, hs, h₀]
  · rw [sectionPrism_δ, hs, h₁]

end InfinityCat
