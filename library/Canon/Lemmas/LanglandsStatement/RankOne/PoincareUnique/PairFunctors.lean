import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares

/-!
# Maps to products of prestacks in groupoids

Maps to a product are isomorphic if their components are.  So maps between products of several
factors are compared in coordinates.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.swapSecond`, `DerivedGeometry.ClassicalPrestack.swapFirst`:
  maps that move a component of a pair.
* `DerivedGeometry.ClassicalPrestack.chartPairs`: the map `((v, n), n') ↦ ((v₁, n), q (v₂, n'))`.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_hom_prod`: isomorphisms of maps to a product.
* `DerivedGeometry.ClassicalPrestack.exists_lift_chartPairs`: maps that lift along `q`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.MainEquivalence (prodSecondMap)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

section Hom

variable {k : Type u} [CommRing k] {V A B : ClassicalPrestack k}

/-- A transformation of maps of prestacks is an identity on the algebras. -/
theorem map_natTrans_app {F G : V.toBasedCategory ⥤ᵇ A.toBasedCategory} (α : F ⟶ G) (v : V.obj) :
    A.p.map (α.toNatTrans.app v) = eqToHom ((F.w_obj v).trans (G.w_obj v).symm) := by
  have := α.isHomLift' v
  simpa using IsHomLift.fac' A.p (𝟙 (V.p.obj v)) (α.toNatTrans.app v)

/-- **Maps to a product are isomorphic if their components are.** -/
theorem nonempty_hom_prod {F G : V.toBasedCategory ⥤ᵇ (A.prod B).toBasedCategory}
    (h₁ : Nonempty (F.comp (fiberProductFst A.toFinal B.toFinal) ⟶
      G.comp (fiberProductFst A.toFinal B.toFinal)))
    (h₂ : Nonempty (F.comp (fiberProductSnd A.toFinal B.toFinal) ⟶
      G.comp (fiberProductSnd A.toFinal B.toFinal))) : Nonempty (F ⟶ G) := by
  obtain ⟨α⟩ := h₁
  obtain ⟨β⟩ := h₂
  refine ⟨{ app := fun v => ⟨α.toNatTrans.app v, β.toNatTrans.app v, ?_⟩
            naturality := fun _ _ φ => FiberProductPoint.Hom.ext (α.toNatTrans.naturality φ)
              (β.toNatTrans.naturality φ)
            isHomLift' := fun v => IsHomLift.of_fac' _ _ _ (F.w_obj v) (G.w_obj v)
              ((map_natTrans_app α v).trans ?_) }⟩
  · exact (congrArg₂ (· ≫ ·) (map_natTrans_app α v)
      (SatakeTheory.DerivedFoundations.prod_iso_hom (G.obj v))).trans ((eqToHom_trans _ _).trans
        ((eqToHom_trans _ _).symm.trans (congrArg₂ (· ≫ ·)
          (SatakeTheory.DerivedFoundations.prod_iso_hom (F.obj v)) (map_natTrans_app β v)).symm))
  · rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- Pairs of isomorphic maps are isomorphic. -/
theorem nonempty_hom_prodLift {F F' : V.toBasedCategory ⥤ᵇ A.toBasedCategory}
    {G G' : V.toBasedCategory ⥤ᵇ B.toBasedCategory} (h₁ : Nonempty (F ⟶ F'))
    (h₂ : Nonempty (G ⟶ G')) : Nonempty (prodLift F G ⟶ prodLift F' G') :=
  nonempty_hom_prod h₁ h₂

end Hom

section Triples

variable {k : Type u} [CommRing k] {V X A A' G : ClassicalPrestack k}
  {p₁ : A.toBasedCategory ⥤ᵇ V.toBasedCategory} {p₂ : A.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {r₁ : A'.toBasedCategory ⥤ᵇ A.toBasedCategory} {r₂ : A'.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {σ : (V.prod X).toBasedCategory ⥤ᵇ A.toBasedCategory}
  {τ : (A.prod X).toBasedCategory ⥤ᵇ A'.toBasedCategory}
  (hσ₁ : Nonempty (σ.comp p₁ ⟶ fiberProductFst V.toFinal X.toFinal))
  (hσ₂ : Nonempty (σ.comp p₂ ⟶ fiberProductSnd V.toFinal X.toFinal))
  (hτ₁ : Nonempty (τ.comp r₁ ⟶ fiberProductFst A.toFinal X.toFinal))
  (hτ₂ : Nonempty (τ.comp r₂ ⟶ fiberProductSnd A.toFinal X.toFinal))
  (β : X.toBasedCategory ⥤ᵇ G.toBasedCategory)

/-- The map `(a, n) ↦ (a₁, n, β a₂)`. -/
def swapSecond (p₁ : A.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (p₂ : A.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    (A.prod G).toBasedCategory ⥤ᵇ ((V.prod G).prod G).toBasedCategory :=
  prodLift (prodLift ((fiberProductFst A.toFinal G.toFinal).comp p₁)
    (fiberProductSnd A.toFinal G.toFinal)) ((fiberProductFst A.toFinal G.toFinal).comp (p₂.comp β))

include hτ₁ hτ₂ in
/-- The map `(a, x) ↦ (a₁, β x, β a₂)`, on triples. -/
theorem nonempty_swapSecond_hom : Nonempty (τ.comp (prodLift (prodLift (r₁.comp p₁) (r₂.comp β))
    (r₁.comp (p₂.comp β))) ⟶ (prodSecondMap A β).comp (swapSecond β p₁ p₂)) :=
  nonempty_hom_prod (nonempty_hom_prod (hτ₁.map fun t => BasedCategory.whiskerRight t p₁)
    (hτ₂.map fun t => BasedCategory.whiskerRight t β))
      (hτ₁.map fun t => BasedCategory.whiskerRight t (p₂.comp β))

/-- The map `(v, n, x) ↦ ((v, x), n)`. -/
def swapFirst (σ : (V.prod X).toBasedCategory ⥤ᵇ A.toBasedCategory) :
    ((V.prod G).prod X).toBasedCategory ⥤ᵇ (A.prod G).toBasedCategory :=
  prodLift ((prodLift ((fiberProductFst (V.prod G).toFinal X.toFinal).comp
    (fiberProductFst V.toFinal G.toFinal)) (fiberProductSnd (V.prod G).toFinal X.toFinal)).comp σ)
      ((fiberProductFst (V.prod G).toFinal X.toFinal).comp (fiberProductSnd V.toFinal G.toFinal))

include hσ₁ hσ₂ in
/-- The map `(v, n, x) ↦ (v, n, β x)`, on triples. -/
theorem nonempty_swapFirst_hom : Nonempty ((swapFirst σ).comp (swapSecond β p₁ p₂) ⟶
    prodSecondMap (V.prod G) β) :=
  nonempty_hom_prod (nonempty_hom_prod (hσ₁.map fun t => BasedCategory.whiskerLeft _ t)
    ⟨𝟙 _⟩) (hσ₂.map fun t => BasedCategory.whiskerLeft _ (BasedCategory.whiskerRight t β))

section Chart

variable {U J P D : ClassicalPrestack k} (q₁ : V.toBasedCategory ⥤ᵇ U.toBasedCategory)
  (q₂ : V.toBasedCategory ⥤ᵇ J.toBasedCategory)
  (q : (J.prod G).toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- The map `((v, n), n') ↦ ((v₁, n), q (v₂, n'))`. -/
def chartPairs : ((V.prod G).prod G).toBasedCategory ⥤ᵇ ((U.prod G).prod P).toBasedCategory :=
  prodLift (prodLift (((fiberProductFst (V.prod G).toFinal G.toFinal).comp
    (fiberProductFst V.toFinal G.toFinal)).comp q₁)
      ((fiberProductFst (V.prod G).toFinal G.toFinal).comp (fiberProductSnd V.toFinal G.toFinal)))
    ((prodLift (((fiberProductFst (V.prod G).toFinal G.toFinal).comp
      (fiberProductFst V.toFinal G.toFinal)).comp q₂)
        (fiberProductSnd (V.prod G).toFinal G.toFinal)).comp q)

variable {q₁ q₂ q}

/-- The composite with a pair. -/
theorem comp_chartPairs {z : A.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {s : A.toBasedCategory ⥤ᵇ U.toBasedCategory} {j : A.toBasedCategory ⥤ᵇ J.toBasedCategory}
    (hs : z.comp q₁ = s) (hj : z.comp q₂ = j) (n n' : A.toBasedCategory ⥤ᵇ G.toBasedCategory) :
    (prodLift (prodLift z n) n').comp (chartPairs q₁ q₂ q) =
      prodLift (prodLift s n) ((prodLift j n').comp q) := by
  subst hs hj
  rfl

/-- A part of the target of `q` that lifts along `q` gives a lift along the map of charts. -/
theorem exists_lift_chartPairs {ρ : (U.prod J).toBasedCategory ⥤ᵇ V.toBasedCategory}
    (h₁ : Nonempty (ρ.comp q₁ ⟶ fiberProductFst U.toFinal J.toFinal))
    (h₂ : Nonempty (ρ.comp q₂ ⟶ fiberProductSnd U.toFinal J.toFinal))
    {g : D.toBasedCategory ⥤ᵇ (J.prod G).toBasedCategory}
    {ι : D.toBasedCategory ⥤ᵇ P.toBasedCategory} (hg : Nonempty (g.comp q ⟶ ι)) :
    ∃ F : ((U.prod G).prod D).toBasedCategory ⥤ᵇ ((V.prod G).prod G).toBasedCategory,
      Nonempty (F.comp (chartPairs q₁ q₂ q) ⟶ prodSecondMap (U.prod G) ι) := by
  let p := fiberProductFst (U.prod G).toFinal D.toFinal
  let r := fiberProductSnd (U.prod G).toFinal D.toFinal
  let z := (prodLift (p.comp (fiberProductFst U.toFinal G.toFinal))
    (r.comp (g.comp (fiberProductFst J.toFinal G.toFinal))))
  let F := prodLift (prodLift (z.comp ρ) (p.comp (fiberProductSnd U.toFinal G.toFinal)))
    (r.comp (g.comp (fiberProductSnd J.toFinal G.toFinal)))
  have i₁ : Nonempty (z.comp (ρ.comp q₁) ⟶ z.comp (fiberProductFst U.toFinal J.toFinal)) :=
    h₁.map fun t => BasedCategory.whiskerLeft z t
  have i₂ : Nonempty (z.comp (ρ.comp q₂) ⟶ z.comp (fiberProductSnd U.toFinal J.toFinal)) :=
    h₂.map fun t => BasedCategory.whiskerLeft z t
  have e₁ : Nonempty (prodLift ((z.comp ρ).comp q₁) (p.comp (fiberProductSnd U.toFinal G.toFinal)) ⟶
      p) := nonempty_hom_prod i₁ ⟨𝟙 _⟩
  have e₂ : Nonempty (prodLift ((z.comp ρ).comp q₂)
      (r.comp (g.comp (fiberProductSnd J.toFinal G.toFinal))) ⟶ r.comp g) :=
    nonempty_hom_prod i₂ ⟨𝟙 _⟩
  refine ⟨F, nonempty_hom_prod e₁ ?_⟩
  exact ⟨BasedCategory.whiskerRight e₂.some q ≫ BasedCategory.whiskerLeft r hg.some⟩

end Chart

end Triples

end DerivedGeometry.ClassicalPrestack

end
