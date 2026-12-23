import Canon.Lemmas.FloerLinks.Webster.ClassMap

/-!
# The map on classes of a negative crossing

In ribbon graphs a crossing followed by the opposite one is straight. So when the functor of a
positive crossing is an equivalence that maps classes by its Reshetikhin–Turaev map and classes
are unique, its right adjoint maps classes by the map of the negative crossing.

## Main results

* `FloerLinks.Webster.tangleClass_positive_negative`
* `FloerLinks.Webster.mapsClasses_negative`
-/

universe u v

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

section Graph

variable {P : Type*} {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]

/-- Slices in the same place whose graphs are inverse compose to the identity. -/
theorem slice_comp_slice_eq_id {K K' L R M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M')
    (g : graphRow M' ⟶ graphRow M) (hfg : f ≫ g = 𝟙 _) (h : K = L ++ (M ++ R))
    (h' : K' = L ++ (M' ++ R)) : slice f h h' ≫ slice g h' h = 𝟙 _ := by
  subst h h'
  let e (A B : List (V × Bool)) : graphRow (A ++ B) ≅ graphRow A ⊗ graphRow B :=
    GraphCat.rebracketIso
      ⟨splitRow A B, joinRow A B, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hplace : ∀ {N N' : List (V × Bool)} (a : graphRow N ⟶ graphRow N'),
      place L R a = (e L (N ++ R)).hom ≫ graphRow L ◁ ((e N R).hom ≫ a ▷ graphRow R ≫
        (e N' R).inv) ≫ (e L (N' ++ R)).inv := fun a => rfl
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id, hplace, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, hfg,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id]

/-- A positive crossing followed by the negative one draws parallel strands. -/
theorem tangleClass_positive_negative (obj : P → V) {n : ℕ} (r : Fin n → P × Bool)
    (i : Fin (n - 1)) :
    (Diagram.positive r i (.negative r i (.nil r))).tangleClass obj = 𝟙 _ := by
  show slice _ _ _ ≫ slice _ _ _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact slice_comp_slice_eq_id _ _ (Quot.sound (IsotopicB.crossing_crossingInv _ _)) _ _

end Graph

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- The map of a negative crossing undoes that of the positive one. -/
theorem rtMap_negative_positive {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (x : Completion col r) :
    rtMap col (.negative r i (.nil r)) (rtMap col (.positive r i (.nil _)) x) = x := by
  have h : rtHom col (.positive r i (.negative r i (.nil r))) = LinearMap.id := by
    simp only [rtHom, tangleClass_positive_negative]
    exact congrArg (fun f : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj r) => f.hom.1) (CategoryTheory.Functor.map_id _ _)
  have h2 := LinearMap.congr_fun
    (rtMap_append (col := col) (.positive r i (.nil _)) (.negative r i (.nil r))) x
  refine h2.symm.trans ?_
  show LinearMap.baseChange QSeries (rtHom col (.positive r i (.negative r i (.nil r)))) x = x
  rw [h, LinearMap.baseChange_id]
  rfl

variable [NeZero D]

/-- **A negative crossing maps classes by its Reshetikhin–Turaev map**, if the positive one does
and is an equivalence and classes exist and are unique. -/
theorem mapsClasses_negative {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (hex : ∀ X : Cat C Q D (labels C w r), ∃ x, IsClass Q D col X x)
    (huniq : ∀ (X : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))) x y,
      IsClass Q D col X x → IsClass Q D col X y → x = y)
    (hequiv : ∀ Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)),
      IsPositiveCrossing C D Q (labels C w r) i Φ → Φ.IsEquivalence)
    (hpos : ∀ Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)),
      IsPositiveCrossing C D Q (labels C w r) i Φ →
        MapsClasses Q D col (.positive r i (.nil _)) Φ)
    {Ψ : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ⥤ Cat C Q D (labels C w r)}
    (hΨ : IsNegativeCrossing C D Q (labels C w r) i Ψ) :
    MapsClasses Q D col (.negative r i (.nil r)) Ψ := by
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := hΨ
  intro X x hx
  have hE : Φ.IsEquivalence := hequiv Φ hΦ
  have hR := @Adjunction.isEquivalence_right_of_isEquivalence_left _ _ _ _ _ _ adj hE
  obtain ⟨y, hy⟩ := hex (Ψ.obj X)
  have hxy := huniq X _ x (isClass_of_iso (hpos Φ hΦ _ y hy)
    ((@asIso _ _ _ _ adj.counit (@Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj
      hR.full hR.faithful)).app X)) hx
  rw [← hxy, rtMap_negative_positive]
  exact hy

end FloerLinks.Webster
