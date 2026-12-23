import Canon.CategoryTheory.InfinityTwo.Basic.Ordinary
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityTwo.NerveUnit
import Canon.Lemmas.SSet.NerveRightKanExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Spaces as `(∞,2)`-categories

The constant simplicial object at a Kan complex is an `(∞,2)`-category, the one all of whose
arrows are invertible. The arrows between two of its objects form the space of paths between two
points, so the `(∞,2)`-category is ordinary as soon as a simplex of dimension at least three is
determined by its boundary.

## Main results

* `AdditionalLemmas.isInfinityTwoCategory_const`: a Kan complex is an `(∞,2)`-category.
* `AdditionalLemmas.isOrdinary_homCategory_const`: a criterion for its categories of arrows to be
  ordinary.
* `AdditionalLemmas.exists_isIso_homCategory`: with one object, the arrows form the level `1`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityCat HigherCat Limits HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace AdditionalLemmas

/-! ### Paths in a Kan complex -/

section Paths

variable {A W K : SSet.{u}} [K.KanComplex]

/-- A family of paths in a Kan complex on a subobject extends, from one of its ends. -/
theorem exists_arrow_extension (j : A ⟶ W) [Mono j] (i : Fin 2) (a : Δ[1] ⊗ A ⟶ K) (g : W ⟶ K)
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ a = j ≫ g) :
    ∃ a' : Δ[1] ⊗ W ⟶ K, Δ[1] ◁ j ≫ a' = a ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ a' = g := by
  have h' : j ≫ g = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd _ _) (fst _ _) ≫ a := by
    rw [← h, comp_lift_assoc, lift_fst, lift_snd]
  obtain ⟨G, -, hG, hG₀⟩ := exists_lift_cylinder_of_mono j (p := terminal.from K)
    (terminal.from _) (lift (snd _ _) (fst _ _) ≫ a) i g (terminal.hom_ext _ _)
    (terminal.hom_ext _ _) h'
  refine ⟨lift (snd _ _) (fst _ _) ≫ G, ?_, ?_⟩
  · have e : (Δ[1] ◁ j : Δ[1] ⊗ A ⟶ _) ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ j ▷ Δ[1] := by
      ext : 1 <;> simp
    rw [reassoc_of% e, hG, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd]
    exact Category.id_comp a
  · rw [← hG₀, comp_lift_assoc, lift_fst, lift_snd]

/-- An end of a family of paths, restricted to a subobject. -/
theorem comp_lift_const_id (j : A ⟶ W) (i : Fin 2) :
    j ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 A) ≫ (Δ[1] ◁ j : Δ[1] ⊗ A ⟶ _) := by
  ext : 1 <;> simp [comp_const]

/-- If maps from `W` to a Kan complex are determined by their restriction to a subobject, then
a family of paths on the subobject, between two fixed points and through a third one that varies,
extends to `W`. -/
theorem exists_comma_diag_extension (j : A ⟶ W) [Mono j]
    (hj : ∀ f g : W ⟶ K, j ≫ f = j ≫ g → f = g) (q₁ q₂ : Δ[0] ⟶ K)
    (β : A ⟶ comma (lift (𝟙 K) (𝟙 K)) (lift q₁ q₂)) :
    ∃ τ : W ⟶ comma (lift (𝟙 K) (𝟙 K)) (lift q₁ q₂), j ≫ τ = β := by
  obtain ⟨h₀, h₁⟩ := comma_slices (lift (𝟙 K) (𝟙 K)) (lift q₁ q₂) β
  set a : Δ[1] ⊗ A ⟶ K ⊗ K := uncurry (β ≫ comma.toArrow _ _)
  let r : W ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from W
  have hr : β ≫ comma.toProd _ _ ≫ snd _ _ = j ≫ r := stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_arrow_extension j 1 (a ≫ fst _ _) (r ≫ q₁) (by
    rw [reassoc_of% h₁, lift_fst, reassoc_of% hr])
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_arrow_extension j 0 (a ≫ snd _ _)
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ a₁) (by
      rw [reassoc_of% comp_lift_const_id, ha₁, reassoc_of% h₀, reassoc_of% h₀, lift_fst, lift_snd])
  have ha₂'' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ a₂ = r ≫ q₂ := hj _ _ (by
    rw [reassoc_of% comp_lift_const_id, ha₂, reassoc_of% h₁, lift_snd, reassoc_of% hr])
  obtain ⟨τ, hτ, hτ'⟩ := exists_comma_lift (lift (𝟙 K) (𝟙 K)) (lift q₁ q₂) (lift a₁ a₂)
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ a₁) r
    (by rw [comp_lift, ha₂', comp_lift, Category.comp_id])
    (by rw [comp_lift, ha₁', ha₂'', comp_lift])
  refine ⟨τ, pullback.hom_ext ?_ ?_⟩
  · change (j ≫ τ) ≫ comma.toArrow _ _ = β ≫ comma.toArrow _ _
    rw [Category.assoc, hτ]
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_uncurry (β ≫ comma.toArrow _ _)))
    rw [comp_lift, ha₁, ha₂, ← comp_lift, lift_fst_snd]
    exact Category.comp_id a
  · change (j ≫ τ) ≫ comma.toProd _ _ = β ≫ comma.toProd _ _
    rw [Category.assoc, hτ']
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, reassoc_of% comp_lift_const_id, ha₁, reassoc_of% h₀, lift_fst,
      Category.comp_id, Category.assoc]

/-- The paths in a Kan complex with the values of a map as their ends form a trivial fibration
over the source of the map. -/
theorem trivialFibrations_comma_id {F : SSet.{u}} (q : F ⟶ K) :
    trivialFibrations (comma.toProd (𝟙 K) q ≫ snd _ _) := by
  intro A W j hj
  have : Mono j := hj
  refine ⟨fun {β r} sq => ?_⟩
  have hsq : β ≫ comma.toProd _ _ ≫ snd _ _ = j ≫ r := sq.w
  obtain ⟨h₀, h₁⟩ := comma_slices (𝟙 K) q β
  obtain ⟨a, ha, ha'⟩ := exists_arrow_extension j 1 (uncurry (β ≫ comma.toArrow _ _)) (r ≫ q) (by
    rw [h₁, reassoc_of% hsq])
  obtain ⟨τ, hτ, hτ'⟩ := exists_comma_lift (𝟙 K) q a
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ a) r (Category.comp_id _).symm ha'
  refine ⟨⟨⟨τ, pullback.hom_ext ?_ ?_, ?_⟩⟩⟩
  · change (j ≫ τ) ≫ comma.toArrow _ _ = β ≫ comma.toArrow _ _
    rw [Category.assoc, hτ]
    exact (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ha) (curry_uncurry (β ≫ comma.toArrow _ _)))
  · change (j ≫ τ) ≫ comma.toProd _ _ = β ≫ comma.toProd _ _
    rw [Category.assoc, hτ']
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, reassoc_of% comp_lift_const_id, ha, h₀, Category.comp_id,
        Category.assoc]
    · rw [Category.assoc, lift_snd, Category.assoc, hsq]
  · rw [reassoc_of% hτ', lift_snd]

end Paths

/-! ### Constant simplicial objects -/

section Const

variable (K : SSet.{u}) [K.KanComplex]

/-- A Kan complex is equivalent to the object of its paths, through the constant paths. -/
theorem exists_isEquivalence_constantPaths :
    ∃ s : K ⟶ comma (𝟙 K) (𝟙 K), s ≫ comma.toProd _ _ = lift (𝟙 K) (𝟙 K) ∧
      s ≫ comma.toArrow _ _ = K.toEHomStdSimplexZero ≫
        eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) K ∧
      IsEquivalence s := by
  obtain ⟨s, hs, hs'⟩ := exists_comma_lift (𝟙 K) (𝟙 K) (snd Δ[1] K) (𝟙 K) (𝟙 K)
    (lift_snd _ _) (lift_snd _ _)
  refine ⟨s, hs', ?_, ?_⟩
  · refine hs.trans (Eq.trans ?_ (congrArg (· ≫ eHomWhiskerRight SSet _ K)
      ((Category.id_comp _).symm.trans (comp_toEHomStdSimplexZero_eq (𝟙 K)))).symm)
    refine Eq.trans (congrArg curry ?_) (curry_comp_eHomWhiskerRight_eq _ _).symm
    rw [whiskerRight_snd_assoc, Category.comp_id]
  · have : (comma (𝟙 K) (𝟙 K)).KanComplex := FieldTheoryResults.DefectTriple.kanComplex_comma _ _
    refine IsEquivalence.of_comp_right (isEquivalence_of_trivialFibration _ fun n =>
      trivialFibrations_comma_id (𝟙 K) _ (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [reassoc_of% hs', lift_snd]
    exact isEquivalence_of_isIso _

/-- The constant simplicial object at a Kan complex is an `(∞,2)`-category. -/
theorem isInfinityTwoCategory_const :
    SimplicialObject.IsInfinityTwoCategory ((Functor.const SimplexCategoryᵒᵖ).obj K) := by
  refine ⟨fun _ => inferInstanceAs K.Quasicategory, ‹_›, fun n₁ n₂ => ?_, ?_⟩
  · obtain ⟨s, hs, hs', hs''⟩ := exists_isEquivalence_constantPaths K
    exact ⟨s, hs, hs'.trans (Category.id_comp _).symm,
      isCategoricalEquivalence_of_isEquivalence hs''⟩
  · have hK (e : K _⦋1⦌) : K.IsInvertibleEdge e :=
      (isInvertibleEdge_of_kanComplex (Edge.mk e rfl rfl)).nonempty_invStruct
    let S := SimplicialObject.invertibleOneMorphisms ((Functor.const SimplexCategoryᵒᵖ).obj K)
    let g : K ⟶ S.toSSet := Subcomplex.lift (𝟙 K) (by
      rintro U _ ⟨x, rfl⟩ f
      exact ⟨⟨_, _, _, _, _, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
        ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩, hK _⟩)
    have hg : g ≫ S.ι = 𝟙 K := Subcomplex.lift_ι _ _
    have : IsIso g := ⟨S.ι, hg, by
      rw [← cancel_mono S.ι, Category.assoc, hg]
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
    exact ⟨g, hg, isCategoricalEquivalence_of_isEquivalence (isEquivalence_of_isIso g)⟩

variable {K}

/-- If the simplices of a Kan complex of dimension at least three are determined by their
boundary, the paths between any two of its points form an ordinary category. -/
theorem isOrdinary_homCategory_const
    (hK : ∀ (n : ℕ) (f g : Δ[n + 3] ⟶ K), ∂Δ[n + 3].ι ≫ f = ∂Δ[n + 3].ι ≫ g → f = g)
    (x y : K _⦋0⦌) :
    (SimplicialObject.homCategory ((Functor.const SimplexCategoryᵒᵖ).obj K) x y).IsOrdinary := by
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have : (Δ[0] : SSet.{u}).KanComplex := (isFibrant_iff _).2 inferInstance
  have : (K ⊗ K).KanComplex := kanComplex_tensor K K
  have : (comma (lift (𝟙 K) (𝟙 K))
      (lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))).KanComplex :=
    FieldTheoryResults.DefectTriple.kanComplex_comma _ _
  exact ⟨inferInstanceAs (comma (lift (𝟙 K) (𝟙 K)) _).Quasicategory,
    isCategoricalEquivalence_unit_of_boundary (X := comma (lift (𝟙 K) (𝟙 K))
      (lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)))
        fun n β => exists_comma_diag_extension ∂Δ[n + 3].ι (hK n) _ _ β⟩

end Const

/-- When the object of objects has one simplex in every dimension, the arrows between the objects
form the level `1`. -/
theorem exists_isIso_homCategory (E : SimplicialObject SSet.{u})
    (h : ∀ U, Subsingleton ((E _⦋0⦌).obj U)) (x y : (E _⦋0⦌) _⦋0⦌) :
    ∃ i : E.homCategory x y ⟶ E _⦋1⦌, IsIso i := by
  let p : E _⦋1⦌ ⟶ E _⦋0⦌ ⊗ E _⦋0⦌ := lift (E.δ 1) (E.δ 0)
  let q : Δ[0] ⟶ E _⦋0⦌ ⊗ E _⦋0⦌ := lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
  have hext {W : SSet.{u}} (f g : W ⟶ E _⦋0⦌ ⊗ E _⦋0⦌) : f = g := by
    ext U w <;> exact (h _).elim _ _
  obtain ⟨d, -, hd⟩ := exists_comma_lift p q (snd Δ[1] (E _⦋1⦌) ≫ p) (𝟙 _)
    (stdSimplex.isTerminalObj₀.from _) (hext _ _) (hext _ _)
  refine ⟨comma.toProd p q ≫ fst _ _, d, pullback.hom_ext (uncurry_injective (hext _ _)) ?_,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hd).trans (lift_fst _ _))⟩
  change ((comma.toProd p q ≫ fst _ _) ≫ d) ≫ comma.toProd p q = 𝟙 _ ≫ comma.toProd p q
  rw [Category.assoc, hd, Category.id_comp]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, lift_fst, Category.comp_id]

end AdditionalLemmas
