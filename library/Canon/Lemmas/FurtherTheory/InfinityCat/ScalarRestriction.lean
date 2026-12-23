import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.ScalarRestriction
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleActions
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.CartesianAdjunction
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CommutativeModules.Over
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianComparison
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Restriction of scalars does not change the underlying object

For a symmetric monoidal `q` the functor that the Cartesian fibration of modules over algebras
determines at an edge of algebras keeps underlying objects, and on them the scalars act through
the edge.  It is unique up to natural equivalence, functorial, and right adjoint to extension of
scalars.

## Main results

* `InfinityCat.FurtherTheory.isScalarRestriction_iff_isModuleRestriction`
* `InfinityCat.FurtherTheory.IsScalarRestriction.areNaturallyEquivalent`
* `InfinityCat.FurtherTheory.IsScalarRestriction.comp`
* `InfinityCat.FurtherTheory.IsScalarRestriction.nonempty_adjunction`
* `InfinityCat.FurtherTheory.IsScalarRestriction.exists_carries`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.FurtherTheory

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B D : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Restriction of scalars is restriction of modules. -/
theorem isScalarRestriction_iff_isModuleRestriction {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} :
    IsScalarRestriction q f R ↔ IsModuleRestriction q f R :=
  Iff.rfl

/-- The modules over `A` are the fibre over `A` of the modules over all algebras. -/
theorem exists_inclusion_modulesOver (q : C ⟶ NFin.{u})
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    ∃ i : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
        fibre (commutativeModules.toFinPointed q) (NFin.pt 1),
      i ≫ (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι =
          (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι ∧
        i ≫ commutativeModules.pointToAlgebras q = SSet.const A ∧
        ∀ {K : SSet.{u}} (g : K ⟶ fibre (commutativeModules.toFinPointed q) (NFin.pt 1)),
          g ≫ commutativeModules.pointToAlgebras q = SSet.const A → ∃ g', g' ≫ i = g := by
  let i : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      fibre (commutativeModules.toFinPointed q) (NFin.pt 1) :=
    Subcomplex.lift ((underlying (commutativeModulesOver.proj q A)).ι ≫
      (commutativeModulesOver q A).ι)
      (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
        (fibre_ι_comp (commutativeModulesOver.proj q A) _)))
  refine ⟨i, Subcomplex.lift_ι _ _, ?_, fun {K} g hg => ?_⟩
  · rw [commutativeModules.pointToAlgebras, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      fibre_ι_comp, comp_const]
  · let g₁ : K ⟶ commutativeModulesOver q A :=
      Subcomplex.lift (g ≫ (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι)
        (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans hg))
    have h : g₁ ≫ commutativeModulesOver.proj q A = SSet.const (NFin.pt 1) := by
      rw [commutativeModulesOver.proj, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
        fibre_ι_comp, comp_const]
    refine ⟨Subcomplex.lift g₁ (range_le_fibre _ _ _ h), ?_⟩
    rw [← cancel_mono (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι, Category.assoc,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

/-- The homotopy of a restriction of scalars, with ends in the modules over all algebras. -/
theorem isScalarRestriction_iff {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    {i : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      fibre (commutativeModules.toFinPointed q) (NFin.pt 1)}
    (hi : i ≫ (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ (commutativeModulesOver q A).ι)
    {j : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      fibre (commutativeModules.toFinPointed q) (NFin.pt 1)}
    (hj : j ≫ (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι =
      (underlying (commutativeModulesOver.proj q B)).ι ≫ (commutativeModulesOver q B).ι) :
    IsScalarRestriction q f R ↔
      ∃ h : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⊗ Δ[1] ⟶
          fibre (commutativeModules.toFinPointed q) (NFin.pt 1),
        h ≫ commutativeModules.pointToAlgebras q = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
          ι₀ ≫ h = R ≫ i ∧ ι₁ ≫ h = j ∧
          ∀ M, SSet.IsCartesianEdge (commutativeModules.pointToAlgebras q)
            (yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ h)) := by
  refine exists_congr fun h => and_congr_right fun _ => and_congr ?_ (and_congr ?_
    (forall_congr' fun _ => (isCartesianEdge_iff_isCoCartesianEdge_op _).symm))
  · rw [← cancel_mono (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι, Category.assoc,
      Category.assoc, hi]
  · rw [← cancel_mono (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι, Category.assoc,
      hj]

namespace IsScalarRestriction

/-- **Restriction of scalars is unique** up to natural equivalence. -/
theorem areNaturallyEquivalent [InnerFibration q] {f : Edge A B}
    {R R' : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsScalarRestriction q f R) (hR' : IsScalarRestriction q f R') :
    AreNaturallyEquivalent R' R := by
  have := _root_.FurtherTheory.innerFibration_fibre_toAlgebras (q := q)
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  obtain ⟨i, hi, hiA, hi'⟩ := exists_inclusion_modulesOver q A
  obtain ⟨j, hj, hjB, hj'⟩ := exists_inclusion_modulesOver q B
  have : Mono i := mono_of_mono_fac hi
  have : Mono j := mono_of_mono_fac hj
  obtain ⟨h, hf, h₀, h₁, hc⟩ := (isScalarRestriction_iff hi hj).1 hR
  obtain ⟨h', hf', h₀', h₁', hc'⟩ := (isScalarRestriction_iff hi hj).1 hR'
  let p := commutativeModules.pointToAlgebras q
  let iA : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶ fibre p A :=
    Subcomplex.lift i (range_le_fibre _ _ _ hiA)
  let iB : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶ fibre p B :=
    Subcomplex.lift j (range_le_fibre _ _ _ hjB)
  have hiA' : iA ≫ (fibre p A).ι = i := Subcomplex.lift_ι _ _
  have hiB' : iB ≫ (fibre p B).ι = j := Subcomplex.lift_ι _ _
  obtain ⟨jA, hjA⟩ := hi' (fibre p A).ι (fibre_ι_comp p A)
  obtain ⟨jB, hjB'⟩ := hj' (fibre p B).ι (fibre_ι_comp p B)
  have hijA : iA ≫ jA = 𝟙 _ := by
    rw [← cancel_mono i, Category.assoc, hjA, hiA', Category.id_comp]
  have hijB : iB ≫ jB = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hjB', hiB', Category.id_comp]
  obtain ⟨η, η₀, η₁, hη⟩ := exists_cartesian_comparison f (jB ≫ R ≫ iA) (jB ▷ Δ[1] ≫ h)
    (by rw [Category.assoc, hf, whiskerRight_snd_assoc])
    (by rw [ι₀_comp_assoc, h₀, Category.assoc, Category.assoc, hiA'])
    (by rw [ι₁_comp_assoc, h₁, hjB'])
    (fun x => by rw [lift_whiskerRight_assoc, const_comp]; exact hc _)
    h' hf' iB (by rw [h₁', hiB']) (R' ≫ iA) (by rw [h₀', Category.assoc, hiA'])
  refine ⟨η ≫ jA, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, η₀, Category.assoc, hijA, Category.comp_id]
  · rw [← Category.assoc, η₁, reassoc_of% hijB, Category.assoc, hijA, Category.comp_id]
  · refine isInvertibleEdge_of_edge_eq ?_ (((hη k).2 (hc' k)).map jA)
    exact (congrArg yonedaEquiv (Category.assoc _ _ _).symm).trans (yonedaEquiv_comp _ jA)

/-- **Restriction of scalars is functorial**: along a composite it is the composite. -/
theorem comp [InnerFibration q] {f : Edge A B} {g : Edge B D} {k : Edge A D}
    (t : Edge.CompStruct f g k)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    {T : (underlying (commutativeModulesOver.proj q D) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hR : IsScalarRestriction q f R) (hT : IsScalarRestriction q g T) :
    IsScalarRestriction q k (T ≫ R) := by
  have := _root_.FurtherTheory.innerFibration_fibre_toAlgebras (q := q)
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  obtain ⟨iA, hA, -, -⟩ := exists_inclusion_modulesOver q A
  obtain ⟨iB, hB, -, -⟩ := exists_inclusion_modulesOver q B
  obtain ⟨iD, hD, -, -⟩ := exists_inclusion_modulesOver q D
  obtain ⟨h, hf, h₀, h₁, hc⟩ := (isScalarRestriction_iff hA hB).1 hR
  obtain ⟨h', hf', h₀', h₁', hc'⟩ := (isScalarRestriction_iff hB hD).1 hT
  let E : SSet.{u} := fibre (commutativeModules.toFinPointed q) (NFin.pt 1)
  have side : ∀ (U : SSet.{u}) (i : Fin 3),
      U ◁ stdSimplex.δ i ≫ snd U Δ[2] ≫ yonedaEquiv.symm t.simplex =
        snd _ _ ≫ yonedaEquiv.symm ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ i t.simplex) :=
    fun U i => by
      rw [whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·) (yonedaEquiv.injective (by
        rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := commutativeModules.pointToAlgebras q)
    (T ▷ Δ[1] ≫ h) h' (by rw [ι₁_comp_assoc, h₁, h₀']) (snd _ Δ[2] ≫ yonedaEquiv.symm t.simplex)
    (by rw [side, t.d₂, Category.assoc, hf, whiskerRight_snd_assoc])
    (by rw [side, t.d₀, hf'])
  refine (isScalarRestriction_iff hA hD).2 ⟨_ ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun M => ?_⟩
  · rw [Category.assoc, hσ, side, t.d₁]
  · rw [Category.assoc, ← h₀, ← ι₀_comp_assoc, ← hσ₂]
    simp only [← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ q i
    rfl
  · rw [← h₁', ← hσ₀]
    simp only [← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ q i
    rfl
  · let τ := yonedaEquiv (lift (const M) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, E.δ i τ =
        yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [← yonedaEquiv_δ_comp, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id]
    rw [← face]
    refine IsCartesianEdge.long_of_triangle inferInstance τ ?_ ?_
    · rw [face, hσ₀]
      exact hc' M
    · rw [face, hσ₂, lift_whiskerRight_assoc, const_comp]
      exact hc _

/-- **Restriction of scalars is right adjoint to extension of scalars**, the functor `F` on modules
of a transport along the edge of algebras. -/
theorem nonempty_adjunction [InnerFibration q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsScalarRestriction q f R)
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    {F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hF : F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ T) :
    ∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
      (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
      Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
        (ObjectProperty.homMk F) (ObjectProperty.homMk R)) := by
  have := _root_.FurtherTheory.innerFibration_fibre_toAlgebras (q := q)
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  have inner : ∀ X, InnerFibration (commutativeModulesOver.proj q X) := fun X =>
    (innerFibration_iff _).2 (MorphismProperty.of_isPullback
      (commutativeModulesOver.isPullback_proj q X)
      ((innerFibration_iff _).1 (commutativeModules.innerFibration_proj q)))
  refine ⟨have := inner A; quasicategory_fibre _ _, have := inner B; quasicategory_fibre _ _, ?_⟩
  obtain ⟨i, hi, hiA, hi'⟩ := exists_inclusion_modulesOver q A
  obtain ⟨j, hj, hjB, hj'⟩ := exists_inclusion_modulesOver q B
  have : Mono i := mono_of_mono_fac hi
  have : Mono j := mono_of_mono_fac hj
  obtain ⟨k, hk, hk₀, hk₁, hkc⟩ := (isScalarRestriction_iff hi hj).1 hR
  obtain ⟨G, hGa, hGp, hG₀, hG₁, hGc⟩ := hT
  let E : (commutativeModules q).Subcomplex :=
    fibre (commutativeModules.toFinPointed q) (NFin.pt 1)
  -- the transport on the modules over `⟨1⟩`
  let h : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    Subcomplex.lift ((underlying (commutativeModulesOver.proj q A)).ι ▷ Δ[1] ≫ G)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, hGp, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hha : h ≫ commutativeModules.pointToAlgebras q =
      snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [← Category.assoc h, Subcomplex.lift_ι, Category.assoc, hGa, whiskerRight_snd_assoc]
  refine nonempty_adjunction_of_isCartesianEdge (p := commutativeModules.pointToAlgebras q)
    (SSet.yonedaEquiv.symm f.edge) i
    (fun g hg => hi' g (hg.trans (congrArg SSet.const (MarkedPointed.app_vertex f).1))) j
    (hjB.trans (congrArg SSet.const (MarkedPointed.app_vertex f).2.symm))
    (fun g hg => hj' g (hg.trans (congrArg SSet.const (MarkedPointed.app_vertex f).2))) _ h
    ⟨?_, fun x => ?_⟩ ?_ ?_ _ k hk hk₀ hk₁ hkc
  · rw [Equiv.symm_apply_apply]
    exact hha
  · refine IsCoCartesianEdge.of_isPullback
      (_root_.FurtherTheory.isPullback_fibre_toAlgebras q) ?_
    refine Eq.mp (congrArg (IsCoCartesianEdge _) ?_)
      (hGc ((underlying (commutativeModulesOver.proj q A)).ι.app _ x))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι, lift_whiskerRight_assoc,
      const_comp]
  · rw [← cancel_mono E.ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc, hG₀, hi]
  · rw [← cancel_mono E.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
      hG₁, hj, ObjectProperty.homMk_hom, reassoc_of% hF]

/-- **The scalars act on a restricted module through `f`**: an invertible edge `u` from the
underlying object of `R M` to that of `M` carries products with a scalar `a` of `A` to products
with the image of `a` under `f`. -/
theorem exists_carries [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsScalarRestriction q f R)
    (M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) :
    ∃ u : Edge ((commutativeModules.forget q).app _ (R.app _ M).1.1)
        ((commutativeModules.forget q).app _ M.1.1), IsInvertibleEdge u ∧
      ∀ a m m' a₁ m₁ m₁' : C _⦋1⦌, Carries (R.app _ M) a m m' →
        IsComposite a ((algebraEval q).app _ (f.edge, NFin.{u}.σ 0 (NFin.pt 1))) a₁ →
          IsComposite m u.edge m₁ → IsComposite m' u.edge m₁' → Carries M a₁ m₁ m₁' := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration q
  obtain ⟨y, hf, hp, hi⟩ := IsModuleRestriction.exists_edge hR M
  exact ⟨y.map (commutativeModules.forget q), hi, fun _ _ _ _ _ _ hc ha hm hm' =>
    hc.of_edge y.src_eq y.tgt_eq hf hp ha hm hm'⟩

end IsScalarRestriction

end InfinityCat.FurtherTheory
