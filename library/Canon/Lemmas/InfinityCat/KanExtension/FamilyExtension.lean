import Canon.Lemmas.InfinityCat.KanExtension.InitialSectionOver
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Families of left Kan extensions extend

Let `A` be a simplicial subset of `B`.  A family of maps on `N`, parametrised by `A`, extends to `B`
with a given extension of the restriction to `C`, when it consists of maps that are initial over
their restrictions at the first vertices of the simplices outside `A`, and such maps exist at the
vertices outside `A`.  For the nerve `N` of a category and a class `Y` of objects, left Kan
extensions from `Y` are such maps (Lurie, *Higher topos theory*, Proposition 4.3.2.15 and 5.1.2.2).

## Main results

* `InfinityCat.IsInitialOver.exists_extension_of_vertices`
* `InfinityCat.exists_family_extension_of_isInitialOver`
* `InfinityCat.KanExtension.exists_family_extension_of_isColimitOver`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace InfinityCat

/-- A map given on a simplicial subset extends over a given map to the base, when the other vertices
have lifts that are initial over the base, and the first vertices of the simplices outside the
subset that lie in it go to such vertices. -/
theorem IsInitialOver.exists_extension_of_vertices {Z S B : SSet.{u}} {π : Z ⟶ S}
    (A : B.Subcomplex) (f : (A : SSet.{u}) ⟶ Z) (v : B ⟶ S) (hfv : f ≫ π = A.ι ≫ v)
    (hv : ∀ b : B _⦋0⦌, b ∉ A.obj _ → ∃ z, π.app _ z = v.app _ b ∧ IsInitialOver π z)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj _ →
      ∀ h : B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b ∈ A.obj _,
        IsInitialOver π (f.app _ ⟨_, h⟩)) :
    ∃ F : B ⟶ Z, A.ι ≫ F = f ∧ F ≫ π = v := by
  classical
  let χ : B _⦋0⦌ → Z _⦋0⦌ := fun b ↦ if h : b ∈ A.obj _ then f.app _ ⟨b, h⟩ else (hv b h).choose
  have hχ (b) (h : b ∈ A.obj _) : χ b = f.app _ ⟨b, h⟩ := dif_pos h
  have hχ' (b) (h : b ∉ A.obj _) : χ b = (hv b h).choose := dif_neg h
  obtain ⟨m, hm⟩ := exists_hom_vertexSubcomplex χ
  have hmk (d : SimplexCategoryᵒᵖ) (b : B _⦋0⦌) (h) :
      m.app d ⟨B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b, h⟩ = Z.map _ (χ b) :=
    (NatTrans.naturality_apply m (SimplexCategory.const d.unop ⦋0⦌ 0).op
      ⟨b, mem_vertexSubcomplex b⟩).trans (congrArg _ (hm b))
  have hπ (b) : π.app _ (χ b) = v.app _ b := by
    by_cases h : b ∈ A.obj _
    · rw [hχ b h]
      exact congrArg (fun φ ↦ φ.app _ ⟨b, h⟩) hfv
    · rw [hχ' b h]
      exact (hv b h).choose_spec.1
  obtain ⟨G, hGA, hGm, hG⟩ := exists_glue_pair A (vertexSubcomplex B) f m π v hfv
    (by
      ext d y
      obtain ⟨b, rfl⟩ := exists_eq_map_const y
      refine (congrArg (π.app d) (hmk d b _)).trans ?_
      exact (NatTrans.naturality_apply π _ _).trans ((congrArg _ (hπ b)).trans
        (NatTrans.naturality_apply v _ _).symm))
    fun d x hA hB ↦ by
      obtain ⟨b, hb⟩ := exists_eq_map_const ⟨x, hB⟩
      obtain rfl : x = _ := congrArg Subtype.val hb
      have h : b ∈ A.obj _ := by
        have h : B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
            (B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) ∈ A.obj (op ⦋0⦌) := A.map _ hA
        rwa [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
          Functor.map_id_apply] at h
      exact (hmk d b _).trans ((congrArg _ (hχ b h)).trans
        (NatTrans.naturality_apply f _ ⟨b, h⟩).symm)
  obtain ⟨F, hF, hFv⟩ := IsInitialOver.exists_extension (A ⊔ vertexSubcomplex B)
    (fun b ↦ Or.inr (mem_vertexSubcomplex b)) G v hG fun n b hb hbA ↦ by
      let b₀ := B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b
      have h₀ : G.app _ ⟨b₀, Or.inr (mem_vertexSubcomplex b₀)⟩ = χ b₀ :=
        (congrArg (fun φ ↦ φ.app _ ⟨b₀, mem_vertexSubcomplex b₀⟩) hGm).trans (hm b₀)
      rw [h₀]
      by_cases h : b₀ ∈ A.obj _
      · rw [hχ b₀ h]
        exact hf n b hb (fun h ↦ hbA (Or.inl h)) h
      · rw [hχ' b₀ h]
        exact (hv b₀ h).choose_spec.2
  exact ⟨F, by rw [← hGA, ← hF]; rfl, hFv⟩

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- **Families of maps that are initial over their restrictions extend.** -/
theorem exists_family_extension_of_isInitialOver {B C N : SSet.{u}} {j : C ⟶ N} (A : B.Subcomplex)
    (v : B ⊗ N ⟶ S) (f : (A : SSet.{u}) ⊗ N ⟶ X) (g : B ⊗ C ⟶ X) (hf : f ≫ q = A.ι ▷ _ ≫ v)
    (hg : g ≫ q = B ◁ j ≫ v) (hfg : (A : SSet.{u}) ◁ j ≫ f = A.ι ▷ _ ≫ g)
    (hv : ∀ b : B _⦋0⦌, b ∉ A.obj _ → ∃ z : N ⟶ X, j ≫ z = lift (const b) (𝟙 C) ≫ g ∧
      z ≫ q = lift (const b) (𝟙 N) ≫ v ∧ IsInitialOver (restrictOver j q) (homVertexEquiv _ _ z))
    (hi : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj _ →
      ∀ h : B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b ∈ A.obj _,
        IsInitialOver (restrictOver j q) (homVertexEquiv _ _
          (lift (const (Y := (A : SSet.{u})) ⟨_, h⟩) (𝟙 N) ≫ f))) :
    ∃ F : B ⊗ N ⟶ X, A.ι ▷ _ ≫ F = f ∧ B ◁ j ≫ F = g ∧ F ≫ q = v := by
  have hgv : curry ((β_ _ B).hom ≫ g) ≫ (ihom _).map q =
      curry ((β_ _ B).hom ≫ v) ≫ (pre j).app S := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc, hg,
      BraidedCategory.braiding_naturality_left_assoc]
  have hfr : curry ((β_ N (A : SSet.{u})).hom ≫ f) ≫ restrictOver j q =
      A.ι ≫ pullback.lift _ _ hgv := by
    refine pullback.hom_ext ?_ ?_ <;> apply MonoidalClosed.uncurry_injective
    · rw [Category.assoc, Category.assoc, restrictOver, pullback.lift_fst, pullback.lift_fst,
        MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
        BraidedCategory.braiding_naturality_left_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hfg]
    · rw [Category.assoc, Category.assoc, restrictOver, pullback.lift_snd, pullback.lift_snd,
        MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc, hf,
        BraidedCategory.braiding_naturality_right_assoc]
  obtain ⟨F, hF, hFr⟩ := IsInitialOver.exists_extension_of_vertices A _ _ hfr
    (fun b hb ↦ by
      obtain ⟨z, hzg, hzv, hz⟩ := hv b hb
      refine ⟨_, SSet.yonedaEquiv.symm.injective ?_, hz⟩
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, restrictOver, pullback.lift_fst, pullback.lift_fst,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        refine congrArg _ ((HigherCat.pre_app_homVertexEquiv _ _ _).trans ?_)
        rw [hzg, ← Equiv.eq_symm_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
          MonoidalClosed.uncurry_curry]
        rfl
      · rw [Category.assoc, Category.assoc, restrictOver, pullback.lift_snd, pullback.lift_snd,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        refine congrArg _ ((rfl : _ = homVertexEquiv _ _ (z ≫ q)).trans ?_)
        rw [hzv, ← Equiv.eq_symm_apply, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
          MonoidalClosed.uncurry_curry]
        rfl)
    fun n b hb hbA h ↦ by
      convert hi n b hb hbA h
      refine (homVertexEquiv _ _).symm.injective
        ((homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).trans ?_)
      rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
      rfl
  refine ⟨(β_ _ _).hom ≫ uncurry F, ?_, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left, hF,
      MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  · have h : F ≫ (pre j).app X = curry ((β_ _ B).hom ≫ g) := by
      rw [← pullback.lift_fst _ _ hgv, ← hFr, Category.assoc, restrictOver, pullback.lift_fst]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← MonoidalClosed.uncurry_pre_app, h,
      MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  · have h : F ≫ (ihom _).map q = curry ((β_ _ B).hom ≫ v) := by
      rw [← pullback.lift_snd _ _ hgv, ← hFr, Category.assoc, restrictOver, pullback.lift_snd]
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, h, MonoidalClosed.uncurry_curry,
      SymmetricCategory.symmetry_assoc]

namespace KanExtension

variable {Q : Type u} [Category.{0} Q] (Y : Q → Prop)

/-- **Families of left Kan extensions extend.** -/
theorem exists_family_extension_of_isColimitOver [InnerFibration q] {B : SSet.{u}}
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj _) (v : B ⊗ nerve Q ⟶ S)
    (f : (A : SSet.{u}) ⊗ nerve Q ⟶ X)
    (g : B ⊗ (chainsIn (fun b : Qᵒᵖ ↦ Y b.unop) : SSet.{u}) ⟶ X)
    (hf : f ≫ q = A.ι ▷ _ ≫ v) (hg : g ≫ q = B ◁ (chainsIn _).ι ≫ v)
    (hfg : (A : SSet.{u}) ◁ (chainsIn _).ι ≫ f = A.ι ▷ _ ≫ g)
    (hcolim : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj _ →
      ∀ x : Q, ¬ Y x → NerveCone.IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ x)) ≫
        lift (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) (𝟙 _) ≫ f)) :
    ∃ F : B ⊗ nerve Q ⟶ X, A.ι ▷ _ ≫ F = f ∧ B ◁ (chainsIn _).ι ≫ F = g ∧ F ≫ q = v :=
  exists_family_extension_of_isInitialOver A v f g hf hg hfg (fun b hb ↦ absurd (hA b) hb)
    fun n b hb hbA _ ↦ isInitialOver_restrictOver_of_isColimitOver Y (hcolim n b hb hbA)

end KanExtension

end InfinityCat
