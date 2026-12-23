import Canon.Lemmas.FoundationalLemmas.GoodTypes.SiftedProduct
import Canon.Lemmas.FoundationalLemmas.PrL.Automorphisms
import Canon.Lemmas.InfinityCat.SiftedDirected
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Sifted colimits of presheaves of sets that preserve finite products

The colimit of a sifted diagram of presheaves of sets that preserve finite products preserves them:
values are left adjoints, and products of sets commute with sifted colimits.

* `InfinityCat.IsUniversalFamily.isIso_app`: a natural transformation that is invertible on a
  diagram is invertible at a colimit that both functors preserve.
* `InfinityCat.preservesFiniteProducts_coconeApex`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Universal

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D'] {K : SSet.{max u v}}
  (p : K ⟶ nerve D) {a : D} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)

/-- A family of morphisms from the images of the vertices of a diagram is universal. -/
def IsUniversalFamily : Prop :=
  (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) ∧
    ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
        ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k

variable {p α}

/-- A universal family gives a colimit cocone with its apex. -/
theorem IsUniversalFamily.exists_isColimitCocone (hα : IsUniversalFamily p α) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm a := by
  obtain ⟨h, hp, hx, hl⟩ := exists_cocone_of_legs p a α hα.1
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq h _ hp hx
  refine ⟨c, (isColimitCocone_nerve_iff_infinityCat c).2 ?_, ha⟩
  rw [hc, ha]
  exact (isColimitCocone_nerve_iff_of_legs h hp hx hl).2 hα.2

/-- A functor whose nerve preserves the colimits of the shape preserves universal families. -/
theorem IsUniversalFamily.existsUnique_map (hα : IsUniversalFamily p α) {G : D ⥤ D'}
    (hG : PreservesColimitsOfShape K (nerveMap G)) (b : D')
    (β : ∀ k : K _⦋0⦌, G.obj (nerveEquiv (p.app _ k)) ⟶ b)
    (hβ : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), G.map (nerve.homEquiv (e.map p)) ≫ β k' = β k) :
    ∃! f : G.obj a ⟶ b, ∀ k, G.map (α k) ≫ f = β k := by
  obtain ⟨h, hp, hx, hl⟩ := exists_cocone_of_legs p a α hα.1
  have h₁ := hG h _ ((isColimitCocone_nerve_iff_of_legs h hp hx hl).2 hα.2)
  have hv : (nerveMap G).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (G.obj a) :=
    nerveEquiv.injective rfl
  rw [hv] at h₁
  refine (isColimitCocone_nerve_iff_of_legs (p := p ≫ nerveMap G)
    (h ≫ nerveMap G) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap G) hp)) h₁.1
      (α := fun k => G.map (α k)) fun k =>
        (congrArg ((nerveMap G).app _) (hl k)).trans (nerveMap_app_mk₁ G (α k))).1 h₁ b β
    fun {k k'} e => ?_
  rw [homEquiv_map_comp_nerveMap]
  exact hβ e

/-- A natural transformation that is invertible on a diagram is invertible at its colimit, where
both functors preserve it. -/
theorem IsUniversalFamily.isIso_app (hα : IsUniversalFamily p α) {G G' : D ⥤ D'}
    (hG : PreservesColimitsOfShape K (nerveMap G)) (hG' : PreservesColimitsOfShape K (nerveMap G'))
    (θ : G ⟶ G') (hθ : ∀ k : K _⦋0⦌, IsIso (θ.app (nerveEquiv (p.app (op ⦋0⦌) k)))) :
    IsIso (θ.app a) := by
  have hα' {k k' : K _⦋0⦌} (e : Edge k k') (F : D ⥤ D') :
      F.map (nerve.homEquiv (e.map p)) ≫ F.map (α k') = F.map (α k) := by
    rw [← F.map_comp, hα.1 e]
  choose ι hι hι' using fun k => (hθ k).out
  obtain ⟨g, hg, -⟩ := hα.existsUnique_map hG' (G.obj a) (fun k => ι k ≫ G.map (α k))
    fun {k k'} e => by
      have h : G'.map (nerve.homEquiv (e.map p)) ≫ ι k' =
          ι k ≫ G.map (nerve.homEquiv (e.map p)) :=
        calc G'.map (nerve.homEquiv (e.map p)) ≫ ι k'
          _ = (ι k ≫ θ.app _) ≫ G'.map (nerve.homEquiv (e.map p)) ≫ ι k' := by
            rw [hι' k, Category.id_comp]
          _ = ι k ≫ (G.map (nerve.homEquiv (e.map p)) ≫ θ.app _) ≫ ι k' := by
            rw [θ.naturality]
            simp only [Category.assoc]
          _ = ι k ≫ G.map (nerve.homEquiv (e.map p)) := by
            rw [Category.assoc, hι k', Category.comp_id]
      rw [← Category.assoc, h, Category.assoc, hα']
  refine ⟨g, ?_, ?_⟩
  · refine (hα.existsUnique_map hG (G.obj a) _ fun e => hα' e G).unique (fun k => ?_)
      fun k => Category.comp_id _
    rw [← Category.assoc, θ.naturality, Category.assoc, hg, ← Category.assoc, hι, Category.id_comp]
  · refine (hα.existsUnique_map hG' (G'.obj a) _ fun e => hα' e G').unique (fun k => ?_)
      fun k => Category.comp_id _
    rw [← Category.assoc, hg, Category.assoc, θ.naturality, ← Category.assoc, hι', Category.id_comp]

end Universal

section Presheaves

variable {A : Type u} [SmallCategory A] {K : SSet.{u + 1}}

/-- The value of presheaves of sets at an object preserves small colimits. -/
theorem preservesColimitsOfShape_nerveMap_evaluation (hK : ∀ n, Small.{u} (K.obj n)) (X : Aᵒᵖ) :
    PreservesColimitsOfShape K (nerveMap ((evaluation Aᵒᵖ (Type u)).obj X)) :=
  (preservesSmallColimits_iff _).1
    (FoundationalLemmas.PrL.preservesSmallColimits_nerveMap_of_leftAdjoint
      (evaluationAdjunctionLeft (Type u) X)) K hK

/-- The product of the values at two objects preserves small sifted colimits. -/
theorem preservesColimitsOfShape_nerveMap_evaluation_prod (hK : ∀ n, Small.{u} (K.obj n))
    (hs : IsSifted K) (X Y : Aᵒᵖ) :
    PreservesColimitsOfShape K (nerveMap ((((evaluation Aᵒᵖ (Type u)).obj X).prod'
      ((evaluation Aᵒᵖ (Type u)).obj Y)) ⋙ FoundationalLemmas.GoodTypes.prodFunctor)) := by
  have h : PreservesColimitsOfShape K (nerveMap (((evaluation Aᵒᵖ (Type u)).obj X).prod'
      ((evaluation Aᵒᵖ (Type u)).obj Y))) := by
    refine preservesColimitsOfShape_nerveMap_of_legs.{u, u + 1} _ fun p a α hα hu b β hβ => ?_
    have hX := IsUniversalFamily.existsUnique_map.{u, u + 1} ⟨hα, hu⟩
      (preservesColimitsOfShape_nerveMap_evaluation hK X) b.1 (fun k => (β k).1)
      fun e => congrArg Prod.fst (hβ e)
    have hY := IsUniversalFamily.existsUnique_map.{u, u + 1} ⟨hα, hu⟩
      (preservesColimitsOfShape_nerveMap_evaluation hK Y) b.2 (fun k => (β k).2)
      fun e => congrArg Prod.snd (hβ e)
    obtain ⟨f, hf, hf'⟩ := hX
    obtain ⟨g, hg, hg'⟩ := hY
    exact ⟨(f, g), fun k => Prod.ext (hf k) (hg k), fun m hm =>
      Prod.ext (hf' m.1 fun k => congrArg Prod.fst (hm k))
        (hg' m.2 fun k => congrArg Prod.snd (hm k))⟩
  intro g x hg
  exact FoundationalLemmas.GoodTypes.preservesColimitsOfShape_nerveMap_prodFunctor_of_isSifted hs _ _
    (h g x hg)

/-- The constant functor at a point preserves small sifted colimits. -/
theorem preservesColimitsOfShape_nerveMap_const_punit {D : Type (u + 1)} [Category.{u} D]
    (hs : IsSifted K) :
    PreservesColimitsOfShape K (nerveMap ((Functor.const D).obj PUnit.{u + 1})) := by
  refine preservesColimitsOfShape_nerveMap_of_legs.{u, u + 1} _ fun p a α hα hu b β hβ => ?_
  obtain ⟨k₀⟩ := hs.1
  have hβ' (k : K _⦋0⦌) : β k = β k₀ := by
    let P : Preorder (PUnit.{u + 1} ⟶ b) :=
      { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans }
    obtain ⟨j, h₁, h₂⟩ := IsSifted.exists_le_le hs (P := PUnit.{u + 1} ⟶ b) β
      (fun e => ((Category.id_comp _).symm.trans (hβ (Edge.mk e rfl rfl))).symm) k k₀
    exact Eq.trans h₁ (Eq.symm h₂)
  exact ⟨β k₀, fun k => (Category.id_comp _).trans (hβ' k).symm,
    fun g hg => (Category.id_comp _).symm.trans (hg k₀)⟩

variable [Limits.HasFiniteCoproducts A]

/-- **The colimit of a small sifted diagram of presheaves of sets that preserve finite products
preserves them.** -/
theorem preservesFiniteProducts_coconeApex (hK : ∀ n, Small.{u} (K.obj n)) (hs : IsSifted K)
    {p : K ⟶ nerve (Aᵒᵖ ⥤ Type u)}
    (hp : ∀ k : K _⦋0⦌, Limits.PreservesFiniteProducts (nerveEquiv (p.app (op ⦋0⦌) k)))
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    Limits.PreservesFiniteProducts (nerveEquiv (coconeApex c)) := by
  obtain ⟨P, α, hP, hl, hα⟩ := exists_legs_of_cocone.{u, u + 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hu : IsUniversalFamily.{u, u + 1} p α := ⟨hα, (isColimitCocone_nerve_iff_of_legs.{u, u + 1}
    (coconeCylinder c) (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg _ hP)) hl).1
    (by rw [← hP]; exact (isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c).1 hc)⟩
  rw [hP, Equiv.apply_symm_apply]
  have hprod (X Y : Aᵒᵖ) : IsIso (prodComparison P X Y) := by
    let θ : (evaluation Aᵒᵖ (Type u)).obj (X ⨯ Y) ⟶ (((evaluation Aᵒᵖ (Type u)).obj X).prod'
        ((evaluation Aᵒᵖ (Type u)).obj Y)) ⋙ FoundationalLemmas.GoodTypes.prodFunctor :=
      { app := fun Q => ↾fun z => (Q.map prod.fst z, Q.map prod.snd z)
        naturality := fun Q Q' f => by
          refine ConcreteCategory.hom_ext _ _ fun z => ?_
          refine Prod.ext ?_ ?_
          · exact (ConcreteCategory.congr_hom (f.naturality (prod.fst : X ⨯ Y ⟶ X)) z).symm
          · exact (ConcreteCategory.congr_hom (f.naturality (prod.snd : X ⨯ Y ⟶ Y)) z).symm }
    have hθ (Q : Aᵒᵖ ⥤ Type u) : prodComparison Q X Y ≫
        (Types.binaryProductIso (Q.obj X) (Q.obj Y)).hom = θ.app Q := by
      refine ConcreteCategory.hom_ext _ _ fun z => ?_
      refine Prod.ext ?_ ?_
      · exact (ConcreteCategory.congr_hom (Types.binaryProductIso_hom_comp_fst _ _) _).trans
          (ConcreteCategory.congr_hom (prodComparison_fst Q X Y) z)
      · exact (ConcreteCategory.congr_hom (Types.binaryProductIso_hom_comp_snd _ _) _).trans
          (ConcreteCategory.congr_hom (prodComparison_snd Q X Y) z)
    have h := hu.isIso_app (preservesColimitsOfShape_nerveMap_evaluation hK _)
      (preservesColimitsOfShape_nerveMap_evaluation_prod hK hs X Y) θ fun k => by
        have := hp k
        have h : IsIso (prodComparison (nerveEquiv (p.app (op ⦋0⦌) k)) X Y) := inferInstance
        exact (hθ _).symm ▸ (asIso (prodComparison (nerveEquiv (p.app (op ⦋0⦌) k)) X Y) ≪≫
          Types.binaryProductIso _ _).isIso_hom
    rw [← hθ] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Types.binaryProductIso _ _).isIso_hom h
  have hterm : IsIso (terminalComparison P) := by
    let θ : (evaluation Aᵒᵖ (Type u)).obj (⊤_ _) ⟶
        (Functor.const (Aᵒᵖ ⥤ Type u)).obj PUnit.{u + 1} :=
      { app := fun Q => ↾fun _ => PUnit.unit }
    have hθ (Q : Aᵒᵖ ⥤ Type u) : terminalComparison Q ≫ Types.terminalIso.{u}.hom = θ.app Q := rfl
    have h := hu.isIso_app (preservesColimitsOfShape_nerveMap_evaluation hK _)
      (preservesColimitsOfShape_nerveMap_const_punit hs) θ fun k => by
        have := hp k
        exact (asIso (terminalComparison (nerveEquiv (p.app (op ⦋0⦌) k))) ≪≫
          Types.terminalIso.{u}).isIso_hom
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (terminalComparison P) Types.terminalIso.{u}.hom
      inferInstance h
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) P := by
    have := PreservesTerminal.of_iso_comparison P
    exact preservesLimitsOfShape_pempty_of_preservesTerminal P
  have : PreservesLimitsOfShape (Discrete WalkingPair) P :=
    ⟨fun {F} => by
      have := PreservesLimitPair.of_iso_prod_comparison P (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)
      exact preservesLimit_of_iso_diagram P (diagramIsoPair F).symm⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal P

end Presheaves

end InfinityCat
