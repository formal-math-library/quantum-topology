import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCoproduct
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Right adjoints of restriction of sections, summand by summand

CoCartesian sections over a coproduct are the families of sections over the summands.  So a map
that respects two decompositions has a right adjoint on sections as soon as each of its parts
has one, and the counit restricts to the counits of the parts.  Along an isomorphism restriction
has its inverse as right adjoint, with constant counit.

Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 2.1.7.
See more: Lurie, Kerodon, Notation 5.3.1.10 (Tag 02T1).

## Main results

* `LanglandsTheory.Sections.exists_adjunction_restriction_of_summands`: the adjunction.
* `LanglandsTheory.Sections.exists_adjunction_restriction_of_isIso`: the isomorphisms.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory.Sections

variable {X S K K' L : SSet.{w}} {q : X ⟶ S} [InnerFibration q] {u : K ⟶ S}

/-- The quasicategory of sections over a map. -/
abbrev sectionsQCat (q : X ⟶ S) [InnerFibration q] {K : SSet.{w}} (v : K ⟶ S) :
    SSet.QCat.{w} :=
  ⟨sectionsOver q v, quasicategory_sectionsOver inferInstance v⟩

/-- Restriction of sections, as a functor of quasicategories. -/
abbrev restrictionFunctor {u' : K' ⟶ S} (g : K' ⟶ K) (h : g ≫ u = u') :
    sectionsQCat q u ⟶ sectionsQCat q u' :=
  ObjectProperty.homMk (restriction q g h)

/-- Along an isomorphism restriction of sections has a right adjoint with constant counit. -/
theorem exists_adjunction_restriction_of_isIso {u' : K' ⟶ S} (g : K' ⟶ K) [IsIso g]
    (h : g ≫ u = u') :
    ∃ (G : sectionsQCat q u' ⟶ sectionsQCat q u)
      (adj : InfinityCat.Adjunction (restrictionFunctor g h) G),
      ∀ y, InfinityCat.IsInvertibleEdge
        (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y) := by
  have h' : inv g ≫ u' = u := by rw [← h, IsIso.inv_hom_id_assoc]
  have e₁ : restriction q g h ≫ restriction q (inv g) h' = 𝟙 (sectionsOver q u) := by
    rw [restriction_comp]
    simp only [IsIso.inv_hom_id]
    exact restriction_id q u
  have e₂ : restriction q (inv g) h' ≫ restriction q g h = 𝟙 (sectionsOver q u') := by
    rw [restriction_comp]
    simp only [IsIso.hom_inv_id]
    exact restriction_id q u'
  refine ⟨ObjectProperty.homMk (restriction q (inv g) h'),
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := ι₀_fst _
      ι₁_unit := (ι₁_fst _).trans e₁.symm
      ι₀_counit := (ι₀_fst _).trans e₂.symm
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _ ≫ restriction q g h, by simp, by simp, by simp⟩
      right_triangle := ⟨fst _ _ ≫ restriction q (inv g) h', by simp, by simp, by simp⟩ },
    fun y => ?_⟩
  refine InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.id y) ?_
    (InfinityCat.isInvertibleEdge_id y)
  change _ = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ fst _ _)
  rw [lift_fst]
  exact (const_app_one (A := (Δ[1] : SSet.{w})) y (stdSimplex.objEquiv.symm (𝟙 _))).symm

variable {ι : Type w} {Ks Ks' : ι → SSet.{w}} (a : ∀ i, Ks i ⟶ K) (a' : ∀ i, Ks' i ⟶ K')

omit [InnerFibration q] in
/-- Maps to sections over a coproduct are determined on the summands. -/
theorem sectionsOver_hom_ext
    (ha : ∀ n, Function.Bijective fun p : Σ i, (Ks i).obj n => (a p.1).app n p.2)
    {f f' : L ⟶ sectionsOver q u}
    (h : ∀ i, f ≫ restriction q (a i) rfl = f' ≫ restriction q (a i) rfl) : f = f' := by
  refine sectionsAt_hom_ext (whiskerRight_comp_jointly_injective a ha fun i => ?_)
  rw [← whiskerLeft_restrict_sectionFamily (restriction_family (a i) rfl) f, h i,
    whiskerLeft_restrict_sectionFamily (restriction_family (a i) rfl)]

omit [InnerFibration q] in
/-- Maps to sections over the summands glue. -/
theorem exists_glue_sectionsOver
    (ha : ∀ n, Function.Bijective fun p : Σ i, (Ks i).obj n => (a p.1).app n p.2)
    (f : ∀ i, L ⟶ sectionsOver q (a i ≫ u)) :
    ∃ F : L ⟶ sectionsOver q u, ∀ i, F ≫ restriction q (a i) rfl = f i := by
  obtain ⟨l, hl⟩ := exists_whiskerRight_comp_eq a ha fun i =>
    Ks i ◁ f i ≫ sectionFamily q (fst (Ks i) Δ[0] ≫ a i ≫ u) (stdSimplex.obj₀Equiv.symm 0)
  have hlq : l ≫ q = fst _ _ ≫ baseAt (fst K Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) := by
    refine whiskerRight_comp_jointly_injective a ha fun i => ?_
    rw [reassoc_of% (hl i), whiskerRight_fst_assoc, baseAt_fst]
    exact ((Category.assoc _ _ _).symm.trans (whiskerLeft_sectionFamily_spec (f i)).1).trans
      (congrArg (_ ≫ ·) (baseAt_fst _))
  obtain ⟨F, hF⟩ := exists_hom_sectionsAt l hlq fun e y => by
    obtain ⟨⟨i, e'⟩, rfl⟩ := (ha _).2 e
    refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_)
      ((whiskerLeft_sectionFamily_spec (f i)).2 e' y)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hl i) (op ⦋1⦌))
      ((e', L.σ 0 y) : (Ks i ⊗ L : SSet.{w}) _⦋1⦌)).symm
  refine ⟨F, fun i => sectionsAt_hom_ext ?_⟩
  rw [whiskerLeft_restrict_sectionFamily (restriction_family (a i) rfl), hF, hl]

/-- **Restriction of sections along a map of coproducts has a right adjoint when its parts have.**
The counit restricts to the counits of the parts. -/
theorem exists_adjunction_restriction_of_summands
    (ha : ∀ n, Function.Bijective fun p : Σ i, (Ks i).obj n => (a p.1).app n p.2)
    (ha' : ∀ n, Function.Bijective fun p : Σ i, (Ks' i).obj n => (a' p.1).app n p.2)
    {u' : K' ⟶ S} (g : K' ⟶ K) (hg : g ≫ u = u') (gs : ∀ i, Ks' i ⟶ Ks i)
    (hgs : ∀ i, gs i ≫ a i = a' i ≫ g)
    (G : ∀ i, sectionsQCat q (a' i ≫ u') ⟶ sectionsQCat q (a i ≫ u))
    (adj : ∀ i, InfinityCat.Adjunction (restrictionFunctor (gs i)
      (show gs i ≫ a i ≫ u = a' i ≫ u' by rw [reassoc_of% (hgs i), hg])) (G i)) :
    ∃ (R : sectionsQCat q u' ⟶ sectionsQCat q u)
      (A : InfinityCat.Adjunction (restrictionFunctor g hg) R),
      ∀ i (y : (sectionsOver q u') _⦋0⦌),
        (restriction q (a' i) rfl).app _
            (MapEdge.component A.counit A.ι₀_counit A.ι₁_counit y).edge =
          (MapEdge.component (adj i).counit (adj i).ι₀_counit (adj i).ι₁_counit
            ((restriction q (a' i) rfl).app _ y)).edge := by
  let ρ := fun i => restriction q (a i) (rfl : a i ≫ u = _)
  let ρ' := fun i => restriction q (a' i) (rfl : a' i ≫ u' = _)
  let F := restriction q g hg
  let Fs := fun i => restriction q (gs i)
    (show gs i ≫ a i ≫ u = a' i ≫ u' by rw [reassoc_of% (hgs i), hg])
  have hF : ∀ i, F ≫ ρ' i = ρ i ≫ Fs i := fun i => by
    simp only [F, ρ, ρ', Fs, restriction_comp, ← hgs]
  obtain ⟨R, hR⟩ := exists_glue_sectionsOver (q := q) (u := u) a ha fun i => ρ' i ≫ (G i).hom
  obtain ⟨η, hη⟩ := exists_glue_sectionsOver (q := q) (u := u) a ha fun i =>
    ρ i ▷ Δ[1] ≫ (adj i).unit
  obtain ⟨ε, hε⟩ := exists_glue_sectionsOver (q := q) (u := u') a' ha' fun i =>
    ρ' i ▷ Δ[1] ≫ (adj i).counit
  obtain ⟨σ, hσ⟩ := exists_glue_sectionsOver (q := q) (u := u') a' ha' fun i =>
    ρ i ▷ Δ[2] ≫ (adj i).left_triangle.choose
  obtain ⟨τ, hτ⟩ := exists_glue_sectionsOver (q := q) (u := u) a ha fun i =>
    ρ' i ▷ Δ[2] ≫ (adj i).right_triangle.choose
  have hσ' := fun i => (adj i).left_triangle.choose_spec
  have hτ' := fun i => (adj i).right_triangle.choose_spec
  let A : InfinityCat.Adjunction (restrictionFunctor (q := q) g hg)
      (ObjectProperty.homMk R : sectionsQCat q u' ⟶ sectionsQCat q u) :=
    { unit := η
      counit := ε
      ι₀_unit := sectionsOver_hom_ext a ha fun i => by
        rw [Category.assoc, hη, ι₀_comp_assoc, (adj i).ι₀_unit, Category.id_comp,
          Category.comp_id]
      ι₁_unit := sectionsOver_hom_ext a ha fun i => by
        rw [Category.assoc, hη, ι₁_comp_assoc, (adj i).ι₁_unit]
        simp only [ObjectProperty.homMk_hom, Category.assoc, hR]
        exact ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (G i).hom) (hF i)).trans (Category.assoc _ _ _))).symm
      ι₀_counit := sectionsOver_hom_ext a' ha' fun i => by
        rw [Category.assoc, hε, ι₀_comp_assoc, (adj i).ι₀_counit]
        simp only [ObjectProperty.homMk_hom, Category.assoc]
        rw [show restriction q g hg ≫ restriction q (a' i) rfl = ρ i ≫ Fs i from hF i,
          reassoc_of% (hR i)]
      ι₁_counit := sectionsOver_hom_ext a' ha' fun i => by
        rw [Category.assoc, hε, ι₁_comp_assoc, (adj i).ι₁_counit, Category.id_comp,
          Category.comp_id]
      left_triangle := by
        refine ⟨σ, sectionsOver_hom_ext a' ha' fun i => ?_, sectionsOver_hom_ext a' ha' fun i => ?_,
          sectionsOver_hom_ext a' ha' fun i => ?_⟩
        all_goals simp only [Category.assoc, ObjectProperty.homMk_hom]
        all_goals rw [hσ, whisker_exchange_assoc]
        · rw [(hσ' i).1, show restriction q g hg ≫ restriction q (a' i) rfl = ρ i ≫ Fs i from hF i,
            reassoc_of% (hη i)]
          rfl
        · rw [(hσ' i).2.1, hε, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
          exact congrArg (fun f => f ▷ _ ≫ _) (hF i).symm
        · rw [(hσ' i).2.2, whiskerRight_fst_assoc]
          exact congrArg (_ ≫ ·) (hF i).symm
      right_triangle := by
        refine ⟨τ, sectionsOver_hom_ext a ha fun i => ?_, sectionsOver_hom_ext a ha fun i => ?_,
          sectionsOver_hom_ext a ha fun i => ?_⟩
        all_goals simp only [Category.assoc, ObjectProperty.homMk_hom]
        all_goals rw [hτ, whisker_exchange_assoc]
        · rw [(hτ' i).1, hη, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
          exact congrArg (fun f => f ▷ _ ≫ _) (hR i).symm
        · rw [(hτ' i).2.1, hR, reassoc_of% (hε i)]
        · rw [(hτ' i).2.2, whiskerRight_fst_assoc]
          exact congrArg (_ ≫ ·) (hR i).symm }
  refine ⟨_, A, fun i y => ?_⟩
  change (ρ' i).app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ ε)) =
    SSet.yonedaEquiv (lift (SSet.const ((ρ' i).app _ y)) (𝟙 Δ[1]) ≫ (adj i).counit)
  rw [← SSet.yonedaEquiv_comp, Category.assoc, hε, lift_whiskerRight_assoc, SSet.const_comp]

end LanglandsTheory.Sections

end
