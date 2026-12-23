import Canon.Lemmas.InfinityCat.Filtered.Eventual
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting

/-!
# Vertical paths of a left fibration

The vertical paths of a map `p : E ⟶ B` are the paths in `E` over constant paths of `B`, with
parameters.  For a left fibration they form a left fibration over `E ×_B E`, and each end is a
trivial fibration.

## Main definitions and results

* `SSet.VerticalPath p`, with `VerticalPath.ev` and `VerticalPath.curry`.
* `VerticalPath.source`, `VerticalPath.target`: the two ends.
* `SSet.leftFibrations.rlp_monomorphisms_source`, `..._target`: the ends are trivial fibrations.
* `SSet.leftFibrations.leftFibrations_ends`: paths are a left fibration over pairs of ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet.modelCategoryQuillen

noncomputable section

namespace SSet

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- The vertical paths of a map: families of paths in the source over constant paths of the
target. -/
def VerticalPath : SSet.{u} where
  obj n := {h : stdSimplex.obj n.unop ⊗ Δ[1] ⟶ E // h ≫ p = fst _ _ ≫ ι₀ ≫ h ≫ p}
  map φ := ↾fun h ↦ ⟨(stdSimplex.map φ.unop ▷ Δ[1]) ≫ h.1, by
    conv_lhs => rw [Category.assoc, h.2, whiskerRight_fst_assoc]
    rw [Category.assoc]
    rfl⟩
  map_id n := by
    have h : stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (stdSimplex.map (𝟙 _) ▷ Δ[1]) ≫ x.1 = x.1
    rw [h, id_whiskerRight, Category.id_comp]
  map_comp f g := by
    have h : stdSimplex.{u}.map (g.unop ≫ f.unop) =
        stdSimplex.map g.unop ≫ stdSimplex.map f.unop := CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (stdSimplex.map (g.unop ≫ f.unop) ▷ Δ[1]) ≫ x.1 =
      (stdSimplex.map g.unop ▷ Δ[1]) ≫ (stdSimplex.map f.unop ▷ Δ[1]) ≫ x.1
    rw [h, comp_whiskerRight, Category.assoc]

namespace VerticalPath

/-- The evaluation of vertical paths. -/
def ev : VerticalPath p ⊗ Δ[1] ⟶ E where
  app n := ↾fun z ↦ z.1.1.app n
    ((stdSimplex.objEquiv.symm (𝟙 n.unop), z.2) : (stdSimplex.obj n.unop ⊗ Δ[1]).obj n)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply z.1.1 φ
      ((stdSimplex.objEquiv.symm (𝟙 n.unop), z.2) : (stdSimplex.obj n.unop ⊗ Δ[1]).obj n))
    change z.1.1.app m ((stdSimplex.objEquiv.symm (𝟙 _ ≫ φ.unop), Δ[1].map φ z.2) :
        (stdSimplex.obj n.unop ⊗ Δ[1]).obj m) =
      z.1.1.app m ((stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 _), Δ[1].map φ z.2) :
        (stdSimplex.obj n.unop ⊗ Δ[1]).obj m)
    rw [Category.id_comp, Category.comp_id]

/-- The projection of vertical paths to the base. -/
def proj : VerticalPath p ⟶ B := ι₀ ≫ ev p ≫ p

/-- Evaluations of vertical paths lie over constant paths of the base. -/
@[reassoc]
lemma ev_comp : ev p ≫ p = fst _ _ ≫ proj p := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact congrArg (fun f : stdSimplex.obj n.unop ⊗ Δ[1] ⟶ B ↦ f.app n
    ((stdSimplex.objEquiv.symm (𝟙 n.unop), z.2) : (stdSimplex.obj n.unop ⊗ Δ[1]).obj n)) z.1.2

/-- The map classified by a family of paths over constant paths. -/
def curry {Z : SSet.{u}} (Φ : Z ⊗ Δ[1] ⟶ E) {h : Z ⟶ B} (hΦ : Φ ≫ p = fst _ _ ≫ h) :
    Z ⟶ VerticalPath p where
  app n := ↾fun z ↦ ⟨(SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ Φ, by
    simp only [Category.assoc, hΦ, whiskerRight_fst_assoc, ι₀_fst_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    change (SSet.yonedaEquiv.symm (Z.map φ z) ▷ Δ[1]) ≫ Φ =
      (stdSimplex.map φ.unop ▷ Δ[1]) ≫ (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ Φ
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- A simplex of the vertical paths is recovered by evaluation. -/
lemma yonedaEquiv_symm_ev {n : SimplexCategoryᵒᵖ} (h : (VerticalPath p).obj n) :
    (SSet.yonedaEquiv.symm h ▷ Δ[1]) ≫ ev p = h.1 := by
  apply NatTrans.ext
  funext m
  refine ConcreteCategory.hom_ext _ _ fun sα ↦ ?_
  obtain ⟨α, s⟩ := sα
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective α
  change h.1.app m ((stdSimplex.objEquiv.symm (𝟙 _ ≫ f), s) :
    (stdSimplex.obj n.unop ⊗ Δ[1]).obj m) = _
  rw [Category.id_comp]

/-- Maps into the vertical paths are determined by their evaluations. -/
lemma hom_ext {Z : SSet.{u}} {z z' : Z ⟶ VerticalPath p}
    (h : (z ▷ Δ[1]) ≫ ev p = (z' ▷ Δ[1]) ≫ ev p) : z = z' := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
  rw [← yonedaEquiv_symm_ev p (z.app n w), ← yonedaEquiv_symm_ev p (z'.app n w),
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, h]

/-- Evaluating a classified family of paths gives it back. -/
lemma whiskerRight_curry_ev {Z : SSet.{u}} (Φ : Z ⊗ Δ[1] ⟶ E) {h : Z ⟶ B}
    (hΦ : Φ ≫ p = fst _ _ ≫ h) : (curry p Φ hΦ ▷ Δ[1]) ≫ ev p = Φ := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun zs ↦ ?_
  obtain ⟨z, s⟩ := zs
  change Φ.app n ((Z.map (𝟙 _) z, s) : (Z ⊗ Δ[1]).obj n) = Φ.app n ((z, s) : (Z ⊗ Δ[1]).obj n)
  rw [show Z.map (𝟙 n) = 𝟙 _ from Z.map_id n]
  rfl

/-- The source of a vertical path. -/
def source : VerticalPath p ⟶ E := ι₀ ≫ ev p

/-- The target of a vertical path. -/
def target : VerticalPath p ⟶ E := ι₁ ≫ ev p

@[reassoc (attr := simp)]
lemma source_comp : source p ≫ p = proj p := Category.assoc _ _ _

@[reassoc (attr := simp)]
lemma target_comp : target p ≫ p = proj p := by
  rw [target, Category.assoc, ev_comp, ι₁_fst_assoc]

@[reassoc]
lemma comp_source {Z : SSet.{u}} (z : Z ⟶ VerticalPath p) :
    z ≫ source p = ι₀ ≫ (z ▷ Δ[1]) ≫ ev p := by
  rw [source, ← Category.assoc, ← ι₀_comp, Category.assoc]

@[reassoc]
lemma comp_target {Z : SSet.{u}} (z : Z ⟶ VerticalPath p) :
    z ≫ target p = ι₁ ≫ (z ▷ Δ[1]) ≫ ev p := by
  rw [target, ← Category.assoc, ← ι₁_comp, Category.assoc]

/-- The constant vertical paths. -/
def refl : E ⟶ VerticalPath p := curry p (fst E Δ[1]) rfl

@[reassoc (attr := simp)]
lemma refl_source : refl p ≫ source p = 𝟙 E := by
  rw [comp_source, refl, whiskerRight_curry_ev, ι₀_fst]

@[reassoc (attr := simp)]
lemma refl_target : refl p ≫ target p = 𝟙 E := by
  rw [comp_target, refl, whiskerRight_curry_ev, ι₁_fst]

/-- The two ends of a vertical path, as a map to the pairs over the base. -/
def ends : VerticalPath p ⟶ pullback p p :=
  pullback.lift (source p) (target p) (by rw [source_comp, target_comp])

@[reassoc (attr := simp)]
lemma ends_fst : ends p ≫ pullback.fst p p = source p := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma ends_snd : ends p ≫ pullback.snd p p = target p := pullback.lift_snd _ _ _

end VerticalPath

namespace leftFibrations

open VerticalPath

variable {p}

/-- The source of vertical paths of a left fibration is a trivial fibration. -/
theorem rlp_monomorphisms_source (hp : leftFibrations p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (source p) := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have hu : (top ▷ Δ[1] ≫ ev p) ≫ p = fst _ _ ≫ i ≫ bot ≫ p := by
    rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, ← source_comp, ← Category.assoc top,
      sq.w, Category.assoc]
  obtain ⟨L, hL, hLu, hL₀⟩ := hp.exists_homotopy_lift i (fst _ _ ≫ bot ≫ p) (top ▷ Δ[1] ≫ ev p)
    bot (by rw [hu, whiskerRight_fst_assoc]) (by rw [ι₀_fst_assoc])
    (by rw [← sq.w, comp_source])
  refine ⟨⟨⟨curry p L hL, VerticalPath.hom_ext p ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hLu]
  · rw [comp_source, whiskerRight_curry_ev, hL₀]

/-- The target of vertical paths of a left fibration is a trivial fibration. -/
theorem rlp_monomorphisms_target (hp : leftFibrations p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (target p) := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have hu : (top ▷ Δ[1] ≫ ev p) ≫ p = fst _ _ ≫ i ≫ bot ≫ p := by
    rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, ← target_comp, ← Category.assoc top,
      sq.w, Category.assoc]
  obtain ⟨L, hL, hLu, hL₁⟩ := hp.exists_homotopy_lift_one_of_const i (bot ≫ p)
    (top ▷ Δ[1] ≫ ev p) bot hu rfl (by rw [← sq.w, comp_target])
  refine ⟨⟨⟨curry p L hL, VerticalPath.hom_ext p ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hLu]
  · rw [comp_target, whiskerRight_curry_ev, hL₁]

/-- The vertical paths of a left fibration are a left fibration over the pairs of their ends. -/
theorem leftFibrations_ends (hp : leftFibrations p) : leftFibrations (ends p) := by
  intro Z W j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  let i : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := ∂Δ[1].ι
  let f := bot ≫ pullback.fst p p
  let g := bot ≫ pullback.snd p p
  let u' : W ⊗ (∂Δ[1] : SSet.{u}) ⟶ E :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Eventual.endsDesc (Z := Δ[0]) (fst W _ ≫ f) (fst W _ ≫ g)
  have hend : ∀ ε, Eventual.endIncl W ε ≫
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
      lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫
        Eventual.endIncl W ε ▷ Δ[0] := fun ε ↦ rfl
  have hu₀ : Eventual.endIncl W 0 ≫ u' = f := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_zero_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hu₁ : Eventual.endIncl W 1 ≫ u' = g := by
    rw [← Category.assoc, hend, Category.assoc, Eventual.endIncl_one_endsDesc, lift_fst_assoc,
      Category.id_comp]
  have hfg : f ≫ p = g ≫ p := by simp only [f, g, Category.assoc, pullback.condition]
  have hu' : u' ≫ p = fst _ _ ≫ f ≫ p := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl W 0 ≫ _ = Eventual.endIncl W 0 ≫ _
      rw [reassoc_of% hu₀, Eventual.endIncl, lift_fst_assoc, Category.id_comp]
    · change Eventual.endIncl W 1 ≫ _ = Eventual.endIncl W 1 ≫ _
      rw [reassoc_of% hu₁, Eventual.endIncl, lift_fst_assoc, Category.id_comp, hfg]
  have hf : top ≫ source p = j ≫ f := by
    simpa [f] using congrArg (· ≫ pullback.fst p p) sq.w
  have hg : top ≫ target p = j ≫ g := by
    simpa [g] using congrArg (· ≫ pullback.snd p p) sq.w
  have hzu : (Z ◁ i) ≫ (top ▷ Δ[1]) ≫ ev p = (j ▷ _) ≫ u' := by
    apply Eventual.ends_hom_ext'
    intro ε
    fin_cases ε
    · change Eventual.endIncl Z 0 ≫ _ = Eventual.endIncl Z 0 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).1, ← comp_source, hf,
        reassoc_of% (show Eventual.endIncl Z 0 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl W 0 from rfl), hu₀]
    · change Eventual.endIncl Z 1 ≫ _ = Eventual.endIncl Z 1 ≫ _
      rw [← Category.assoc, (Eventual.endIncl_whiskerLeft Z).2, ← comp_target, hg,
        reassoc_of% (show Eventual.endIncl Z 1 ≫ j ▷ (∂Δ[1] : SSet.{u}) =
          j ≫ Eventual.endIncl W 1 from rfl), hu₁]
  obtain ⟨L, hL, hLu, hLv⟩ := hp.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj)) (snd _ _ ≫ f ≫ p)
    ((β_ _ _).hom ≫ u')
    ((β_ _ _).hom ≫ (top ▷ Δ[1]) ≫ ev p)
    (by rw [Category.assoc, hu', ← Category.assoc, braiding_hom_fst, whiskerRight_snd_assoc])
    (by
      rw [Category.assoc, Category.assoc, ev_comp, whiskerRight_fst_assoc, ← source_comp,
        reassoc_of% hf, ← Category.assoc, braiding_hom_fst, whiskerLeft_snd_assoc])
    (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hzu,
        BraidedCategory.braiding_naturality_right_assoc])
  refine ⟨⟨⟨curry p ((β_ _ _).hom ≫ L) (h := f ≫ p)
    (by rw [Category.assoc, hL, ← Category.assoc, braiding_hom_snd]), ?_, ?_⟩⟩⟩
  · apply VerticalPath.hom_ext p
    rw [comp_whiskerRight_assoc, whiskerRight_curry_ev,
      BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc]
  · have hLu' : (W ◁ i) ≫ (β_ W Δ[1]).hom ≫ L = u' := by
      rw [BraidedCategory.braiding_naturality_right_assoc, hLu, SymmetricCategory.symmetry_assoc]
    apply pullback.hom_ext
    · rw [Category.assoc, ends_fst, comp_source, whiskerRight_curry_ev,
        ← (Eventual.endIncl_whiskerLeft W).1, Category.assoc, hLu', hu₀]
    · rw [Category.assoc, ends_snd, comp_target, whiskerRight_curry_ev,
        ← (Eventual.endIncl_whiskerLeft W).2, Category.assoc, hLu', hu₁]

end leftFibrations

end SSet
