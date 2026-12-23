/-
Trivalent-ambidextrous pairs in graded categories and the law for all endomorphisms.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.AmbidextrousTrace
import Canon.Lemmas.FurtherTheory.RelativeModular.SemisimpleClass
import Canon.RelativeModular.Grading
import Canon.RelativeModular.SmallSet

/-!
# Trivalent-ambidextrous pairs in graded categories

The law of a trivalent-ambidextrous pair is asked for the graphs with two vertices. Applied at two
vertices one after the other it compares edges that have no vertex in common. In a graded pivotal
category whose classes of degrees outside a small symmetric set are semisimple, with simple objects
in each and without zero products of two such objects, the endomorphisms of `V ⊗ W` are sums of
composites of trivalent vertices, so the law gives that of the partial traces for all endomorphisms.

## Main results

* `FurtherTheorems.RelativeSpherical.mul_eq_mul_of_trivalent`: two edges without a common vertex.
* `FurtherTheorems.RelativeSpherical.isPairwiseAmbidextrous_of_isGrading`: the law for all
  endomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PivotalCategoryB TensorCat
open FurtherTheory (IsSemisimpleClass IsTrivalentAmbidextrous)
open ModifiedTrace (IsSimple IsPairwiseAmbidextrous)
open RelativeModular (IsGrading IsSmallSymmetric)

universe w₁ w v u

namespace FurtherTheorems.RelativeSpherical

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

/-- Two edges `V` and `W` of a closed graph with trivalent vertices `W ⟶ E ⊗ B` and `V ⊗ E ⟶ S` at
the ends of an edge `E` give the same number, whatever the rest `R` of the graph is. -/
theorem mul_eq_mul_of_trivalent (h : IsTrivalentAmbidextrous k A d) {V W E B S : C}
    (hV : A V) (hW : A W) (hE : A E) (hB : A B) (hS : A S) (ι : W ⟶ E ⊗ B) (p : V ⊗ E ⟶ S)
    (R : S ⊗ B ⟶ V ⊗ W) {a b : k}
    (ha : partialTracePlus pivotalNatIso (V ◁ ι ≫ (α_ V E B).inv ≫ p ▷ B ≫ R) = a • 𝟙 V)
    (hb : partialTraceMinus pivotalNatIso (V ◁ ι ≫ (α_ V E B).inv ≫ p ▷ B ≫ R) = b • 𝟙 W) :
    d V * a = d W * b := by
  let M : V ⊗ (E ⊗ B) ⟶ V ⊗ W := (α_ V E B).inv ≫ p ▷ B ≫ R
  let g : S ⟶ V ⊗ E := ptrRight B (R ≫ V ◁ ι ≫ (α_ V E B).inv)
  have hg : ptrRight B ((α_ V E B).hom ≫ (M ≫ V ◁ ι) ≫ (α_ V E B).inv) = p ≫ g := by
    rw [← ptrRight_comp_left]
    simp [M]
  obtain ⟨x, hx⟩ := (h.isSimple E hE).2 (ptrLeft V (p ≫ g))
  obtain ⟨y, hy⟩ := (h.isSimple B hB).2 (partialTraceMinus pivotalNatIso (ptrLeft V M ≫ ι))
  obtain ⟨c, hc⟩ := (h.isSimple S hS).2 (g ≫ p)
  have h₁ := h.cut_eq_cut V E S hV hE hS p g a x c ?_ ?_ hc.symm
  · have h₂ := h.cut_eq_cut E B W hE hB hW (ptrLeft V M) ι x y b ?_ hy.symm ?_
    · rw [h₁.1, ← h₁.2, h₂.1]
    · rw [partialTracePlus_eq_ptrRight, ← ptrLeft_comp_right, ← ptrLeft_ptrRight, hg]
      exact hx.symm
    · rw [← ptrLeft_comp_left, ← partialTraceMinus_eq_ptrLeft]
      exact hb
  · rw [partialTracePlus_eq_ptrRight] at ha ⊢
    rw [← hg, ← ptrRight_tensor, ← ptrRight_cyclic]
    exact ha
  · rw [partialTraceMinus_eq_ptrLeft]
    exact hx.symm

variable {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

/-- Outside a small symmetric set `X` there is an element `g` such that `v + g` and `-g + w` are
outside `X` too. -/
theorem exists_notMem_of_isSmallSymmetric (hX : IsSmallSymmetric X) (v w : G) :
    ∃ g, g ∉ X ∧ v + g ∉ X ∧ -g + w ∉ X := by
  classical
  obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hX.2 {0, -v, w})
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
    Set.iUnion_iUnion_eq_left, Set.mem_union, not_or] at hg
  refine ⟨g, fun h => hg.1 ⟨g, h, zero_vadd G g⟩, fun h => hg.2.1 ⟨v + g, h, by simp⟩,
    fun h => hg.2.2 ⟨-w + g, ?_, by simp⟩⟩
  rw [← hX.1]
  simpa [add_comm] using h

variable (hX : IsSmallSymmetric X) (h𝒞 : IsGrading 𝒞)
  (hss : ∀ g, g ∉ X → IsSemisimpleClass k (𝒞 g))
  (hA : ∀ V, A V ↔ IsSimple k V ∧ ∃ g, g ∉ X ∧ 𝒞 g V)

include h𝒞 hss hA in
/-- The law of the partial traces at `V` and `W` when there is a non-zero morphism `W ⟶ E ⊗ P` with
`E` in `A` and the degrees of `P` and of `V ⊗ E` outside `X`. -/
theorem mul_endScalar_eq_mul_endScalar (h : IsTrivalentAmbidextrous k A d)
    {V W E P : C} {g v w : G} (hV : A V) (hW : A W) (hE : A E) (hvV : 𝒞 v V) (hwW : 𝒞 w W)
    (hgE : 𝒞 g E) (hP : 𝒞 (-g + w) P) (hw : w ∉ X) (hvg : v + g ∉ X) (hgw : -g + w ∉ X)
    {c : W ⟶ E ⊗ P} (hc : c ≠ 0) (f : V ⊗ W ⟶ V ⊗ W) :
    d V * endScalar k (ptrRight W f) = d W * endScalar k (ptrLeft V f) := by
  classical
  have hsV := h.isSimple V hV
  have hsW := h.isSimple W hW
  obtain ⟨π, hπ⟩ := (hss w hw).exists_comp_eq_id hwW hsW (by simpa using h𝒞.tensor_mem hgE hP) hc
  obtain ⟨n, B, a, a', hB, ha⟩ := (hss _ hgw).exists_sum_eq_id hP
  obtain ⟨m, S, p, p', hS, hp⟩ := (hss _ hvg).exists_sum_eq_id (h𝒞.tensor_mem hvV hgE)
  let F (i : Fin n) (j : Fin m) : V ⊗ W ⟶ V ⊗ W :=
    V ◁ (c ≫ E ◁ a i) ≫ (α_ V E (B i)).inv ≫ p j ▷ B i ≫
      (p' j ▷ B i ≫ (α_ V E (B i)).hom ≫ V ◁ (E ◁ a' i ≫ π) ≫ f)
  have hf : ∑ i, ∑ j, F i j = f := by
    calc ∑ i, ∑ j, F i j
        = ∑ i, V ◁ (c ≫ E ◁ a i) ≫ (α_ V E (B i)).inv ≫ (∑ j, p j ≫ p' j) ▷ B i ≫
            (α_ V E (B i)).hom ≫ V ◁ (E ◁ a' i ≫ π) ≫ f := by
          simp [F, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = V ◁ (c ≫ E ◁ (∑ i, a i ≫ a' i) ≫ π) ≫ f := by
          simp [hp, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = f := by simp [ha, hπ]
  have hF (i : Fin n) (j : Fin m) :
      d V * endScalar k (ptrRight W (F i j)) = d W * endScalar k (ptrLeft V (F i j)) := by
    refine mul_eq_mul_of_trivalent h hV hW hE ((hA _).2 ⟨(hB i).2, _, hgw, (hB i).1⟩)
      ((hA _).2 ⟨(hS j).2, _, hvg, (hS j).1⟩)
      (c ≫ E ◁ a i) (p j) (p' j ▷ B i ≫ (α_ V E (B i)).hom ≫ V ◁ (E ◁ a' i ≫ π) ≫ f) ?_ ?_
    · rw [partialTracePlus_eq_ptrRight]
      exact (hsV.endScalar_smul_id_eq _).symm
    · rw [partialTraceMinus_eq_ptrLeft]
      exact (hsW.endScalar_smul_id_eq _).symm
  rw [← hf]
  simp only [ptrRight_sum, ptrLeft_sum, endScalar_sum hsV.bijective_algebraMap,
    endScalar_sum hsW.bijective_algebraMap, Finset.mul_sum, hF]

include hX h𝒞 hss hA in
/-- In a graded category with semisimple classes of degrees outside a small symmetric set, simple
objects in each and no zero products of two of them, a trivalent-ambidextrous pair on these objects
has the law of the partial traces for all endomorphisms. -/
theorem isPairwiseAmbidextrous_of_isGrading
    (h : IsTrivalentAmbidextrous k A d) (hsimple : ∀ g, g ∉ X → ∃ V, 𝒞 g V ∧ IsSimple k V)
    (htensor : ∀ V W : C, A V → A W → ¬IsZero (V ⊗ W)) : IsPairwiseAmbidextrous k A d := by
  refine ⟨fun {V} hV => h.isSimple V hV, fun {V} hV => h.rightDual_mem V hV,
    fun {V} hV => h.apply_rightDual V hV, fun {V W} hV hW f => ?_⟩
  obtain ⟨v, hv, hgV⟩ := ((hA V).1 hV).2
  obtain ⟨w, hw, hgW⟩ := ((hA W).1 hW).2
  obtain ⟨g, hg, hvg, hgw⟩ := exists_notMem_of_isSmallSymmetric hX v w
  obtain ⟨E, hgE, hsE⟩ := hsimple g hg
  have hE : A E := (hA E).2 ⟨hsE, g, hg, hgE⟩
  let c : W ⟶ E ⊗ ((Eᘁ : C) ⊗ W) := (λ_ W).inv ≫ η_ E (Eᘁ : C) ▷ W ≫ (α_ _ _ _).hom
  have hc : c ≠ 0 := by
    intro h0
    refine htensor _ _ (h.rightDual_mem E hE) hW ((IsZero.iff_id_eq_zero _).2 ?_)
    calc 𝟙 ((Eᘁ : C) ⊗ W)
        = 𝟙 _ ⊗≫ ((Eᘁ : C) ◁ η_ E (Eᘁ : C) ⊗≫ ε_ E (Eᘁ : C) ▷ (Eᘁ : C)) ▷ W ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (Eᘁ : C) ◁ c ⊗≫ ε_ E (Eᘁ : C) ▷ ((Eᘁ : C) ⊗ W) ⊗≫ 𝟙 _ := by
          dsimp only [c]; monoidal
      _ = 0 := by simp [h0, monoidalComp]
  exact mul_endScalar_eq_mul_endScalar h𝒞 hss hA h hV hW hE hgV hgW hgE
    (h𝒞.tensor_mem (h𝒞.rightDual_mem hgE) hgW) hw hvg hgw hc f

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- An object whose endomorphisms are the scalars and that is a direct sum is isomorphic to one of
the summands. -/
theorem exists_iso_of_isBilimit {W : C} (hW : IsSimple k W) {n : ℕ} {S : Fin n → C}
    {b : Bicone S} (hb : b.IsBilimit) (hbW : b.pt = W) : ∃ i, Nonempty (W ≅ S i) := by
  subst hbW
  obtain ⟨i, hi⟩ : ∃ i, b.π i ≫ b.ι i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hW.id_ne_zero (by rw [← IsBilimit.total hb, Finset.sum_eq_zero fun i _ => hn i])
  obtain ⟨c, hc⟩ := hW.2 (b.π i ≫ b.ι i)
  have hc' : c • 𝟙 b.pt = b.π i ≫ b.ι i := hc
  have h2 : c • b.π i = b.π i := by
    rw [← Category.id_comp (b.π i), ← Linear.smul_comp, hc', Category.assoc, bicone_ι_π_self,
      Category.comp_id, Category.id_comp]
  have h1 : c = 1 := by
    by_contra hne
    refine hi ?_
    have : (c - 1) • b.π i = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rw [(smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne), zero_comp]
  exact ⟨i, ⟨⟨b.π i, b.ι i, by rw [← hc', h1, one_smul], bicone_ι_π_self b i⟩⟩⟩

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A class is semisimple when its objects are direct sums of members, in the class, of a family of
simple objects without non-zero morphisms between different ones. That the endomorphisms of the unit
object are the scalars is read off, if nothing else is said, from a relative spherical structure in
the context. -/
theorem isSemisimpleClass_of_family {D : ObjectProperty C} {I : Type*} {V : I → C}
    (hs : ∀ i, IsSimple k (V i)) (h0 : ∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0)
    (hI : ∀ W : C, D W → ∃ (n : ℕ) (s : Fin n → {i | D (V i)}) (b : Bicone fun q => V (s q)),
      b.pt = W ∧ Nonempty b.IsBilimit)
    (hu : IsSimple k (𝟙_ C) := by
      exact ‹RelativeModular.IsRelativeSpherical _ _ _ _›.unit_simple) :
    IsSemisimpleClass k D := by
  refine (Supplements.isSemisimpleClass_iff_isSimple hu).2 ⟨fun W hW => ?_,
    fun W W' hD hD' hW hW' he f => ?_⟩
  · obtain ⟨n, s, b, hb, hl⟩ := hI W hW
    exact ⟨n, _, b, hb, hl, fun q => ⟨(s q).2, hs _⟩⟩
  · obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := hI W hD
    obtain ⟨i, ⟨a⟩⟩ := exists_iso_of_isBilimit hW hl hb
    obtain ⟨n', s', b', hb', ⟨hl'⟩⟩ := hI W' hD'
    obtain ⟨j, ⟨a'⟩⟩ := exists_iso_of_isBilimit hW' hl' hb'
    have hij : (s i : I) ≠ s' j := fun h => he.false (a ≪≫ eqToIso (by rw [h]) ≪≫ a'.symm)
    rw [← cancel_epi a.inv, ← cancel_mono a'.hom, comp_zero, zero_comp, Category.assoc]
    exact h0 _ _ hij _

end FurtherTheorems.RelativeSpherical
