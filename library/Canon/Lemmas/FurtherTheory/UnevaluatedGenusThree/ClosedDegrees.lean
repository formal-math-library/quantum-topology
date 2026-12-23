/-
Two dots vanish exactly if the closed surfaces of degree other than zero do.
-/
import Canon.Lemmas.ClarkMorrisonWalker.BesideSurface
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.FurtherTheory.UnevaluatedGenusThree.Source

/-!
# The relation of two dots and the degrees of closed surfaces

By neck cutting a disc with two dots is a disc beside a sphere with three dots, of degree `-4`.  So
the relation of two dots is what makes the closed surfaces of degree other than zero vanish.

## Main results

* `FurtherTheory.UnevaluatedGenusThree.relationSpan_union_closed`: the other relations and the
  closed surfaces of degree other than zero span what the local relations span.
-/

noncomputable section

namespace FurtherTheory.UnevaluatedGenusThree

open CategoryTheory Sum ClarkMorrisonWalker ClarkMorrisonWalker.DisorientedSurface
  ClarkMorrisonWalker.LocalPicture ClarkMorrisonWalker.DotReplacement
  ClarkMorrisonWalker.DeloopBeside

variable {R : Type} [CommRing R] {ω : Rˣ} {S S' T T' : DisorientedSmoothing}

/-- A surface carried along bijections of its ends is zero modulo relations if the surface is. -/
theorem single_carry_mem {L : Set (LocalCombination R)} {Y : DisorientedSurface S T}
    (h : (single Y : Free.of R S ⟶ Free.of R T) ∈ relationSpan L _ _) (σ : SmoothingIso S S')
    (τ : SmoothingIso T T') :
    (single (Y.carry σ τ) : Free.of R S' ⟶ Free.of R T') ∈ relationSpan L _ _ := by
  rw [← single_comp ((carry_comp_carry Y (product T) σ (.refl T) τ).trans
      ((isHomeomorphic_comp_product Y).carry σ τ)),
    ← single_comp ((carry_comp_carry (product S) Y σ (.refl S) (.refl T)).trans
      ((isHomeomorphic_product_comp Y).carry σ (.refl T))),
    HalvedHandles.single_congr (carry_refl Y)]
  exact mem_relationSpan_comp (comp_mem_relationSpan _ h) _

/-- Curves beside nothing are the curves. -/
def dropEmpty (T : DisorientedSmoothing) :
    SmoothingIso (DisorientedSmoothing.empty.disjointUnion T) T where
  circle := Equiv.emptySum PEmpty T.Circle
  source := Equiv.emptySum PEmpty T.Source
  sink := Equiv.emptySum PEmpty T.Sink
  interval_source := by
    rintro (s | s) b
    exacts [s.elim, rfl]

/-- Curves with nothing beside them are the curves. -/
def dropEmpty' (T : DisorientedSmoothing) :
    SmoothingIso (T.disjointUnion DisorientedSmoothing.empty) T where
  circle := Equiv.sumEmpty T.Circle PEmpty
  source := Equiv.sumEmpty T.Source PEmpty
  sink := Equiv.sumEmpty T.Sink PEmpty
  interval_source := by
    rintro (s | s) b
    exacts [rfl, s.elim]

/-- Nothing beside curves is curves beside nothing. -/
def swapEmpty (T : DisorientedSmoothing) :
    SmoothingIso (DisorientedSmoothing.empty.disjointUnion T)
      (T.disjointUnion DisorientedSmoothing.empty) where
  circle := Equiv.sumComm PEmpty T.Circle
  source := Equiv.sumComm PEmpty T.Source
  sink := Equiv.sumComm PEmpty T.Sink
  interval_source := by
    rintro (s | s) b
    exacts [s.elim, rfl]

/-- A closed surface put beside a product is the surface beside the product, its ends renamed. -/
theorem beside_carry_isHomeomorphic
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (T : DisorientedSmoothing) :
    ((Y.beside T).carry (swapEmpty T) (dropEmpty T)).IsHomeomorphic (Y.insertPicture T) := by
  refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | (s | s))
    all_goals first | exact s.elim | exact t.elim | rfl
  · rintro ((c | c) | c | ⟨z | m | m, b⟩)
    all_goals first | exact c.elim | rfl
  · rintro (r | r) <;> rfl
  · rintro (r | r) <;> rfl

/-- A picture without boundary put beside a product. -/
theorem glueRelation_single {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) (T : DisorientedSmoothing) :
    glueRelation T (⟨M, Finsupp.single P 1⟩ : LocalCombination R) = single (P.insertPicture T) :=
  Finsupp.mapDomain_single

/-- A closed surface of another degree than zero vanishes beside every product. -/
theorem insertPicture_mem (ω : Rˣ)
    {Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h : Y.degree ≠ 0) (T : DisorientedSmoothing) :
    (single (Y.insertPicture T) : Free.of R _ ⟶ Free.of R T) ∈
      relationSpan (localRelations R ω) _ _ := by
  have h₀ : (single Y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R _) ∈
      relationSpan (localRelations R ω) _ _ :=
    HalvedHandles.mem_of_map_eq_zero (DisCob.ofSurface_eq_zero_of_degree_ne_zero h)
  rw [← HalvedHandles.single_congr (beside_carry_isHomeomorphic Y T)]
  refine single_carry_mem ?_ _ _
  have := besideMap_mem_relationSpan T h₀
  rwa [show besideMap T (single Y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R _) =
    single (Y.beside T) from Finsupp.mapDomain_single] at this

variable (R) in
/-- The closed surfaces of another degree than zero. -/
abbrev closedRelations : Set (LocalCombination R) :=
  {r | ∃ Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty,
    Y.degree ≠ 0 ∧ r = ⟨DisorientedSmoothing.empty, Finsupp.single Y 1⟩}

/-- A sphere with dots beside a product is the sphere put there, the empty end forgotten. -/
theorem sphere_carry_isHomeomorphic (T : DisorientedSmoothing) (k : ℕ) :
    (((sphere.withDots fun _ => k).insertPicture T).carry (dropEmpty' T)
      (.refl T)).IsHomeomorphic ((product T).addSphere k) := by
  refine ⟨(Equiv.sumEmpty T.Mark PEmpty), (Equiv.optionEquivSumPUnit _).symm, ?_, ?_, ?_, ?_⟩
  · rintro ((s | t) | (s | t)) <;> rfl
  · rintro (c | c | ⟨z | z, b⟩)
    exacts [rfl, rfl, rfl, z.elim]
  · rintro (r | r) <;> rfl
  · rintro (r | r) <;> rfl

/-- **Two dots vanish exactly if the closed surfaces of degree other than zero do**: with the other
relations these span what the local relations span. -/
theorem relationSpan_union_closed (ω : Rˣ) (X Y : Free R DisorientedSmoothing) :
    relationSpan (relations R ω ∪ closedRelations R) X Y =
      relationSpan (localRelations R ω) X Y := by
  refine le_antisymm (relationSpan_le (fun r hr T => ?_) X Y)
    (relationSpan_le (fun r hr T => ?_) X Y)
  · rcases hr with hr | ⟨Z, hZ, rfl⟩
    · simpa using comp_glue_mem (T := T) hr.1 (𝟙 _)
    · rw [glueRelation_single]
      exact insertPicture_mem ω hZ T
  · by_cases h : r = dots 2
    · subst h
      have hn : (neck : LocalCombination R) ∈ relations R ω ∪ closedRelations R :=
        .inl mem_relations_neck
      have h3 : (sphereBeside T 3 : Free.of R T ⟶ _) ∈
          relationSpan (relations R ω ∪ closedRelations R) _ _ := by
        have hd : (sphere.withDots fun _ => 3).degree ≠ 0 := by
          have : IsEmpty {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
              m.isEntry = true} := ⟨fun m => isEmptyElim m.1⟩
          have e : (sphere.withDots fun _ => 3).degree = 2 - 0 - 2 * 3 := by
            show ∑ᶠ _r : Unit, (2 : ℤ) - _ - 2 * ∑ᶠ _r : Unit, ((3 : ℕ) : ℤ) = _
            simp [finsum_eq_sum_of_fintype]
          rw [e]
          norm_num
        have := comp_glue_mem (T := T) (L := relations R ω ∪ closedRelations R)
          (.inr ⟨_, hd, rfl⟩) (𝟙 _)
        rw [Category.id_comp, glueRelation_single] at this
        have := single_carry_mem this (dropEmpty' T) (.refl T)
        rwa [HalvedHandles.single_congr (sphere_carry_isHomeomorphic T 3)] at this
      have h2 := sphereBeside_two_mem (L := relations R ω ∪ closedRelations R) T
        (.inl mem_relations_dottedSphere) hn
      rw [glueRelation_dots]
      have h := capBeside_sub_mem T hn 2
      rw [sub_sub] at h
      simpa using add_mem h (add_mem (comp_mem_relationSpan (single (capBeside T 0)) h3)
        (comp_mem_relationSpan (single (capBeside T 1)) h2))
    · simpa using comp_glue_mem (T := T) (L := relations R ω ∪ closedRelations R)
        (.inl ⟨hr, h⟩) (𝟙 _)

end FurtherTheory.UnevaluatedGenusThree

end
