import Canon.Lemmas.DouglasReutter.Locality.Sum
import Canon.Lemmas.Links2.DouglasReutter.OrdSimplex
import Canon.Published2.DouglasReutter.Representatives

/-!
# Complete choices from a palette and representatives of the simple labels

In the proof that the state sum of Douglas and Reutter is local, the labels of the edges and
triangles are chosen from a finite palette, and a choice is complete when it has exactly one
representative of every class of simple objects at every edge, and of every class of simple
1-morphisms at every triangle.  The official notion is
`Published2.DouglasReutter.Representatives`.

## Main results

* `Published2.Links.LocalStateSum.isComplete_iff`: the complete choices are the choices that consist
  of official representatives.
* `Published2.Links.LocalStateSum.exists_isChoiceOf`: on finitely many vertices all official
  representatives in a prefusion 2-category are a choice from some palette.
-/

open CategoryTheory Bicategory SemistrictMonoidal
open DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex Representatives)

universe w' w v u u₁

namespace Published2.Links.LocalStateSum

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {V : Type u₁} [LinearOrder V] {ρ : Palette M}

/-- The choice `R` from a palette consists of the official representatives `ω`, at every edge
`x < y` and at every triangle `x < y < z` with chosen objects on its edges. -/
structure IsChoiceOf (R : Choice ρ V) (ω : Representatives M V) : Prop where
  obj {x y : V} (hxy : x < y) : R.obj {x, y} = ω.obj x y hxy
  hom {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B} :
    A ∈ ω.obj x y hxy → X ∈ ω.obj y z hyz → Y ∈ ω.obj x z (hxy.trans hyz) →
      R.hom {x, y, z} A X Y = ω.hom x y z hxy hyz A X Y

/-- **Complete choices are official representatives**: a choice from a palette is complete exactly
when it consists of the representatives of an official choice of representatives. -/
theorem isComplete_iff {R : Choice ρ V} : R.IsComplete ↔ ∃ ω, IsChoiceOf R ω := by
  constructor
  · intro hR
    exact ⟨{
      obj := fun x y _ => R.obj {x, y}
      hom := fun x y z _ _ A X Y => R.hom {x, y, z} A X Y
      isSimple_of_mem := fun hA => ρ.isSimple_of_mem (R.obj_subset _ hA)
      simple_of_mem := fun _ _ _ hf => ρ.simple_of_mem (R.hom_subset _ _ _ _ hf)
      existsUnique_obj := fun hxy A hA => hR.1 _ (Finset.card_pair hxy.ne) A hA
      existsUnique_hom := fun {x y z hxy hyz A X Y} f hA hX hY hf =>
        hR.2 x y z hxy hyz A hA X hX Y hY f hf }, fun _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl⟩
  · rintro ⟨ω, hω⟩
    refine ⟨fun e he A hA => ?_, fun x y z hxy hyz A hA X hX Y hY f hf => ?_⟩
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he
      rcases hxy.lt_or_gt with h | h
      · rw [hω.obj h]
        exact ω.existsUnique_obj h A hA
      · rw [Finset.pair_comm, hω.obj h]
        exact ω.existsUnique_obj h A hA
    · rw [hω.obj hxy] at hA
      rw [hω.obj hyz] at hX
      rw [hω.obj (hxy.trans hyz)] at hY
      rw [hω.hom hxy hyz hA hX hY]
      exact ω.existsUnique_hom f hA hX hY hf

/-- A state has chosen labels in the official sense exactly when the choice allows its object on
every edge and its 1-morphism on every triangle. -/
theorem contains_iff {R : Choice ρ V} {ω : Representatives M V} (hω : IsChoiceOf R ω)
    {K : PreAbstractSimplicialComplex V} {Γ : State M K} :
    ω.Contains Γ ↔ (∀ e, Γ.obj e ∈ R.obj (OrdSimplex.edge e).support) ∧
      ∀ t, Γ.hom t ∈ R.hom (OrdSimplex.triangle t).support _ _ _ := by
  have hobj e : Γ.obj e ∈ ω.obj _ _ e.2.1 ↔ Γ.obj e ∈ R.obj (OrdSimplex.edge e).support :=
    (Set.ext_iff.1 (hω.obj e.2.1) _).symm
  refine (and_congr_right fun ho => forall_congr' fun t => ?_).trans
    (and_congr_left' (forall_congr' hobj))
  exact (Set.ext_iff.1 (hω.hom t.2.1 t.2.2.1 (ho t.edge2) (ho t.edge0) (ho t.edge1)) _).symm

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

include h in
/-- The official representatives at an edge are finite in number. -/
theorem finite_obj (ω : Representatives M V) {x y : V} (hxy : x < y) : (ω.obj x y hxy).Finite := by
  have := h.finite_simple
  choose f hf using fun X : {X : B // IsSimple X} => ω.existsUnique_obj hxy X.1 X.2
  let g : Quot (fun X Y : {X : B // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1)) → B :=
    Quot.lift f fun X Y hXY => ((hf X).2 _ ⟨(hf Y).1.1, nonempty_equivalence_trans hXY
      (hf Y).1.2⟩).symm
  exact (Set.finite_range g).subset fun Y hY => ⟨Quot.mk _ ⟨Y, ω.isSimple_of_mem hY⟩,
    ((hf ⟨Y, _⟩).2 Y ⟨hY, ⟨Bicategory.Equivalence.id Y⟩⟩).symm⟩

include h in
/-- The official representatives at a triangle are finite in number, for chosen objects. -/
theorem finite_hom (ω : Representatives M V) {x y z : V} {hxy : x < y} {hyz : y < z} {A X Y : B}
    (hA : A ∈ ω.obj x y hxy) (hX : X ∈ ω.obj y z hyz) (hY : Y ∈ ω.obj x z (hxy.trans hyz)) :
    (ω.hom x y z hxy hyz A X Y).Finite := by
  have := (h.isFiniteSemisimpleCategory (M.tensorObj A X) Y).finite_simpleClasses
  choose g hg using fun s : {s : Quotient (isIsomorphicSetoid (M.tensorObj A X ⟶ Y)) //
    Simple s.out} => ω.existsUnique_hom s.1.out hA hX hY s.2
  refine (Set.finite_range g).subset fun f hf => ?_
  have := ω.simple_of_mem hA hX hY hf
  obtain ⟨i⟩ : Nonempty ((⟦f⟧ : Quotient (isIsomorphicSetoid _)).out ≅ f) :=
    Quotient.mk_out (s := isIsomorphicSetoid _) f
  exact ⟨⟨⟦f⟧, Simple.of_iso i⟩, ((hg ⟨⟦f⟧, _⟩).2 f ⟨hf, ⟨i⟩⟩).symm⟩

include h in
/-- On finitely many vertices the official representatives in a prefusion 2-category are always a
choice from some palette. -/
theorem exists_isChoiceOf [Finite V] (ω : Representatives M V) :
    ∃ (ρ : Palette M) (R : Choice ρ V), IsChoiceOf R ω := by
  cases nonempty_fintype V
  -- the representatives at a set of vertices
  let O (e : Finset V) : Set B := {A | ∃ x y hxy, e = {x, y} ∧ A ∈ ω.obj x y hxy}
  let H (t : Finset V) (A X Y : B) : Set (M.tensorObj A X ⟶ Y) :=
    {f | ∃ x y z hxy hyz, t = {x, y, z} ∧ A ∈ ω.obj x y hxy ∧ X ∈ ω.obj y z hyz ∧
      Y ∈ ω.obj x z (hxy.trans hyz) ∧ f ∈ ω.hom x y z hxy hyz A X Y}
  have hO {x y : V} (hxy : x < y) : O {x, y} = ω.obj x y hxy := by
    refine Set.Subset.antisymm ?_ fun A hA => ⟨x, y, hxy, rfl, hA⟩
    rintro A ⟨x', y', hxy', he, hA⟩
    have := OrdSimplex.support_injective (K := ⊤)
      (a₁ := .edge ⟨(x, y), hxy, Finset.insert_nonempty _ _⟩)
      (a₂ := .edge ⟨(x', y'), hxy', Finset.insert_nonempty _ _⟩) he
    injection this with this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val this)
    exact hA
  have hH {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B} (hA : A ∈ ω.obj x y hxy)
      (hX : X ∈ ω.obj y z hyz) (hY : Y ∈ ω.obj x z (hxy.trans hyz)) :
      H {x, y, z} A X Y = ω.hom x y z hxy hyz A X Y := by
    refine Set.Subset.antisymm ?_ fun f hf => ⟨x, y, z, hxy, hyz, rfl, hA, hX, hY, hf⟩
    rintro f ⟨x', y', z', hxy', hyz', he, -, -, -, hf⟩
    have := OrdSimplex.support_injective (K := ⊤)
      (a₁ := .triangle ⟨(x, y, z), hxy, hyz, Finset.insert_nonempty _ _⟩)
      (a₂ := .triangle ⟨(x', y', z'), hxy', hyz', Finset.insert_nonempty _ _⟩) he
    injection this with this
    have := congrArg Subtype.val this
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hf
  refine ⟨{
    obj := ⋃ e, O e
    hom := fun A X Y => ⋃ t, H t A X Y
    finite_obj := Set.finite_iUnion fun e => ?_
    finite_hom := fun A X Y => Set.finite_iUnion fun t => ?_
    isSimple_of_mem := fun hA => ?_
    simple_of_mem := fun hf => ?_
    mem_obj_of_mem_hom := fun hf => ?_ }, ⟨O, H, Set.subset_iUnion O,
      fun t A X Y => Set.subset_iUnion (H · A X Y) t⟩, hO, hH⟩
  · by_cases he : ∃ x y, x < y ∧ e = {x, y}
    · obtain ⟨x, y, hxy, rfl⟩ := he
      exact hO hxy ▸ finite_obj h ω hxy
    · exact Set.finite_empty.subset fun A ⟨x, y, hxy, hxe, _⟩ => he ⟨x, y, hxy, hxe⟩
  · by_cases hf : (H t A X Y).Nonempty
    · obtain ⟨f, x, y, z, hxy, hyz, rfl, hA, hX, hY, -⟩ := hf
      exact hH hxy hyz hA hX hY ▸ finite_hom h ω hA hX hY
    · exact Set.not_nonempty_iff_eq_empty.1 hf ▸ Set.finite_empty
  · obtain ⟨e, x, y, hxy, -, hA⟩ := Set.mem_iUnion.1 hA
    exact ω.isSimple_of_mem hA
  · obtain ⟨t, x, y, z, hxy, hyz, -, hA, hX, hY, hf⟩ := Set.mem_iUnion.1 hf
    exact ω.simple_of_mem hA hX hY hf
  · obtain ⟨t, x, y, z, hxy, hyz, -, hA, hX, hY, -⟩ := Set.mem_iUnion.1 hf
    exact ⟨Set.mem_iUnion.2 ⟨_, x, y, hxy, rfl, hA⟩, Set.mem_iUnion.2 ⟨_, y, z, hyz, rfl, hX⟩,
      Set.mem_iUnion.2 ⟨_, x, z, _, rfl, hY⟩⟩

end Published2.Links.LocalStateSum
