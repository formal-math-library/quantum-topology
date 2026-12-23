import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep

/-!
# Universal values over the middle level of a triangle

In a triangle of a family on correspondences each output has a square of parts for each position
of the middle level under it: the parts of that position at the two levels of the first operator.
When the first edge has universal values and the changes of these squares satisfy base change of
tensor products, the value from the start to the middle level is universal over the map to the
output.

## Main results

* `LanglandsTheory.Hecke.isUniversalValue_initialPush`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 2}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {c : Fin (π.obj (σ.obj 2)).card}

/-- A position of the middle level under an output. -/
abbrev leafPosition (i : Fin (middlePart c).leaves.card) : Fin (π.obj (σ.obj 1)).card :=
  (middlePart c).leaves.orderEmbOfFin rfl i

/-- The part of a position of the middle level with its level at the start. -/
abbrev leafStart (i : Fin (middlePart c).leaves.card) : SubOperation π σ :=
  ⟨0, 0, 1, le_rfl, Fin.zero_le _, leafPosition i⟩

/-- The part of a position of the middle level alone. -/
abbrev leafEnd (i : Fin (middlePart c).leaves.card) : SubOperation π σ :=
  ⟨1, 1, 1, le_rfl, le_rfl, leafPosition i⟩

/-- A position under an output goes to it. -/
theorem map_leafPosition (i : Fin (middlePart c).leaves.card) :
    positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) (leafPosition i) = some c :=
  SubOperation.mem_leaves.1 ((middlePart c).leaves.orderEmbOfFin_mem rfl i)

/-- The map from the start of the output to the start of a position. -/
def toLeafStart (i : Fin (middlePart c).leaves.card) : initialPart c ⟶ leafStart i :=
  ⟨le_rfl, le_rfl, Fin.le_last (1 : Fin 3), map_leafPosition i⟩

/-- The map from the start of a position to the position. -/
def leafPush (i : Fin (middlePart c).leaves.card) : leafStart i ⟶ leafEnd i :=
  ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _ _⟩

/-- The map from the middle of the output to a position. -/
def toLeafEnd (i : Fin (middlePart c).leaves.card) : middlePart c ⟶ leafEnd i :=
  ⟨le_rfl, le_rfl, Fin.le_last (1 : Fin 3), map_leafPosition i⟩

/-- Composing with an equality into one point only keeps the points not sent to the base point. -/
theorem comp_eqToHom_of_one {a b : FinPtd.{w}} (f : a ⟶ b) (e : b = FinPtd.of 1)
    (g : a ⟶ FinPtd.of.{w} 1) (h : ∀ j, (g j).isSome = (f j).isSome) : f ≫ eqToHom e = g := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  funext j
  specialize h j
  rcases hf : f j with _ | u <;> rcases hg : g j with _ | v <;> simp_all
  exact Subsingleton.elim (α := Fin 1) _ _

/-- Universality does not depend on the name of the last codomain. -/
theorem isUniversalOver_of_comp_eqToHom {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {Q : C' ⥤ D} {R : C' ⥤ C} {a b d d' : D} {φ : a ⟶ b} {ψ : b ⟶ d} {x : C}
    {y : C'} {θ : x ⟶ R.obj y} (e : d = d') (h : IsUniversalOver P Q R φ (ψ ≫ eqToHom e) θ) :
    IsUniversalOver P Q R φ ψ θ := by
  subst e
  simpa using h

/-- A part with one level has one position. -/
theorem card_leaves_of_level_eq {x : SubOperation π σ} (h : x.level = x.last) :
    x.leaves.card = 1 := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain rfl : l = la := h
  refine Finset.card_eq_one.2 ⟨r, Finset.ext fun a => ?_⟩
  rw [SubOperation.mem_leaves, Finset.mem_singleton, positionMap_map_self]
  exact Option.some_inj

/-- The map to a position reads off its index. -/
theorem toFinPtd_map_toLeafEnd (i : Fin (middlePart c).leaves.card) :
    (SubOperation.toFinPtd σ).map (toLeafEnd i) ≫
        eqToHom (congrArg FinPtd.of.{w} (card_leaves_of_level_eq (x := leafEnd i) rfl)) =
      FinPtd.rho.{w} (middlePart c).leaves.card i := by
  refine comp_eqToHom_of_one _ _ _ fun (j : Fin (middlePart c).leaves.card) => ?_
  change (FinPtd.rho.{w} _ i j).isSome = (SubOperation.leavesMap (toLeafEnd i) j).isSome
  by_cases h : j = i
  · subst h
    have hm : leafPosition j ∈ (leafEnd j).leaves :=
      SubOperation.mem_leaves.2 (positionMap_map_self _ _)
    simp [FinPtd.rho, SubOperation.leavesMap, positionMap_id, hm]
  · have hm : (middlePart c).leaves.orderEmbOfFin rfl j ∉ (leafEnd i).leaves := fun hm => by
      rw [SubOperation.mem_leaves, positionMap_map_self] at hm
      exact h (((middlePart c).leaves.orderEmbOfFin rfl).injective (Option.some_inj.1 hm))
    simp [FinPtd.rho, SubOperation.leavesMap, positionMap_id, hm, h]

/-- The map to the end of an output sends all positions under it to it. -/
theorem toFinPtd_map_finalPush :
    (SubOperation.toFinPtd σ).map (finalPush c) ≫ eqToHom (congrArg FinPtd.of.{w}
        (card_leaves_of_level_eq (x := ⟨2, 2, 2, le_rfl, le_rfl, c⟩) rfl)) =
      FinPtd.fold.{w} (middlePart c).leaves.card := by
  refine comp_eqToHom_of_one _ _ _ fun (j : Fin (middlePart c).leaves.card) => ?_
  change (FinPtd.fold.{w} _ j).isSome = (SubOperation.leavesMap (finalPush c) j).isSome
  have hm : c ∈ (⟨2, 2, 2, le_rfl, le_rfl, c⟩ : SubOperation π σ).leaves :=
    SubOperation.mem_leaves.2 (positionMap_map_self _ _)
  have e : positionMap π (σ.map (homOfLE (finalPush c).level_le))
      ((middlePart c).leaves.orderEmbOfFin rfl j) = some c :=
    SubOperation.mem_leaves.1 ((middlePart c).leaves.orderEmbOfFin_mem rfl j)
  simp [FinPtd.fold, SubOperation.leavesMap, e, hm]

variable [Quasicategory B] [Quasicategory (B ⊗ NFin.{w})] {s : partPoints ω σ ⟶ E}

/-- **Universal values over the middle level**, from squares with the parts of the positions
under the output. -/
theorem isUniversalValue_initialPush (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hs : IsCorrespondenceSection ω β p σ s)
    (h₁ : ∀ i : Fin (middlePart c).leaves.card, IsUniversalValue hs (leafPush i) (𝟙 _))
    {T : PartTransport ω β (initialPush c)} (S : Fin (middlePart c).leaves.card → PartSquare T)
    (hl : ∀ i, (S i).left = leafStart i) (hr : ∀ i, (S i).right = leafEnd i)
    (hK : (partsChange T S).IsTensorBaseChange hq) :
    IsUniversalValue hs (initialPush c) ((SubOperation.toFinPtd σ).map (finalPush c)) := by
  have key : ∀ i, IsUniversalValue hs (S i).push (𝟙 _) ∧
      ∃ e : (SubOperation.toFinPtd σ).obj (S i).right = FinPtd.of.{w} 1,
        (SubOperation.toFinPtd σ).map (S i).toRight ≫ eqToHom e =
          FinPtd.rho.{w} (middlePart c).leaves.card i := fun i => by
    have hl' := hl i
    have hr' := hr i
    generalize S i = P at hl' hr'
    obtain ⟨x', z, a, h, g, _, _, _, _, _, _, _, _, _, _⟩ := P
    dsimp only at hl' hr'
    subst hl' hr'
    obtain rfl : h = leafPush i := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
    obtain rfl : g = toLeafEnd i := Subsingleton.elim (α := SubOperation.Hom _ _) _ _
    exact ⟨h₁ i, _, toFinPtd_map_toLeafEnd i⟩
  have h := isUniversalValue_of_squares hs hq hW S (fun i => by rw [hl i]) (fun i => by rw [hr i])
    (fun i => (key i).2.fst) (fun i => (key i).2.snd) (fun i => (key i).1) hK
  rw [← toFinPtd_map_finalPush] at h
  obtain ⟨T', hT'⟩ := h
  exact ⟨T', isUniversalOver_of_comp_eqToHom _ hT'⟩

/-- **Universal values over the middle level of a triangle** whose first edge has them. -/
theorem isUniversalValue_initialPush_of_edge (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (t : (correspondenceFamily ω β p) _⦋2⦌)
    (h₂ : IsUniversalEdge ω β p ((correspondenceFamily ω β p).δ 2 t))
    (c : Fin (π.obj (t.1.obj 2)).card) {T : PartTransport ω β (initialPush c)}
    (S : Fin (middlePart c).leaves.card → PartSquare T)
    (hl : ∀ i, (S i).left = leafStart i) (hr : ∀ i, (S i).right = leafEnd i)
    (hK : (partsChange T S).IsTensorBaseChange hq) :
    IsUniversalValue t.2.2 (initialPush c) ((SubOperation.toFinPtd t.1).map (finalPush c)) :=
  isUniversalValue_initialPush hq hW t.2.2
    (fun i => (isUniversalValue_restrict_iff (SimplexCategory.δ (n := 1) 2).toOrderHom t.2.2 _).1
      (h₂ (leafPosition i))) S hl hr hK

end LanglandsTheory.Hecke
