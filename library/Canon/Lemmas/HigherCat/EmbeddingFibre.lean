import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# Homotopy fibres that are empty or contractible

The homotopy fibres of a map of Kan complexes over the points of one path component of the
target are weakly equivalent, and a weak homotopy equivalence of maps induces weak homotopy
equivalences of homotopy fibres.  So the condition that every homotopy fibre is empty or weakly
contractible can be tested on one point of each path component, and it is invariant under weak
homotopy equivalences of maps.  This file proves these facts and computes the homotopy fibres of
isomorphisms, of weak homotopy equivalences, of maps of discrete simplicial sets and of maps to
a terminal simplicial set, and decides which nerves of groups and of codiscrete categories are
weakly contractible.

## Main results

* `HigherCat.isEmpty_or_isWeakEquivalence_toUnit_iff`: being empty or weakly contractible
  passes along weak homotopy equivalences.
* `HigherCat.isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence`: the homotopy fibres of a
  weak homotopy equivalence of Kan complexes are weakly contractible.
* `HigherCat.isEmpty_or_isWeakEquivalence_toUnit_hoFiber_discrete_iff`: the homotopy fibres of
  a map of discrete simplicial sets are the discrete simplicial sets on the fibres.
* `HigherCat.isWeakEquivalence_hoFiber_ι_of_isTerminal`: the homotopy fibre of a map to a
  terminal simplicial set is weakly equivalent to the source.
* `HigherCat.forall_isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff`: invariance under weak
  homotopy equivalences of maps of Kan complexes.
* `HigherCat.π₀_mk_eq_of_isWeakEquivalence_toUnit_hoFiber`: two points with images in one path
  component lie in one path component when the homotopy fibre is weakly contractible.
* `HigherCat.isWeakEquivalence_toUnit_nerve_singleObj_iff`: the nerve of a group is weakly
  contractible exactly when the group is trivial.
* `HigherCat.isWeakEquivalence_toUnit_nerve_codiscrete`: the nerve of the codiscrete category on
  a nonempty type is weakly contractible.
-/

universe v w u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {X Y X' Y' : SSet.{u}}

/-! ### Passing along weak homotopy equivalences -/

/-- A weak homotopy equivalence has a source without vertices exactly when its target has no
vertices. -/
theorem isEmpty_vertices_iff_of_isWeakEquivalence {A B : SSet.{u}} {φ : A ⟶ B}
    (hφ : IsWeakEquivalence φ) : IsEmpty (A _⦋0⦌) ↔ IsEmpty (B _⦋0⦌) := by
  constructor
  · intro hA
    refine ⟨fun b => ?_⟩
    obtain ⟨c, -⟩ := hφ.bijective_mapπ₀.2 (SSet.π₀.mk b)
    obtain ⟨a, -⟩ := SSet.π₀.mk_surjective c
    exact hA.false a
  · intro hB
    exact ⟨fun a => hB.false (φ.app _ a)⟩

/-- Being empty or weakly contractible passes along weak homotopy equivalences, in both
directions. -/
theorem isEmpty_or_isWeakEquivalence_toUnit_iff {A B : SSet.{u}} {φ : A ⟶ B}
    (hφ : IsWeakEquivalence φ) :
    (IsEmpty (A _⦋0⦌) ∨ IsWeakEquivalence (toUnit A)) ↔
      (IsEmpty (B _⦋0⦌) ∨ IsWeakEquivalence (toUnit B)) :=
  or_congr (isEmpty_vertices_iff_of_isWeakEquivalence hφ) (isWeakEquivalence_toUnit_iff hφ)

/-- The point is weakly contractible. -/
theorem isWeakEquivalence_toUnit_stdSimplex_zero :
    IsWeakEquivalence (toUnit (Δ[0] : SSet.{u})) := by
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  exact isWeakEquivalence_of_isIso _

/-! ### Isomorphisms, weak homotopy equivalences, empty sources -/

/-- The homotopy fibres of an isomorphism are weakly contractible. -/
theorem isWeakEquivalence_toUnit_hoFiber_of_isIso (f : X ⟶ Y) [IsIso f] (y : Y _⦋0⦌) :
    IsWeakEquivalence (toUnit (hoFiber f y)) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_snd_of_isIso f _)).2
    isWeakEquivalence_toUnit_stdSimplex_zero

/-- The homotopy fibres of a weak homotopy equivalence of Kan complexes are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence [SSet.KanComplex X]
    [SSet.KanComplex Y] {f : X ⟶ Y} (hf : IsWeakEquivalence f) (y : Y _⦋0⦌) :
    IsWeakEquivalence (toUnit (hoFiber f y)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f)
    (g := (SSet.const y : Δ[0] ⟶ Y)) (f' := 𝟙 Y) (g' := (SSet.const y : Δ[0] ⟶ Y)) (α := f)
    (β := 𝟙 _) (γ := 𝟙 Y) hf (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (by simp) (by simp)
  exact (isWeakEquivalence_toUnit_iff hm).2 (isWeakEquivalence_toUnit_hoFiber_of_isIso (𝟙 Y) y)

/-- The homotopy fibres of a map out of a simplicial set without vertices have no vertices. -/
theorem isEmpty_hoFiber_of_isEmpty [IsEmpty (X _⦋0⦌)] (f : X ⟶ Y) (y : Y _⦋0⦌) :
    IsEmpty ((hoFiber f y) _⦋0⦌) :=
  ⟨fun p => isEmptyElim ((hoFiber.ι f y).app _ p)⟩

/-! ### Discrete simplicial sets -/

/-- The homotopy fibre of a map of discrete simplicial sets over a point `t` is empty or weakly
contractible exactly when at most one element is sent to `t`. -/
theorem isEmpty_or_isWeakEquivalence_toUnit_hoFiber_discrete_iff {S T : Type u} (φ : S → T)
    (t : T) :
    (IsEmpty ((hoFiber (discrete.map (↾φ)) t) _⦋0⦌) ∨
        IsWeakEquivalence (toUnit (hoFiber (discrete.map (↾φ)) t))) ↔
      ∀ s s' : S, φ s = t → φ s' = t → s = s' := by
  let e := discreteFibreIso (hasConstantPaths_discrete T) (discrete.map (↾φ))
    (SSet.const t : Δ[0] ⟶ discrete.obj T)
  refine (isEmpty_or_isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso e.hom)).trans ?_
  rw [isWeakEquivalence_toUnit_discrete_iff]
  constructor
  · rintro (h | ⟨⟨h⟩⟩) s s' hs hs'
    · exact (h.false ⟨s, hs⟩).elim
    · exact congrArg Subtype.val ((h.uniq ⟨s, hs⟩).trans (h.uniq ⟨s', hs'⟩).symm)
  · intro h
    by_cases hne : Nonempty {s : S // φ s = t}
    · obtain ⟨⟨s, hs⟩⟩ := hne
      exact Or.inr ⟨⟨⟨⟨s, hs⟩⟩, fun a => Subtype.ext (h _ _ a.2 hs)⟩⟩
    · exact Or.inl (not_nonempty_iff.1 hne)

/-! ### Maps to a terminal simplicial set -/

/-- The homotopy fibre of a map to a terminal simplicial set is weakly equivalent to the source
of the map, by the projection. -/
theorem isWeakEquivalence_hoFiber_ι_of_isTerminal {K T : SSet.{u}} (hT : IsTerminal T)
    (f : K ⟶ T) (y : T _⦋0⦌) : IsWeakEquivalence (hoFiber.ι f y) := by
  have : IsIso (SSet.const y : Δ[0] ⟶ T) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ hT _
  exact isWeakEquivalence_hoPullback_fst_of_isIso f _

/-! ### Invariance -/

/-- A weak homotopy equivalence of maps of Kan complexes induces weak homotopy equivalences of
homotopy fibres. -/
theorem isWeakEquivalence_hoFiber_map [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'} {α : X ⟶ X'}
    {γ : Y ⟶ Y'} (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ) (hf : f ≫ γ = α ≫ f')
    (y : Y _⦋0⦌) : IsWeakEquivalence (hoFiber.map α γ hf y) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα (isWeakEquivalence_id _) hγ hf _

/-- The homotopy fibres of a map of Kan complexes over the two ends of an edge of the target are
both empty or weakly contractible, or neither is. -/
theorem isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff_of_edge [SSet.KanComplex X]
    [SSet.KanComplex Y] (f : X ⟶ Y) {y₀ y₁ : Y _⦋0⦌} (e : SSet.Edge y₀ y₁) :
    (IsEmpty ((hoFiber f y₀) _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f y₀))) ↔
      (IsEmpty ((hoFiber f y₁) _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f y₁))) := by
  have h₀ : (SSet.const y₀ : Δ[0] ⟶ Y) ≫ 𝟙 Y = intervalVertex 0 ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [Category.comp_id, intervalVertex_zero_comp_edge]
  have h₁ : (SSet.const y₁ : Δ[0] ⟶ Y) ≫ 𝟙 Y = intervalVertex 1 ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [Category.comp_id, intervalVertex_one_comp_edge]
  exact (isEmpty_or_isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_hoPullback_map_const f _ 0 h₀)).trans
    (isEmpty_or_isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_hoPullback_map_const f _ 1 h₁)).symm

/-- For maps of Kan complexes, the condition that every homotopy fibre is empty or weakly
contractible is invariant under weak homotopy equivalences of maps. -/
theorem forall_isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex X'] [SSet.KanComplex Y'] {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {α : X ⟶ X'} {γ : Y ⟶ Y'} (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ)
    (hf : f ≫ γ = α ≫ f') :
    (∀ y : Y _⦋0⦌, IsEmpty ((hoFiber f y) _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f y))) ↔
      ∀ y' : Y' _⦋0⦌,
        IsEmpty ((hoFiber f' y') _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f' y')) := by
  have key : ∀ y : Y _⦋0⦌,
      (IsEmpty ((hoFiber f y) _⦋0⦌) ∨ IsWeakEquivalence (toUnit (hoFiber f y))) ↔
        (IsEmpty ((hoFiber f' (γ.app _ y)) _⦋0⦌) ∨
          IsWeakEquivalence (toUnit (hoFiber f' (γ.app _ y)))) := fun y =>
    isEmpty_or_isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoFiber_map hα hγ hf y)
  constructor
  · intro h y'
    obtain ⟨c, hc⟩ := hγ.bijective_mapπ₀.2 (SSet.π₀.mk y')
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Y' hc
    exact (isEmpty_or_isWeakEquivalence_toUnit_hoFiber_iff_of_edge f' e).1 ((key y).1 (h y))
  · intro h y
    exact (key y).2 (h _)

/-! ### Path components -/

/-- A point `x` of the source and an edge from its image to `y` give a point of the homotopy
fibre over `y` that lies over `x`. -/
theorem exists_vertex_hoFiber_of_edge (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : SSet.Edge (f.app _ x) y) : ∃ p : (hoFiber f y) _⦋0⦌, (hoFiber.ι f y).app _ p = x := by
  obtain ⟨q, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (f := f) (g := (SSet.const y : Δ[0] ⟶ Y))
    (SSet.const x) (𝟙 Δ[0]) q (by rw [h₀, SSet.const_comp]) (by rw [h₁, Category.id_comp])), ?_⟩
  have h := SSet.yonedaEquiv_comp (hoPullback.mk (f := f) (g := (SSet.const y : Δ[0] ⟶ Y))
    (SSet.const x) (𝟙 Δ[0]) q (by rw [h₀, SSet.const_comp]) (by rw [h₁, Category.id_comp]))
    (hoFiber.ι f y)
  refine h.symm.trans ?_
  unfold hoFiber.ι
  rw [hoPullback.mk_fst, SSet.yonedaEquiv_const]

/-- A point of the homotopy fibre over `y` gives an edge from the image of its underlying point
of the source to `y`. -/
theorem nonempty_edge_of_vertex_hoFiber (f : X ⟶ Y) {y : Y _⦋0⦌} (p : (hoFiber f y) _⦋0⦌) :
    Nonempty (SSet.Edge (f.app _ ((hoFiber.ι f y).app _ p)) y) := by
  refine (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.yonedaEquiv.symm p ≫ hoPullback.path _ _, ?_, ?_⟩
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hoPullback.condition₀ f _).symm)).trans ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact (congrArg (fun t => (hoPullback.fst f (SSet.const y) ≫ f).app _ t)
      (Equiv.apply_symm_apply SSet.yonedaEquiv p)).trans rfl
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hoPullback.condition₁ f _).symm)).trans ?_
    exact SSet.comp_const _ _

/-- If two points of the source of a map to a Kan complex have images in one path component,
and the homotopy fibre over the image of the second is weakly contractible, then the two points
lie in one path component. -/
theorem π₀_mk_eq_of_isWeakEquivalence_toUnit_hoFiber [SSet.KanComplex Y] (f : X ⟶ Y)
    {x x' : X _⦋0⦌} (h : SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (f.app _ x'))
    (hc : IsWeakEquivalence (toUnit (hoFiber f (f.app _ x')))) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Y h
  obtain ⟨p, hp⟩ := exists_vertex_hoFiber_of_edge f e
  obtain ⟨p', hp'⟩ := exists_vertex_hoFiber_of_edge f (SSet.Edge.id (f.app _ x'))
  have := congrArg (SSet.mapπ₀ (hoFiber.ι f _)) (π₀_mk_eq_of_isWeakEquivalence_toUnit hc p p')
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hp, hp'] at this

/-! ### Constant endomorphisms and nerves -/

/-- A simplicial set with a vertex is weakly contractible exactly when its constant endomorphism
at that vertex is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toUnit_iff_isWeakEquivalence_const {K : SSet.{u}} (v : K _⦋0⦌) :
    IsWeakEquivalence (toUnit K) ↔ IsWeakEquivalence (SSet.const v : K ⟶ K) := by
  have h₁ : (SSet.const v : 𝟙_ SSet.{u} ⟶ K) ≫ toUnit K = 𝟙 _ := toUnit_unique _ _
  have h₂ : toUnit K ≫ (SSet.const v : 𝟙_ SSet.{u} ⟶ K) = SSet.const v := SSet.comp_const _ _
  constructor
  · intro h
    rw [← h₂]
    exact h.comp (h.of_comp_right (by rw [h₁]; exact isWeakEquivalence_id _))
  · intro h
    exact IsWeakEquivalence.of_comp_of_comp (f := (SSet.const v : 𝟙_ SSet.{u} ⟶ K))
      (h := (SSet.const v : 𝟙_ SSet.{u} ⟶ K)) (by rw [h₁]; exact isWeakEquivalence_id _)
      (by rw [h₂]; exact h)

/-- The constant endomorphism of a nerve at an object is induced by the constant functor. -/
theorem const_nerveEquiv_symm_eq_nerveMap {C : Type w} [Category.{v} C] (c : C) :
    (SSet.const (nerveEquiv.symm c) : nerve C ⟶ nerve C) =
      nerveMap ((Functor.const C).obj c) := by
  ext k x
  rfl

/-- The nerve of a group is weakly contractible exactly when the group is trivial. -/
theorem isWeakEquivalence_toUnit_nerve_singleObj_iff (H : Type) [Group H] :
    IsWeakEquivalence (toUnit (nerve (SingleObj H))) ↔ Subsingleton H := by
  rw [isWeakEquivalence_toUnit_iff_isWeakEquivalence_const (nerveEquiv.symm (SingleObj.star H)),
    const_nerveEquiv_symm_eq_nerveMap]
  have e : (Functor.const (SingleObj H)).obj (SingleObj.star H) = SingleObj.mapHom H H 1 := rfl
  rw [e, isWeakEquivalence_nerveMap_mapHom_iff]
  constructor
  · intro h
    exact ⟨fun a b => h.1 rfl⟩
  · intro h
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩

/-- The nerve of the codiscrete category on a nonempty type is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_codiscrete (T : Type u) [Nonempty T] :
    IsWeakEquivalence (toUnit (nerve (Codiscrete T))) := by
  have e : (SSet.const (nerveEquiv.symm (Codiscrete.mk (Classical.arbitrary T))) :
      nerve (Codiscrete T) ⟶ nerve (Codiscrete T)) =
      nerveMap (Codiscrete.functorOfFun fun _ : T => Classical.arbitrary T) :=
    const_nerveEquiv_symm_eq_nerveMap _
  refine (isWeakEquivalence_toUnit_iff_isWeakEquivalence_const (K := nerve (Codiscrete T))
    (nerveEquiv.symm (Codiscrete.mk (Classical.arbitrary T)))).2 ?_
  rw [e]
  exact isWeakEquivalence_nerveMap_functorOfFun _

/-! ### Kan complexes -/

/-- The monoidal unit of simplicial sets, the point, is a Kan complex. -/
instance kanComplex_tensorUnit : SSet.KanComplex (𝟙_ SSet.{u}) :=
  kanComplex_of_isTerminal isTerminalTensorUnit

/-- The nerve of a group is a Kan complex. -/
instance kanComplex_nerve_singleObj (H : Type u) [Group H] :
    SSet.KanComplex (nerve (SingleObj H)) :=
  kanComplex_nerve_of_groupoid _

end HigherCat
