import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.OverSliceColimit

/-!
# Edges and initial objects in a fat slice over an object

An edge of the slice over `y` makes a commutative triangle with the edges of its ends in the
homotopy category below, and conversely a triangle gives an edge of the slice.  An edge below
that factors the image of an edge of the slice lifts to a factorisation in the slice.  An object
of the slice over an initial object is initial, and all initial objects of the slice are so.

## Main results

* `InfinityCat.homMk_sliceEdge`: the triangle of an edge.
* `InfinityCat.exists_edge_of_triangle`: the edge of a triangle.
* `InfinityCat.exists_factor_lift`: lifting factorisations.
* `InfinityCat.isHomInitial_slice_iff`: initial objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {y : C _⦋0⦌}

omit [Quasicategory C] in
/-- The image of an edge under a map, as a map of the interval. -/
theorem toMap_map {X Y : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) (f : X ⟶ Y) :
    (e.map f).toMap = e.toMap ≫ f :=
  SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply SSet.yonedaEquiv (e.map f).edge).trans
    ((congrArg (f.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge)).symm.trans
      (SSet.yonedaEquiv_comp _ _).symm))

omit [Quasicategory C] in
/-- The edge of an object of the slice is constant on constant families. -/
theorem const_comp_cocone (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
      (SSet.const g : (Δ[1] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ altSliceOver.cocone y = sliceEdge g := by
  rw [const_whiskerRight_cocone, lift_snd_assoc, Category.id_comp]

omit [Quasicategory C] in
/-- The objects below the ends of the edge of an object of the slice. -/
theorem exists_sliceEdge (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) :
    ∃ f : Edge ((altSliceOver.forget _).app _ g) y, f.toMap = sliceEdge g :=
  ⟨(unitEdge.map (sliceEdge g)).ofEq (sliceEdge_app_zero g) (sliceEdge_app_one g),
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)⟩

omit [Quasicategory C] in
/-- An edge of the slice gives a commutative triangle below. -/
theorem homMk_sliceEdge {g g' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌} (t : Edge g g')
    {f : Edge ((altSliceOver.forget _).app _ g) y} (hf : f.toMap = sliceEdge g)
    {f' : Edge ((altSliceOver.forget _).app _ g') y} (hf' : f'.toMap = sliceEdge g') :
    Truncated.HomotopyCategory.homMk (t.map (altSliceOver.forget _)).toTruncated ≫
        Truncated.HomotopyCategory.homMk f'.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated := by
  let φ : Δ[1] ⊗ Δ[1] ⟶ C := t.toMap ▷ Δ[1] ≫ altSliceOver.cocone y
  have hside : ∀ (i : Fin 2) (z : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌),
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ t.toMap =
        SSet.const z →
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ φ = sliceEdge z := by
    intro i z hz
    rw [← const_comp_cocone z i]
    simp only [φ, ← Category.assoc, lift_whiskerRight, hz, const_comp, const_app_vertex]
  have hz₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ t.toMap =
      SSet.const g := by
    have h := δ_one_toMap t
    rw [stdSimplex.δ_one_eq_const] at h
    have h' := congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ ·) h
    simpa only [comp_const, ← Category.assoc] using h'
  have hz₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ t.toMap =
      SSet.const g' := by
    have h := δ_zero_toMap t
    rw [stdSimplex.δ_zero_eq_const] at h
    have h' := congrArg (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ ·) h
    simpa only [comp_const, ← Category.assoc] using h'
  have htop : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ =
      (t.map (altSliceOver.forget _)).toMap := by
    rw [toMap_map]
    change (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ φ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hbot : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ φ =
      (Edge.id y).toMap := by
    change (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ φ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, Edge.toMap_id]
  let d : Edge ((altSliceOver.forget _).app _ g) y := (squareDiagonal.map φ).ofEq
    (by
      refine (congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ C =>
        x.app _ (stdSimplex.obj₀Equiv.symm 0)) (hside 0 g hz₀)).trans ?_
      exact sliceEdge_app_zero g)
    (by
      refine (congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ C =>
        x.app _ (stdSimplex.obj₀Equiv.symm 1)) (hside 1 g' hz₁)).trans ?_
      exact sliceEdge_app_one g')
  obtain ⟨a, b⟩ := homMk_square φ (t.map (altSliceOver.forget _)) f' f (Edge.id y) d
    (by rw [htop, Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hside 1 g' hz₁, ← hf', Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hside 0 g hz₀, ← hf, Edge.toMap, Equiv.apply_symm_apply])
    (by rw [hbot, Edge.toMap, Equiv.apply_symm_apply])
    (by rfl)
  have hy := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) y
  have b' := (congrArg (Truncated.HomotopyCategory.homMk f.toTruncated ≫ ·) hy).symm.trans b
  exact a.trans (b'.symm.trans (Category.comp_id _))

omit [Quasicategory C] in
/-- The last vertex of the map of a triangle. -/
theorem app_two_simplex {a b c : C _⦋0⦌} {e₀ : Edge a b} {e₁ : Edge b c} {e₂ : Edge a c}
    (s : Edge.CompStruct e₀ e₁ e₂) :
    (SSet.yonedaEquiv.symm s.simplex).app _ (stdSimplex.obj₀Equiv.symm 2) = c := by
  have e₀' : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 2) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by decide
  have e₁' := congrArg SSet.yonedaEquiv
    (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) s.δ_comp_simplex.2.2)
  rw [reassoc_of% e₀', const_comp, yonedaEquiv_const, δ_zero_toMap, yonedaEquiv_const] at e₁'
  exact e₁'

omit [Quasicategory C] in
/-- A triangle below whose last two edges are those of two objects of the slice gives an edge
between them. -/
theorem exists_edge_of_triangle {g g' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌}
    {e : Edge ((altSliceOver.forget _).app _ g) ((altSliceOver.forget _).app _ g')}
    {f : Edge ((altSliceOver.forget _).app _ g) y} {f' : Edge ((altSliceOver.forget _).app _ g') y}
    (hf : f.toMap = sliceEdge g) (hf' : f'.toMap = sliceEdge g')
    (s : Edge.CompStruct e f' f) : Nonempty (Edge g g') := by
  obtain ⟨c₂, c₁, c₀⟩ := s.δ_comp_simplex
  let φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := coneToTriangle ≫ SSet.yonedaEquiv.symm s.simplex
  obtain ⟨F, hF, hFp⟩ := exists_lift_of_cocone (z := y) e.toMap φ
    (by rw [ι₀_coneToTriangle_assoc, c₂])
    (by rw [ι₁_coneToTriangle_assoc, const_comp, app_two_simplex s])
  have key : ∀ (i : Fin 2) (z : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ φ = sliceEdge z →
      F.app _ (stdSimplex.obj₀Equiv.symm i) = z := by
    intro i z hi
    have h : (SSet.const (F.app _ (stdSimplex.obj₀Equiv.symm i)) : (Δ[1] : SSet.{u}) ⟶ _) =
        SSet.const z := by
      refine altSliceOver.hom_ext_cocone ?_
      rw [const_whiskerRight_cocone, const_whiskerRight_cocone]
      refine congrArg (snd _ _ ≫ ·) ?_
      rw [← hi, ← hF, ← const_comp_cocone _ i, lift_whiskerRight_assoc, comp_const,
        lift_whiskerRight_assoc, const_comp]
    exact (const_app_vertex (X := (Δ[1] : SSet.{u})) _ (stdSimplex.obj₀Equiv.symm 0)).symm.trans
      ((congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ _ => x.app _ (stdSimplex.obj₀Equiv.symm 0)) h).trans
        (const_app_vertex _ _))
  exact ⟨(unitEdge.map F).ofEq
    (key 0 g (by rw [side_coneToTriangle_assoc, if_pos rfl, c₁, hf]))
    (key 1 g' (by rw [side_coneToTriangle_assoc, if_neg (by decide), c₀, hf']))⟩

/-- A factorisation below of an edge of the slice lifts to the slice. -/
theorem exists_factor_lift {g g' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌} (t : Edge g g')
    {o : C _⦋0⦌} {q : Edge ((altSliceOver.forget _).app _ g) o}
    {j : Edge o ((altSliceOver.forget _).app _ g')}
    (s : Edge.CompStruct q j (t.map (altSliceOver.forget _))) :
    ∃ (o' : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) (q' : Edge g o') (j' : Edge o' g'),
      (altSliceOver.forget _).app _ o' = o ∧
      Truncated.HomotopyCategory.homMk q'.toTruncated ≫
          Truncated.HomotopyCategory.homMk j'.toTruncated =
        Truncated.HomotopyCategory.homMk t.toTruncated := by
  have := quasicategory_altSliceOver y
  obtain ⟨c₂, c₁, c₀⟩ := s.δ_comp_simplex
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := coneToTriangle ≫ SSet.yonedaEquiv.symm s.simplex
  let z₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let A : (Δ[1] : SSet.{u}).Subcomplex := Subcomplex.range z₀
  have hA : A.ι = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    ext d ⟨x, o, rfl⟩
    rfl
  let gA : (A : SSet.{u}) ⊗ Δ[1] ⟶ altSliceOver (yonedaEquiv.symm y) := snd _ _ ≫ t.toMap
  have hg : gA ≫ altSliceOver.forget _ = A.ι ▷ Δ[1] ≫ H := by
    have e : A.ι ▷ Δ[1] = snd _ _ ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
      rw [hA]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [e, Category.assoc, Category.assoc, side_coneToTriangle_assoc, if_pos rfl, c₁, toMap_map]
  have ht₁ : t.toMap.app _ (stdSimplex.obj₀Equiv.symm 1) = g' := by
    have h := congrArg SSet.yonedaEquiv (δ_zero_toMap t)
    rwa [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h
  have ht₀ : t.toMap.app _ (stdSimplex.obj₀Equiv.symm 0) = g := by
    have h := congrArg SSet.yonedaEquiv (δ_one_toMap t)
    rwa [yonedaEquiv_const, stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_const] at h
  obtain ⟨L, hLA, hL₁, hL⟩ := LiftsHomotopiesFromOne.altSliceOver_forget y A H gA
    (SSet.const g' : (Δ[1] : SSet.{u}) ⟶ _) hg
    (by rw [ι₁_coneToTriangle_assoc, const_comp, const_comp, app_two_simplex s])
    (by rw [ι₁_snd_assoc, const_comp, comp_const, ht₁])
  have hside : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ L =
      t.toMap := by
    let a : (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.from _ ≫ Subcomplex.toRange z₀
    have e : lift a (𝟙 (Δ[1] : SSet.{u})) ≫ A.ι ▷ Δ[1] =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
      rw [lift_whiskerRight, hA, comp_const]
    rw [← e, Category.assoc, hLA, lift_snd_assoc, Category.id_comp]
  let o' := L.app _ ((stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
  have hL11 : L.app _ ((stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = g' :=
    (congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ _ => x.app _ (stdSimplex.obj₀Equiv.symm 1)) hL₁).trans
      (const_app_vertex _ _)
  have hL00 : L.app _ ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = g :=
    (congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ _ => x.app _ (stdSimplex.obj₀Equiv.symm 0))
      hside).trans ht₀
  have ho' : (altSliceOver.forget _).app _ o' = o := by
    refine (congrArg (fun x : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C => x.app _
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) hL).trans ?_
    have h := congrArg SSet.yonedaEquiv (δ_zero_toMap q)
    rw [yonedaEquiv_const, stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_const] at h
    refine (congrArg (fun x : (Δ[1] : SSet.{u}) ⟶ C => x.app _ (stdSimplex.obj₀Equiv.symm 1))
      ((ι₀_coneToTriangle_assoc _).trans c₂)).trans h
  let q' : Edge g o' :=
    (unitEdge.map (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ L)).ofEq hL00 rfl
  let j' : Edge o' g' :=
    (unitEdge.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ L)).ofEq rfl hL11
  let d : Edge g g' := (squareDiagonal.map L).ofEq hL00 hL11
  refine ⟨o', q', j', ho', ?_⟩
  obtain ⟨a, b⟩ := homMk_square L q' j' t (Edge.id g') d
    (by rfl) (by rfl) (by rw [hside, Edge.toMap, Equiv.apply_symm_apply])
    (by
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv hL₁).symm
      rw [← Edge.toMap_id, Edge.toMap, Equiv.apply_symm_apply])
    (by rfl)
  have hy := Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj (altSliceOver (yonedaEquiv.symm y))) g'
  have b' := (congrArg (Truncated.HomotopyCategory.homMk t.toTruncated ≫ ·) hy).symm.trans b
  exact a.trans (b'.symm.trans (Category.comp_id _))

/-- When `C` has an initial object, an object of the slice is initial exactly when the object
below it is. -/
theorem isHomInitial_slice_iff {z : C _⦋0⦌} (hz : IsHomInitial C z)
    (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) :
    IsHomInitial (altSliceOver (yonedaEquiv.symm y)) g ↔
      IsHomInitial C ((altSliceOver.forget _).app _ g) := by
  have := quasicategory_altSliceOver y
  let U : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have : IsEmpty (U _⦋0⦌) := ⟨fun x => x.2.elim⟩
  let em (X : SSet.{u}) : U ⊗ Δ[1] ⟶ X :=
    { app := fun d => ↾fun x => x.1.2.elim
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim }
  have hu : ∀ {X : SSet.{u}} (f f' : U ⊗ Δ[1] ⟶ X), f = f' := fun f f' => by
    ext d x
    exact x.1.2.elim
  have hu₀ : ∀ {X : SSet.{u}} (f f' : U ⟶ X), f = f' := fun f f' => by
    ext d x
    exact x.2.elim
  constructor
  · intro hg
    have h := altSliceOver.isColimitCocone_comp_forget
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (em _) g).2
        (isStronglyInitial_of_isHomInitial hg)) (hu₀ (ι₀ ≫ em C) _)
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (em C) z).2
        (isStronglyInitial_of_isHomInitial hz))
    exact ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1 h).isHomInitial
  · intro hg
    refine IsStronglyInitial.isHomInitial ?_
    refine (isColimitCocone_iff_isStronglyInitial_of_isEmpty (em _) g).1 ?_
    refine IsColimitCocone.of_comp_forget (hu₀ _ _) ?_
    rw [hu (em _ ≫ _) (em C)]
    exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty (em C) _).2
      (isStronglyInitial_of_isHomInitial hg)

end InfinityCat
