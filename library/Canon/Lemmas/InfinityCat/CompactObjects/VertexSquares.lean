import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver
import Canon.Lemmas.InfinityCat.CompactObjects.SquareLinks
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Maps out of a vertex of a slice as squares

For a family `π : K ⟶ C // y` and an object `g` of the slice, the maps out of `g` into the values
of the family, indexed by `c : T ⟶ K`, are the same as the squares whose sides are the edge of
`g` and the cocone of `π` along `c` and whose far side is constant at `y`.  Squares also extend
to linked squares of the other kind along monomorphisms.

## Main definitions and results

* `InfinityCat.sliceEdge`: the edge of an object of the slice.
* `InfinityCat.vertexSquare`, `InfinityCat.exists_vertexSquare_eq`,
  `InfinityCat.vertexSquare_inj`: the correspondence.
* `InfinityCat.exists_pathSquare_extension`, `InfinityCat.exists_sliceSquare_extension`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C K T T' : SSet.{u}} {y : C _⦋0⦌}

/-- The edge of an object of the slice over `y`. -/
noncomputable def sliceEdge (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) : Δ[1] ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    (SSet.const g : (Δ[0] : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ altSliceOver.cocone y

/-- A constant family of objects of the slice has a constant edge. -/
theorem const_whiskerRight_cocone (T : SSet.{u}) (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) :
    (SSet.const g : T ⟶ _) ▷ Δ[1] ≫ altSliceOver.cocone y = snd _ _ ≫ sliceEdge g :=
  rfl

/-- The edge of an object of the slice ends at `y`. -/
theorem sliceEdge_app_one (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) :
    (sliceEdge g).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
  have h := congrArg (ι₁ ≫ ·) (const_whiskerRight_cocone (Δ[0] : SSet.{u}) g)
  simp only [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, ι₁_snd_assoc, const_comp] at h
  exact (yonedaEquiv_const _).symm.trans ((congrArg yonedaEquiv h.symm).trans (yonedaEquiv_const _))

/-- The edge of an object of the slice starts at the object below it. -/
theorem sliceEdge_app_zero (g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌) :
    (sliceEdge g).app _ (stdSimplex.obj₀Equiv.symm 0) = (altSliceOver.forget _).app _ g := by
  have h := congrArg (ι₀ ≫ ·) (const_whiskerRight_cocone (Δ[0] : SSet.{u}) g)
  simp only [ι₀_comp_assoc, altSliceOver.ι₀_cocone, ι₀_snd_assoc, const_comp] at h
  exact (yonedaEquiv_const _).symm.trans ((congrArg yonedaEquiv h.symm).trans (yonedaEquiv_const _))

variable {π : K ⟶ altSliceOver (yonedaEquiv.symm y)}
  {g : (altSliceOver (yonedaEquiv.symm y)) _⦋0⦌}

/-- The family of squares of a family of maps out of an object of the slice. -/
noncomputable def vertexSquare (f : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _)) :
    (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ▷ Δ[1] ≫
    (sliceOver.exists_hom_eq f).choose) ▷ Δ[1] ≫ altSliceOver.cocone y

/-- Squares of maps are natural. -/
theorem vertexSquare_comp (j : T' ⟶ T) (f : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _)) :
    vertexSquare (j ≫ f) = (j ▷ _) ▷ _ ≫ vertexSquare f := by
  obtain ⟨h₀, h₁, hG⟩ := (sliceOver.exists_hom_eq f).choose_spec
  obtain ⟨h₀', h₁', hG'⟩ := (sliceOver.exists_hom_eq (j ≫ f)).choose_spec
  have hr := congrArg (j ≫ ·) hG
  simp only [sliceOver.comp_hom] at hr
  rw [vertexSquare, vertexSquare, sliceOver.hom_inj (hG'.trans hr.symm)]
  rfl

/-- Squares of maps out of an object of the slice have the sides of the slice. -/
theorem isSliceSquare_vertexSquare {f : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _)}
    {c : T ⟶ K} (hf : f ≫ sliceOver.proj π _ = c) :
    IsSliceSquare (sliceEdge g) (c ▷ Δ[1] ≫ π ▷ Δ[1] ≫ altSliceOver.cocone y)
      (vertexSquare f) := by
  obtain ⟨h₀, h₁, -⟩ := (sliceOver.exists_hom_eq f).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · rw [vertexSquare, ← comp_whiskerRight_assoc, ι₀_comp_assoc, h₀, comp_const, comp_const,
      const_whiskerRight_cocone]
  · rw [vertexSquare, ← comp_whiskerRight_assoc, ι₁_comp_assoc, h₁, lift_snd_assoc, hf,
      Category.id_comp, comp_whiskerRight_assoc]
  · rw [vertexSquare, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, sliceEdge_app_one]

/-- Every square with the sides of the slice is that of a family of maps. -/
theorem exists_vertexSquare_eq {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} {c : T ⟶ K}
    (hS : IsSliceSquare (sliceEdge g) (c ▷ Δ[1] ≫ π ▷ Δ[1] ≫ altSliceOver.cocone y) S) :
    ∃ f : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _),
      f ≫ sliceOver.proj π _ = c ∧ vertexSquare f = S := by
  obtain ⟨G', hG', -⟩ := exists_lift_of_cocone (z := y) (ι₀ ≫ S) S rfl
    (by rw [hS.far, sliceEdge_app_one])
  have e₀ : ι₀ ≫ G' = (SSet.const g : T ⟶ _) := by
    refine altSliceOver.hom_ext_cocone ?_
    rw [comp_whiskerRight_assoc, hG', hS.side₀, const_whiskerRight_cocone]
  have e₁ : ι₁ ≫ G' = c ≫ π := by
    refine altSliceOver.hom_ext_cocone ?_
    rw [comp_whiskerRight_assoc, hG', hS.side₁, comp_whiskerRight_assoc]
  let f : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _) :=
    sliceOver.hom (snd Δ[0] T ▷ Δ[1] ≫ G') c
      (by rw [ι₀_comp_assoc, e₀, comp_const, comp_const]) (by rw [ι₁_comp_assoc, e₁])
  refine ⟨f, sliceOver.hom_proj _ _ _ _, ?_⟩
  obtain ⟨h₀, h₁, hG⟩ := (sliceOver.exists_hom_eq f).choose_spec
  rw [vertexSquare, sliceOver.hom_inj hG, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
    Category.id_comp, hG']

/-- A family of maps is determined by its squares and its indices. -/
theorem vertexSquare_inj {f f' : T ⟶ sliceOver π (SSet.const g : Δ[0] ⟶ _)}
    (hp : f ≫ sliceOver.proj π _ = f' ≫ sliceOver.proj π _)
    (h : vertexSquare f = vertexSquare f') : f = f' := by
  obtain ⟨h₀, h₁, hG⟩ := (sliceOver.exists_hom_eq f).choose_spec
  obtain ⟨h₀', h₁', hG'⟩ := (sliceOver.exists_hom_eq f').choose_spec
  have : Epi (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ▷ (Δ[1] : SSet.{u})) :=
    (SplitEpi.mk (snd Δ[0] T ▷ Δ[1]) (by
      rw [← comp_whiskerRight, ← id_whiskerRight]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp))).epi
  have e := (cancel_epi (lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T) ▷ (Δ[1] : SSet.{u}))).1
    (altSliceOver.hom_ext_cocone h)
  rw [← hG, ← hG']
  congr 1

variable {φ : Δ[1] ⟶ C} {e : T ⊗ Δ[1] ⟶ C}

/-- Two squares over an empty simplicial set are linked. -/
theorem areLinked_of_isEmpty (hT : ∀ d, IsEmpty (T.obj d)) (S W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) :
    AreLinked φ S W := by
  let τ : T ⊗ Δ[3] ⟶ C :=
    { app := fun d => ↾fun x => (hT d).elim x.1
      naturality := fun d d' f => by ext x; exact (hT d).elim x.1 }
  exact ⟨by ext d x; exact (hT d).elim x.1, τ, by ext d x; exact (hT d).elim x.1,
    by ext d x; exact (hT d).elim x.1, fun d t => (hT d).elim t⟩

/-- Linked path squares extend along monomorphisms. -/
theorem exists_pathSquare_extension [Quasicategory C] {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hS : IsSliceSquare φ e S) (j : T' ⟶ T) [Mono j] {W' : (T' ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h' : AreLinked φ ((j ▷ _) ▷ _ ≫ S) W') :
    ∃ W, IsPathSquare φ e W ∧ (j ▷ _) ▷ _ ≫ W = W' ∧ AreLinked φ S W := by
  let r := Subcomplex.toRange j
  have hr : inv r ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  have h'' := h'.restrict (inv r)
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, hr] at h''
  obtain ⟨W, hW, hWA, hSW⟩ := exists_pathSquare_of_sliceSquare hS _ h''
  refine ⟨W, hW, ?_, hSW⟩
  have e := congrArg ((r ▷ _) ▷ _ ≫ ·) hWA
  simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, r, Subcomplex.toRange_ι,
    IsIso.hom_inv_id, id_whiskerRight, Category.id_comp] at e
  exact e

/-- Linked slice squares extend along monomorphisms. -/
theorem exists_sliceSquare_extension [Quasicategory C] {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hW : IsPathSquare φ e W) (j : T' ⟶ T) [Mono j] {S' : (T' ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h' : AreLinked φ S' ((j ▷ _) ▷ _ ≫ W)) :
    ∃ S, IsSliceSquare φ e S ∧ (j ▷ _) ▷ _ ≫ S = S' ∧ AreLinked φ S W := by
  let r := Subcomplex.toRange j
  have hr : inv r ≫ j = (Subcomplex.range j).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  have h'' := h'.restrict (inv r)
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, hr] at h''
  obtain ⟨S, hS, hSA, hSW⟩ := exists_sliceSquare_of_pathSquare hW _ h''
  refine ⟨S, hS, ?_, hSW⟩
  have e := congrArg ((r ▷ _) ▷ _ ≫ ·) hSA
  simp only [← comp_whiskerRight_assoc, ← comp_whiskerRight, r, Subcomplex.toRange_ι,
    IsIso.hom_inv_id, id_whiskerRight, Category.id_comp] at e
  exact e

/-- A slice square has a linked path square. -/
theorem exists_linked_pathSquare [Quasicategory C] {S : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hS : IsSliceSquare φ e S) : ∃ W, IsPathSquare φ e W ∧ AreLinked φ S W := by
  obtain ⟨W, hW, -, hSW⟩ := exists_pathSquare_extension hS (⊥ : T.Subcomplex).ι
    (W' := ((⊥ : T.Subcomplex).ι ▷ _) ▷ _ ≫ S)
    (areLinked_of_isEmpty (fun d => ⟨fun (x : (⊥ : T.Subcomplex).obj d) => x.2.elim⟩) _ _)
  exact ⟨W, hW, hSW⟩

/-- A path square has a linked slice square. -/
theorem exists_linked_sliceSquare [Quasicategory C] {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hW : IsPathSquare φ e W) : ∃ S, IsSliceSquare φ e S ∧ AreLinked φ S W := by
  obtain ⟨S, hS, -, hSW⟩ := exists_sliceSquare_extension hW (⊥ : T.Subcomplex).ι
    (S' := ((⊥ : T.Subcomplex).ι ▷ _) ▷ _ ≫ W)
    (areLinked_of_isEmpty (fun d => ⟨fun (x : (⊥ : T.Subcomplex).obj d) => x.2.elim⟩) _ _)
  exact ⟨S, hS, hSW⟩

end InfinityCat
