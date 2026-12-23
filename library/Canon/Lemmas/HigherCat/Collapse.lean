import Canon.HigherCat.Pointed

/-!
# Collapsing the image of a map of multi-simplicial spaces

For a map `j : A₀ ⟶ A` of `N`-uple simplicial spaces, `HigherCat.collapseImage j` is `A` with the
image of `j` collapsed to one simplex in every degree of every level. The quotient map
`HigherCat.collapseImage.π j` is constant on `A₀`, at the class of the image of any object of
`A₀`, and it identifies two simplices only if they are equal or both lie in the image of `j`.
This gives strictly pointed maps out of a space whose base point is a map from a space with many
objects.

## Main definitions

* `HigherCat.collapseImage j`: the collapse of the image of `j`.
* `HigherCat.collapseImage.π j`: the quotient map.
* `HigherCat.collapseImage.base j a₀`: the class of the image of an object `a₀` of `A₀`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ} {A₀ A : NUpleSimplicialSpace.{u} N}

/-- Two simplices of `A` are related if both lie in the image of `j`. -/
def collapseImage.Rel (j : A₀ ⟶ A) (m : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (a b : (A.obj m).obj l) : Prop :=
  a ∈ Set.range ((j.app m).app l) ∧ b ∈ Set.range ((j.app m).app l)

/-- The structure maps of a level of `A` preserve the image of `j`. -/
theorem collapseImage.Rel.map {j : A₀ ⟶ A} {m : (Fin N → SimplexCategory)ᵒᵖ}
    {l l' : SimplexCategoryᵒᵖ} (φ : l ⟶ l') {a b : (A.obj m).obj l}
    (h : collapseImage.Rel j m l a b) :
    collapseImage.Rel j m l' ((A.obj m).map φ a) ((A.obj m).map φ b) := by
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := h
  exact ⟨⟨(A₀.obj m).map φ s, NatTrans.naturality_apply (j.app m) φ s⟩,
    ⟨(A₀.obj m).map φ t, NatTrans.naturality_apply (j.app m) φ t⟩⟩

/-- The structure maps between the levels of `A` preserve the image of `j`. -/
theorem collapseImage.Rel.mapLevel {j : A₀ ⟶ A} {m m' : (Fin N → SimplexCategory)ᵒᵖ}
    (ψ : m ⟶ m') {l : SimplexCategoryᵒᵖ} {a b : (A.obj m).obj l}
    (h : collapseImage.Rel j m l a b) :
    collapseImage.Rel j m' l ((A.map ψ).app l a) ((A.map ψ).app l b) := by
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := h
  have hn : ∀ s : (A₀.obj m).obj l, (j.app m').app l ((A₀.map ψ).app l s) =
      (A.map ψ).app l ((j.app m).app l s) :=
    fun s => congrArg (fun f => f.app l s) (j.naturality ψ)
  exact ⟨⟨(A₀.map ψ).app l s, hn s⟩, ⟨(A₀.map ψ).app l t, hn t⟩⟩

/-- A level of `HigherCat.collapseImage`: the level of `A` with the image of `j` collapsed. -/
def collapseImage.level (j : A₀ ⟶ A) (m : (Fin N → SimplexCategory)ᵒᵖ) : SSet.{u} where
  obj l := Quot (collapseImage.Rel j m l)
  map φ := TypeCat.ofHom (Quot.map ((A.obj m).map φ) fun _ _ h => h.map φ)
  map_id l := by
    ext a : 3
    induction a using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) ((A.obj m).map_id_apply l a)
  map_comp φ φ' := by
    ext a : 3
    induction a using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) ((A.obj m).map_comp_apply φ φ' a)

/-- The `N`-uple simplicial space obtained from `A` by collapsing the image of `j : A₀ ⟶ A`: in
every degree of every level, all simplices in the image of `j` become one simplex, and the
other simplices are kept. -/
def collapseImage (j : A₀ ⟶ A) : NUpleSimplicialSpace.{u} N where
  obj m := collapseImage.level j m
  map {m m'} ψ :=
    { app := fun l => TypeCat.ofHom (Quot.map ((A.map ψ).app l) fun _ _ h => h.mapLevel ψ)
      naturality := fun l l' φ => by
        ext a : 3
        induction a using Quot.ind with
        | mk a => exact congrArg (Quot.mk _) (NatTrans.naturality_apply (A.map ψ) φ a) }
  map_id m := by
    ext l a : 4
    induction a using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (congrArg (fun f => f.app l a) (A.map_id m))
  map_comp ψ ψ' := by
    ext l a : 4
    induction a using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (congrArg (fun f => f.app l a) (A.map_comp ψ ψ'))

/-- The quotient map onto the collapse of the image of `j`. -/
def collapseImage.π (j : A₀ ⟶ A) : A ⟶ collapseImage j where
  app m :=
    { app := fun l => TypeCat.ofHom (Quot.mk (collapseImage.Rel j m l))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The quotient map identifies two simplices exactly if they are equal or both lie in the image
of `j`. -/
theorem collapseImage.π_app_eq_iff (j : A₀ ⟶ A) (m : (Fin N → SimplexCategory)ᵒᵖ)
    (l : SimplexCategoryᵒᵖ) (a b : (A.obj m).obj l) :
    ((collapseImage.π j).app m).app l a = ((collapseImage.π j).app m).app l b ↔
      a = b ∨ (a ∈ Set.range ((j.app m).app l) ∧ b ∈ Set.range ((j.app m).app l)) := by
  constructor
  · intro h
    have key : ∀ a b : (A.obj m).obj l, Relation.EqvGen (collapseImage.Rel j m l) a b →
        a = b ∨ collapseImage.Rel j m l a b := by
      intro a b h'
      induction h' with
      | rel a b h => exact Or.inr h
      | refl a => exact Or.inl rfl
      | symm a b _ ih => exact ih.imp Eq.symm And.symm
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | h1
        · exact ih2
        · rcases ih2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr ⟨h1.1, h2.2⟩
    exact key a b (Quot.eqvGen_exact h)
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- The object of the collapse that is the class of the image of an object `a₀` of `A₀`. The
quotient map is constant on `A₀` at this object. -/
def collapseImage.base (j : A₀ ⟶ A) (a₀ : A₀.Obj) : (collapseImage j).Obj :=
  ((collapseImage.π j).app (op (zeroIndex N))).app (op ⦋0⦌)
    ((j.app (op (zeroIndex N))).app (op ⦋0⦌) a₀)

/-- The quotient map is constant on `A₀`, at the class of the image of any object of `A₀`. -/
theorem collapseImage.comp_π (j : A₀ ⟶ A) (a₀ : A₀.Obj) :
    j ≫ collapseImage.π j = A₀.constAt (collapseImage.base j a₀) := by
  ext m l s
  refine Quot.sound ⟨⟨s, rfl⟩, ?_⟩
  refine ⟨(A₀.obj m).map (l.unop.const ⦋0⦌ 0).op ((A₀.map (toZero m.unop).op).app (op ⦋0⦌) a₀), ?_⟩
  have h1 : (j.app m).app (op ⦋0⦌) ((A₀.map (toZero m.unop).op).app (op ⦋0⦌) a₀) =
      (A.map (toZero m.unop).op).app (op ⦋0⦌) ((j.app (op (zeroIndex N))).app (op ⦋0⦌) a₀) :=
    congrArg (fun f => f.app (op ⦋0⦌) a₀) (j.naturality (toZero m.unop).op)
  exact (NatTrans.naturality_apply (j.app m) (l.unop.const ⦋0⦌ 0).op _).trans
    (congrArg ((A.obj m).map (l.unop.const ⦋0⦌ 0).op) h1)

end HigherCat
