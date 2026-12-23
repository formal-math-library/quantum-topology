/-
The symmetric monoidal category of the Γ-category of sum diagrams.
-/
import Canon.Lemmas.Links2.GammaCategory.Reading
import Canon.Lemmas.Links2.GammaCategory.SpecialSum
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.IsoCat

/-!
# The category at `⟨1⟩` of the Γ-category of sum diagrams

A sum diagram over `⟨1⟩` in a symmetric monoidal category `C` is the same as an object of `C`.  So
the category at `⟨1⟩` of the Γ-category of sum diagrams is `C`, with its tensor product and its
exchange.

## Main definitions and results

* `Published2.SumDiagram.underlying C`: the isomorphism of categories.
* `Published2.SumDiagram.nerveOneIso C`: the nerve of the Γ-category at `⟨1⟩` is that of `C`.
* `Published2.SumDiagram.nonempty_braided_underlying`: the isomorphism respects the tensor product
  and the exchange.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.SegalDiagram
open StatementNotions

namespace Published2.SumDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The object of a sum diagram over `⟨1⟩`. -/
def underlying (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    gammaLevel (gammaCategory C) 1 ⥤ C where
  obj X := X.obj (elements {0})
  map f := f.1 (elements {0})

section Single

/-- An object, or the unit. -/
private def pick (c : C) : Bool → C
  | false => 𝟙_ C
  | true => c

/-- The tensor product of an object with the unit, or of two units. -/
private def pickSum (c : C) : ∀ {a b d : Bool}, IsBoolSum a b d → (pick c a ⊗ pick c b ≅ pick c d)
  | false, false, false, _ => λ_ (𝟙_ C)
  | false, true, true, _ => λ_ c
  | true, false, true, _ => ρ_ c

omit [SymmetricCategory C] in
private theorem pickSum_unit {c : C} {a z : Bool} (hz : z = false) (h : IsBoolSum a z a)
    (h' : pick c z = 𝟙_ C) :
    (pickSum c h).hom = pick c a ◁ eqToHom h' ≫ (ρ_ (pick c a)).hom := by
  subst hz
  rcases a with _ | _
  · change (λ_ (𝟙_ C)).hom = 𝟙_ C ◁ 𝟙 _ ≫ (ρ_ (𝟙_ C)).hom
    monoidal
  · change (ρ_ c).hom = c ◁ 𝟙 _ ≫ (ρ_ c).hom
    monoidal

private theorem pickSum_comm {c : C} {a b d : Bool} (h : IsBoolSum a b d) (h' : IsBoolSum b a d) :
    (β_ (pick c a) (pick c b)).hom ≫ (pickSum c h').hom = (pickSum c h).hom := by
  obtain ⟨h, rfl⟩ := h
  rcases a with _ | _ <;> rcases b with _ | _
  · exact (braiding_leftUnitor (𝟙_ C)).trans unitors_equal.symm
  · exact braiding_rightUnitor c
  · exact braiding_leftUnitor c
  · exact absurd h (by decide)

omit [SymmetricCategory C] in
private theorem pickSum_assoc {c : C} {a b d ab bd w : Bool} (h₁ : IsBoolSum a b ab)
    (h₂ : IsBoolSum ab d w) (h₃ : IsBoolSum b d bd) (h₄ : IsBoolSum a bd w) :
    (pickSum c h₁).hom ▷ pick c d ≫ (pickSum c h₂).hom =
      (α_ _ _ _).hom ≫ pick c a ◁ (pickSum c h₃).hom ≫ (pickSum c h₄).hom := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  obtain ⟨h₃, rfl⟩ := h₃
  rcases a with _ | _ <;> rcases b with _ | _ <;> rcases d with _ | _
  · change (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      (α_ _ _ _).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom
    monoidal
  · change (λ_ (𝟙_ C)).hom ▷ c ≫ (λ_ c).hom = (α_ _ _ _).hom ≫ 𝟙_ C ◁ (λ_ c).hom ≫ (λ_ c).hom
    monoidal
  · change (λ_ c).hom ▷ 𝟙_ C ≫ (ρ_ c).hom = (α_ _ _ _).hom ≫ 𝟙_ C ◁ (ρ_ c).hom ≫ (λ_ c).hom
    monoidal
  · exact absurd h₃ (by decide)
  · change (ρ_ c).hom ▷ 𝟙_ C ≫ (ρ_ c).hom = (α_ _ _ _).hom ≫ c ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ c).hom
    monoidal
  · exact absurd h₂ (by decide)
  · exact absurd h₁ (by decide)
  · exact absurd h₁ (by decide)

/-- The sum diagram over `⟨1⟩` of an object. -/
private noncomputable def single (c : C) : SumDiagram C 1 where
  obj S := pick c S.top
  sum h := pickSum c h.top
  obj_empty := by rw [Index.top_empty]; rfl
  sum_empty h := pickSum_unit Index.top_empty h.top _
  sum_comm h h' := pickSum_comm h.top h'.top
  sum_assoc h₁ h₂ h₃ h₄ := pickSum_assoc h₁.top h₂.top h₃.top h₄.top

private theorem underlying_single (c : C) : (underlying C).obj (single c) = c := by
  have h : (elements {(0 : Fin 1)}).top = true := by
    rw [Index.top, elements_singleton_val]
    simp
  exact (congrArg (pick c) h : _)

/-- A set of elements of `⟨1⟩` is empty or has the only element. -/
private theorem eq_empty_or_eq (S : Index 1) : S = .empty ∨ S = elements {0} := by
  obtain ⟨S, rfl⟩ := elements_surjective S
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact Or.inl elements_empty
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Or.inr (congrArg elements (Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun _ _ => Subsingleton.elim _ _⟩))

/-- A sum diagram over `⟨1⟩` is determined by its object. -/
private theorem eq_of_underlying {X Y : SumDiagram C 1}
    (h : X.obj (elements {0}) = Y.obj (elements {0})) : X = Y := by
  obtain ⟨X, ρ, hX, hX', cX, _⟩ := X
  obtain ⟨Y, σ, hY, hY', cY, _⟩ := Y
  obtain rfl : X = Y := funext fun S => by
    rcases eq_empty_or_eq S with rfl | rfl
    · exact hX.trans hY.symm
    · exact h
  have key {S U : Index 1} (hS : S.IsSum .empty U) : (ρ hS).hom = (σ hS).hom := by
    obtain rfl : S = U := S.isSum_empty.union_eq.symm.trans hS.union_eq
    exact (hX' hS).trans (hY' hS).symm
  congr 1
  funext S T U hS
  refine Iso.ext ?_
  rcases eq_empty_or_eq T with rfl | rfl
  · exact key hS
  · rcases eq_empty_or_eq S with rfl | rfl
    · rw [← cX hS hS.symm, ← cY hS hS.symm, key]
    · exact absurd (disjoint_elements.1 hS.1) (by simp)

instance : (underlying C).IsIso where
  faithful := ⟨fun {X Y f g} h => hom_ext_elements fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h⟩
  full := ⟨fun {X Y} u => by
    have e (Z : SumDiagram C 1) (i : Fin 1) : Z.obj (elements {i}) = Z.obj (elements {0}) :=
      congrArg (fun i => Z.obj (elements {i})) (Subsingleton.elim i 0)
    obtain ⟨f, hf⟩ := exists_hom fun i => eqToHom (e X i) ≫ u ≫ eqToHom (e Y i).symm
    exact ⟨f, (hf 0).trans ((Category.id_comp _).trans (Category.comp_id u))⟩⟩
  bijective_obj := ⟨fun X Y => eq_of_underlying, fun c => ⟨single c, underlying_single c⟩⟩

/-- The nerve of the Γ-category of sum diagrams at `⟨1⟩` is the nerve of the category. -/
noncomputable def nerveOneIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : (gammaCategory C ⋙ nerveFunctor).obj (1 : ℕ) ≅ nerve C :=
  NatIso.ofComponents fun n => Equiv.toIso
    { toFun F := F ⋙ underlying C
      invFun F := F ⋙ (underlying C).strictInv
      left_inv F := congrArg (F ⋙ ·) (underlying C).asIsomorphism.unit_eq.symm
      right_inv F := congrArg (F ⋙ ·) (underlying C).asIsomorphism.counit_eq }

end Single

section Reading

/-- The elements of `⟨2⟩` that are folded to `1` are the two elements that the Segal morphisms
keep. -/
theorem isSum_fold : ((elements {0}).pre (SegalGamma.segalMorphism 2 0)).IsSum
    ((elements {0}).pre (SegalGamma.segalMorphism 2 1)) ((elements {0}).pre gammaFold) := by
  rw [pre_segalMorphism, pre_segalMorphism]
  refine ⟨disjoint_elements.2 (by decide), Set.ext fun (j : Fin 3) => ?_⟩
  change j ∈ Fin.succ '' _ ∪ Fin.succ '' _ ↔ gammaFold.hom.toFun j ∈ Fin.succ '' _
  simp
  revert j
  decide

/-- No element of `⟨0⟩` goes to `1`. -/
theorem pre_fromZero : (elements {0}).pre gammaFromZero = (.empty : Index 0) := by
  refine Subtype.ext (Set.ext fun (j : Fin 1) => ?_)
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact iff_of_false (fun ⟨i, _, h⟩ => Fin.succ_ne_zero i h) id

variable {m : ℕ}

/-- The unit is the image of every sum diagram over `⟨0⟩`. -/
theorem unit_eq (W : SumDiagram C 0) : 𝟙_ C = W.obj ((elements {0}).pre gammaFromZero) :=
  W.obj_empty.symm.trans (congrArg W.obj pre_fromZero).symm

/-- A morphism of sum diagrams is the identity at the empty set. -/
theorem map_empty {X Y : SumDiagram C m} (f : X ⟶ Y) {E : Index m} (hE : E = .empty)
    (hX : 𝟙_ C = X.obj E) (hY : 𝟙_ C = Y.obj E) : eqToHom hX ≫ f.1 E = eqToHom hY := by
  subst hE
  rw [f.2.1, eqToHom_trans]

/-- The tensor product of the object at the empty set with an object is this object. -/
theorem sum_empty_left (X : SumDiagram C m) {E S : Index m} (hE : E = .empty) (h : E.IsSum S S)
    (hX : 𝟙_ C = X.obj E) : eqToHom hX ▷ X.obj S ≫ (X.sum h).hom = (λ_ (X.obj S)).hom := by
  subst hE
  rw [← X.sum_comm h h.symm, X.sum_empty, BraidedCategory.braiding_naturality_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, eqToHom_trans, eqToHom_refl, whiskerLeft_id,
    Category.id_comp, braiding_rightUnitor]

/-- The fold of a sum diagram over `⟨2⟩` is the tensor product of its two objects. -/
noncomputable def reading (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    GammaReading (gammaCategory C) (underlying C) where
  comp := NatIso.ofComponents (fun W => W.sum isSum_fold) fun f => (f.2.2 isSum_fold).symm
  unit := NatIso.ofComponents (fun W => eqToIso (unit_eq W)) fun {W W'} f =>
    (Category.id_comp _).trans (map_empty f pre_fromZero (unit_eq W) (unit_eq W')).symm

/-- The elements that one of two maps sends to `1`, for a decomposition of a map to `⟨1⟩`. -/
theorem isSum_of_split {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c) :
    ((elements {0}).pre a).IsSum ((elements {0}).pre b) ((elements {0}).pre c) := by
  obtain ⟨g, rfl, rfl, rfl⟩ := s
  exact isSum_fold.pre g

/-- The comparison along a decomposition is the isomorphism of the sum diagram. -/
theorem split_hom {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    (W : gammaLevel (gammaCategory C) m) :
    ((reading C).split s W).hom = (SumDiagram.sum W (isSum_of_split s)).hom := by
  have h := (reading C).split_heq s W
  obtain ⟨g, rfl, rfl, rfl⟩ := s
  exact eq_of_heq h

/-- The comparison of the unit is an equality. -/
theorem base_hom (W : gammaLevel (gammaCategory C) m) :
    ((reading C).base W).hom = eqToHom (unit_eq ((push (gammaToZero m)).obj W)) :=
  eq_of_heq ((reading C).base_heq W)

/-- **The symmetric monoidal category of the Γ-category of sum diagrams** in `C` is `C`. -/
theorem nonempty_braided_underlying (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    letI := (segalDiagram_gammaCategory C).monoidalCategory
    letI := (segalDiagram_gammaCategory C).symmetricCategory
    Nonempty (underlying C).Braided := by
  refine Published3.GammaCategory.nonempty_braided_of_reading (reading C)
    (segalDiagram_gammaCategory C) (fun W => ?_) (fun W => ?_) fun W => ?_
  · rw [split_hom, split_hom, split_hom, split_hom]
    exact (SumDiagram.sum_assoc W _ _ _ _).symm
  · rw [split_hom, base_hom]
    exact sum_empty_left W (congrArg (Index.pre (gammaToZero 1)) pre_fromZero) _ _
  · rw [split_hom, split_hom]
    exact SumDiagram.sum_comm W _ _

end Reading

end Published2.SumDiagram
