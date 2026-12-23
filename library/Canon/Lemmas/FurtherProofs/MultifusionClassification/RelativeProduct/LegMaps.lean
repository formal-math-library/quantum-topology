/-
Naturality of the morphism from the first factor to a relative tensor product.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Leg

/-!
# Naturality of the morphism from the first factor

* `firstFactor_comp`: the strict functors `x ↦ (x, 1)` are natural.
* `map_legValue`: so are the comparisons of the values of the objects of `E`.
-/

universe w u v v' v₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (restricted)

/-- Two composites are equal if their functors and the elements of their isomorphisms are. -/
theorem comp_ext {k : Type w} [Field k] {ι : Type} {E : Type*} [Category* E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y Y' Z : CentralCat.{w, u} k ι E}
    {Φ : X ⟶ Y} {Ψ : Y ⟶ Z} {Φ' : X ⟶ Y'} {Ψ' : Y' ⟶ Z}
    (h : Φ.functor ≫ Ψ.functor = Φ'.functor ≫ Ψ'.functor)
    {y : ∀ i, E → Cells (Z.toGrayCat.hom i i)} (hy : ∀ i e, cell (compatIso Ψ i e).hom = y i e)
    (h' : ∀ i e, mapFun (Ψ.functor.fn i i) (cell (compatIso Φ i e).hom) * y i e =
      mapFun (Ψ'.functor.fn i i) (cell (compatIso Φ' i e).hom) * cell (compatIso Ψ' i e).hom) :
    Φ ≫ Ψ = Φ' ≫ Ψ' :=
  centralHom_ext h fun i e => by
    rw [cell_compatIso_comp, cell_compatIso_comp, hy, h']

variable {k : Type w} [Field k] {ι κ : Type} [Subsingleton κ] (c : ι → κ)

theorem obj_unitAt {D D' : LinearGrayCat.{w, u} k κ} (Ψ : LinearGrayCat.Functor D D') (i j : κ) :
    Ψ.obj i j (unitAt D i j) = unitAt D' i j := by
  obtain rfl := Subsingleton.elim i j
  exact Ψ.obj_unit i

theorem cell_map_unitAt {D D' : LinearGrayCat.{w, u} k κ} (Ψ : LinearGrayCat.Functor D D')
    (i j : κ) : GrayCategories.cell (((Ψ.fn i j).map _ _).map (𝟙 (𝟙 (unitAt D i j)))) =
      GrayCategories.cell (𝟙 (𝟙 (unitAt D' i j))) := by
  rw [CategoryTheory.Functor.map_id, LinearTwoFun.map_id, obj_unitAt]

variable [IsAlgClosed k] {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E] {E₁ : Type v₁} [Category.{u} E₁]
  [Preadditive E₁] [Linear k E₁] [MonoidalCategory E₁] [BraidedCategory E₁] [IsMultifusion k E₁]
  {s : E ⥤ E₁} [s.Braided] [s.Additive] [s.Linear k]

section

variable {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι E₁} (Φ : X ⟶ restricted s Y)
  (Γ : D ⟶ restricted s D')

theorem IsTensorWord.map {i j : ι} {P Q : (relativeProduct X D).hom i j} {p q : P ⟶ Q}
    {w : Cells ((relativeProduct X D).hom i j)} {e : E} {x : Cells (X.toGrayCat.hom i j)}
    {y : Cells (D.toGrayCat.hom i j)} (h : IsTensorWord p q w e x y) :
    IsTensorWord ((((mapProduct Φ Γ).fn i j).map _ _).obj p)
      ((((mapProduct Φ Γ).fn i j).map _ _).obj q) (mapFun ((mapProduct Φ Γ).fn i j) w) (s.obj e)
      (mapFun ((under Φ).fn i j) x *
        left ((((under Φ).fn i j).map _ _).obj (PairHom.fst q)) (value Φ (Pair.fst Q) e))
      (right ((((under Γ).fn i j).map _ _).obj (PairHom.snd p))
          (cell ((EquivariantFun.ofHom Γ i j).iso (Pair.snd P) e).inv) *
        mapFun ((under Γ).fn i j) y) := by
  obtain ⟨u, rfl, hu⟩ := h
  exact ⟨_, mapFun_cell _ _, hu.map _ _⟩

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E₁] in
theorem value_unitObj (i : ι) (e : E) : value Φ (X.toGrayCat.unit i) e = compat Φ i e := by
  rw [value_eq, (under Φ).obj_unit, Cells.tensorRight_unit]

omit [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k E₁] in
theorem value_unitObj_inv (i : ι) (e : E) :
    cell ((EquivariantFun.ofHom Φ i i).iso (X.toGrayCat.unit i) e).inv =
      cell (compatIso Φ i e).inv :=
  inv_eq_inv (value_unitObj Φ i e) (cell_hom_inv ((EquivariantFun.ofHom Φ i i).iso _ e))
    (cell_inv_hom (compatIso Φ i e))

theorem word_map_balance (i : ι) (e : E) :
    IsTensorWord (((mapProduct Φ Γ).endMap i).obj (firstValue X D i e))
      (((mapProduct Φ Γ).endMap i).obj (secondValue X D i e))
      (mapFun ((mapProduct Φ Γ).fn i i) (cell (balance X D i e))) (s.obj e) (compat Φ i e)
      (cell (compatIso Γ i e).inv) := by
  have h := ((word_balance X D i e).map Φ Γ).castEnd ((mapProduct Φ Γ).obj_unit i)
  refine h.congr rfl ?_ ?_
  · rw [map_one, one_mul]
    exact (congrArg (fun f => left f _) (((under Φ).fn i i).map_id _)).trans
      ((left_id_cell _).trans (value_unitObj Φ i e))
  · rw [map_one, mul_one]
    exact (congrArg (fun f => right f _) (((under Γ).fn i i).map_id _)).trans
      ((right_id_cell _).trans (value_unitObj_inv Γ i e))

end

section

variable {X : CentralCat.{w, u} k ι E} {D : CentralCat.{w, u} k κ E} {Y : CentralCat.{w, u} k ι E₁}
  {D' : CentralCat.{w, u} k κ E₁} (Φ : X ⟶ restricted s Y) (Γ : D ⟶ restricted s D')

/-- The restriction of a morphism over `s` along a map of sets of objects. -/
def reindexOver : D.reindex c ⟶ restricted s (D'.reindex c) := CentralCat.reindexHom c Γ

variable {Γ' : D.reindex c ⟶ restricted s (D'.reindex c)} (hΓ : Γ' = reindexOver c Γ)

include hΓ

theorem firstFactor_comp : (firstFactor c D).comp (mapProduct Φ Γ') =
    LinearGrayCat.Functor.comp (under Φ) (firstFactor c D') := by
  subst hΓ
  exact GrayCategories.functor_ext fun {i j _ _ f g} η =>
    (congrArg GrayCategories.cell (map_ofPair (p := firstHom c D f) (q := firstHom c D g)
      (EquivariantFun.ofHom Φ i j) (EquivariantFun.ofHom (reindexOver c Γ) i j) η (𝟙 _))).trans
        (cell_ofPair_congr rfl (cell_map_unitAt (under Γ) (c i) (c j)))

theorem firstFactor_endMap {i : ι} (z : X.toGrayCat.EndUnit i) :
    ((mapProduct Φ Γ').endMap i).obj (firstHom c D z) =
      firstHom c D' (((under Φ).endMap i).obj z) := by
  have h := congrArg (fun F : LinearGrayCat.Functor X.toGrayCat
    (relativeProduct Y (D'.reindex c)) => (F.endMap i).obj z) (firstFactor_comp c Φ Γ hΓ)
  exact (CategoryTheory.Functor.congr_obj (LinearGrayCat.Functor.endMap_comp_eq (firstFactor c D)
    (mapProduct Φ Γ') i) z).symm.trans (h.trans (CategoryTheory.Functor.congr_obj
      (LinearGrayCat.Functor.endMap_comp_eq (under Φ) (firstFactor c D') i) z))

theorem map_balance (i : ι) (e : E) {v : Cells ((relativeProduct Y (D'.reindex c)).hom i i)}
    (hv : IsPairWord (((mapProduct Φ Γ').endMap i).obj (secondValue X (D.reindex c) i e))
      (secondValue Y (D'.reindex c) i (s.obj e)) v 1 (compat Γ' i e)) :
    mapFun ((mapProduct Φ Γ').fn i i) (cell (balance X (D.reindex c) i e)) * v =
      mapFun ((firstFactor c D').fn i i) (compat Φ i e) *
        cell (balance Y (D'.reindex c) i (s.obj e)) := by
  have h := ((isPair_firstMap c D' (compatIso Φ i e).hom).word.comp_tensor
    (word_balance Y (D'.reindex c) i (s.obj e)))
  refine (((word_map_balance Φ Γ' i e).cast (firstFactor_endMap c Φ Γ hΓ _) rfl).comp hv).eq h
    ?_ ?_
  · rw [map_one]
    rfl
  · rw [map_one, one_mul]
    exact cell_inv_hom (compatIso Γ' i e)

end

variable {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k] {t₁ : E₁ ⥤ E'}
  [t₁.Braided] [t₁.Additive] [t₁.Linear k] (f : t ≅ s ⋙ t₁) [NatTrans.IsMonoidal f.hom]
  {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E₁} (Φ : X ⟶ restricted s Y)
  {V W : CentralCat.{w, u} k κ E'} (Ψ : V ⟶ W)

theorem map_legValue (i : ι) (e : E) :
    mapFun ((mapOver f Φ (CentralCat.reindexHom c Ψ)).functor.fn i i)
          (cell (legValue X t c V i e)) *
        (cell (compatIso (mapOver f Φ (CentralCat.reindexHom c Ψ)) i (t.obj e)).hom *
          cell (((productOver Y t₁ (W.reindex c)).central.fn i).map (f.hom.app e))) =
      mapFun ((legFunctor Y t₁ c W).fn i i) (compat Φ i e) *
        cell (legValue Y t₁ c W i (s.obj e)) :=
  map_balance c Φ (spread f Ψ) (Γ' := spread f (CentralCat.reindexHom c Ψ)) rfl i e
    (((liesOver_mapOver f Φ (CentralCat.reindexHom c Ψ) i (t.obj e)).comp (word_productMap Y
      (D := restricted t₁ (W.reindex c)) (W.reindex c).central i (f.hom.app e))).congr rfl
        (one_mul _) (compat_spread f (CentralCat.reindexHom c Ψ) i e).symm)

end FurtherProofs.RelativeProduct
