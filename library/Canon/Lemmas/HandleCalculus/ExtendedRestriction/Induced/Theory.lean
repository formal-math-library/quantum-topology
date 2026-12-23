/-
The theory induced by a homomorphism out of the bordism bicategory.
-/
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Induced.Cells
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Unique
import Canon.AlgebraicTopology.TQFT.Extended.OnceExtended

/-!
# The induced theory

Closed 3-manifolds as 1-cells and bordisms as 2-cells form a monoidal functor from the bordism
category to the endomorphisms of the empty surface, which carries the symmetry to a twist.  So a
monoidal functor on these endomorphisms which carries the twists to the symmetry gives a theory;
for a homomorphism of bicategories read as vector spaces it is its restriction.

## Main definitions

* `HandleCalculus.cellFunctor`: the functor to the endomorphisms of the empty surface.
* `HandleCalculus.inducedTQFT F hF`: the theory of a monoidal functor `F`.

## Main results

* `HandleCalculus.exists_isRestrictionOf`, `exists_isRestrictionOf_onceExtendedTFT`.
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Functor.LaxMonoidal BordismB
open scoped Manifold ContDiff

noncomputable section

universe w v u x

namespace HandleCalculus

/-- The mapping cylinders of an isomorphism of 1-cells and of its inverse. -/
def endsIso {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (p : CollarDiffeo f g) : @Iso ClosedCells _ f g where
  hom := TwoBordism.Class.ofDiffeo p
  inv := TwoBordism.Class.ofDiffeo p.symm
  hom_inv_id := TwoBordism.Class.vcomp_ofDiffeo_symm p
  inv_hom_id := TwoBordism.Class.vcomp_ofDiffeo_symm' p

/-- A class of bordisms as a class of 2-cells between the 1-cells of its ends. -/
def cellMap {M N : ClosedOrientedManifold 3} (w : Hom M N) :
    TwoBordism.Class (closedCell M) (closedCell N) :=
  Quotient.liftOn w
    (fun W => cellClass W (closedCellDiffeomorph M) (closedCellDiffeomorph N)
      (preserves_closedCellDiffeomorph M) (preserves_closedCellDiffeomorph N))
    fun _ _ h => cellClass_congr h _ _ _ _

theorem cellMap_mk {M N : ClosedOrientedManifold 3} (W : BordismB M N) :
    cellMap (Hom.mk W) = cellClass W (closedCellDiffeomorph M) (closedCellDiffeomorph N)
      (preserves_closedCellDiffeomorph M) (preserves_closedCellDiffeomorph N) :=
  rfl

/-- The identity goes to the identity. -/
theorem cellMap_id (M : ClosedOrientedManifold 3) :
    cellMap (Hom.id M) = TwoBordism.Class.id (closedCell M) :=
  cellClass_cylinder _

/-- Composition goes to vertical composition. -/
theorem cellMap_comp {M N P : ClosedOrientedManifold 3} (v : Hom M N) (w : Hom N P) :
    cellMap (v.comp w) = TwoBordism.Class.vcomp (cellMap v) (cellMap w) := by
  obtain ⟨V, rfl⟩ := Hom.exists_rep v
  obtain ⟨W, rfl⟩ := Hom.exists_rep w
  rw [Hom.mk_comp_mk_eq_of_isGluing (isGluing_glueL_glueR V W), cellMap_mk, cellMap_mk,
    cellMap_mk]
  exact cellClass_glue (isGluing_glueL_glueR V W) _ _ _ _ _ _

/-- The value on the bordism of a diffeomorphism. -/
theorem cellMap_ofDiffeo {M N : ClosedOrientedManifold 3}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (hφ : M.orientation.Preserves N.orientation φ) :
    cellMap (Hom.ofDiffeo φ hφ) =
      TwoBordism.Class.ofDiffeo (endsDiffeo (closedCellDiffeomorph M)
        (φ.trans (closedCellDiffeomorph N)) (preserves_closedCellDiffeomorph M)
        (hφ.diffeomorph_trans (preserves_closedCellDiffeomorph N))) :=
  cellClass_ofDiffeo φ hφ _ fun x =>
    endsDiffeo_apply (closedCellDiffeomorph M) (φ.trans (closedCellDiffeomorph N)) _ _ x

/-- A closed 3-manifold as a 1-cell, and a class of bordisms as a class of 2-cells. -/
def cellFunctor : ClosedOrientedManifold 3 ⥤ ClosedCells where
  obj := closedCell
  map := cellMap
  map_id := cellMap_id
  map_comp := cellMap_comp

/-- The gluing of the 1-cells of two closed manifolds is the 1-cell of their disjoint union. -/
theorem exists_sumDiffeo (M N : ClosedOrientedManifold 3) :
    ∃ p : CollarDiffeo (glue (closedCell M) (closedCell N)) (closedCell (M.sum N)),
      (∀ x, p (glueL _ _ (closedCellDiffeomorph M x)) =
        closedCellDiffeomorph (M.sum N) (Sum.inl x)) ∧
      ∀ y, p (glueR _ _ (closedCellDiffeomorph N y)) =
        closedCellDiffeomorph (M.sum N) (Sum.inr y) := by
  obtain ⟨e, he, el, er⟩ := exists_diffeomorph_glue (closedCellDiffeomorph M)
    (closedCellDiffeomorph N) (preserves_closedCellDiffeomorph M)
    (preserves_closedCellDiffeomorph N)
  let p := endsDiffeo e (closedCellDiffeomorph (M.sum N)) he (preserves_closedCellDiffeomorph _)
  exact ⟨p, fun x => (congrArg p (el x).symm).trans (endsDiffeo_apply _ _ _ _ _),
    fun y => (congrArg p (er y).symm).trans (endsDiffeo_apply _ _ _ _ _)⟩

/-- The gluing of the 1-cells of two closed manifolds, onto the 1-cell of their disjoint union. -/
def sumDiffeo (M N : ClosedOrientedManifold 3) :
    CollarDiffeo (glue (closedCell M) (closedCell N)) (closedCell (M.sum N)) :=
  Classical.choose (exists_sumDiffeo M N)

@[simp]
theorem sumDiffeo_glueL (M N : ClosedOrientedManifold 3) (x : M.carrier) :
    sumDiffeo M N (glueL _ _ (closedCellDiffeomorph M x)) =
      closedCellDiffeomorph (M.sum N) (Sum.inl x) :=
  (Classical.choose_spec (exists_sumDiffeo M N)).1 x

@[simp]
theorem sumDiffeo_glueR (M N : ClosedOrientedManifold 3) (y : N.carrier) :
    sumDiffeo M N (glueR _ _ (closedCellDiffeomorph N y)) =
      closedCellDiffeomorph (M.sum N) (Sum.inr y) :=
  (Classical.choose_spec (exists_sumDiffeo M N)).2 y

instance : IsEmpty (closedCell (ClosedOrientedManifold.empty 3)).carrier :=
  haveI : IsEmpty (ClosedOrientedManifold.empty 3).carrier := inferInstanceAs (IsEmpty Empty)
  Function.isEmpty (closedCellDiffeomorph (ClosedOrientedManifold.empty 3)).symm

/-- The identity 1-cell is the 1-cell of the empty manifold. -/
def unitDiffeo :
    CollarDiffeo (cylinder (ClosedOrientedManifold.empty 2))
      (closedCell (ClosedOrientedManifold.empty 3)) :=
  ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
     contMDiff_toFun := fun p => isEmptyElim p
     contMDiff_invFun := fun p => isEmptyElim p },
    fun p => isEmptyElim p, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩

/-- Naturality of the comparison with disjoint unions. -/
theorem hglue_vcomp_sumDiffeo {M N M' N' : ClosedOrientedManifold 3} (v : Hom M N)
    (w : Hom M' N') :
    TwoBordism.Class.vcomp (TwoBordism.Class.hglue (cellMap v) (cellMap w))
        (TwoBordism.Class.ofDiffeo (sumDiffeo N N')) =
      TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo (sumDiffeo M M'))
        (cellMap (v.tensor w)) := by
  obtain ⟨V, rfl⟩ := Hom.exists_rep v
  obtain ⟨W, rfl⟩ := Hom.exists_rep w
  obtain ⟨eS, hS, hSl, hSr⟩ := exists_diffeomorph_glue (closedCellDiffeomorph M)
    (closedCellDiffeomorph M') (preserves_closedCellDiffeomorph M)
    (preserves_closedCellDiffeomorph M')
  obtain ⟨eT, hT, hTl, hTr⟩ := exists_diffeomorph_glue (closedCellDiffeomorph N)
    (closedCellDiffeomorph N') (preserves_closedCellDiffeomorph N)
    (preserves_closedCellDiffeomorph N')
  rw [Hom.mk_tensor_mk, cellMap_mk, cellMap_mk, cellMap_mk,
    ← cellClass_sum V W hS hT hSl hSr hTl hTr,
    cellClass_vcomp_ofDiffeo (V.sum W) (sumDiffeo N N') (eN' := closedCellDiffeomorph (N.sum N'))
      (by rintro (y | y)
          · exact (congrArg (sumDiffeo N N') (hTl y)).trans (sumDiffeo_glueL N N' y)
          · exact (congrArg (sumDiffeo N N') (hTr y)).trans (sumDiffeo_glueR N N' y))
      (preserves_closedCellDiffeomorph _),
    ofDiffeo_vcomp_cellClass (V.sum W) (sumDiffeo M M') (eM := eS)
      (by rintro (y | y)
          · exact (congrArg (sumDiffeo M M') (hSl y)).trans (sumDiffeo_glueL M M' y)
          · exact (congrArg (sumDiffeo M M') (hSr y)).trans (sumDiffeo_glueR M M' y)) hS]

/-- Disjoint union goes to composition. -/
instance : cellFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := endsIso unitDiffeo
      μIso := fun M N => endsIso (sumDiffeo M N)
      μIso_hom_natural_left := fun {M N} w X => by
        have h := hglue_vcomp_sumDiffeo w (Hom.id X)
        rw [cellMap_id] at h
        exact h
      μIso_hom_natural_right := fun {M N} X w => by
        have h := hglue_vcomp_sumDiffeo (Hom.id X) w
        rw [cellMap_id] at h
        exact h
      associativity := fun X Y Z => by
        change TwoBordism.Class.vcomp
            (TwoBordism.Class.hglue (TwoBordism.Class.ofDiffeo (sumDiffeo X Y))
              (TwoBordism.Class.id (closedCell Z)))
            (TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo (sumDiffeo (X.sum Y) Z))
              (cellMap (Hom.ofDiffeo (ClosedOrientedManifold.sumAssoc X Y Z)
                (ClosedOrientedManifold.preserves_sumAssoc X Y Z)))) =
          TwoBordism.Class.vcomp
            (TwoBordism.Class.ofDiffeo
              (assocDiffeo (closedCell X) (closedCell Y) (closedCell Z)))
            (TwoBordism.Class.vcomp
              (TwoBordism.Class.hglue (TwoBordism.Class.id (closedCell X))
                (TwoBordism.Class.ofDiffeo (sumDiffeo Y Z)))
              (TwoBordism.Class.ofDiffeo (sumDiffeo X (Y.sum Z))))
        rw [cellMap_ofDiffeo, ← TwoBordism.Class.ofDiffeo_refl,
          ← TwoBordism.Class.ofDiffeo_refl, TwoBordism.Class.hglue_ofDiffeo,
          TwoBordism.Class.hglue_ofDiffeo, TwoBordism.Class.vcomp_ofDiffeo,
          TwoBordism.Class.vcomp_ofDiffeo, TwoBordism.Class.vcomp_ofDiffeo,
          TwoBordism.Class.vcomp_ofDiffeo]
        refine congrArg _ (CollarDiffeo.ext fun p => ?_)
        rcases glue_cases (glue (closedCell X) (closedCell Y)) (closedCell Z) p with
          ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rcases glue_cases (closedCell X) (closedCell Y) q with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · obtain ⟨b, rfl⟩ : ∃ z, closedCellDiffeomorph X z = a :=
            (closedCellDiffeomorph X).surjective a
            simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, sumDiffeo_glueL,
              assocDiffeo_left, CollarDiffeo.refl_apply]
            erw [sumDiffeo_glueL, endsDiffeo_apply]
          · obtain ⟨b, rfl⟩ : ∃ z, closedCellDiffeomorph Y z = a :=
            (closedCellDiffeomorph Y).surjective a
            simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, glueDiffeo_glueR,
              sumDiffeo_glueL, sumDiffeo_glueR, assocDiffeo_middle]
            erw [sumDiffeo_glueL, endsDiffeo_apply, sumDiffeo_glueR]
            rfl
        · obtain ⟨b, rfl⟩ : ∃ z, closedCellDiffeomorph Z z = q :=
            (closedCellDiffeomorph Z).surjective q
          simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, sumDiffeo_glueR,
            assocDiffeo_right, CollarDiffeo.refl_apply]
          erw [endsDiffeo_apply, sumDiffeo_glueR]
          rfl
      left_unitality := fun X => by
        change TwoBordism.Class.ofDiffeo (leftUnitDiffeo (closedCell X) 1 one_pos) =
          TwoBordism.Class.vcomp
            (TwoBordism.Class.hglue (TwoBordism.Class.ofDiffeo unitDiffeo)
              (TwoBordism.Class.id (closedCell X)))
            (TwoBordism.Class.vcomp
              (TwoBordism.Class.ofDiffeo (sumDiffeo (ClosedOrientedManifold.empty 3) X))
              (cellMap (Hom.ofDiffeo (ClosedOrientedManifold.emptySum X)
                (ClosedOrientedManifold.preserves_emptySum X))))
        rw [cellMap_ofDiffeo, ← TwoBordism.Class.ofDiffeo_refl,
          TwoBordism.Class.hglue_ofDiffeo, TwoBordism.Class.vcomp_ofDiffeo,
          TwoBordism.Class.vcomp_ofDiffeo]
        refine congrArg _ (CollarDiffeo.ext fun p => ?_)
        rcases glue_cases (cylinder (ClosedOrientedManifold.empty 2)) (closedCell X) p with
          ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact isEmptyElim q
        · obtain ⟨b, rfl⟩ : ∃ z, closedCellDiffeomorph X z = q :=
            (closedCellDiffeomorph X).surjective q
          obtain ⟨σ, β, -, -, h₃⟩ := exists_leftUnitDiffeo_form (closedCell X) (δ := 1) one_pos
          rw [h₃ _ fun ⟨q, _⟩ => isEmptyElim q.2]
          simp only [CollarDiffeo.trans_apply, glueDiffeo_glueR, CollarDiffeo.refl_apply,
            sumDiffeo_glueR]
          rfl
      right_unitality := fun X => by
        change TwoBordism.Class.ofDiffeo (rightUnitDiffeo (closedCell X) 1 one_pos) =
          TwoBordism.Class.vcomp
            (TwoBordism.Class.hglue (TwoBordism.Class.id (closedCell X))
              (TwoBordism.Class.ofDiffeo unitDiffeo))
            (TwoBordism.Class.vcomp
              (TwoBordism.Class.ofDiffeo (sumDiffeo X (ClosedOrientedManifold.empty 3)))
              (cellMap (Hom.ofDiffeo (ClosedOrientedManifold.sumEmpty X)
                (ClosedOrientedManifold.preserves_sumEmpty X))))
        rw [cellMap_ofDiffeo, ← TwoBordism.Class.ofDiffeo_refl,
          TwoBordism.Class.hglue_ofDiffeo, TwoBordism.Class.vcomp_ofDiffeo,
          TwoBordism.Class.vcomp_ofDiffeo]
        refine congrArg _ (CollarDiffeo.ext fun p => ?_)
        rcases glue_cases (closedCell X) (cylinder (ClosedOrientedManifold.empty 2)) p with
          ⟨q, rfl⟩ | ⟨q, rfl⟩
        · obtain ⟨b, rfl⟩ : ∃ z, closedCellDiffeomorph X z = q :=
            (closedCellDiffeomorph X).surjective q
          obtain ⟨σ, β, -, -, h₃⟩ := exists_rightUnitDiffeo_form (closedCell X) (δ := 1) one_pos
          rw [h₃ _ fun ⟨q, _⟩ => isEmptyElim q.2]
          simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, CollarDiffeo.refl_apply,
            sumDiffeo_glueL]
          rfl
        · exact isEmptyElim q }

section Induced

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : ClosedCells ⥤ D) [F.Monoidal]
  (hF : ∀ {f g : ClosedCells} (η : f ⊗ g ⟶ g ⊗ f), Oriented.CobBicat.IsTwist η →
    μ F f g ≫ F.map η = (β_ (F.obj f) (F.obj g)).hom ≫ μ F g f)

/-- The symmetry goes to a twist. -/
theorem isTwist_sumDiffeo (M N : ClosedOrientedManifold 3) :
    ∃ η : (cellFunctor.obj M ⊗ cellFunctor.obj N : ClosedCells) ⟶
        cellFunctor.obj N ⊗ cellFunctor.obj M, Oriented.CobBicat.IsTwist η ∧
      μ cellFunctor M N ≫ cellFunctor.map (β_ M N).hom = η ≫ μ cellFunctor N M := by
  let s := endsDiffeo (closedCellDiffeomorph (M.sum N))
    ((ClosedOrientedManifold.sumComm M N).trans (closedCellDiffeomorph (N.sum M)))
    (preserves_closedCellDiffeomorph _)
    ((ClosedOrientedManifold.preserves_sumComm M N).diffeomorph_trans
      (preserves_closedCellDiffeomorph _))
  let Θ := ((sumDiffeo M N).trans s).trans (sumDiffeo N M).symm
  have hΘ : ∀ p, sumDiffeo N M (Θ p) = s (sumDiffeo M N p) := fun p => by simp [Θ]
  refine ⟨TwoBordism.Class.ofDiffeo Θ, ⟨Θ, ⟨Θ.toDiffeomorph, Θ.preserves, Θ.inCollar, Θ.outCollar,
    fun _ => rfl, rfl⟩, fun p => ?_, fun q => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ z, closedCellDiffeomorph M z = p :=
            (closedCellDiffeomorph M).surjective p
    refine (sumDiffeo N M).toDiffeomorph.injective ((hΘ _).trans ?_)
    change s (sumDiffeo M N (glueL (closedCell M) (closedCell N) _)) =
      sumDiffeo N M (glueR (closedCell N) (closedCell M) _)
    rw [sumDiffeo_glueL, sumDiffeo_glueR]
    erw [endsDiffeo_apply]
  · obtain ⟨y, rfl⟩ : ∃ z, closedCellDiffeomorph N z = q :=
            (closedCellDiffeomorph N).surjective q
    refine (sumDiffeo N M).toDiffeomorph.injective ((hΘ _).trans ?_)
    change s (sumDiffeo M N (glueR (closedCell M) (closedCell N) _)) =
      sumDiffeo N M (glueL (closedCell N) (closedCell M) _)
    rw [sumDiffeo_glueR, sumDiffeo_glueL]
    erw [endsDiffeo_apply]
  · change TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo (sumDiffeo M N))
        (cellMap (Hom.ofDiffeo (ClosedOrientedManifold.sumComm M N)
          (ClosedOrientedManifold.preserves_sumComm M N))) =
      TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo Θ)
        (TwoBordism.Class.ofDiffeo (sumDiffeo N M))
    rw [cellMap_ofDiffeo, TwoBordism.Class.vcomp_ofDiffeo,
      TwoBordism.Class.vcomp_ofDiffeo]
    exact congrArg _ (CollarDiffeo.ext fun p => (hΘ p).symm)

include hF in
/-- The composite with a functor carrying twists to the symmetry is braided. -/
theorem braided_cellFunctor_comp (M N : ClosedOrientedManifold 3) :
    μ (cellFunctor ⋙ F) M N ≫ (cellFunctor ⋙ F).map (β_ M N).hom =
      (β_ ((cellFunctor ⋙ F).obj M) ((cellFunctor ⋙ F).obj N)).hom ≫
        μ (cellFunctor ⋙ F) N M := by
  obtain ⟨η, hη, e⟩ := isTwist_sumDiffeo M N
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc,
    ← F.map_comp, e]
  rw [F.map_comp, reassoc_of% (hF η hη)]

/-- The theory of a monoidal functor on the closed 1-cells which carries twists to the
symmetry. -/
def inducedTQFT : TQFT 3 D :=
  TQFT.ofBraided (cellFunctor ⋙ F)
    { (inferInstance : (cellFunctor ⋙ F).Monoidal) with
      braided := braided_cellFunctor_comp F hF }

end Induced

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}

/-- Every homomorphism whose values, read as vector spaces, carry twists to the symmetry has a
restriction. -/
theorem exists_isRestrictionOf (E : SymmetricMonoidalHomomorphism (BordismBicat 2) C)
    (Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k) [Φ.Monoidal]
    (hΦ : ∀ {f g : ClosedCells} (η : f ⊗ g ⟶ g ⊗ f), Oriented.CobBicat.IsTwist η →
      μ (OnceExtendedTFT.restriction E ⋙ Φ) f g ≫ (OnceExtendedTFT.restriction E ⋙ Φ).map η =
        (β_ _ _).hom ≫ μ (OnceExtendedTFT.restriction E ⋙ Φ) g f) :
    ∃ Z : TQFT 3 (ModuleCat.{x} k), IsRestrictionOf Z E Φ := by
  set F := OnceExtendedTFT.restriction E ⋙ Φ
  let d : ∀ (M : ClosedOrientedManifold 3)
      (f : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2))
      (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier), M.orientation.Preserves f.orientation e →
      CollarDiffeo f (closedCell M) := fun M f e he =>
    endsDiffeo e (closedCellDiffeomorph M) he (preserves_closedCellDiffeomorph M)
  refine ⟨inducedTQFT F hΦ, fun M f e he => F.mapIso (endsIso (d M f e he)), ?_, ?_, ?_⟩
  · intro M N f g eM eN hM hN W V hV
    refine (F.map_comp (X := f) (Y := g) (Z := closedCell N) _ _).symm.trans
      (Eq.trans (congrArg _ ?_) (F.map_comp (X := f) (Y := closedCell M) (Z := closedCell N) _ _))
    change TwoBordism.Class.vcomp (TwoBordism.Class.mk V)
        (TwoBordism.Class.ofDiffeo (d N g eN hN)) =
      TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo (d M f eM hM))
        (cellClass W (closedCellDiffeomorph M) (closedCellDiffeomorph N)
          (preserves_closedCellDiffeomorph M) (preserves_closedCellDiffeomorph N))
    rw [mk_eq_cellClass hV hM hN,
      cellClass_vcomp_ofDiffeo W (d N g eN hN) (eN' := closedCellDiffeomorph N)
        (fun y => endsDiffeo_apply _ _ _ _ y) (preserves_closedCellDiffeomorph N),
      ofDiffeo_vcomp_cellClass W (d M f eM hM) (eM := eM)
        (fun y => endsDiffeo_apply _ _ _ _ y) hM]
  · intro e he
    refine congrArg (fun t => ε F ≫ t) (congrArg F.map ?_)
    exact congrArg TwoBordism.Class.ofDiffeo (CollarDiffeo.ext fun p =>
      (isEmptyElim (show (cylinder (ClosedOrientedManifold.empty 2)).carrier from p)))
  · intro M N f g eM eN hM hN e he el er
    refine Eq.trans ?_ ((congrArg (fun t => t ≫ F.map (endsIso (sumDiffeo M N)).hom)
      (Functor.LaxMonoidal.μ_natural F (endsIso (d M f eM hM)).hom
        (endsIso (d N g eN hN)).hom).symm).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun t => μ F f g ≫ t)
      (Eq.trans (congrArg F.map ?_) (F.map_comp _ _))
    change TwoBordism.Class.ofDiffeo (d (M.sum N) (glue f g) e he) = TwoBordism.Class.vcomp
      (TwoBordism.Class.vcomp
        (TwoBordism.Class.hglue (TwoBordism.Class.ofDiffeo (d M f eM hM)) (TwoBordism.Class.id g))
        (TwoBordism.Class.hglue (TwoBordism.Class.id (closedCell M))
          (TwoBordism.Class.ofDiffeo (d N g eN hN))))
      (TwoBordism.Class.ofDiffeo (sumDiffeo M N))
    rw [← TwoBordism.Class.hglue_eq_vcomp, TwoBordism.Class.hglue_ofDiffeo,
      TwoBordism.Class.vcomp_ofDiffeo]
    refine congrArg _ (CollarDiffeo.ext fun p => ?_)
    rcases glue_cases f g p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨y, rfl⟩ : ∃ z, eM z = q := eM.surjective q
      rw [CollarDiffeo.trans_apply, glueDiffeo_glueL, ← el]
      simp only [d, endsDiffeo_apply, sumDiffeo_glueL]
      exact endsDiffeo_apply e (closedCellDiffeomorph (M.sum N)) _ _ (Sum.inl y)
    · obtain ⟨y, rfl⟩ : ∃ z, eN z = q := eN.surjective q
      rw [CollarDiffeo.trans_apply, glueDiffeo_glueR, ← er]
      simp only [d, endsDiffeo_apply, sumDiffeo_glueR]
      exact endsDiffeo_apply e (closedCellDiffeomorph (M.sum N)) _ _ (Sum.inr y)

/-- Every once-extended theory has a restriction to the bordism category. -/
theorem exists_isRestrictionOf_onceExtendedTFT
    {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k} [Φ.Monoidal]
    {Z' : ClosedCells ⥤ ModuleCat.{x} k} [Z'.Monoidal] (T : OnceExtendedTFT Φ Z') :
    ∃ Z : TQFT 3 (ModuleCat.{x} k), IsRestrictionOf Z T.toHomomorphism Φ := by
  refine exists_isRestrictionOf T.toHomomorphism Φ fun {f g} η hη => ?_
  have i := T.restrictionIso_isMonoidal.tensor
  refine (cancel_mono (T.restrictionIso.hom.app (g ⊗ f))).1 ?_
  rw [Category.assoc, T.restrictionIso.hom.naturality η, ← Category.assoc, i, Category.assoc,
    T.map_twist η hη, ← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc,
    ← i, Category.assoc]

end HandleCalculus
