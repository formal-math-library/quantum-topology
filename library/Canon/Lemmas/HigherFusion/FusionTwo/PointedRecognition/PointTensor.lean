/-
Products of functors out of points.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Chart
import Canon.Lemmas.Semisimple.BiadditiveExtension

/-!
# Products of functors out of points

Functors out of the points in degrees `g` and `h` have a product out of the point in degree
`g * h`, with the pairs of basis vectors as basis. It is biadditive and turns composition with
tensor products of functors into composition factor by factor.

## Main definitions and results

* `HigherFusion.GradedTwoVect.pointTensorFunctor`: the product.
* `HigherFusion.GradedTwoVect.pointTensorComp`: its compatibility with composition.
-/

universe u

open CategoryTheory CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type} [Monoid G] {A B A' B' A'' B'' : GradedTwoVect k G}
  {g h : G}

/-- The pairs of basis vectors of two functors out of points, out of the product point. -/
@[implicit_reducible]
def pointTensor (u : point g ⟶ A) (w : point h ⟶ B) : point (g * h) ⟶ tensorObj A B :=
  ⟨u.basis × w.basis, fun _ => (), fun b => (u.tgt b.1, w.tgt b.2),
    fun b => congrArg₂ (· * ·) (u.deg_tgt b.1) (w.deg_tgt b.2)⟩

/-- The product of two natural transformations between functors out of points. -/
def pointTensor₂ {u u' : point g ⟶ A} {w w' : point h ⟶ B} (η : u ⟶ u') (θ : w ⟶ w') :
    pointTensor u w ⟶ pointTensor u' w' :=
  ⟨fun b c => η.mat b.1 c.1 * θ.mat b.2 c.2, fun b c hne => by
    by_contra h0
    exact hne ⟨rfl, Prod.ext (η.ends (left_ne_zero_of_mul h0)).2
      (θ.ends (right_ne_zero_of_mul h0)).2⟩⟩

@[simp]
theorem pointTensor₂_mat {u u' : point g ⟶ A} {w w' : point h ⟶ B} (η : u ⟶ u') (θ : w ⟶ w')
    (b : (pointTensor u w).basis) (c : (pointTensor u' w').basis) :
    (pointTensor₂ η θ).mat b c = η.mat b.1 c.1 * θ.mat b.2 c.2 :=
  rfl

theorem pointTensor₂_id (u : point g ⟶ A) (w : point h ⟶ B) :
    pointTensor₂ (𝟙 u) (𝟙 w) = 𝟙 (pointTensor u w) := by
  ext ⟨b, b'⟩ ⟨c, c'⟩
  simp only [pointTensor₂_mat, id_mat, ite_zero_mul_ite_zero, mul_one]
  exact if_congr Prod.mk_inj.symm rfl rfl

theorem pointTensor₂_comp {u u' u'' : point g ⟶ A} {w w' w'' : point h ⟶ B} (η : u ⟶ u')
    (η' : u' ⟶ u'') (θ : w ⟶ w') (θ' : w' ⟶ w'') :
    pointTensor₂ (η ≫ η') (θ ≫ θ') = pointTensor₂ η θ ≫ pointTensor₂ η' θ' := by
  ext b d
  change (η ≫ η').mat b.1 d.1 * (θ ≫ θ').mat b.2 d.2 =
    ∑ c : u'.basis × w'.basis,
      (η.mat b.1 c.1 * θ.mat b.2 c.2) * (η'.mat c.1 d.1 * θ'.mat c.2 d.2)
  rw [comp_mat, comp_mat, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable (A B g h) in
/-- The product of functors out of points, as a functor. -/
@[implicit_reducible]
def pointTensorFunctor :
    (point g ⟶ A) × (point h ⟶ B) ⥤ (point (g * h) ⟶ tensorObj A B) where
  obj p := pointTensor p.1 p.2
  map η := pointTensor₂ η.1 η.2
  map_id _ := pointTensor₂_id _ _
  map_comp _ _ := pointTensor₂_comp _ _ _ _

theorem isBiadditive_pointTensor : IsBiadditive (pointTensorFunctor A B g h) where
  map_add_left _ _ _ := hom₂_ext fun _ _ => add_mul ..
  map_add_right _ _ _ := hom₂_ext fun _ _ => mul_add ..

/-- The product of two vectors is the vector of the pair. -/
def pointTensorSingle (x : A.ι) (hx : A.deg x = g) (y : B.ι) (hy : B.deg y = h) :
    pointTensor (single (pointPlace x hx)) (single (pointPlace y hy)) ≅
      single (pointPlace (A := tensorObj A B) (x, y) (congrArg₂ (· * ·) hx hy)) :=
  relabel (Equiv.punitProd Unit) (fun _ => rfl) fun _ => rfl

/-- The bijection of bases behind `pointTensorComp`. -/
def pointInterchange (u : point g ⟶ A) (w : point h ⟶ B) (φ : A ⟶ A') (ψ : B ⟶ B') :
    (pointTensor u w ≫ tensorMap φ ψ).basis ≃ (pointTensor (u ≫ φ) (w ≫ ψ)).basis where
  toFun p := (Meet.mk p.fst.1 p.snd.1 (congrArg Prod.fst p.meet),
    Meet.mk p.fst.2 p.snd.2 (congrArg Prod.snd p.meet))
  invFun q := Meet.mk (q.1.fst, q.2.fst) (q.1.snd, q.2.snd) (Prod.ext q.1.meet q.2.meet)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Field k] in
theorem pointInterchange_src (u : point g ⟶ A) (w : point h ⟶ B) (φ : A ⟶ A') (ψ : B ⟶ B') :
    ∀ p, (pointTensor (u ≫ φ) (w ≫ ψ)).src (pointInterchange u w φ ψ p) =
      (pointTensor u w ≫ tensorMap φ ψ).src p :=
  fun _ => rfl

omit [Field k] in
theorem pointInterchange_tgt (u : point g ⟶ A) (w : point h ⟶ B) (φ : A ⟶ A') (ψ : B ⟶ B') :
    ∀ p, (pointTensor (u ≫ φ) (w ≫ ψ)).tgt (pointInterchange u w φ ψ p) =
      (pointTensor u w ≫ tensorMap φ ψ).tgt p :=
  fun _ => rfl

/-- Composing a product with a tensor product of functors composes the factors. -/
def pointTensorComp (u : point g ⟶ A) (w : point h ⟶ B) (φ : A ⟶ A') (ψ : B ⟶ B') :
    pointTensor u w ≫ tensorMap φ ψ ≅ pointTensor (u ≫ φ) (w ≫ ψ) :=
  relabel (pointInterchange u w φ ψ) (pointInterchange_src u w φ ψ)
    (pointInterchange_tgt u w φ ψ)

theorem pointTensorComp_natural {u u' : point g ⟶ A} {w w' : point h ⟶ B} (η : u ⟶ u')
    (θ : w ⟶ w') (φ : A ⟶ A') (ψ : B ⟶ B') :
    pointTensor₂ η θ ▷ tensorMap φ ψ ≫ (pointTensorComp u' w' φ ψ).hom =
      (pointTensorComp u w φ ψ).hom ≫ pointTensor₂ (η ▷ φ) (θ ▷ ψ) := by
  ext p q
  rw [pointTensorComp, pointTensorComp, monoIso_hom, monoIso_hom, comp_monoHom_mat,
    monoHom_comp_mat]
  simp only [Units.val_one, one_mul, mul_one, whiskerRight_mat, pointTensor₂_mat,
    ite_zero_mul_ite_zero]
  exact if_congr Prod.ext_iff rfl rfl

theorem pointTensorComp_natural₂ (u : point g ⟶ A) (w : point h ⟶ B) {φ φ' : A ⟶ A'}
    {ψ ψ' : B ⟶ B'} (ξ : φ ⟶ φ') (ζ : ψ ⟶ ψ') :
    pointTensor u w ◁ tensorMap₂ ξ ζ ≫ (pointTensorComp u w φ' ψ').hom =
      (pointTensorComp u w φ ψ).hom ≫ pointTensor₂ (u ◁ ξ) (w ◁ ζ) := by
  ext p q
  rw [pointTensorComp, pointTensorComp, monoIso_hom, monoIso_hom, comp_monoHom_mat,
    monoHom_comp_mat]
  simp only [Units.val_one, one_mul, mul_one, whiskerLeft_mat, pointTensor₂_mat,
    ite_zero_mul_ite_zero]
  exact if_congr Prod.ext_iff rfl rfl

theorem pointTensorComp_comp (u : point g ⟶ A) (w : point h ⟶ B) (φ : A ⟶ A') (φ' : A' ⟶ A'')
    (ψ : B ⟶ B') (ψ' : B' ⟶ B'') :
    pointTensor u w ◁ (relabel (interchange φ φ' ψ ψ') (interchange_src φ φ' ψ ψ')
        (interchange_tgt φ φ' ψ ψ')).hom ≫
      (α_ _ _ _).inv ≫ (pointTensorComp u w φ ψ).hom ▷ tensorMap φ' ψ' ≫
        (pointTensorComp (u ≫ φ) (w ≫ ψ) φ' ψ').hom ≫
          pointTensor₂ (α_ u φ φ').hom (α_ w ψ ψ').hom =
      (pointTensorComp u w (φ ≫ φ') (ψ ≫ ψ')).hom := by
  have e : pointTensor₂ (α_ u φ φ').hom (α_ w ψ ψ').hom =
      monoHom ((assocEquiv u φ φ').prodCongr (assocEquiv w ψ ψ')) (fun _ => 1) (fun _ => rfl)
        (fun _ => rfl) := by
    ext b c
    change (if assocEquiv u φ φ' b.1 = c.1 then (1 : k) else 0) *
      (if assocEquiv w ψ ψ' b.2 = c.2 then (1 : k) else 0) = if _ then _ else 0
    rw [ite_zero_mul_ite_zero, mul_one]
    exact if_congr ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩ rfl rfl
  rw [e, pointTensorComp, pointTensorComp, pointTensorComp]
  simp only [monoIso_hom, monoIso_inv, associator_eq, Units.val_one, inv_one,
    whiskerLeft_monoHom, monoHom_whiskerRight]
  repeat erw [monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

theorem pointTensorComp_id (u : point g ⟶ A) (w : point h ⟶ B) :
    pointTensor₂ (ρ_ u).inv (ρ_ w).inv ≫ (pointTensorComp u w (𝟙 A) (𝟙 B)).inv ≫
      pointTensor u w ◁ (relabel (Equiv.refl _) (tensorId_src A B) (tensorId_tgt A B)).hom =
      (ρ_ (pointTensor u w)).inv := by
  have e : pointTensor₂ (ρ_ u).inv (ρ_ w).inv =
      monoHom ((compIdEquiv u).symm.prodCongr (compIdEquiv w).symm) (fun _ => 1) (fun _ => rfl)
        (fun _ => rfl) := by
    ext b c
    simp only [rightUnitor_eq, monoIso_inv, Units.val_one, inv_one, pointTensor₂_mat]
    change (if (compIdEquiv u).symm b.1 = c.1 then (1 : k) else 0) *
      (if (compIdEquiv w).symm b.2 = c.2 then (1 : k) else 0) = if _ then _ else 0
    rw [ite_zero_mul_ite_zero, mul_one]
    exact if_congr ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩ rfl rfl
  rw [e, pointTensorComp]
  simp only [monoIso_hom, monoIso_inv, rightUnitor_eq, Units.val_one, inv_one,
    whiskerLeft_monoHom]
  repeat erw [monoHom_comp]
  exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

end HigherFusion.GradedTwoVect

end
