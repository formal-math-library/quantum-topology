import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.OneSummand
import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.PointCalculus
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Steps

/-!
# Graded 2-vector spaces in the delooping of a fermion

A homomorphism from a group `G` to the group of a delooping takes the `G`-graded 2-vector spaces
with one summand to the delooping: a 1-morphism becomes the sum of as many copies of the unit as its
basis has vectors.

## Main definitions

* `FurtherProofs.EmergentFermions.OneSummand.copiesFunctor`: the pseudofunctor.
* `FurtherProofs.EmergentFermions.OneSummand.vec`: the point of a basis vector.
-/

universe w v u

open CategoryTheory HigherFusion Limits
open scoped Bicategory
open GradedTwoVect (Meet Meet.mk)

noncomputable section

namespace FurtherProofs.EmergentFermions.OneSummand

open StepDelooping StepDelooping.Point

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [HasFiniteBiproducts M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K} (hc : c.elt ≠ 1)
  {G : Type} [Group G] {a : (Fin 4 → G) → ℂˣ} {ha : IsNormalizedCocycle a} (s : G →* K)
  {X Y Z W : (oneSummand a ha).Obj}

/-- The image of an object. -/
def point (c : CentralInvolution K) (F : FermionLines M) (X : (oneSummand a ha).Obj) :
    FermionDelooping F c := ⟨s (deg X)⟩

open MonoidalCategory in
/-- The sum of the copies of the unit that a 1-morphism gives. -/
def copies (f : X ⟶ Y) : point s c F X ⟶ point s c F Y :=
  (⟨⨁ fun _ : basis f => 𝟙_ M, (F.isAdditive_steps c hc).of_sum (biproduct.π _) (biproduct.ι _)
    biproduct.total fun b => by
      rw [point, point, deg_eq f b]
      exact (F.steps c).unit _⟩ : StepDelooping.Hom _ _)

/-- The point of a basis vector. -/
def vec (f : X ⟶ Y) (b : basis f) : Point (copies (F := F) hc s f) := (Frame.sum _).pt b

theorem spans_vec (f : X ⟶ Y) : Spans (vec (F := F) hc s f) := ⟨Frame.sum _, rfl⟩

/-- The 2-morphism of a matrix. -/
def copiesMap {f g : X ⟶ Y} (η : f ⟶ g) : copies (F := F) hc s f ⟶ copies hc s g :=
  (Frame.sum _).matrix (Frame.sum _) (Restriction.Cell.val η).mat

theorem push_vec {f g : X ⟶ Y} (η : f ⟶ g) (b : basis f) :
    (vec (F := F) hc s f b).push (copiesMap hc s η) =
      ∑ d, (Restriction.Cell.val η).mat b d • vec hc s g d :=
  (Frame.sum _).pt_matrix (Frame.sum _) _ b

open Classical in
theorem push_vec_of_mat {f g : X ⟶ Y} {η : f ⟶ g} {b : basis f} {d : basis g} {z : ℂ}
    (h : ∀ d', (Restriction.Cell.val η).mat b d' = if d = d' then z else 0) :
    (vec (F := F) hc s f b).push (copiesMap hc s η) = z • vec hc s g d := by
  rw [push_vec, Finset.sum_eq_single d]
  · rw [h, if_pos rfl]
  · intro d' _ hd
    rw [h, if_neg hd.symm, zero_smul]
  · simp

theorem copiesMap_add {f g : X ⟶ Y} (η θ : f ⟶ g) :
    copiesMap (F := F) hc s (η + θ) = copiesMap hc s η + copiesMap hc s θ :=
  (spans_vec hc s f).hom_ext fun b => by
    rw [push_add, push_vec, push_vec, push_vec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => add_smul _ _ _

theorem copiesMap_smul {f g : X ⟶ Y} (r : ℂ) (η : f ⟶ g) :
    copiesMap (F := F) hc s (r • η) = r • copiesMap hc s η :=
  (spans_vec hc s f).hom_ext fun b => by
    rw [push_smul, push_vec, push_vec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_smul _ _ _

/-- The comparison with a composite. -/
def copiesComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    copies (F := F) hc s (f ≫ g) ≅ copies hc s f ≫ copies hc s g :=
  homIso ((Frame.sum _).iso ((Frame.sum _).tensor (Frame.sum _)) (meetEquiv f g))

@[simp] theorem push_copiesComp (f : X ⟶ Y) (g : Y ⟶ Z) (p : basis (f ≫ g)) :
    (vec (F := F) hc s (f ≫ g) p).push (copiesComp hc s f g).hom =
      (vec hc s f (Meet.fst p)).mul (vec hc s g (Meet.snd p)) :=
  (Frame.sum _).pt_desc _ p

@[simp] theorem push_copiesComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (b : basis f) (d : basis g) :
    ((vec (F := F) hc s f b).mul (vec hc s g d)).push (copiesComp hc s f g).inv =
      vec hc s (f ≫ g) ((meetEquiv f g).symm (b, d)) :=
  push_inv (push_copiesComp hc s f g _)

/-- The comparison with an identity. -/
def copiesId (X : (oneSummand a ha).Obj) : copies (F := F) hc s (𝟙 X) ≅ 𝟙 (point s c F X) :=
  homIso ((Frame.sum X.obj.ι).iso (.ofIso (Iso.refl _)) (Equiv.ofUnique _ _))

@[simp] theorem push_copiesId (X : (oneSummand a ha).Obj) (x : basis (𝟙 X)) :
    (vec (F := F) hc s (𝟙 X) x).push (copiesId hc s X).hom = one (point s c F X) :=
  (Frame.sum X.obj.ι).pt_desc _ x

/-- **Graded 2-vector spaces with one summand in a delooping**: 1-morphisms become sums of copies of
the unit. -/
def copiesFunctor : (oneSummand a ha).Obj ⥤ᵖ FermionDelooping F c where
  obj X := point s c F X
  map f := copies hc s f
  map₂ η := copiesMap hc s η
  map₂_id f := (spans_vec hc s f).hom_ext fun b => by
    rw [push_vec_of_mat (d := b) (z := 1) hc s fun _ => rfl]
    simp
  map₂_comp {_ _ f g h} η θ := (spans_vec hc s f).hom_ext fun b => by
    simp only [push_comp, push_vec, sum_push, smul_push, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_smul
  mapId X := copiesId hc s X
  mapComp f g := copiesComp hc s f g
  map₂_whisker_left f g h η := (spans_vec hc s _).hom_ext fun b => by
    simp only [push_comp, push_vec, push_copiesComp, push_whiskerLeft, Point.mul_sum,
      Point.mul_smul, sum_push, smul_push, push_copiesComp_inv]
    rw [← (meetEquiv f h).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (Meet.fst b)]
    · exact Finset.sum_congr rfl fun d _ => congrArg (· • _) (if_pos rfl)
    · intro d _ hd
      exact Finset.sum_eq_zero fun d' _ =>
        (congrArg (· • _) (if_neg (Ne.symm hd))).trans (zero_smul _ _)
    · simp
  map₂_whisker_right {_ _ _ f g} η h := (spans_vec hc s _).hom_ext fun b => by
    simp only [push_comp, push_vec, push_copiesComp, push_whiskerRight, Point.sum_mul,
      Point.smul_mul, sum_push, smul_push, push_copiesComp_inv]
    rw [← (meetEquiv g h).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (Meet.snd b)]
    · exact congrArg (· • _) (if_pos rfl)
    · exact fun d' _ hd => (congrArg (· • _) (if_neg (Ne.symm hd))).trans (zero_smul _ _)
    · simp
  map₂_associator f g h := (spans_vec hc s _).hom_ext fun b => by
    rw [push_vec_of_mat (z := 1) hc s fun _ => rfl]
    simp only [one_smul, push_comp, push_copiesComp, push_whiskerRight, push_associator,
      push_whiskerLeft, push_copiesComp_inv]
    rfl
  map₂_left_unitor f := (spans_vec hc s _).hom_ext fun b => by
    rw [push_vec_of_mat (z := 1) hc s fun _ => rfl]
    simp only [one_smul, push_comp, push_copiesComp, push_whiskerRight, push_copiesId,
      push_leftUnitor]
    rfl
  map₂_right_unitor f := (spans_vec hc s _).hom_ext fun b => by
    rw [push_vec_of_mat (z := 1) hc s fun _ => rfl]
    simp only [one_smul, push_comp, push_copiesComp, push_whiskerLeft, push_copiesId,
      push_rightUnitor]
    rfl

end FurtherProofs.EmergentFermions.OneSummand

end
