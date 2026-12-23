/-
Central endomorphisms pass 1-morphisms out of tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.ExtendedFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift

/-!
# Passing 1-morphisms out of tensor products

A central endomorphism of a linear Gray category passes a 1-morphism `x ⊗ y ⟶ w` by an interchange
and its half-braiding with `x`, so that it acts on `y` afterwards.

* `FurtherProofs.Cells.passing`: the passage.
* `FurtherProofs.Cells.left_half_passing`: passages and half-braidings.
* `FurtherProofs.Cells.left_cross_passing`: passages and interchanges.
* `FurtherProofs.Cells.left_passing_assoc`: passages past several 1-morphisms agree.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

open MultifusionClassification (CentralEnd.actRight_id CentralEnd.comp CentralEnd.unit
  word_compBraiding)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

section

variable {x y : D.hom i j} (z : D.EndUnit i)

/-- Whiskering on the left by the product of a 1-morphism with the unit on the left. -/
theorem left_unit_obj (f : x ⟶ y) : left (((D.left (D.unit i)).map x y).obj f) = left f :=
  left_heq (D.unit_tensor x) (D.unit_tensor y)
    (heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) f)

/-- Whiskering on the right by the product of a 1-morphism with the unit on the left. -/
theorem right_unit_obj (f : x ⟶ y) : right (((D.left (D.unit i)).map x y).obj f) = right f :=
  right_heq (D.unit_tensor x) (D.unit_tensor y)
    (heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) f)

/-- The inverse exchange of an endomorphism of the unit on the right with a 1-morphism. -/
theorem cell_swapRight_inv (f : x ⟶ y) : cell (D.swapRight z f).inv = crossInv D z f := by
  refine left_inv_eq_right_inv ?_ (cross_mul_crossInv D _ _)
  rw [← cell_swapRight, ← cell_comp, Iso.inv_hom_id, cell_id]

/-- The interchange with an endomorphism of the unit is natural. -/
theorem cross_unit_natural {f f' : x ⟶ y} (θ : f ⟶ f') :
    left ((D.actRight x).obj z) (cell θ) * cross D z f' =
      cross D z f * right ((D.actRight y).obj z) (cell θ) := by
  have h := cross_natural_right D z θ
  rw [tensorLeft_unit] at h
  rwa [← left_castEnd (D.unit_tensor x), ← right_castEnd (D.unit_tensor y)] at h

/-- The inverse interchange with an endomorphism of the unit is natural. -/
theorem crossInv_unit_natural {f f' : x ⟶ y} (θ : f ⟶ f') :
    right ((D.actRight y).obj z) (cell θ) * crossInv D z f' =
      crossInv D z f * left ((D.actRight x).obj z) (cell θ) := by
  have h := congrArg (fun t => crossInv D z f * t * crossInv D z f') (cross_unit_natural z θ)
  simp only [mul_assoc, cross_mul_crossInv, mul_one] at h
  rw [← mul_assoc (crossInv D z f) (cross D z f), crossInv_mul_cross, one_mul] at h
  exact h.symm

/-- The interchange of an endomorphism of the unit with a composite. -/
theorem cross_unit_comp {y' : D.hom i j} (f : x ⟶ y) (g : y ⟶ y') :
    cross D z (f ≫ g) = right g (cross D z f) * left f (cross D z g) := by
  rw [cross_comp_right, left_unit_obj, right_unit_obj]

/-- The inverse interchange of an endomorphism of the unit with a composite. -/
theorem crossInv_unit_comp {y' : D.hom i j} (f : x ⟶ y) (g : y ⟶ y') :
    crossInv D z (f ≫ g) = left f (crossInv D z g) * right g (crossInv D z f) := by
  rw [crossInv_comp_right, left_unit_obj, right_unit_obj]

/-- The interchange of a composite of endomorphisms of the unit. -/
theorem cross_comp_unit (z' : D.EndUnit i) (f : x ⟶ y) : cross D (z ≫ z') f =
    left ((D.actRight x).obj z) (cross D z' f) * right ((D.actRight y).obj z') (cross D z f) := by
  refine (cross_comp_left D z z' f).trans ?_
  rw [← left_castEnd (D.unit_tensor x), ← right_castEnd (D.unit_tensor y)]
  rfl

/-- The inverse interchange of a composite of endomorphisms of the unit. -/
theorem crossInv_comp_unit (z' : D.EndUnit i) (f : x ⟶ y) : crossInv D (z ≫ z') f =
    right ((D.actRight y).obj z') (crossInv D z f) *
      left ((D.actRight x).obj z) (crossInv D z' f) := by
  refine (crossInv_comp_left D z z' f).trans ?_
  rw [← left_castEnd (D.unit_tensor x), ← right_castEnd (D.unit_tensor y)]
  rfl

/-- The inverse interchange of a left action. -/
theorem crossInv_actLeft_left (x' : D.hom l i) (f : x ⟶ y) :
    crossInv D ((D.actLeft x').obj z) f = tensorLeft D x' (crossInv D z f) := by
  rw [← mul_one (crossInv D _ f), ← map_one (tensorLeft D x'), ← cross_mul_crossInv D z f, map_mul,
    ← cross_actLeft, ← mul_assoc, crossInv_mul_cross, one_mul]

end

section

/-- A computation in a monoid. -/
private theorem mul_eq_mul_of_exchange {M : Type*} [Monoid M] {a b p p' q q' r r' s s' t u v : M}
    (hp : p' * p = 1) (hq : q * q' = 1) (h₁ : s * (t * q) = p * a * b) (h₂ : r * u = t * v)
    (h₃ : s * r = r' * s') : a * (b * (q' * v)) = p' * r' * s' * u := by
  calc
    a * (b * (q' * v)) = p' * p * (a * (b * (q' * v))) := by rw [hp, one_mul]
    _ = p' * (s * (t * q)) * (q' * v) := by rw [h₁]; simp only [mul_assoc]
    _ = p' * s * (t * (q * q' * v)) := by simp only [mul_assoc]
    _ = p' * (s * r) * u := by rw [hq, one_mul, ← h₂]; simp only [mul_assoc]
    _ = p' * r' * s' * u := by rw [h₃]; simp only [mul_assoc]

/-- A computation in a monoid. -/
private theorem mul_eq_mul_of_assoc {M : Type*} [Monoid M] {a b p q r r' s s' t t' u v v' w : M}
    (h₁ : b * p = q * r) (h₂ : s * r' = r * s') (h₃ : t * (u * v) = a * q * s)
    (h₄ : w * t' = v * v') {z : M} (h₅ : r' = v' * z) :
    a * b * (p * s') = t * (u * w * (t' * z)) :=
  calc
    a * b * (p * s') = a * (b * p) * s' := by simp only [mul_assoc]
    _ = a * q * (r * s') := by rw [h₁]; simp only [mul_assoc]
    _ = a * q * s * r' := by rw [← h₂]; simp only [mul_assoc]
    _ = t * u * (v * v') * z := by rw [← h₃, h₅]; simp only [mul_assoc]
    _ = t * (u * w * (t' * z)) := by rw [← h₄]; simp only [mul_assoc]

variable (c : D.CentralEnd)

/-- The half-braiding past a tensor product, in words. -/
theorem cell_half_tensor (x : D.hom i j) (y : D.hom j l) :
    cell (c.halfBraiding (D.tensor x y)).hom = tensorRight D y (cell (c.halfBraiding x).hom) *
      tensorLeft D x (cell (c.halfBraiding y).hom) :=
  (congrArg cell (c.tensor x y)).trans
    (CentralExtension.cell_tensorBraiding (fun x => c.halfBraiding x) x y)

/-- The half-braiding past the first factor of a tensor product. -/
def halfFirst (x : D.hom i j) (y : D.hom j l) : (D.actRight (D.tensor x y)).obj (c.app i) ≅
    ((D.left x).map y y).obj ((D.actRight y).obj (c.app j)) :=
  eqToIso (D.actRight_tensor x y _) ≪≫ ((D.right y).map x x).mapIso (c.halfBraiding x) ≪≫
    eqToIso (D.act_middle x y _)

/-- The half-braiding past the first factor, in words. -/
theorem cell_halfFirst (x : D.hom i j) (y : D.hom j l) : cell (halfFirst c x y).hom =
    tensorRight D y (cell (c.halfBraiding x).hom) := by
  rw [halfFirst, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, cell_comp, cell_comp,
    cell_eqToHom, cell_eqToHom, one_mul, mul_one, Functor.mapIso_hom, mapFun_cell]

variable {x : D.hom i j} {y : D.hom j l} {w : D.hom i l} (m : D.tensor x y ⟶ w)

/-- A central endomorphism passes a 1-morphism from a tensor product. -/
def passing : m ≫ (D.actRight w).obj (c.app i) ≅
    ((D.left x).map y y).obj ((D.actRight y).obj (c.app j)) ≫ m :=
  (D.swapRight (c.app i) m).symm ≪≫ whiskerRightIso (halfFirst c x y) m

/-- The passage, in words. -/
theorem cell_passing : cell (passing c m).hom = crossInv D (c.app i) m *
    right m (tensorRight D y (cell (c.halfBraiding x).hom)) := by
  rw [passing, Iso.trans_hom, cell_comp, Iso.symm_hom, cell_swapRight_inv, whiskerRightIso_hom,
    ← right_cell, cell_halfFirst]

/-- Half-braidings are natural, in words. -/
theorem left_half {x y : D.hom i j} (f : x ⟶ y) : left f (cell (c.halfBraiding y).hom) *
    cross D f (c.app j) = crossInv D (c.app i) f * right f (cell (c.halfBraiding x).hom) := by
  have h := CentralExtension.right_halfBraiding (fun x => c.halfBraiding x)
    (fun f => c.natural f) f
  have h' := congrArg (fun t => crossInv D (c.app i) f * t * cross D f (c.app j)) h
  simp only [mul_assoc, crossInv_mul_cross, mul_one] at h'
  rw [← mul_assoc (crossInv D _ _) (cross D _ _), crossInv_mul_cross, one_mul] at h'
  exact h'.symm

/-- The half-braiding past the target of a 1-morphism from a tensor product. -/
theorem left_half_passing : left m (cell (c.halfBraiding w).hom) * cross D m (c.app l) =
    cell (passing c m).hom * right m (tensorLeft D x (cell (c.halfBraiding y).hom)) := by
  rw [left_half, cell_passing, mul_assoc, ← map_mul]
  exact congrArg (fun t => crossInv D _ m * right m t) (cell_half_tensor c x y)

/-- The interchange with a 1-morphism carries passages to passages. -/
theorem left_cross_passing {y' : D.hom j l} {w' : D.hom i l} (m' : D.tensor x y' ⟶ w')
    {p : w ⟶ w'} {q : y ⟶ y'} (σ : m ≫ p ⟶ ((D.left x).map y y').obj q ≫ m') :
    left m (cross D (c.app i) p) * (right ((D.actRight w').obj (c.app i)) (cell σ) *
        left (((D.left x).map y y').obj q) (cell (passing c m').hom)) =
      right p (cell (passing c m).hom) *
        left (((D.left x).map y y).obj ((D.actRight y).obj (c.app j))) (cell σ) *
          right m' (tensorLeft D x (cross D (c.app j) q)) := by
  have h₁ := cross_unit_natural (c.app i) σ
  have h₂ := congrArg (right m') (cross_natural_left D (c.halfBraiding x).hom q)
  have h₃ := exchange (halfFirst c x y).hom σ
  have e₁ := congrArg (right p) (crossInv_mul_cross D (c.app i) m)
  have e₂ := congrArg (left (((D.left x).map y y').obj q)) (cross_mul_crossInv D (c.app i) m')
  rw [cross_unit_comp, cross_unit_comp] at h₁
  rw [cross_actLeft, cross_actRight] at h₂
  rw [cell_halfFirst, right_comp_apply, right_comp_apply] at h₃
  rw [cell_passing, cell_passing]
  simp only [map_mul, map_one, left_right_apply] at h₁ h₂ h₃ e₁ e₂ ⊢
  exact mul_eq_mul_of_exchange e₁ e₂ h₁ h₂ h₃

/-- Passages past the 1-morphisms of two products with three factors agree. -/
theorem left_passing_assoc {n : ι} {v : D.hom l n} {t : D.hom i l} {u : D.hom j n} {w : D.hom i n}
    (μ : D.tensor x y ⟶ t) (a : D.tensor t v ⟶ w) (b : D.tensor y v ⟶ u) (a' : D.tensor x u ⟶ w)
    {f : D.tensor (D.tensor x y) v ⟶ w} (hf : f ≍ ((D.left x).map _ _).obj b ≫ a')
    (α : ((D.right v).map _ _).obj μ ≫ a ⟶ f) :
    left (((D.right v).map _ _).obj μ) (cell (passing c a).hom) *
        (right a (cross D μ ((D.actRight v).obj (c.app l))) *
          left (((D.left x).map _ _).obj (((D.left y).map _ _).obj ((D.actRight v).obj (c.app l))))
            (cell α)) =
      right ((D.actRight w).obj (c.app i)) (cell α) *
        (left (((D.left x).map _ _).obj b) (cell (passing c a').hom) *
          right a' (tensorLeft D x (cell (passing c b).hom))) := by
  have ht := cell_half_tensor c x y
  have h₁ := congrArg (tensorRight D v) (left_half c μ)
  have h₂ := exchange (halfFirst c (D.tensor x y) v).hom α
  have h₃ := crossInv_unit_natural (c.app i) α
  have h₄ := crossInv_natural_left D (c.halfBraiding x).hom b
  have e : left (((D.left (D.tensor x y)).map v v).obj ((D.actRight v).obj (c.app l))) =
      left (((D.left x).map _ _).obj (((D.left y).map _ _).obj ((D.actRight v).obj (c.app l)))) :=
    (left_heq (D.tensor_assoc x y v).symm (D.tensor_assoc x y v).symm
      (heq_obj (D.tensor_assoc x y v).symm (D.tensor_assoc x y v).symm (D.left_tensor x y v v)
        ((D.actRight v).obj (c.app l)))).symm
  have e₁ : right f = right (((D.left x).map _ _).obj b ≫ a') :=
    right_heq (D.tensor_assoc x y v) rfl hf
  have e₂ : crossInv D (c.app i) f = crossInv D (c.app i) (((D.left x).map _ _).obj b ≫ a') := by
    have (P : D.hom i n) (h : D.tensor (D.tensor x y) v = P) (g : P ⟶ w) (hg : f ≍ g) :
        crossInv D (c.app i) f = crossInv D (c.app i) g := by
      subst h
      rw [eq_of_heq hg]
    exact this _ (D.tensor_assoc x y v) _ hf
  rw [crossInv_actLeft_left, crossInv_actRight_left] at h₄
  rw [e, e₁, cell_halfFirst] at h₂
  rw [e₂, crossInv_unit_comp, crossInv_unit_comp] at h₃
  rw [map_mul, map_mul, mapFun_left, mapFun_right, tensorRight_crossInv,
    ← cross_actRight_right] at h₁
  rw [cell_passing, cell_passing, cell_passing, map_mul, map_mul, map_mul, map_mul,
    left_right_apply, left_right_apply]
  refine mul_eq_mul_of_assoc ?_ h₂ h₃ ((map_mul (right a') _ _).symm.trans
    ((congrArg (right a') h₄).trans (map_mul _ _ _))) ?_
  · rw [← map_mul, right_comp_apply, ← map_mul]
    exact congrArg (right a) h₁
  · rw [ht, right_comp_apply, ← map_mul, map_mul, ← tensorRight_tensor, map_mul]
    refine congrArg (fun t => right a' (_ * t)) ?_
    rw [← tensorLeft_tensorRight, mapFun_cell (D.right v), mapFun_cell (D.left x), mapFun_right]

end

section

variable {x : D.hom i j} {y : D.hom j l} {w : D.hom i l} (m : D.tensor x y ⟶ w)

/-- Passages are natural in the central endomorphism. -/
theorem left_map_passing {c c' : D.CentralEnd} (f : c ⟶ c') :
    left m (tensorRight D w (cell (f.app i))) * cell (passing c' m).hom =
      cell (passing c m).hom * right m (tensorLeft D x (tensorRight D y (cell (f.app j)))) := by
  have h := congrArg cell (f.comm x)
  have h' := crossInv_natural_left D (f.app i) m
  rw [left_unit_obj, right_unit_obj] at h'
  rw [cell_comp, cell_comp, cell_actRight, cell_actLeft] at h
  rw [cell_passing, cell_passing, ← mul_assoc, h', mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    tensorRight_tensor, ← map_mul, h, map_mul, tensorLeft_tensorRight]

/-- The passage of a composite of central endomorphisms. -/
theorem cell_passing_comp (c c' : D.CentralEnd) : cell (passing (CentralEnd.comp c c') m).hom =
    right ((D.actRight w).obj (c'.app i)) (cell (passing c m).hom) *
      left (((D.left x).map y y).obj ((D.actRight y).obj (c.app j))) (cell (passing c' m).hom) := by
  have h₁ : crossInv D ((CentralEnd.comp c c').app i) m = _ :=
    crossInv_comp_unit (c.app i) (c'.app i) m
  have h₂ := exchange (halfFirst c x y).hom (D.swapRight (c'.app i) m).inv
  have h₃ : tensorRight D y (cell ((CentralEnd.comp c c').halfBraiding x).hom) =
      right ((D.actRight (D.tensor x y)).obj (c'.app i))
          (tensorRight D y (cell (c.halfBraiding x).hom)) *
        left (((D.left x).map y y).obj ((D.actRight y).obj (c.app j)))
          (tensorRight D y (cell (c'.halfBraiding x).hom)) := by
    refine (congrArg (tensorRight D y) (word_compBraiding c c' x)).trans ?_
    rw [map_mul, mapFun_left, mapFun_right, D.actRight_tensor, ← D.act_middle]
    rfl
  rw [cell_swapRight_inv, cell_halfFirst, right_comp_apply, right_comp_apply] at h₂
  rw [cell_passing, cell_passing, cell_passing, h₁, h₃, map_mul, map_mul, map_mul, left_right_apply,
    mul_assoc, mul_assoc, ← mul_assoc (right _ (right m _)), ← h₂, mul_assoc]

/-- The passage of the identity is trivial. -/
theorem cell_passing_unit : cell (passing (CentralEnd.unit D) m).hom = 1 := by
  have h : cell ((CentralEnd.unit D).halfBraiding x).hom = 1 :=
    cell_eqToHom (CentralEnd.actRight_id x)
  rw [cell_passing, h, map_one, map_one, mul_one]
  exact crossInv_id_left D _ m

end

end FurtherProofs.Cells
