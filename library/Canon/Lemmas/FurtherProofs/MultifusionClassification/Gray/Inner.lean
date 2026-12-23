import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# Inner automorphisms of linear Gray categories

Let `g i` be a strictly invertible endomorphism of every object `i` of a linear Gray category.  Then
`x ↦ g i ⊗ x ⊗ (g j)⁻¹` is a strict automorphism.

## Main definitions

* `FurtherProofs.GrayCategories.Gauge D`: families of strictly invertible endomorphisms.
* `FurtherProofs.GrayCategories.Gauge.inner`: their inner automorphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type}

/-- A family of strictly invertible endomorphisms of the objects of a linear Gray category. -/
@[ext]
structure Gauge (D : LinearGrayCat.{w, u} k ι) where
  /-- The endomorphisms. -/
  obj (i : ι) : D.hom i i
  /-- Their inverses. -/
  inv (i : ι) : D.hom i i
  obj_inv (i : ι) : D.tensor (obj i) (inv i) = D.unit i
  inv_obj (i : ι) : D.tensor (inv i) (obj i) = D.unit i

theorem cell_interchange_congr {D : LinearGrayCat.{w, u} k ι} {i j l : ι} {a a' : D.hom i j}
    (f : a ⟶ a') {b b' c c' : D.hom j l} {g : b ⟶ b'} {h : c ⟶ c'} (e : arr g = arr h) :
    cell (D.interchange f g).hom = cell (D.interchange f h).hom := by
  obtain ⟨rfl, rfl, e, -⟩ := cell_eq_iff.1 e
  rw [eq_of_heq e]

namespace Gauge

variable {D : LinearGrayCat.{w, u} k ι} (g : Gauge D) {i j l : ι}

theorem inv_obj_tensor (x : D.hom i j) :
    D.tensor (g.inv i) (D.tensor (g.obj i) x) = x := by
  rw [← D.tensor_assoc, g.inv_obj, D.unit_tensor]

theorem obj_tensor (a : D.hom i j) (b : D.hom j l) :
    D.tensor (D.tensor (g.obj i) (D.tensor a b)) (g.inv l) =
      D.tensor (D.tensor (D.tensor (g.obj i) a) (g.inv j))
        (D.tensor (D.tensor (g.obj j) b) (g.inv l)) := by
  simp only [D.tensor_assoc, g.inv_obj_tensor]

/-- The inner automorphism `x ↦ g i ⊗ x ⊗ (g j)⁻¹`. -/
def inner : D ⟶ D where
  obj i j x := D.tensor (D.tensor (g.obj i) x) (g.inv j)
  fn i j := (D.left (g.obj i)).comp (D.right (g.inv j))
  obj_unit i := by rw [D.tensor_unit, g.obj_inv]
  obj_tensor := g.obj_tensor
  fn_left {i j l} a x y := heq_functor (g.obj_tensor a x) (g.obj_tensor a y) fun α => by
    change cell (((D.right (g.inv l)).map _ _).map (((D.left (g.obj i)).map _ _).map
      (((D.left a).map x y).map α))) =
        cell (((D.left (D.tensor (D.tensor (g.obj i) a) (g.inv j))).map _ _).map
          (((D.right (g.inv l)).map _ _).map (((D.left (g.obj j)).map x y).map α)))
    have h : D.tensor (D.tensor (D.tensor (g.obj i) a) (g.inv j)) (g.obj j) =
        D.tensor (g.obj i) a := by
      rw [D.tensor_assoc, g.inv_obj, D.tensor_unit]
    rw [cell_left_right, cell_map_congr (D.right (g.inv l)) (cell_left_tensor D (g.obj i) a α),
      cell_map_congr (D.right (g.inv l)) (cell_left_tensor D _ (g.obj j) α), h]
  fn_right {i j l} b x y := heq_functor (g.obj_tensor x b) (g.obj_tensor y b) fun α => by
    change cell (((D.right (g.inv l)).map _ _).map (((D.left (g.obj i)).map _ _).map
      (((D.right b).map x y).map α))) =
        cell (((D.right (D.tensor (D.tensor (g.obj j) b) (g.inv l))).map _ _).map
          (((D.right (g.inv j)).map _ _).map (((D.left (g.obj i)).map x y).map α)))
    have h : D.tensor (g.inv j) (D.tensor (D.tensor (g.obj j) b) (g.inv l)) =
        D.tensor b (g.inv l) := by
      rw [D.tensor_assoc, g.inv_obj_tensor]
    rw [cell_map_congr (D.right (g.inv l)) (cell_left_right D (g.obj i) b α), cell_right_tensor,
      cell_right_tensor, h]
  fn_interchange {i j l a a' b b'} p q := by
    refine (cell_eq_iff.1 (?_ : cell _ = cell _)).2.2.2.2
    change cell (((D.right (g.inv l)).map _ _).map (((D.left (g.obj i)).map _ _).map
      (D.interchange p q).hom)) = cell (D.interchange
        (((D.right (g.inv j)).map _ _).obj (((D.left (g.obj i)).map _ _).obj p))
        (((D.right (g.inv l)).map _ _).obj (((D.left (g.obj j)).map _ _).obj q))).hom
    rw [cell_map_congr (D.right (g.inv l)) (cell_left_interchange D (g.obj i) p q),
      cell_right_interchange, cell_middle_interchange]
    refine cell_interchange_congr _ ?_
    have h := cell_left_tensor D (g.inv j) (g.obj j) (𝟙 q)
    rw [g.inv_obj] at h
    have h' := cell_map_congr (D.right (g.inv l)) (h.trans
      (cell_functor (D.unit_tensor b) (D.unit_tensor b') (D.left_unit b b') (𝟙 q)))
    simp only [CategoryTheory.Functor.map_id] at h'
    rw [arr_left_right]
    exact h'.symm

variable (D) in
/-- The units. -/
protected def one : Gauge D where
  obj := D.unit
  inv := D.unit
  obj_inv _ := D.unit_tensor _
  inv_obj _ := D.unit_tensor _

theorem inner_one : (Gauge.one D).inner = 𝟙 D := functor_ext fun {i j x y _ _} α => by
  refine (cell_map_congr (D.right (D.unit j)) (cell_functor (D.unit_tensor x) (D.unit_tensor y)
    (D.left_unit x y) α)).trans ?_
  exact cell_functor (D.tensor_unit x) (D.tensor_unit y) (D.right_unit x y) α

/-- The products of two families. -/
protected def mul (g h : Gauge D) : Gauge D where
  obj i := D.tensor (g.obj i) (h.obj i)
  inv i := D.tensor (h.inv i) (g.inv i)
  obj_inv i := by
    rw [D.tensor_assoc, ← D.tensor_assoc (h.obj i), h.obj_inv, D.unit_tensor, g.obj_inv]
  inv_obj i := by rw [D.tensor_assoc, g.inv_obj_tensor, h.inv_obj]

theorem inner_mul (h : Gauge D) : (g.mul h).inner = h.inner ≫ g.inner :=
  functor_ext fun {i j _ _ _ _} α => by
    refine (cell_right_tensor D _ _ _).symm.trans (cell_map_congr (D.right (g.inv j)) ?_)
    refine Eq.trans ?_ (cell_left_right D _ _ _).symm
    exact cell_map_congr (D.right (h.inv j)) (cell_left_tensor D _ _ α).symm

section

variable {κ : ∀ i, D.hom i i} (h : ∀ i, D.tensor (κ i) (κ i) = D.unit i)

/-- The powers of endomorphisms of order two. -/
def power (p : ι → ZMod 2) : Gauge D where
  obj i := if p i = 0 then D.unit i else κ i
  inv i := if p i = 0 then D.unit i else κ i
  obj_inv i := by
    split
    exacts [D.unit_tensor _, h i]
  inv_obj i := by
    split
    exacts [D.unit_tensor _, h i]

theorem power_zero : power h 0 = Gauge.one D :=
  Gauge.ext (by simp [power, Gauge.one]) (by simp [power, Gauge.one])

theorem power_one : (power h 1).obj = κ := by
  simp [power, (by decide : (1 : ZMod 2) ≠ 0)]

theorem power_add (p q : ι → ZMod 2) : power h (p + q) = (power h p).mul (power h q) := by
  have e (a b : ZMod 2) (i : ι) : (if a + b = 0 then D.unit i else κ i) =
      D.tensor (if a = 0 then D.unit i else κ i) (if b = 0 then D.unit i else κ i) := by
    fin_cases a <;> fin_cases b
    · exact (D.unit_tensor _).symm
    · exact (D.unit_tensor _).symm
    · exact (D.tensor_unit _).symm
    · exact (h i).symm
  refine Gauge.ext (funext fun i => e _ _ i) (funext fun i => ?_)
  rw [add_comm]
  exact e _ _ i

end

/-- The image of a family under a strict functor. -/
def map {E : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ E) : Gauge E where
  obj i := Φ.obj i i (g.obj i)
  inv i := Φ.obj i i (g.inv i)
  obj_inv i := by rw [← Φ.obj_tensor, g.obj_inv, Φ.obj_unit]
  inv_obj i := by rw [← Φ.obj_tensor, g.inv_obj, Φ.obj_unit]

theorem inner_comp {E : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ E) :
    g.inner ≫ Φ = Φ ≫ (g.map Φ).inner := functor_ext fun {i j _ _ _ _} α => by
  refine (cell_fn_right Φ _ _).trans ?_
  exact cell_map_congr (E.right _) (cell_fn_left Φ _ α)

theorem map_power {E : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ E) {κ : ∀ i, D.hom i i}
    (h : ∀ i, D.tensor (κ i) (κ i) = D.unit i) {κ' : ∀ i, E.hom i i}
    (h' : ∀ i, E.tensor (κ' i) (κ' i) = E.unit i) (e : ∀ i, Φ.obj i i (κ i) = κ' i)
    (p : ι → ZMod 2) : (power h p).map Φ = power h' p := by
  have e (i : ι) : Φ.obj i i (if p i = 0 then D.unit i else κ i) =
      if p i = 0 then E.unit i else κ' i := by
    split
    exacts [Φ.obj_unit i, e i]
  exact Gauge.ext (funext e) (funext e)

end Gauge

end FurtherProofs.GrayCategories
