import Canon.Lemmas.RingTheory.Nilpotent.ExpBijective
import Canon.Lemmas.RingTheory.RankOneIdempotent
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The obstruction cocycle of a line given by rank-one idempotents

Let a diagram of algebras carry at each vertex a rank-one idempotent, such that along every map
the one at the target absorbs the image of the one at the source modulo nilpotents: the lines of
the idempotents agree on the reduced algebras.  Comparing the projections along two maps and
along their composite gives a unit congruent to one, and its logarithm is a two-cocycle on the
diagram, the obstruction to connecting the lines along all maps.

## Main results

* `RankOne.exists_obstruction`: the cocycle.
* `RankOne.cocycle_comp_natTrans`: cocycles at two functors with a map between them differ by a
  coboundary.
* `RankOne.coboundary_square`: a coboundary along a commutative square of parallel pairs.
-/

universe w v u

open CategoryTheory IsNilpotent

noncomputable section

namespace RankOne

variable {k : Type u} [CommRing k] {I : Type w} [Category.{v} I] {B : I ⥤ CommAlgCat.{u} k}

/-- The image of a matrix in the reduced algebra. -/
abbrev reducedMatrix {A : Type*} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix (Fin 2) (Fin 2) (A ⧸ nilradical A) :=
  M.map (Ideal.Quotient.mk (nilradical A))

variable [Algebra ℚ k] {e : ∀ x, Matrix (Fin 2) (Fin 2) (B.obj x)}
  (ht : ∀ x, (e x).trace = 1) (hd : ∀ x, (e x).det = 0)
  (habs : ∀ {x y} (f : x ⟶ y),
    reducedMatrix (e y) * reducedMatrix ((e x).map (B.map f).hom) = reducedMatrix (e y))

include ht in
omit [Algebra ℚ k] hd habs in
/-- An absorbed product has trace congruent to one. -/
theorem isNilpotent_trace_sub_one {x : I} {M : Matrix (Fin 2) (Fin 2) (B.obj x)}
    (h : reducedMatrix M = reducedMatrix (e x)) : IsNilpotent (M.trace - 1) := by
  rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  have ha : ∀ N : Matrix (Fin 2) (Fin 2) (B.obj x),
      Ideal.Quotient.mk (nilradical (B.obj x)) N.trace = (reducedMatrix N).trace := fun N =>
    AddMonoidHom.map_trace (Ideal.Quotient.mk (nilradical (B.obj x))).toAddMonoidHom N
  rw [ha, h, ← ha, ht, map_one]

include ht hd habs in
/-- **The obstruction cocycle.** -/
theorem exists_obstruction :
    ∃ c : ∀ {x y z : I}, (x ⟶ y) → (y ⟶ z) → B.obj z,
      (∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z), IsNilpotent (c f g) ∧
        let _ : Algebra ℚ (B.obj z) := Algebra.compHom (B.obj z) (algebraMap ℚ k)
        exp (c f g) * (e z * (e x).map (B.map (f ≫ g)).hom).trace =
          (e z * (e y).map (B.map g).hom * (e x).map (B.map (f ≫ g)).hom).trace) ∧
      ∀ {x y z w : I} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        (B.map h).hom (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0 := by
  let alg : ∀ z, Algebra ℚ (B.obj z) := fun z => Algebra.compHom (B.obj z) (algebraMap ℚ k)
  have hone : ∀ {x z : I} (f : x ⟶ z), IsNilpotent ((e z * (e x).map (B.map f).hom).trace - 1) :=
    fun f => isNilpotent_trace_sub_one ht ((Matrix.map_mul).trans (habs f))
  have htwo : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z), IsNilpotent
      ((e z * (e y).map (B.map g).hom * (e x).map (B.map (f ≫ g)).hom).trace - 1) := fun f g =>
    isNilpotent_trace_sub_one ht <| by
      rw [reducedMatrix, Matrix.map_mul, Matrix.map_mul]
      exact (congrArg (· * _) (habs g)).trans (habs _)
  have hc : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z), ∃ c : B.obj z, IsNilpotent c ∧
      exp c * (e z * (e x).map (B.map (f ≫ g)).hom).trace =
        (e z * (e y).map (B.map g).hom * (e x).map (B.map (f ≫ g)).hom).trace := by
    intro x y z f g
    obtain ⟨a, ha, ha'⟩ := exists_exp_eq (hone (f ≫ g))
    obtain ⟨b, hb, hb'⟩ := exists_exp_eq (htwo f g)
    refine ⟨b - a, (Commute.all _ _).isNilpotent_sub hb ha, ?_⟩
    rw [← ha', ← exp_add_of_commute (Commute.all _ _) ((Commute.all _ _).isNilpotent_sub hb ha) ha,
      sub_add_cancel, hb']
  choose c hn hc using @hc
  refine ⟨@c, fun f g => ⟨hn f g, hc f g⟩, fun {x y z w} f g h => ?_⟩
  have hu : ∀ {a : B.obj w}, IsNilpotent (a - 1) → IsUnit a := fun {a} ha =>
    add_sub_cancel (1 : B.obj w) a ▸ ha.isUnit_one_add
  let E₁ := (e x).map (B.map (f ≫ g ≫ h)).hom
  let E₂ := (e y).map (B.map (g ≫ h)).hom
  let E₃ := (e z).map (B.map h).hom
  have htr : ∀ {p q : I} (φ : p ⟶ q), ((e p).map (B.map φ).hom).det = 0 := fun {p q} φ =>
    ((B.map φ).hom.toRingHom.map_det _).symm.trans
      ((congrArg (fun a => (B.map φ).hom a) (hd p)).trans (map_zero (B.map φ).hom))
  have hmap : ∀ {p q : I} (φ : p ⟶ q) (ψ : q ⟶ w) (M : Matrix (Fin 2) (Fin 2) (B.obj p)),
      (M.map (B.map φ).hom).map (B.map ψ).hom = M.map (B.map (φ ≫ ψ)).hom := fun φ ψ M => by
    ext i j
    simp
  -- the four equations
  have h₁ := congrArg (B.map h).hom (hc f g)
  rw [map_mul, show (B.map h).hom (exp (c f g)) = exp ((B.map h).hom (c f g)) from
    map_exp (hn f g) (B.map h).hom.toRingHom] at h₁
  have ht' : ∀ M : Matrix (Fin 2) (Fin 2) (B.obj z),
      (B.map h).hom M.trace = (M.map (B.map h).hom).trace := fun M =>
    AddMonoidHom.map_trace (B.map h).hom.toRingHom.toAddMonoidHom M
  simp only [ht', Matrix.map_mul, hmap, Category.assoc] at h₁
  have h₂ := hc f (g ≫ h)
  have h₃ := hc (f ≫ g) h
  have h₄ := hc g h
  simp only [Category.assoc] at h₃
  have n₁ := (hn f g).map (B.map h).hom
  refine exp_injOn (A := B.obj w)
    ((Commute.all _ _).isNilpotent_sub ((Commute.all _ _).isNilpotent_add
      ((Commute.all _ _).isNilpotent_sub n₁ (hn f (g ≫ h))) (hn (f ≫ g) h)) (hn g h))
    IsNilpotent.zero ?_
  have s₁ := Matrix.trace_mul_trace_eq (d := e w) (c := E₃) (b := E₂) (a := E₁)
    (htr _) (htr _)
  have s₂ := Matrix.trace_mul_trace_eq' (d := e w) (c := E₃) (b := E₂) (a := E₁)
    (htr _) (hd w)
  have hu₁ : IsUnit (E₃ * E₁).trace := hu (by
    have a := (hone (f ≫ g)).map (B.map h).hom
    rw [map_sub, map_one, ht', Matrix.map_mul, hmap, Category.assoc] at a
    exact a)
  have hp₁ : exp (((B.map h).hom (c f g)) + c (f ≫ g) h) * (e w * E₁).trace =
      (e w * E₃ * E₂ * E₁).trace := by
    refine hu₁.mul_left_cancel ?_
    rw [exp_add_of_commute (Commute.all _ _) n₁ (hn _ h), ← mul_assoc, ← mul_assoc,
      mul_comm (E₃ * E₁).trace, h₁, mul_assoc, h₃]
    exact s₁
  have hp₂ : exp (c f (g ≫ h) + c g h) * (e w * E₁).trace = (e w * E₃ * E₂ * E₁).trace := by
    refine (hu (hone (g ≫ h))).mul_left_cancel ?_
    rw [exp_add_of_commute (Commute.all _ _) (hn _ _) (hn g h)]
    calc (e w * E₂).trace * (exp (c f (g ≫ h)) * exp (c g h) * (e w * E₁).trace)
        = (exp (c g h) * (e w * E₂).trace) * (exp (c f (g ≫ h)) * (e w * E₁).trace) := by ring
      _ = (e w * E₃ * E₂).trace * (e w * E₂ * E₁).trace := congrArg₂ (· * ·) h₄ h₂
      _ = _ := s₂
  have hne : ((B.map h).hom (c f g) + c (f ≫ g) h) = c f (g ≫ h) + c g h :=
    exp_injOn ((Commute.all _ _).isNilpotent_add n₁ (hn _ _))
      ((Commute.all _ _).isNilpotent_add (hn _ _) (hn _ _))
      ((hu (hone (f ≫ g ≫ h))).mul_right_cancel (hp₁.trans hp₂.symm))
  rw [show (B.map h).hom (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0 by
    linear_combination hne]

omit [Algebra ℚ k] in
/-- **Cocycles at two functors with a map between them differ by a coboundary.** -/
theorem cocycle_comp_natTrans {c : ∀ {x y z : I}, (x ⟶ y) → (y ⟶ z) → B.obj z}
    (hc : ∀ {x y z w : I} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
      (B.map h).hom (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0)
    {J : Type*} [Category J] {S S' : J ⥤ I} (η : S ⟶ S') {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
    c (S'.map f) (S'.map g) - (B.map (η.app z)).hom (c (S.map f) (S.map g)) =
      (B.map (S'.map g)).hom (c (η.app x) (S'.map f) - c (S.map f) (η.app y)) -
        (c (η.app x) (S'.map (f ≫ g)) - c (S.map (f ≫ g)) (η.app z)) +
        (c (η.app y) (S'.map g) - c (S.map g) (η.app z)) := by
  have h₁ := hc (S.map f) (S.map g) (η.app z)
  have h₂ := hc (S.map f) (η.app y) (S'.map g)
  have h₃ := hc (η.app x) (S'.map f) (S'.map g)
  rw [η.naturality g, ← S.map_comp] at h₁
  rw [η.naturality f] at h₂
  rw [← S'.map_comp] at h₃
  rw [map_sub]
  linear_combination h₂ - h₁ - h₃

omit [Algebra ℚ k] in
/-- **A coboundary along a square of parallel pairs**: the differences of the values along the
pairs determine the difference of the two coboundaries. -/
theorem coboundary_square {c : ∀ {x y z : I}, (x ⟶ y) → (y ⟶ z) → B.obj z}
    {a : ∀ {x y : I}, (x ⟶ y) → B.obj y}
    (ha : ∀ {x y z : I} (f : x ⟶ y) (g : y ⟶ z),
      c f g = (B.map g).hom (a f) - a (f ≫ g) + a g)
    {x y x' y' : I} {i₁ i₂ : x ⟶ y} {r : x ⟶ x'} {h : y ⟶ y'} {j₁ j₂ : x' ⟶ y'}
    (e₁ : i₁ ≫ h = r ≫ j₁) (e₂ : i₂ ≫ h = r ≫ j₂) :
    (c i₂ h - c i₁ h) - (c r j₂ - c r j₁) =
      (B.map h).hom (a i₂ - a i₁) - ((B.map j₂).hom (a r) - (B.map j₁).hom (a r)) -
        (a j₂ - a j₁) := by
  rw [ha, ha, ha, ha, e₁, e₂, map_sub]
  ring

end RankOne

end
