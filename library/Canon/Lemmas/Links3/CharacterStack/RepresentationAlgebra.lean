import Canon.Published3.CharacterStack.RepresentationAlgebra

/-!
# Functions on the representation scheme

The functions on the representation scheme of a group `Γ` in an affine group scheme `G = Spec H`
have values at all homomorphisms from `Γ` to the points of `G`, and are determined by these values.

## Main statements

* `Published3.CharacterStack.RepAlgebra.eval`: the value at a homomorphism.
* `Published3.CharacterStack.RepAlgebra.ext_eval`: the values determine the function.
* `Published3.CharacterStack.RepAlgebra.algHom_ext`: maps of algebras are determined by the
  coordinates.
-/

noncomputable section

namespace Published3.CharacterStack.RepAlgebra

open AffineGroup

universe u v w

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {Γ : Type w} [Group Γ]

/-- Maps of algebras that agree on the coordinates are equal. -/
theorem algHom_ext {S : Type*} [CommRing S] [Algebra k S] {f f' : RepAlgebra k H Γ →ₐ[k] S}
    (h : ∀ γ x, f (coord γ x) = f' (coord γ x)) : f = f' :=
  Ideal.Quotient.algHom_ext (I := repIdeal k H Γ) k (MvPolynomial.algHom_ext fun x => h x.1 x.2)

variable {R : Type (max u v w)} [CommRing R] [Algebra k R]

/-- The value of a function on the representation scheme at a homomorphism. -/
def eval (ρ : Γ →* Points k H R) : RepAlgebra k H Γ →ₐ[k] R :=
  Ideal.Quotient.liftₐ (repIdeal k H Γ) (MvPolynomial.aeval fun x : Γ × H => (ρ x.1).hom x.2)
    fun p hp => by
      simp only [repIdeal, Ideal.mem_iInf] at hp
      exact hp R _ _ ρ

/-- The value of a coordinate. -/
theorem eval_coord (ρ : Γ →* Points k H R) (γ : Γ) (h : H) : eval ρ (coord γ h) = (ρ γ).hom h :=
  MvPolynomial.aeval_X _ _

/-- Functions with the same values at all homomorphisms are equal. -/
theorem ext_eval {a b : RepAlgebra k H Γ} (h : ∀ (R : Type (max u v w)) [CommRing R] [Algebra k R]
    (ρ : Γ →* Points k H R), eval ρ a = eval ρ b) : a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := repIdeal k H Γ) a
  obtain ⟨p', rfl⟩ := Ideal.Quotient.mk_surjective (I := repIdeal k H Γ) b
  refine Ideal.Quotient.eq.2 ?_
  simp only [repIdeal, Ideal.mem_iInf]
  intro R _ _ ρ
  exact RingHom.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (h R ρ)))

/-- The coordinates at an element of the group form a map of algebras. -/
def coordHom (γ : Γ) : H →ₐ[k] RepAlgebra k H Γ where
  toFun := coord γ
  map_one' := ext_eval fun R _ _ ρ => by simp [eval_coord]
  map_mul' h h' := ext_eval fun R _ _ ρ => by simp [eval_coord]
  map_zero' := ext_eval fun R _ _ ρ => by simp [eval_coord]
  map_add' h h' := ext_eval fun R _ _ ρ => by simp [eval_coord]
  commutes' c := ext_eval fun R _ _ ρ => by simp [eval_coord]

/-- The homomorphism at which the functions are evaluated is the image of the coordinates. -/
theorem map_eval_coordHom (ρ : Γ →* Points k H R) (γ : Γ) :
    Points.map (eval ρ) (Points.of (coordHom γ)) = ρ γ :=
  Points.ext fun h => eval_coord ρ γ h

/-- The coordinates are multiplicative in the element of the group. -/
theorem of_coordHom_mul (γ δ : Γ) : Points.of (coordHom (k := k) (H := H) (γ * δ)) =
    Points.of (coordHom γ) * Points.of (coordHom δ) := by
  refine Points.ext fun h => ext_eval fun R _ _ ρ => ?_
  have h1 := map_mul (Points.map (eval ρ)) (Points.of (coordHom γ)) (Points.of (coordHom δ))
  rw [map_eval_coordHom, map_eval_coordHom, ← map_mul, ← map_eval_coordHom ρ (γ * δ)] at h1
  exact congrArg (fun g => Points.hom g h) h1.symm

end Published3.CharacterStack.RepAlgebra
