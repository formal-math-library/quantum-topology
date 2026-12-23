import Canon.LieSuper.DirectSum
import Canon.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Duflo.Functorial
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# The symmetric algebra of two copies of a Lie superalgebra

`LieSuper.Duflo.Sym g` is the symmetric algebra `S(g)`, the enveloping algebra of the abelian
Lie superalgebra on the super vector space of `g`, and `Sym₂ g` is `S(g × g)`.  The projections
`proj g i`, the sum `addMap g` and the inclusions `incl g i` are the algebra maps induced by the
corresponding linear maps.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The Lie superalgebra `g × g`, on the module `Fin 2 → L`. -/
abbrev double : LieSuperalgebraB k (Fin 2 → L) :=
  LieSuperalgebraB.pi fun _ : Fin 2 => g

/-- The abelian Lie superalgebra on the super vector space of `g`, whose enveloping algebra is
`S(g)`. -/
abbrev ab : LieSuperalgebraB k L :=
  LieSuperalgebraB.abelian g.part g.isCompl

omit [CharZero k] in
/-- The bracket of the abelian Lie superalgebra is zero. -/
theorem ab_bracket : (ab g).bracket = 0 :=
  rfl

/-- The algebra `S(g)`, as the enveloping algebra of the abelian Lie superalgebra on `g`. -/
abbrev Sym : Type _ :=
  UniversalEnveloping (ab g)

/-- The algebra `S(g × g)`. -/
abbrev Sym₂ : Type _ :=
  UniversalEnveloping (ab (double g))

/-- The `i`-th coordinate `(Fin 2 → L) → L`. -/
abbrev coord (i : Fin 2) : (Fin 2 → L) →ₗ[k] L :=
  LinearMap.proj (R := k) (φ := fun _ : Fin 2 => L) i

/-- The algebra map `S(g × g) → S(g)` induced by the `i`-th projection. -/
noncomputable def proj (i : Fin 2) : Sym₂ g →ₐ[k] Sym g :=
  UniversalEnveloping.map (ab (double g)) (ab g) (coord i)
    (fun _ _ hx => hx i (Set.mem_univ i)) (fun _ _ => rfl)

/-- The algebra map `S(g × g) → S(g)` induced by the sum `(x, y) ↦ x + y`. -/
noncomputable def addMap : Sym₂ g →ₐ[k] Sym g :=
  UniversalEnveloping.map (ab (double g)) (ab g) (coord 0 + coord 1)
    (fun j x hx => by
      have h0 : x 0 ∈ g.part j := hx 0 (Set.mem_univ 0)
      have h1 : x 1 ∈ g.part j := hx 1 (Set.mem_univ 1)
      exact Submodule.add_mem (g.part j) h0 h1)
    (fun _ _ => map_zero (coord (k := k) (L := L) 0 + coord 1))

/-- The algebra map `S(g) → S(g × g)` induced by the inclusion of the `i`-th factor. -/
noncomputable def incl (i : Fin 2) : Sym g →ₐ[k] Sym₂ g :=
  UniversalEnveloping.map (ab g) (ab (double g)) (LinearMap.single k (fun _ : Fin 2 => L) i)
    (fun j x hx l _ => by
      have hx' : x ∈ g.part j := hx
      by_cases h : l = i
      · subst h
        simpa using hx'
      · have h0 : (LinearMap.single k (fun _ : Fin 2 => L) i) x l = 0 := by
          simp [Pi.single_eq_of_ne h]
        rw [h0]
        exact Submodule.zero_mem (g.part j))
    (fun _ _ => map_zero (LinearMap.single k (fun _ : Fin 2 => L) i))

variable {A : Type*} [Ring A] [Algebra k A]

omit [CharZero k] in
/-- The inclusion of a factor on the elements of `g`. -/
theorem incl_ι (i : Fin 2) (x : L) :
    incl g i (ι (ab g) x) = ι (ab (double g)) ((LinearMap.single k (fun _ : Fin 2 => L) i) x) :=
  map_ι _ _ _ x

omit [CharZero k] in
/-- The projection onto a factor on the elements of `g × g`. -/
theorem proj_ι (i : Fin 2) (x : Fin 2 → L) : proj g i (ι (ab (double g)) x) = ι (ab g) (x i) :=
  map_ι _ _ _ x

omit [CharZero k] in
/-- The sum map on the elements of `g × g`. -/
theorem addMap_ι (x : Fin 2 → L) : addMap g (ι (ab (double g)) x) = ι (ab g) (x 0 + x 1) :=
  map_ι _ _ _ x

omit [CharZero k] in
/-- The inclusion of a factor commutes with the coproducts. -/
theorem comul_incl (i : Fin 2) (a : Sym g) :
    comul (ab (double g)) (incl g i a) =
      TensorProduct.map (incl g i).toLinearMap (incl g i).toLinearMap (comul (ab g) a) :=
  comul_map _ _ _ a

omit [CharZero k] in
/-- The inclusion of a factor commutes with the projections onto the elements of degree one. -/
theorem linearPart_incl (i : Fin 2) (a : Sym g) :
    linearPart (ab (double g)) (ab_bracket (double g)) (incl g i a) =
      (LinearMap.single k (fun _ : Fin 2 => L) i) (linearPart (ab g) (ab_bracket g) a) :=
  linearPart_map _ _ _ (ab_bracket g) (ab_bracket (double g)) a

omit [CharZero k] in
/-- The inclusion of a factor preserves the parts. -/
theorem single_mem_part (i : Fin 2) {j : ZMod 2} {x : L} (hx : x ∈ g.part j) :
    (LinearMap.single k (fun _ : Fin 2 => L) i) x ∈ (ab (double g)).part j := by
  intro l _
  by_cases h : l = i
  · subst h
    simpa using hx
  · have h0 : (LinearMap.single k (fun _ : Fin 2 => L) i) x l = 0 := by
      simp [Pi.single_eq_of_ne h]
    rw [h0]
    exact Submodule.zero_mem (g.part j)

omit [CharZero k] in
/-- The projection onto a factor after the inclusion of the same factor is the identity. -/
theorem proj_incl_self (i : Fin 2) (a : Sym g) : proj g i (incl g i a) = a := by
  have h : (proj g i).comp (incl g i) = AlgHom.id k (Sym g) := by
    ext x
    simp [incl_ι, proj_ι]
  exact DFunLike.congr_fun h a

omit [CharZero k] in
/-- The projection onto a factor after the inclusion of the other factor is the counit. -/
theorem proj_incl_of_ne {i j : Fin 2} (h : i ≠ j) (a : Sym g) :
    proj g i (incl g j a) = algebraMap k (Sym g) (counit (ab g) a) := by
  have h' : (proj g i).comp (incl g j) = (Algebra.ofId k (Sym g)).comp (counit (ab g)) := by
    ext x
    simp [incl_ι, proj_ι, counit_ι, Pi.single_eq_of_ne h]
  exact DFunLike.congr_fun h' a

omit [CharZero k] in
/-- The sum map after the inclusion of a factor is the identity. -/
theorem addMap_incl (i : Fin 2) (a : Sym g) : addMap g (incl g i a) = a := by
  have h : (addMap g).comp (incl g i) = AlgHom.id k (Sym g) := by
    ext x
    fin_cases i <;> simp [incl_ι, addMap_ι]
  exact DFunLike.congr_fun h a

omit [CharZero k] in
/-- The two projections applied to the coproduct of `i₁ a * i₂ b` give `a ⊗ b`. -/
theorem map_proj_comul_incl_mul_incl (a b : Sym g) :
    TensorProduct.map (proj g 0).toLinearMap (proj g 1).toLinearMap
      (comul (ab (double g)) (incl g 0 a * incl g 1 b)) = TensorProduct.tmul k a b := by
  induction a using induction_left_of_mem_part with
  | one =>
    have h0 : (proj g 0).toLinearMap ∘ₗ (incl g 1).toLinearMap =
        Algebra.linearMap k (Sym g) ∘ₗ (counit (ab g)).toLinearMap := by
      ext u
      exact proj_incl_of_ne g (by decide) u
    have h1 : (proj g 1).toLinearMap ∘ₗ (incl g 1).toLinearMap = LinearMap.id := by
      ext u
      exact proj_incl_self g 1 u
    have h2 : TensorProduct.map (Algebra.linearMap k (Sym g) ∘ₗ (counit (ab g)).toLinearMap)
        (LinearMap.id : Sym g →ₗ[k] Sym g) =
        TensorProduct.map (Algebra.linearMap k (Sym g)) LinearMap.id ∘ₗ
          (counit (ab g)).toLinearMap.rTensor (Sym g) := by
      rw [LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [map_one, one_mul, comul_incl, ← LinearMap.comp_apply, ← TensorProduct.map_comp, h0, h1, h2,
      LinearMap.comp_apply, rTensor_counit_comul, TensorProduct.map_tmul,
      Algebra.linearMap_apply, map_one, LinearMap.id_apply]
  | add u v hu hv => rw [map_add, add_mul, map_add, map_add, hu, hv, TensorProduct.add_tmul]
  | smul r u hu =>
    rw [map_smul, smul_mul_assoc, map_smul, map_smul, hu, TensorProduct.smul_tmul']
  | ι_mul j x hx u hu =>
    have hy : (LinearMap.single k (fun _ : Fin 2 => L) 0) x ∈ (ab (double g)).part j :=
      single_mem_part g 0 hx
    have e : incl g 0 (ι (ab g) x) =
        ι (ab (double g)) ((LinearMap.single k (fun _ : Fin 2 => L) 0) x) :=
      incl_ι g 0 x
    have p0 : proj g 0 (ι (ab (double g)) ((LinearMap.single k (fun _ : Fin 2 => L) 0) x)) =
        ι (ab g) x := by
      rw [← e, proj_incl_self]
    have p1 : proj g 1 (ι (ab (double g)) ((LinearMap.single k (fun _ : Fin 2 => L) 0) x)) =
        0 := by
      rw [← e, proj_incl_of_ne g (by decide), counit_ι, map_zero]
    have key : ∀ t : TensorProduct k (Sym₂ g) (Sym₂ g),
        TensorProduct.map (proj g 0).toLinearMap (proj g 1).toLinearMap
          (TensorProduct.map (LinearMap.mulLeft k (ι (ab (double g))
              ((LinearMap.single k (fun _ : Fin 2 => L) 0) x))) LinearMap.id t +
            TensorProduct.map ((parityHom (ab (double g))).toLinearMap ^ j.val)
              (LinearMap.mulLeft k (ι (ab (double g))
                ((LinearMap.single k (fun _ : Fin 2 => L) 0) x))) t) =
          TensorProduct.map (LinearMap.mulLeft k (ι (ab g) x)) LinearMap.id
            (TensorProduct.map (proj g 0).toLinearMap (proj g 1).toLinearMap t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | tmul c d =>
        simp only [TensorProduct.map_tmul, map_add, LinearMap.mulLeft_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply, map_mul, p0, p1, zero_mul, TensorProduct.tmul_zero,
          add_zero]
      | add t t' ht ht' =>
        simp only [map_add] at ht ht' ⊢
        rw [add_add_add_comm, ht, ht']
    rw [map_mul (incl g 0) (ι (ab g) x) u, mul_assoc, e, comul_ι_mul hy, key, hu,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply]

omit [CharZero k] in
/-- The convolution of `f ∘ p₀` and `f' ∘ p₁` on a product `i₀ a * i₁ b` is `f a * f' b`. -/
theorem mul_comp_proj_apply_incl_mul_incl (f f' : Sym g →ₗ[k] A)
    (a b : Sym g) :
    (WithConv.toConv (f ∘ₗ (proj g 0).toLinearMap : Sym₂ g →ₗ[k] A) *
        WithConv.toConv (f' ∘ₗ (proj g 1).toLinearMap : Sym₂ g →ₗ[k] A)).ofConv
        (incl g 0 a * incl g 1 b) =
      f a * f' b := by
  change LinearMap.mul' k A (TensorProduct.map (f ∘ₗ (proj g 0).toLinearMap)
    (f' ∘ₗ (proj g 1).toLinearMap) (comul (ab (double g)) (incl g 0 a * incl g 1 b))) = _
  rw [TensorProduct.map_comp, LinearMap.comp_apply, map_proj_comul_incl_mul_incl,
    TensorProduct.map_tmul, LinearMap.mul'_apply]

omit [CharZero k] in
/-- The sum map sends `i₀ a * i₁ b` to `a * b`. -/
theorem addMap_incl_mul_incl (a b : Sym g) :
    addMap g (incl g 0 a * incl g 1 b) = a * b := by
  rw [map_mul, addMap_incl, addMap_incl]

omit [CharZero k] in
/-- The bracket of `g × g` with an element of one factor lies in that factor. -/
theorem double_bracket_single (z : Fin 2 → L) (i : Fin 2) (w : L) :
    (double g).bracket z ((LinearMap.single k (fun _ : Fin 2 => L) i) w) =
      (LinearMap.single k (fun _ : Fin 2 => L) i) (g.bracket (z i) w) := by
  funext l
  change g.bracket (z l) ((Pi.single i w : Fin 2 → L) l) =
    (Pi.single i (g.bracket (z i) w) : Fin 2 → L) l
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- The inclusion of a factor intertwines the adjoint actions. -/
theorem adjointAction_incl (z : Fin 2 → L) (i : Fin 2) (a : Sym g) :
    adjointAction (double g) z (incl g i a) = incl g i (adjointAction g (z i) a) := by
  change LinearMap.mul' k (Sym₂ g) (TensorProduct.map
      (ι (ab (double g)) ∘ₗ (double g).bracket z ∘ₗ
        linearPart (ab (double g)) (ab_bracket (double g)))
      LinearMap.id (comul (ab (double g)) (incl g i a))) =
    incl g i (LinearMap.mul' k (Sym g) (TensorProduct.map
      (ι (ab g) ∘ₗ g.bracket (z i) ∘ₗ linearPart (ab g) (ab_bracket g)) LinearMap.id
      (comul (ab g) a)))
  rw [comul_incl]
  generalize comul (ab g) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c d =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, map_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      linearPart_incl, double_bracket_single, incl_ι]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- The inclusion of a factor sends invariants to invariants. -/
theorem incl_mem_symmetricInvariants (i : Fin 2) {a : Sym g} (ha : a ∈ symmetricInvariants g) :
    incl g i a ∈ symmetricInvariants (double g) := by
  refine (mem_symmetricInvariants_iff _).2 fun z => ?_
  rw [adjointAction_incl, (mem_symmetricInvariants_iff a).1 ha, map_zero]

/-- The product `i₀ a * i₁ b` of two invariants of `S(g)` is an invariant of `S(g × g)`. -/
theorem incl_mul_incl_mem_symmetricInvariants {a b : Sym g}
    (ha : a ∈ symmetricInvariants g) (hb : b ∈ symmetricInvariants g) :
    incl g 0 a * incl g 1 b ∈ symmetricInvariants (double g) :=
  mul_mem_symmetricInvariants (incl_mem_symmetricInvariants g 0 ha)
    (incl_mem_symmetricInvariants g 1 hb)

end Duflo

end LieSuper
