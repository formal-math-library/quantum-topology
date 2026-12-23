/-
The chosen vectors of quantum `sl(2)` at the sixth root of unity and the unrolled quantum group.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.BentVertices
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepFusion
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.Models.FurtherTheory.ModifiedSixJ.SlTwo

/-!
# The chosen vectors and the unrolled quantum group

The published table of modified 6j-symbols at `q = exp (π i / 3)` is that of the modules `V_a` of
the unrolled quantum group, one for each complex number `a` that is not an integer. Its generator
`H` acts on `V_a` with the highest weight `a + 2`, so `V_a` and `V_(a+6)` are not isomorphic. Here
`H` is forgotten, but the vector of the indices `a, b, c` still spans the space of the morphisms
`𝟙 ⟶ V_a ⊗ (V_b ⊗ V_c)` of the unrolled quantum group.

## Main results

* `FurtherTheory.PublishedSixJ.exists_unrolled_iff`: the statement.
-/

open CategoryTheory MonoidalCategory TensorProduct PivotalCategoryB CGP
open QuantumGroup QuantumGroup.SemiRestricted QuantumGroup.SemiRestricted.WeightRep

noncomputable section

namespace FurtherTheory.PublishedSixJ

open UnrolledSl2 (rootQ WeightModuleB typicalModule)

/-- The space of the product of three modules `V_a`. -/
abbrev TripleSpace : Type := (Fin 3 → ℂ) ⊗[ℂ] ((Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ))

section Coordinates

variable {a b c : ℂ}

/-- A coefficient of a vector of `V_a`. -/
def coord (a : ℂ) (p : Fin 3) : (typical 3 a).obj.V →ₗ[ℂ] ℂ :=
  (LinearMap.proj p : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)

theorem coord_vec (a : ℂ) (p j : Fin 3) : coord a p (vec a j) = if j = p then 1 else 0 := by
  change (Pi.single j 1 : Fin 3 → ℂ) p = _
  simp [Pi.single_apply, eq_comm]

theorem coord_F (v : (typical 3 a).obj.V) :
    coord a 0 ((typical 3 a).obj.ρ (QuantumSlTwo.F _) v) = 0 ∧
      coord a 1 ((typical 3 a).obj.ρ (QuantumSlTwo.F _) v) = coord a 0 v ∧
        coord a 2 ((typical 3 a).obj.ρ (QuantumSlTwo.F _) v) = coord a 1 v := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec v
  simp [F_vec_zero, F_vec_one, F_vec_two, coord_vec]

theorem coord_E (v : (typical 3 a).obj.V) :
    coord a 0 ((typical 3 a).obj.ρ (QuantumSlTwo.E _) v) =
        (qBrace 3 (a + 2) / qBrace 3 1) * coord a 1 v ∧
      coord a 1 ((typical 3 a).obj.ρ (QuantumSlTwo.E _) v) =
        (qBrace 3 (a + 1) / qBrace 3 1) * coord a 2 v ∧
        coord a 2 ((typical 3 a).obj.ρ (QuantumSlTwo.E _) v) = 0 := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec v
  simp [E_vec_zero, E_vec_one, E_vec_two, coord_vec, mul_comm]

theorem coord_K (p : Fin 3) (v : (typical 3 a).obj.V) :
    coord a p ((typical 3 a).obj.ρ (QuantumSlTwo.K _) v) =
      qPow 3 (a + 2 - 2 * (p : ℕ)) * coord a p v := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec v
  fin_cases p <;> simp [K_vec, coord_vec, mul_comm]

theorem coord_Kinv (p : Fin 3) (v : (typical 3 a).obj.V) :
    coord a p ((typical 3 a).obj.ρ (QuantumSlTwo.Kinv _) v) =
      qPow 3 (-(a + 2 - 2 * (p : ℕ))) * coord a p v := by
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec v
  simp only [map_add, map_smul, Kinv_apply (K_vec a _), coord_vec]
  fin_cases p <;> simp [mul_comm]

theorem coord_H (p : Fin 3) (v : (typical 3 a).obj.V) :
    coord a p ((typicalModule 3 a).obj.ρ UnrolledSl2.H v) =
      (a + 2 - 2 * (p : ℕ)) * coord a p v := by
  have h : ∀ j, (typicalModule 3 a).obj.ρ UnrolledSl2.H (vec a j) =
      (a + 2 - 2 * (j : ℕ)) • vec a j := fun j => by
    rw [show a + 2 - 2 * ((j : ℕ) : ℂ) = a + (3 : ℕ) - 1 - 2 * (j : ℕ) by push_cast; ring]
    exact UnrolledSl2.highestWeightRep_H_single (n := 3) (UnrolledSl2.hwCoeff_cast_self 3 _) j
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec v
  have e : (typicalModule 3 a).obj.ρ UnrolledSl2.H (x • vec a 0 + y • vec a 1 + z • vec a 2) =
      x • (a + 2 - 2 * ((0 : Fin 3) : ℕ)) • vec a 0 +
        y • (a + 2 - 2 * ((1 : Fin 3) : ℕ)) • vec a 1 +
        z • (a + 2 - 2 * ((2 : Fin 3) : ℕ)) • vec a 2 := by
    rw [← h, ← h, ← h]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))) (map_smul _ _ _))
  rw [e]
  fin_cases p <;> simp [coord_vec, mul_comm]

/-- A coefficient of a vector of `V_a ⊗ (V_b ⊗ V_c)`. -/
def coord₃ (a b c : ℂ) (p q s : Fin 3) :
    (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c) : WeightRep 3).obj.V →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (coord a p)
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (coord b q) (coord c s))

theorem coord₃_tmul (p q s : Fin 3) (x : (typical 3 a).obj.V) (y : (typical 3 b).obj.V)
    (z : (typical 3 c).obj.V) :
    coord₃ a b c p q s (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = coord a p x * (coord b q y * coord c s z) :=
  rfl

/-- Linear forms that agree on products are equal. -/
theorem triple_ext {f g : (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c) : WeightRep 3).obj.V →ₗ[ℂ] ℂ}
    (h : ∀ x y z, f (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = g (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) : f = g := by
  refine TensorProduct.ext' fun x w => ?_
  have e : f ∘ₗ TensorProduct.mk ℂ (typical 3 a).obj.V
      (typical 3 b ⊗ typical 3 c : WeightRep 3).obj.V x =
      g ∘ₗ TensorProduct.mk ℂ (typical 3 a).obj.V
        (typical 3 b ⊗ typical 3 c : WeightRep 3).obj.V x := TensorProduct.ext' fun y z => h x y z
  exact LinearMap.congr_fun e w

/-- A vector without coefficients is zero. -/
theorem eq_zero_of_coord₃ (a b c : ℂ) {u : TripleSpace}
    (h : ∀ p q s, coord₃ a b c p q s u = 0) : u = 0 := by
  let B := Pi.basisFun ℂ (Fin 3)
  let BB : Module.Basis (Fin 3 × Fin 3 × Fin 3) ℂ TripleSpace := B.tensorProduct (B.tensorProduct B)
  refine BB.ext_elem fun ⟨p, q, s⟩ => ?_
  have h₁ : ∀ x y z : Fin 3 → ℂ, BB.repr (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) (p, q, s) = x p * (y q * z s) :=
    fun x y z => by
      simp [BB, B, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  have e : BB.coord (p, q, s) = coord₃ a b c p q s := triple_ext fun x y z => h₁ x y z
  exact (LinearMap.congr_fun e u).trans ((h p q s).trans (map_zero (BB.coord (p, q, s))).symm)

theorem coord₃_F (p q s : Fin 3) (x : (typical 3 a).obj.V) (y : (typical 3 b).obj.V)
    (z : (typical 3 c).obj.V) :
    coord₃ a b c p q s ((typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.F _)
        (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
      qPow 3 (-(a + 2 - 2 * (p : ℕ))) * coord a p x *
          (qPow 3 (-(b + 2 - 2 * (q : ℕ))) * coord b q y *
              coord c s ((typical 3 c).obj.ρ (QuantumSlTwo.F _) z) +
            coord b q ((typical 3 b).obj.ρ (QuantumSlTwo.F _) y) * coord c s z) +
        coord a p ((typical 3 a).obj.ρ (QuantumSlTwo.F _) x) * (coord b q y * coord c s z) := by
  rw [F_tmul, F_tmul, tmul_add, map_add, map_add, coord₃_tmul, coord₃_tmul, coord₃_tmul, coord_Kinv,
    coord_Kinv]
  ring

theorem coord₃_E (p q s : Fin 3) (x : (typical 3 a).obj.V) (y : (typical 3 b).obj.V)
    (z : (typical 3 c).obj.V) :
    coord₃ a b c p q s ((typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.E _)
        (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
      coord a p x * (coord b q y * coord c s ((typical 3 c).obj.ρ (QuantumSlTwo.E _) z) +
          coord b q ((typical 3 b).obj.ρ (QuantumSlTwo.E _) y) *
            (qPow 3 (c + 2 - 2 * (s : ℕ)) * coord c s z)) +
        coord a p ((typical 3 a).obj.ρ (QuantumSlTwo.E _) x) *
          (qPow 3 (b + 2 - 2 * (q : ℕ)) * coord b q y *
            (qPow 3 (c + 2 - 2 * (s : ℕ)) * coord c s z)) := by
  rw [E_tmul, E_tmul, K_tmul, tmul_add, map_add, map_add, coord₃_tmul, coord₃_tmul, coord₃_tmul,
    coord_K, coord_K]
  ring

/-- The coefficients of an invariant vector near the highest and the lowest weight are zero. -/
theorem coord₃_eq_zero (ha : ∀ z : ℤ, a ≠ z) (hb : ∀ z : ℤ, b ≠ z) (hc : ∀ z : ℤ, c ≠ z)
    {u : (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c) : WeightRep 3).obj.V}
    (hE : (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.E _) u = 0)
    (hF : (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.F _) u = 0)
    (p q s : Fin 3) (h : (p : ℕ) + q + s ≤ 1 ∨ 5 ≤ (p : ℕ) + q + s) :
    coord₃ a b c p q s u = 0 := by
  have low {p q s p' q' s' : Fin 3} (m : ℂ) (hm : m ≠ 0)
      (e : ∀ x y z, coord₃ a b c p' q' s' ((typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ
        (QuantumSlTwo.F _) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
          m * (coord a p x * (coord b q y * coord c s z))) : coord₃ a b c p q s u = 0 := by
    have e' : coord₃ a b c p' q' s' ∘ₗ (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ
        (QuantumSlTwo.F _) = m • coord₃ a b c p q s := triple_ext e
    have h := LinearMap.congr_fun e' u
    rw [LinearMap.comp_apply, hF, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hm
  have high {p q s p' q' s' : Fin 3} (m : ℂ) (hm : m ≠ 0)
      (e : ∀ x y z, coord₃ a b c p' q' s' ((typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ
        (QuantumSlTwo.E _) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z))) =
          m * (coord a p x * (coord b q y * coord c s z))) : coord₃ a b c p q s u = 0 := by
    have e' : coord₃ a b c p' q' s' ∘ₗ (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ
        (QuantumSlTwo.E _) = m • coord₃ a b c p q s := triple_ext e
    have h := LinearMap.congr_fun e' u
    rw [LinearMap.comp_apply, hE, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hm
  have q0 : ∀ x, qPow 3 x ≠ 0 := QPow.ne_zero 3
  have k1 : ∀ {x : ℂ}, (∀ z : ℤ, x ≠ z) → qBrace 3 (x + 1) / qBrace 3 1 ≠ 0 := fun hx =>
    div_ne_zero (by exact_mod_cast qBrace_add_ne_zero hx 1) qBrace_three_one_ne_zero
  have k2 : ∀ {x : ℂ}, (∀ z : ℤ, x ≠ z) → qBrace 3 (x + 2) / qBrace 3 1 ≠ 0 := fun hx =>
    div_ne_zero (by exact_mod_cast qBrace_add_ne_zero hx 2) qBrace_three_one_ne_zero
  have c000 : coord₃ a b c 0 0 0 u = 0 := low (p' := 1) (q' := 0) (s' := 0) 1 one_ne_zero
    fun x y z => by rw [coord₃_F, (coord_F x).2.1, (coord_F y).1, (coord_F z).1]; ring
  have c100 : coord₃ a b c 1 0 0 u = 0 := low (p' := 2) (q' := 0) (s' := 0) 1 one_ne_zero
    fun x y z => by rw [coord₃_F, (coord_F x).2.2, (coord_F y).1, (coord_F z).1]; ring
  have c010 : coord₃ a b c 0 1 0 u = 0 := low (p' := 0) (q' := 2) (s' := 0) _
    (q0 (-(a + 2 - 2 * ((0 : Fin 3) : ℕ))))
    fun x y z => by rw [coord₃_F, (coord_F x).1, (coord_F y).2.2, (coord_F z).1]; ring
  have c001 : coord₃ a b c 0 0 1 u = 0 := low (p' := 0) (q' := 0) (s' := 2) _
    (mul_ne_zero (q0 (-(a + 2 - 2 * ((0 : Fin 3) : ℕ))))
      (q0 (-(b + 2 - 2 * ((0 : Fin 3) : ℕ)))))
    fun x y z => by rw [coord₃_F, (coord_F x).1, (coord_F y).1, (coord_F z).2.2]; ring
  have c222 : coord₃ a b c 2 2 2 u = 0 := high (p' := 1) (q' := 2) (s' := 2) _
    (mul_ne_zero (k1 ha) (mul_ne_zero (q0 (b + 2 - 2 * ((2 : Fin 3) : ℕ)))
      (q0 (c + 2 - 2 * ((2 : Fin 3) : ℕ)))))
    fun x y z => by rw [coord₃_E, (coord_E x).2.1, (coord_E y).2.2, (coord_E z).2.2]; ring
  have c122 : coord₃ a b c 1 2 2 u = 0 := high (p' := 0) (q' := 2) (s' := 2) _
    (mul_ne_zero (k2 ha) (mul_ne_zero (q0 (b + 2 - 2 * ((2 : Fin 3) : ℕ)))
      (q0 (c + 2 - 2 * ((2 : Fin 3) : ℕ)))))
    fun x y z => by rw [coord₃_E, (coord_E x).1, (coord_E y).2.2, (coord_E z).2.2]; ring
  have c212 : coord₃ a b c 2 1 2 u = 0 := high (p' := 2) (q' := 0) (s' := 2) _
    (mul_ne_zero (k2 hb) (q0 (c + 2 - 2 * ((2 : Fin 3) : ℕ))))
    fun x y z => by rw [coord₃_E, (coord_E x).2.2, (coord_E y).1, (coord_E z).2.2]; ring
  have c221 : coord₃ a b c 2 2 1 u = 0 := high (p' := 2) (q' := 2) (s' := 0) _ (k2 hc)
    fun x y z => by rw [coord₃_E, (coord_E x).2.2, (coord_E y).2.2, (coord_E z).1]; ring
  fin_cases p <;> fin_cases q <;> fin_cases s <;> first | assumption | (exfalso; simp at h)

/-- The coefficients of `K u`. -/
theorem coord₃_K (p q s : Fin 3)
    (u : (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c) : WeightRep 3).obj.V) :
    coord₃ a b c p q s ((typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.K _) u) =
      qPow 3 (a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ))) * coord₃ a b c p q s u := by
  have e : coord₃ a b c p q s ∘ₗ
      (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ (QuantumSlTwo.K _) =
      qPow 3 (a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ))) • coord₃ a b c p q s :=
    triple_ext fun x y z => by
      rw [LinearMap.comp_apply, K_tmul, K_tmul, coord₃_tmul, coord_K, coord_K, coord_K,
        LinearMap.smul_apply, coord₃_tmul, smul_eq_mul,
        show a + b + c + 6 - 2 * (((p : ℕ) : ℂ) + ((q : ℕ) : ℂ) + ((s : ℕ) : ℂ)) =
          (a + 2 - 2 * (p : ℕ)) + ((b + 2 - 2 * (q : ℕ)) + (c + 2 - 2 * (s : ℕ))) by ring,
        ← qPow_mul_qPow, ← qPow_mul_qPow]
      ring
  exact LinearMap.congr_fun e u

/-- The generator `H` on a product of two modules of the unrolled quantum group. -/
theorem H_tmul {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : UnrolledSl2 ℂ (rootQ 3) →ₐ[ℂ] Module.End ℂ V)
    (σ : UnrolledSl2 ℂ (rootQ 3) →ₐ[ℂ] Module.End ℂ W) (v : V) (w : W) :
    Hopf.tensorRep ρ σ UnrolledSl2.H (v ⊗ₜ[ℂ] w) =
      ρ UnrolledSl2.H v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] σ UnrolledSl2.H w := by
  simp [Hopf.tensorRep_apply, Module.endTensorEndAlgHom_apply]

/-- The generator `H` on the product of three modules. -/
def weightOp (a b c : ℂ) : TripleSpace →ₗ[ℂ] TripleSpace :=
  (typicalModule 3 a ⊗ (typicalModule 3 b ⊗ typicalModule 3 c)).obj.ρ UnrolledSl2.H

/-- The coefficients of `H u`. -/
theorem coord₃_weightOp (p q s : Fin 3) (u : TripleSpace) :
    coord₃ a b c p q s (weightOp a b c u) =
      (a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ))) * coord₃ a b c p q s u := by
  have hT : ∀ x y z : Fin 3 → ℂ, weightOp a b c (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      (typicalModule 3 a).obj.ρ UnrolledSl2.H x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) +
        (x ⊗ₜ[ℂ] ((typicalModule 3 b).obj.ρ UnrolledSl2.H y ⊗ₜ[ℂ] z) +
          x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] (typicalModule 3 c).obj.ρ UnrolledSl2.H z)) := fun x y z =>
    (H_tmul (typicalModule 3 a).obj.ρ (Hopf.tensorRep (typicalModule 3 b).obj.ρ
      (typicalModule 3 c).obj.ρ) x (y ⊗ₜ[ℂ] z)).trans (congrArg (_ + ·) ((congrArg (x ⊗ₜ[ℂ] ·)
        (H_tmul (typicalModule 3 b).obj.ρ (typicalModule 3 c).obj.ρ y z)).trans
          (tmul_add x _ _)))
  let φ : TripleSpace →ₗ[ℂ] ℂ := coord₃ a b c p q s
  have e : φ ∘ₗ weightOp a b c =
      (a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ)) : ℂ) • φ :=
    triple_ext (a := a) (b := b) (c := c) fun x y z => by
      refine (congrArg φ (hT x y z)).trans ?_
      refine (map_add φ _ _).trans ((congrArg₂ (· + ·) (coord₃_tmul p q s _ y z)
        ((map_add φ _ _).trans (congrArg₂ (· + ·) (coord₃_tmul p q s x _ z)
          (coord₃_tmul p q s x y _)))).trans ?_)
      rw [coord_H p x, coord_H q y, coord_H s z]
      refine Eq.trans ?_ (congrArg ((a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ)) : ℂ) * ·)
        (coord₃_tmul p q s x y z).symm)
      ring
  exact LinearMap.congr_fun e u

/-- For the sums `-2`, `0` and `2` invariant vectors have weight zero. -/
theorem weightOp_eq_zero (h : a + b + c = -2 ∨ a + b + c = 0 ∨ a + b + c = 2) {u : TripleSpace}
    (hK : ∀ p q s : Fin 3, qPow 3 (a + b + c + 6 - 2 * ((p : ℕ) + (q : ℕ) + (s : ℕ))) *
      coord₃ a b c p q s u = coord₃ a b c p q s u)
    (van : ∀ p q s : Fin 3, (p : ℕ) + q + s ≤ 1 ∨ 5 ≤ (p : ℕ) + q + s → coord₃ a b c p q s u = 0) :
    weightOp a b c u = 0 := by
  refine eq_zero_of_coord₃ a b c fun p q s => ?_
  rw [coord₃_weightOp]
  by_cases ht : (p : ℕ) + q + s ≤ 1 ∨ 5 ≤ (p : ℕ) + q + s
  · rw [van p q s ht, mul_zero]
  by_cases h0 : coord₃ a b c p q s u = 0
  · rw [h0, mul_zero]
  have h1 := mul_right_cancel₀ h0 ((hK p q s).trans (one_mul _).symm)
  have hq : ∀ n : ℤ, qPow 3 (2 * (n : ℂ)) = 1 → (3 : ℤ) ∣ n := fun n hn => by
    have h0 : qBrace 3 (n : ℂ) = 0 := by
      rw [qBrace, sub_eq_zero, ← mul_left_inj' (QPow.ne_zero 3 (n : ℂ)), qPow_neg_mul_qPow,
        qPow_mul_qPow, ← two_mul, hn]
    obtain ⟨m, hm⟩ := (QBrace.eq_zero_iff three_ne_zero _).1 h0
    exact ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
  obtain ⟨e, he, he'⟩ : ∃ e : ℤ, a + b + c = 2 * e ∧ (e = -1 ∨ e = 0 ∨ e = 1) := by
    rcases h with h | h | h
    · exact ⟨-1, by rw [h]; norm_num, .inl rfl⟩
    · exact ⟨0, by rw [h]; norm_num, .inr (.inl rfl)⟩
    · exact ⟨1, by rw [h]; norm_num, .inr (.inr rfl)⟩
  have hd := hq (e + 3 - ((p : ℕ) + (q : ℕ) + (s : ℕ) : ℕ)) (by
    rw [← h1, he]
    congr 1
    push_cast
    ring)
  have h2 : e + 3 - ((p : ℕ) + (q : ℕ) + (s : ℕ) : ℕ) = 0 := by omega
  have h3 : (e : ℂ) + 3 - (((p : ℕ) : ℂ) + ((q : ℕ) : ℂ) + ((s : ℕ) : ℂ)) = 0 := by
    exact_mod_cast h2
  rw [he]
  linear_combination (2 * coord₃ a b c p q s u) * h3

/-- For other sums no invariant vector has weight zero. -/
theorem eq_zero_of_weightOp (h : ¬(a + b + c = -2 ∨ a + b + c = 0 ∨ a + b + c = 2))
    {u : TripleSpace} (hH : weightOp a b c u = 0)
    (van : ∀ p q s : Fin 3, (p : ℕ) + q + s ≤ 1 ∨ 5 ≤ (p : ℕ) + q + s → coord₃ a b c p q s u = 0) :
    u = 0 := by
  refine eq_zero_of_coord₃ a b c fun p q s => ?_
  by_cases ht : (p : ℕ) + q + s ≤ 1 ∨ 5 ≤ (p : ℕ) + q + s
  · exact van p q s ht
  have h0 := coord₃_weightOp (a := a) (b := b) (c := c) p q s u
  rw [hH] at h0
  refine (mul_eq_zero.1 (h0.symm.trans (map_zero (coord₃ a b c p q s)))).resolve_left
    fun h1 => h ?_
  obtain ⟨t, ht'⟩ : ∃ t : ℕ, t = (p : ℕ) + q + s := ⟨_, rfl⟩
  have h2 : a + b + c = 2 * (t : ℂ) - 6 := by
    rw [ht']
    push_cast
    linear_combination h1
  rw [h2]
  obtain rfl | rfl | rfl : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · exact .inl (by norm_num)
  · exact .inr (.inl (by norm_num))
  · exact .inr (.inr (by norm_num))

end Coordinates

/-- An isomorphism of the last factor cancels. -/
theorem comp_hom_inv {C : Type*} [Category C] [MonoidalCategory C] {X A B D D' : C}
    (x : X ⟶ A ⊗ (B ⊗ D)) (w : D ≅ D') :
    (x ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ w.hom))) ≫ (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ w.inv)) = x := by
  simp

variable {a b c : NonInteger}

/-- For the sums `-2`, `0` and `2` every vector is a multiple of the chosen one. -/
theorem exists_eq_smul_slTwoVec
    (h : a.1 + b.1 + c.1 = -2 ∨ a.1 + b.1 + c.1 = 0 ∨ a.1 + b.1 + c.1 = 2)
    (x : 𝟙_ (WeightRep 3) ⟶ weightModule a ⊗ (weightModule b ⊗ weightModule c)) :
    ∃ t : ℂ, x = t • slTwoVec a b c := by
  obtain ⟨s, hs⟩ := exists_split a.1 b.1 (dualIndex c).1
  let w := slTwoData.w c (dualIndex c) rfl
  have hc : c.1 + (dualIndex c).1 = 0 := add_dualIndex rfl
  have hv := slTwoVec_eq rfl hs
  have hs0 : s ≠ 0 := by
    have := (slTwoVec_ne_zero_iff a b c).2 h
    rwa [hv, Pivotal.ofSplit_comp_ne_zero_iff] at this
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (dualIndex c).1 = a.1 + b.1 + (3 : ℕ) - 1 + 2 * k := by
    rcases h with h | h | h
    · exact ⟨0, by push_cast; linear_combination hc - h⟩
    · exact ⟨-1, by push_cast; linear_combination hc - h⟩
    · exact ⟨-2, by push_cast; linear_combination hc - h⟩
  have h1 := finrank_hom_typical_tensor (r := 3) b.2
    (fun n hn => (dualIndex c).2 (n + 2 + 2 * k) (by rw [hk, hn]; push_cast; ring)) k hk
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' s hs0).1 h1 (Pivotal.splitLast
    (weightModule (dualIndex c)) (x ≫ (𝟙 (weightModule a) ⊗ₘ (𝟙 (weightModule b) ⊗ₘ w.hom))))
  have hx : x ≫ (𝟙 (weightModule a) ⊗ₘ (𝟙 (weightModule b) ⊗ₘ w.hom)) =
      t • Pivotal.ofSplit ((weightModule (dualIndex c))ᘁ : WeightRep 3) s := by
    refine (SpineCalculus.bijective_splitLast (weightModule (dualIndex c))).1 (ht.symm.trans ?_)
    exact ((SpineCalculus.splitLastLinearMap (k := ℂ) (weightModule (dualIndex c))).map_smul t
      _).trans (congrArg (t • ·) (Pivotal.splitLast_ofSplit _ s)) |>.symm
  refine ⟨t, (comp_hom_inv x w).symm.trans ?_⟩
  rw [hx, Linear.smul_comp, hv]

/-- The action on the product is that of the unrolled quantum group. -/
theorem triple_rho (a b c : ℂ) (g : QuantumSlTwo (rootQ 3)) :
    (typical 3 a ⊗ (typical 3 b ⊗ typical 3 c)).obj.ρ g =
      (typicalModule 3 a ⊗ (typicalModule 3 b ⊗ typicalModule 3 c)).obj.ρ
        (toUnrolled (rootQ 3) g) := by
  have e₁ : (typical 3 b ⊗ typical 3 c).obj.ρ =
      (typicalModule 3 b ⊗ typicalModule 3 c).obj.ρ.comp (toUnrolled (rootQ 3)) :=
    AlgHom.ext fun g => typical_tensor_rho b c g
  change Hopf.tensorRep (typical 3 a).obj.ρ (typical 3 b ⊗ typical 3 c).obj.ρ g = _
  rw [e₁]
  exact AlgHom.congr_fun (tensorRep_comp_toUnrolled
    (Δ := Bialgebra.comulAlgHom ℂ (QuantumSlTwo (rootQ 3))) (typicalModule 3 a).obj.ρ
    (typicalModule 3 b ⊗ typicalModule 3 c).obj.ρ (QuantumSlTwo.comul_E _)
    (QuantumSlTwo.comul_F _) (QuantumSlTwo.comul_K _)) g

/-- The value of a vector is invariant. -/
theorem rho_vector (x : 𝟙_ (WeightRep 3) ⟶ weightModule a ⊗ (weightModule b ⊗ weightModule c))
    (g : QuantumSlTwo (rootQ 3)) :
    (weightModule a ⊗ (weightModule b ⊗ weightModule c)).obj.ρ g (x.hom.1 (1 : ℂ)) =
      Coalgebra.counit (R := ℂ) g • x.hom.1 (1 : ℂ) := by
  refine (map_rho x g (1 : ℂ)).symm.trans ?_
  have e : (𝟙_ (WeightRep 3)).obj.ρ g (1 : ℂ) = Coalgebra.counit (R := ℂ) g • (1 : ℂ) := by
    change Hopf.trivialRep ℂ (QuantumSlTwo (rootQ 3)) g 1 = _
    simp
  exact (congrArg x.hom.1 e).trans (map_smul x.hom.1 _ _)

/-- A vector is a morphism of modules of the unrolled quantum group when `H` kills its value. -/
theorem exists_unrolled_iff_weightOp
    (x : 𝟙_ (WeightRep 3) ⟶ weightModule a ⊗ (weightModule b ⊗ weightModule c)) :
    (∃ y : 𝟙_ (WeightModuleB 3) ⟶
        typicalModule 3 a.1 ⊗ (typicalModule 3 b.1 ⊗ typicalModule 3 c.1),
      ∀ z : ℂ, (y.hom.1 z : TripleSpace) = x.hom.1 z) ↔
        weightOp a.1 b.1 c.1 (x.hom.1 (1 : ℂ)) = 0 := by
  let u : TripleSpace := x.hom.1 (1 : ℂ)
  have hx : ∀ z : ℂ, (x.hom.1 z : TripleSpace) = z • u := fun z =>
    (congrArg x.hom.1 (mul_one z).symm).trans (map_smul x.hom.1 z (1 : ℂ))
  constructor
  · rintro ⟨y, hy⟩
    have h := LinearMap.congr_fun (y.hom.2 UnrolledSl2.H) (1 : ℂ)
    have e : (𝟙_ (WeightModuleB 3)).obj.ρ UnrolledSl2.H (1 : ℂ) = (0 : ℂ) := by
      change Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 3)) UnrolledSl2.H 1 = _
      simp
    refine (congrArg (weightOp a.1 b.1 c.1) (hy 1).symm).trans (h.symm.trans ?_)
    exact (congrArg y.hom.1 e).trans (map_zero y.hom.1)
  · intro hH
    let f : ℂ →ₗ[ℂ] TripleSpace := LinearMap.toSpanSingleton ℂ TripleSpace u
    obtain ⟨g1, g2, g3, -⟩ := toUnrolled_generators (q := rootQ 3)
    let ρ : UnrolledSl2 ℂ (rootQ 3) →ₐ[ℂ] Module.End ℂ TripleSpace :=
      (typicalModule 3 a.1 ⊗ (typicalModule 3 b.1 ⊗ typicalModule 3 c.1)).obj.ρ
    have comm : ∀ (g : UnrolledSl2 ℂ (rootQ 3)) (m : ℂ),
        Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 3)) g 1 = m → ρ g u = m • u →
          f ∘ₗ Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 3)) g = ρ g ∘ₗ f := fun g m h₁ h₂ => by
      refine LinearMap.ext_ring ?_
      change Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 3)) g 1 • u = ρ g ((1 : ℂ) • u)
      rw [h₁, one_smul, h₂]
    have act : ∀ (g : QuantumSlTwo (rootQ 3)) {g' m}, toUnrolled (rootQ 3) g = g' →
        Coalgebra.counit (R := ℂ) g = m → ρ g' u = m • u := fun g {g' m} hg hm =>
      hg ▸ hm ▸ (LinearMap.congr_fun (triple_rho a.1 b.1 c.1 g) u).symm.trans (rho_vector x g)
    have hf : Hopf.IsRepHom (Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 3))) ρ f :=
      UnrolledSl2.isRepHom_of_generators_of_K
        (comm _ 0 (by simp) (act (QuantumSlTwo.E _) g1 (by simp)))
        (comm _ 0 (by simp) (act (QuantumSlTwo.F _) g2 (by simp)))
        (comm _ 1 (by simp) (act (QuantumSlTwo.K _) g3 (by simp)))
        (comm _ 0 (by simp) (hH.trans (zero_smul ℂ u).symm))
    exact ⟨ObjectProperty.homMk ⟨f, hf⟩, fun z => (hx z).symm⟩

/-- **The vectors are those of the unrolled quantum group**: a vector is a morphism of modules of
the unrolled quantum group from the trivial module to `V_a ⊗ (V_b ⊗ V_c)` exactly when it is a
multiple of the chosen one. -/
theorem exists_unrolled_iff
    (x : 𝟙_ (WeightRep 3) ⟶ weightModule a ⊗ (weightModule b ⊗ weightModule c)) :
    (∃ y : 𝟙_ (WeightModuleB 3) ⟶
        typicalModule 3 a.1 ⊗ (typicalModule 3 b.1 ⊗ typicalModule 3 c.1),
      ∀ z : ℂ, (y.hom.1 z : TripleSpace) = x.hom.1 z) ↔ ∃ t : ℂ, x = t • slTwoVec a b c := by
  rw [exists_unrolled_iff_weightOp]
  have hE := (rho_vector x (QuantumSlTwo.E _)).trans
    ((congrArg (· • x.hom.1 (1 : ℂ)) (by simp : _ = (0 : ℂ))).trans (zero_smul ℂ _))
  have hF := (rho_vector x (QuantumSlTwo.F _)).trans
    ((congrArg (· • x.hom.1 (1 : ℂ)) (by simp : _ = (0 : ℂ))).trans (zero_smul ℂ _))
  have hK := (rho_vector x (QuantumSlTwo.K _)).trans
    ((congrArg (· • x.hom.1 (1 : ℂ)) (by simp : _ = (1 : ℂ))).trans (one_smul ℂ _))
  have van := coord₃_eq_zero a.2 b.2 c.2 hE hF
  by_cases h : a.1 + b.1 + c.1 = -2 ∨ a.1 + b.1 + c.1 = 0 ∨ a.1 + b.1 + c.1 = 2
  · exact iff_of_true (weightOp_eq_zero h (fun p q s => (coord₃_K p q s _).symm.trans
      (congrArg (coord₃ a.1 b.1 c.1 p q s) hK)) van) (exists_eq_smul_slTwoVec h x)
  · have hv : slTwoVec a b c = 0 := not_not.1 fun h' => h ((slTwoVec_ne_zero_iff a b c).1 h')
    constructor
    · intro hH
      have hu := eq_zero_of_weightOp h hH van
      refine ⟨0, ?_⟩
      rw [zero_smul]
      refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_))
      exact hu
    · rintro ⟨t, rfl⟩
      rw [hv, smul_zero]
      exact map_zero (weightOp a.1 b.1 c.1)

end FurtherTheory.PublishedSixJ

end
