/-
Interchange lemmas for the operators of the further generators of Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.CalcSwapSigma

/-!
# Interchange of the generators `ψ`, `φ`, `χ` with the other generators

The lemmas `KacMoody.sw_K₁_K₂_g` of `Canon.Lemmas.KacMoody.CalcSwap` for the operators
`KacMoody.Zpsi`, `KacMoody.Zphi`, `KacMoody.Zchi` of the further generators of Rouquier's
2-Kac–Moody algebra against dots, crossings, units, counits and sideways crossings: the
instances that the proofs use.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- Interchange: a generator `ψ` and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_psi_dot_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i₁ j₁ ((1, i₂) :: v) (Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v f) =
      Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v (Zpsi a ur i₁ j₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_psi i₁ j₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a generator `ψ` and, on its right next to it, a power of a dot
    can be applied in either
order. -/
theorem sw_psi_dots_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i₁ j₁ ((1, i₂) :: v) ((Zdot a ((-1, j₁) :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ((1, i₁) :: (-1, j₁) :: ur) i₂ v ^ m₂) (Zpsi a ur i₁ j₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_psi_dot_0 a ur i₁ j₁ i₂ v g) m₂ f

/-- Interchange: a generator `φ` and, on its right next to it, a dot can be applied in either
order. -/
theorem sw_phi_dot_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ ((1, i₂) :: v) (Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zdot a ur i₂ v (Zphi a ur i₁ n₁ ((1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_phi i₁ n₁) (isGenFam_dot i₂) a ur [] v f

/-- Interchange: a generator `φ` and, on its right next to it, a unit can be applied in either
order. -/
theorem sw_phi_unit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ v (Zunit a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zunit a ur i₂ v (Zphi a ur i₁ n₁ ((-1, i₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_phi i₁ n₁) (isGenFam_unit i₂) a ur [] v f

/-- Interchange: a generator `φ` and, on its right next to it, a counit can be applied in either
order. -/
theorem sw_phi_counit_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ ((1, i₂) :: (-1, i₂) :: v) (Zcounit a ((-1, i₁) :: (1, i₁) :: ur) i₂ v f) =
      Zcounit a ur i₂ v (Zphi a ur i₁ n₁ v f) :=
  Zgen_exch (isGenFam_phi i₁ n₁) (isGenFam_counit i₂) a ur [] v f

/-- Interchange: a generator `φ` and, on its right next to it, a power of a dot
    can be applied in either
order. -/
theorem sw_phi_dots_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ : I) (m₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ ((1, i₂) :: v) ((Zdot a ((-1, i₁) :: (1, i₁) :: ur) i₂ v ^ m₂) f) =
      (Zdot a ur i₂ v ^ m₂) (Zphi a ur i₁ n₁ ((1, i₂) :: v) f) :=
  pow_apply_comm_right (fun g => sw_phi_dot_0 a ur i₁ n₁ i₂ v g) m₂ f

/-- Interchange: a dot and, on its right next to it, a generator `φ` can be applied in either
order. -/
theorem sw_dot_phi_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zdot a ur i₁ v (Zphi a ((1, i₁) :: ur) i₂ n₂ v f) =
      Zphi a ((1, i₁) :: ur) i₂ n₂ v (Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_phi i₂ n₂) a ur [] v f

/-- Interchange: a power of a dot and, on its right next to it, a generator `φ`
    can be applied in either
order. -/
theorem sw_dots_phi_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    (Zdot a ur i₁ v ^ m₁) (Zphi a ((1, i₁) :: ur) i₂ n₂ v f) =
      Zphi a ((1, i₁) :: ur) i₂ n₂ v ((Zdot a ur i₁ ((1, i₂) :: (-1, i₂) :: v) ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_phi_0 a ur i₁ i₂ n₂ v g) m₁ f

/-- Interchange: a dot and, on its right next to it, a generator `χ` can be applied in either
order. -/
theorem sw_dot_chi_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (Zchi a ((1, i₁) :: ur) i₂ n₂ v f) =
      Zchi a ((1, i₁) :: ur) i₂ n₂ v (Zdot a ur i₁ v f) :=
  Zgen_exch (isGenFam_dot i₁) (isGenFam_chi i₂ n₂) a ur [] v f

/-- Interchange: a unit and, on its right next to it, a generator `χ` can be applied in either
order. -/
theorem sw_unit_chi_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (Zchi a ((1, i₁) :: (-1, i₁) :: ur) i₂ n₂ v f) =
      Zchi a ur i₂ n₂ v (Zunit a ur i₁ v f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_chi i₂ n₂) a ur [] v f

/-- Interchange: a counit and, on its right next to it, a generator `χ` can be applied in either
order. -/
theorem sw_counit_chi_0 (a : X) (ur : List (Letter I)) (i₁ i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zcounit a ur i₁ ((-1, i₂) :: (1, i₂) :: v) (Zchi a ur i₂ n₂ v f) =
      Zchi a ((-1, i₁) :: (1, i₁) :: ur) i₂ n₂ v (Zcounit a ur i₁ v f) :=
  Zgen_exch (isGenFam_counit i₁) (isGenFam_chi i₂ n₂) a ur [] v f

/-- Interchange: a power of a dot and, on its right next to it, a generator `χ`
    can be applied in either
order. -/
theorem sw_dots_chi_0 (a : X) (ur : List (Letter I)) (i₁ : I) (m₁ : ℕ) (i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    (Zdot a ur i₁ ((-1, i₂) :: (1, i₂) :: v) ^ m₁) (Zchi a ((1, i₁) :: ur) i₂ n₂ v f) =
      Zchi a ((1, i₁) :: ur) i₂ n₂ v ((Zdot a ur i₁ v ^ m₁) f) :=
  pow_apply_comm_left (fun g => sw_dot_chi_0 a ur i₁ i₂ n₂ v g) m₁ f

/-- Interchange: a generator `φ` and, on its right behind one letter, a crossing
    can be applied in either
order. -/
theorem sw_phi_cross_1 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (p : Letter I) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ (p :: (1, i₂) :: (1, j₂) :: v) (Zcross a (p :: (-1, i₁) ::
        (1, i₁) :: ur) i₂ j₂ v f) =
      Zcross a (p :: ur) i₂ j₂ v (Zphi a ur i₁ n₁ (p :: (1, j₂) :: (1, i₂) :: v) f) :=
  Zgen_exch (isGenFam_phi i₁ n₁) (isGenFam_cross i₂ j₂) a ur [p] v f

/-- Interchange: a crossing and, on its right behind one letter, a generator `χ`
    can be applied in either
order. -/
theorem sw_cross_chi_1 (a : X) (ur : List (Letter I)) (i₁ j₁ : I) (p : Letter I) (i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zcross a ur i₁ j₁ (p :: (-1, i₂) :: (1, i₂) :: v) (Zchi a (p :: (1, i₁) ::
        (1, j₁) :: ur) i₂ n₂ v f) =
      Zchi a (p :: (1, j₁) :: (1, i₁) :: ur) i₂ n₂ v (Zcross a ur i₁ j₁ (p :: v) f) :=
  Zgen_exch (isGenFam_cross i₁ j₁) (isGenFam_chi i₂ n₂) a ur [p] v f

/-- Interchange: a generator `φ` and, on its right behind two letters, a counit
    can be applied in either
order. -/
theorem sw_phi_counit_2 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (p q : Letter I) (i₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ (p :: q :: (1, i₂) :: (-1, i₂) :: v) (Zcounit a (q :: p :: (-1, i₁) ::
        (1, i₁) :: ur) i₂ v f) =
      Zcounit a (q :: p :: ur) i₂ v (Zphi a ur i₁ n₁ (p :: q :: v) f) :=
  Zgen_exch (isGenFam_phi i₁ n₁) (isGenFam_counit i₂) a ur [p, q] v f

/-- Interchange: a unit and, on its right behind two letters, a generator `χ`
    can be applied in either
order. -/
theorem sw_unit_chi_2 (a : X) (ur : List (Letter I)) (i₁ : I) (p q : Letter I) (i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i₁ (p :: q :: (-1, i₂) :: (1, i₂) :: v) (Zchi a (q :: p :: (1, i₁) ::
        (-1, i₁) :: ur) i₂ n₂ v f) =
      Zchi a (q :: p :: ur) i₂ n₂ v (Zunit a ur i₁ (p :: q :: v) f) :=
  Zgen_exch (isGenFam_unit i₁) (isGenFam_chi i₂ n₂) a ur [p, q] v f

/-- Interchange: a generator `φ` and, on its right next to it, a sideways crossing
    can be applied in either
order. -/
theorem sw_phi_sigma_0 (a : X) (ur : List (Letter I)) (i₁ : I) (n₁ : ℕ) (i₂ j₂ : I)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i₁ n₁ ((1, i₂) :: (-1, j₂) :: v) (Zsigma a ((-1, i₁) :: (1, i₁) :: ur) i₂ j₂ v f) =
      Zsigma a ur i₂ j₂ v (Zphi a ur i₁ n₁ ((-1, j₂) :: (1, i₂) :: v) f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_phi_unit_0, sw_phi_cross_1, sw_phi_counit_2]

/-- Interchange: a sideways crossing and, on its right next to it, a generator `χ`
    can be applied in either
order. -/
theorem sw_sigma_chi_0 (a : X) (ur : List (Letter I)) (i₁ j₁ i₂ : I) (n₂ : ℕ)
    (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i₁ j₁ ((-1, i₂) :: (1, i₂) :: v) (Zchi a ((1, i₁) :: (-1, j₁) :: ur) i₂ n₂ v f) =
      Zchi a ((-1, j₁) :: (1, i₁) :: ur) i₂ n₂ v (Zsigma a ur i₁ j₁ v f) :=
  by
  rw [Zsigma_apply, Zsigma_apply, sw_counit_chi_0, sw_cross_chi_1, sw_unit_chi_2]

end KacMoody
