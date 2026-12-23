import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.OddCoordinates

/-!
# Moving a morphism along a derivation

Derivations of the smooth functions act on the functions on a superdomain.  If two morphisms into a
superdomain differ on the coordinates by the product of a derivation with an even function of square
zero, then they differ in this way on all functions.

## Main definitions

* `FurtherTheory.extendDerivation q d`: the derivation `d` applied to all coefficients.

## Main results

* `FurtherTheory.CSManifold.onGlobal_eq_add`: the difference of two such morphisms.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheory

open CliffordAlgebra (contractLeft)

section Contraction

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {d : Module.Dual ℂ N} {v : N}

theorem eq_ι_mul_contractLeft (hv : d v = 1) {w : ExteriorAlgebra ℂ N}
    (h : ExteriorAlgebra.ι ℂ v * w = 0) : w = ExteriorAlgebra.ι ℂ v * contractLeft d w := by
  have := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ N)) d v w
  rw [hv, one_smul] at this
  exact sub_eq_zero.1 (this.symm.trans ((congrArg _ h).trans (map_zero _)))

theorem algebraMapInv_eq_zero_of_ι_mul (hv : d v = 1) {w : ExteriorAlgebra ℂ N}
    (h : ExteriorAlgebra.ι ℂ v * w = 0) : ExteriorAlgebra.algebraMapInv w = 0 := by
  rw [eq_ι_mul_contractLeft hv h, map_mul]
  simp [ExteriorAlgebra.algebraMapInv]

theorem contractLeft_map {l : M →ₗ[ℂ] N} (hl : ∀ m, d (l m) = 0) (w : ExteriorAlgebra ℂ M) :
    contractLeft d (ExteriorAlgebra.map l w) = 0 := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    exact (congrArg _ (AlgHom.commutes (ExteriorAlgebra.map l) r)).trans
      (CliffordAlgebra.contractLeft_algebraMap _ d r)
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul x m hx =>
    rw [map_mul]
    refine (congrArg (fun a => contractLeft d (a * _)) (ExteriorAlgebra.map_apply_ι l m)).trans ?_
    refine (CliffordAlgebra.contractLeft_ι_mul d (l m) _).trans ?_
    rw [hl, hx, zero_smul, mul_zero, sub_zero]

theorem map_eq_zero_of_ι_mul (hv : d v = 1) {l : M →ₗ[ℂ] N} (hl : ∀ m, d (l m) = 0)
    {w : ExteriorAlgebra ℂ M} (h : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.map l w = 0) :
    ExteriorAlgebra.map l w = 0 := by
  rw [eq_ι_mul_contractLeft hv h, contractLeft_map hl, mul_zero]

theorem algebraMapInv_map (l : M →ₗ[ℂ] N) (w : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map l w) = ExteriorAlgebra.algebraMapInv w :=
  DFunLike.congr_fun (f := ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map l))
    (g := ExteriorAlgebra.algebraMapInv)
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp [ExteriorAlgebra.algebraMapInv])) w

end Contraction

variable {p q : ℕ}

section Derivation

variable {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- A linear operator on the smooth functions applied to all coefficients of a function on a
superdomain. -/
def extendDerivation (q : ℕ) (d : smoothFunctions V →ₗ[ℂ] smoothFunctions V) :
    grassmannFunctions p q V →ₗ[ℂ] grassmannFunctions p q V :=
  (tensorEquiv q V).toLinearMap ∘ₗ d.rTensor _ ∘ₗ (tensorEquiv q V).symm.toLinearMap

variable {d : smoothFunctions V →ₗ[ℂ] smoothFunctions V}

theorem extendDerivation_mul_ofGrassmann (f : smoothFunctions V)
    (w : ExteriorAlgebra ℂ (Fin q → ℂ)) :
    extendDerivation q d (ofSmooth q f * ofGrassmann V w) = ofSmooth q (d f) * ofGrassmann V w := by
  rw [← tensorEquiv_tmul, ← tensorEquiv_tmul]
  simp [extendDerivation]

/-- The functions on a superdomain are sums of products of smooth functions with elements of the
exterior algebra. -/
theorem grassmannFunctions_induction {P : grassmannFunctions p q V → Prop}
    (h : ∀ f w, P (ofSmooth q f * ofGrassmann V w)) (hadd : ∀ a b, P a → P b → P (a + b))
    (a : grassmannFunctions p q V) : P a := by
  obtain ⟨t, rfl⟩ := (tensorEquiv q V).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simpa using h 0 0
  | tmul f w => exact tensorEquiv_tmul f w ▸ h f w
  | add x y hx hy => exact map_add (tensorEquiv q V) x y ▸ hadd _ _ hx hy

/-- The coefficients of a derivative are the derivatives of the coefficients. -/
theorem applyForm_extendDerivation (l : ExteriorAlgebra ℂ (Fin q → ℂ) →ₗ[ℂ] ℂ)
    (a : grassmannFunctions p q V) : applyForm l (extendDerivation q d a) = d (applyForm l a) := by
  have h : ∀ f w, applyForm l (ofSmooth q f * ofGrassmann V w) = l w • f := fun f w =>
    Subtype.ext (funext fun x => by
      change l (algebraMap ℂ _ (f.1 x) * w) = l w * f.1 x
      rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm])
  induction a using grassmannFunctions_induction with
  | h f w => rw [extendDerivation_mul_ofGrassmann, h, h, map_smul]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

theorem extendDerivation_ofSmooth (f : smoothFunctions V) :
    extendDerivation q d (ofSmooth q f) = ofSmooth q (d f) := by
  have h := extendDerivation_mul_ofGrassmann (d := d) f (1 : ExteriorAlgebra ℂ (Fin q → ℂ))
  rwa [map_one, mul_one, mul_one] at h

theorem extendDerivation_ofGrassmann (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (w : ExteriorAlgebra ℂ (Fin q → ℂ)) : extendDerivation q d (ofGrassmann V w) = 0 := by
  have h := extendDerivation_mul_ofGrassmann (d := d) 1 w
  have h1 : d 1 = 0 := by
    have := hd 1 1
    rwa [mul_one, mul_one, one_mul, left_eq_add] at this
  rwa [map_one, one_mul, h1, map_zero, zero_mul] at h

/-- A homomorphism of algebras can be moved along a derivation by an element of square zero. -/
def addDerivation {A B : Type*} [CommRing A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (Φ : A →ₐ[ℂ] B) (d : A →ₗ[ℂ] A) (hd : ∀ a b, d (a * b) = d a * b + a * d b) (e : B)
    (he : e * e = 0) (hc : ∀ b, Commute e b) : A →ₐ[ℂ] B :=
  AlgHom.ofLinearMap (Φ.toLinearMap + (LinearMap.mulLeft ℂ e).comp (Φ.toLinearMap.comp d))
    (by
      have h1 : d 1 = 0 := by
        have := hd 1 1
        rwa [mul_one, mul_one, one_mul, left_eq_add] at this
      simp [h1])
    fun a b => by
      have h2 : e * Φ (d a) * (e * Φ (d b)) = 0 := by
        rw [mul_assoc, ← mul_assoc (Φ (d a)), ← (hc (Φ (d a))).eq, mul_assoc, ← mul_assoc, he,
          zero_mul]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.mulLeft_apply, hd, map_add, map_mul, mul_add, add_mul, h2, add_zero]
      rw [← mul_assoc, ← mul_assoc (Φ a), ← (hc (Φ a)).eq, mul_assoc e (Φ a), add_assoc]

/-- A homomorphism from the functions on a superdomain can be moved along a derivation by a central
element of square zero. -/
theorem exists_algHom_add_derivation {B : Type*} [Ring B] [Algebra ℂ B]
    (G : grassmannFunctions p q V →ₐ[ℂ] B) (hd : ∀ a b, d (a * b) = d a * b + a * d b) {e : B}
    (he : e * e = 0) (hc : ∀ b, Commute e b) :
    ∃ Ψ : grassmannFunctions p q V →ₐ[ℂ] B, ∀ a, Ψ a = G a + e * G (extendDerivation q d a) := by
  have hF : ∀ f, addDerivation (G.comp (ofSmooth q)) d hd e he hc f =
      G (ofSmooth q f) + e * G (ofSmooth q (d f)) := fun _ => rfl
  have hG : ∀ f w, Commute (G (ofSmooth q f)) (G (ofGrassmann V w)) := fun f w =>
    (commute_ofSmooth_ofGrassmann f w).map G
  obtain ⟨Ψ, h₁, h₂⟩ := exists_algHom_extend (addDerivation (G.comp (ofSmooth q)) d hd e he hc)
    (G.comp (ofGrassmann V)) fun f w => by
      rw [hF]
      exact (hG f w).add_left ((hc _).mul_left (hG _ w))
  refine ⟨Ψ, fun a => ?_⟩
  induction a using grassmannFunctions_induction with
  | h f w =>
    rw [map_mul, h₁, h₂, hF, extendDerivation_mul_ofGrassmann, map_mul, map_mul, add_mul, mul_assoc]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, mul_add, add_add_add_comm]

end Derivation

namespace CSManifold

open Supermanifold (openImage)

variable {W : Opens (EuclideanSpace ℝ (Fin p))} {T : CSManifold.{0}}

theorem HasValue.onGlobal {M N : CSManifold} (f : Hom M N) {a : N.functions ⊤} {x : M.space} {c : ℂ}
    (h : N.HasValue a (f x) c) : M.HasValue (f.onGlobal a) x c :=
  (h.pullback f).restrict _ trivial

/-- Two morphisms into a superdomain that differ on the coordinates by a derivation times an even
function of square zero differ in this way on all functions. -/
theorem onGlobal_eq_add {g g' : Hom T (superDomain p q W)} {e : T.functions ⊤} (he : e * e = 0)
    (hp : (T.functions ⊤).parity e = e)
    {d : smoothFunctions (openImage (⊤ : Opens W)) →ₗ[ℂ] smoothFunctions (openImage (⊤ : Opens W))}
    (hd : ∀ a b, d (a * b) = d a * b + a * d b)
    (hX : ∀ i, g'.onGlobal (evenCoord i) = g.onGlobal (evenCoord i) +
      e * g.onGlobal (ofSmooth q (d (coordinate i))))
    (hΘ : ∀ j, g'.onGlobal (oddCoord j) = g.onGlobal (oddCoord j))
    (a : (superDomain p q W).functions ⊤) :
    g'.onGlobal a = g.onGlobal a + e * g.onGlobal (extendDerivation q d a) := by
  obtain ⟨Ψ, hΨ⟩ := exists_algHom_add_derivation (q := q) (B := T.functions ⊤)
    g.onGlobal.toAlgHom hd he fun b => (T.functions ⊤).even_comm e b hp
  have h : g'.onGlobal.toAlgHom = Ψ := by
    refine algHom_ext_superDomain (T := T) (U := ⊤) (V := ⊤) (b := g') (fun _ _ => trivial)
      (fun i x _ => hasValue_onGlobal g' i x) (fun i => ?_) fun j => ?_
    · refine (hX i).trans (Eq.trans ?_ (hΨ (ofSmooth q (coordinate i))).symm)
      exact congrArg (fun b => g.onGlobal (evenCoord i) + e * g.onGlobal b)
        (extendDerivation_ofSmooth (d := d) (coordinate i)).symm
    · refine (hΘ j).trans (Eq.trans ?_ (hΨ (ofGrassmann _ (.ι ℂ (Pi.single j 1)))).symm)
      refine (add_zero _).symm.trans (congrArg (g.onGlobal (oddCoord j) + ·) ?_)
      exact ((congrArg (fun b => e * g.onGlobal b) (extendDerivation_ofGrassmann hd _)).trans
        ((congrArg (e * ·) (map_zero _)).trans (mul_zero e))).symm
  exact (DFunLike.congr_fun h a).trans (hΨ a)

end CSManifold

end FurtherTheory

end
